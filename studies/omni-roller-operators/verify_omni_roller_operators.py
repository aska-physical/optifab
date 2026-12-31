"""Verify Lean proofs, exact identities, numerical bounds and source hygiene."""

import argparse
import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile

STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
ALLOWED_ROOT_PY = frozenset(
    {
        "omni_roller_oracle.py",
        "omni_roller_benchmarks.py",
        "verify_omni_roller_operators.py",
        "test_omni_roller_operators.py",
    }
)
ALLOWED_LAKEFILE_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
FORBIDDEN_PATH_PATTERNS = (
    re.compile(r"/ho" + r"me/[A-Za-z0-9_.-]+"),
    re.compile(r"/Us" + r"ers/[A-Za-z0-9_.-]+"),
    re.compile(r"C:\\Us" + r"ers\\[A-Za-z0-9_.-]+"),
)
FORBIDDEN_EXTS = (
    ".pyc",
    ".pyo",
    ".npy",
    ".npz",
    ".pkl",
    ".pt",
    ".pth",
    ".bin",
    ".safetensors",
    ".gguf",
    ".so",
)

FORBIDDEN_ORACLE_NAMES = frozenset(
    {
        "float",
        "complex",
        "round",
        "divmod",
        "eval",
        "exec",
        "compile",
        "__import__",
        "globals",
        "locals",
        "builtins",
        "vars",
        "setattr",
        "delattr",
        "dir",
        "breakpoint",
        "open",
        "getattr",
        "input",
    }
)
FORBIDDEN_ORACLE_ATTRS = frozenset(
    {
        "format",
        "format_map",
        "loads",
        "load",
        "JSONDecoder",
        "truediv",
        "read_text",
        "write_text",
        "read_bytes",
        "write_bytes",
        "stat",
        "__globals__",
        "__builtins__",
        "__subclasses__",
        "__class__",
        "__base__",
        "__bases__",
        "__mro__",
        "__dict__",
        "__getattribute__",
        "__reduce__",
        "__new__",
        "__truediv__",
        "__rtruediv__",
        "__itruediv__",
        "__pow__",
        "__float__",
    }
)
ALLOWED_ORACLE_IMPORTS = frozenset({"fractions", "math"})
ALLOWED_ORACLE_MATH_ATTRS = frozenset({"gcd", "lcm", "isqrt", "comb", "factorial"})


class VerificationError(RuntimeError):
    """Fail-closed verification exception."""


def _is_strict_int(x):
    return type(x) is int


def _is_strict_num(x):
    return type(x) is int or type(x) is float


def _open_nofollow_dir_chain(path):
    """Walk ancestor directories with O_DIRECTORY|O_NOFOLLOW to prevent symlink traversal."""
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    parts = [p for p in parent.split(os.sep) if p]
    dir_fd = os.open(os.sep, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in parts:
            next_fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fd)
            os.close(dir_fd)
            dir_fd = next_fd
    except Exception:
        os.close(dir_fd)
        raise
    return dir_fd, os.path.basename(abs_path)


def safe_read_bytes(path):
    """Read regular file safely with O_NOFOLLOW|O_NONBLOCK and S_ISREG check."""
    dir_fd, fname = _open_nofollow_dir_chain(path)
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0)
        fd = os.open(fname, flags, dir_fd=dir_fd)
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise VerificationError("NON_REGULAR_FILE: " + os.path.basename(path))
        chunks = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks), st
    finally:
        os.close(fd)


def safe_read_text(path):
    raw, st = safe_read_bytes(path)
    if b"\r" in raw:
        raise VerificationError("CRLF_LINE_ENDING: " + os.path.basename(path))
    return raw.decode("utf-8"), st


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("DUPLICATE_JSON_KEY: " + repr(k))
        out[k] = v
    return out


def _parse_float_finite(token):
    if len(token) > 64:
        raise VerificationError("FLOAT_TOKEN_TOO_LONG")
    val = float(token)
    if not math.isfinite(val):
        raise VerificationError("NON_FINITE_FLOAT: " + token)
    if val == 0.0:
        stripped = token.lstrip("+-").split("e")[0].split("E")[0].replace(".", "")
        if any(ch != "0" for ch in stripped):
            raise VerificationError("FLOAT_UNDERFLOW_TO_ZERO: " + token)
    return val


def _reject_json_constant(token):
    raise VerificationError("FORBIDDEN_JSON_CONSTANT: " + token)


def strict_json_loads(text):
    if "\r" in text:
        raise VerificationError("CR_IN_JSON")
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_float_finite,
        parse_constant=_reject_json_constant,
    )


def strict_json_eq(a, b):
    """Exact type-strict recursive equality (0 bool==int, 0 NaN/inf, signed -0.0 aware)."""
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a != b:
            return False
        return math.copysign(1.0, a) == math.copysign(1.0, b)
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b:
                return False
            if not strict_json_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    return a == b


def canonical_json_bytes(obj):
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return text.encode("utf-8")


def audit_pure_q_oracle_ast(source_text):
    """Closed-world full ast.walk scanner banning floats, dynamic bypasses, and non-Q operations."""
    violations = []
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        return False, ["SYNTAX_ERROR: " + str(exc)]

    def _check_dup_defs(stmts):
        seen = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if st.name in seen:
                    violations.append("AST_DUP_DEF: " + st.name)
                seen.add(st.name)
                _check_dup_defs(st.body)
            elif isinstance(st, (ast.If, ast.For, ast.While, ast.With)):
                _check_dup_defs(st.body)
                if hasattr(st, "orelse"):
                    _check_dup_defs(st.orelse)
            elif isinstance(st, ast.Try):
                _check_dup_defs(st.body)
                for h in st.handlers:
                    _check_dup_defs(h.body)
                _check_dup_defs(st.orelse)
                _check_dup_defs(st.finalbody)

    _check_dup_defs(tree.body)
    top_level_imports = set(id(n) for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom)))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value) is float or type(node.value) is complex:
                violations.append("FORBIDDEN_FLOAT_OR_COMPLEX_LITERAL: " + repr(node.value))
        elif isinstance(node, ast.Import):
            if id(node) not in top_level_imports:
                violations.append("FORBIDDEN_NESTED_IMPORT")
            for alias in node.names:
                if alias.name not in ALLOWED_ORACLE_IMPORTS or alias.asname is not None:
                    violations.append("FORBIDDEN_IMPORT: " + alias.name)
        elif isinstance(node, ast.ImportFrom):
            if id(node) not in top_level_imports:
                violations.append("FORBIDDEN_NESTED_IMPORTFROM")
            if node.level != 0 or node.module != "fractions":
                violations.append("FORBIDDEN_IMPORTFROM: " + str(node.module))
            for alias in node.names:
                if alias.name != "Fraction" or alias.asname is not None:
                    violations.append("FORBIDDEN_IMPORTFROM_NAME: " + alias.name)
        elif isinstance(node, ast.Div):
            violations.append("FORBIDDEN_TRUEDIV_OPERATOR")
        elif isinstance(node, ast.Pow):
            violations.append("FORBIDDEN_POW_OPERATOR")
        elif isinstance(node, ast.Mod):
            violations.append("FORBIDDEN_MOD_OPERATOR")
        elif isinstance(node, ast.Assert):
            violations.append("FORBIDDEN_BARE_ASSERT")
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_ORACLE_NAMES:
                violations.append("FORBIDDEN_NAME: " + node.id)
        elif isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN_ORACLE_ATTRS:
                violations.append("FORBIDDEN_ATTR: " + node.attr)
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in ALLOWED_ORACLE_MATH_ATTRS:
                    violations.append("FORBIDDEN_MATH_ATTR: " + node.attr)
    return len(violations) == 0, violations


def clean_lean_source(src):
    """Char-by-char Lean 4 lexer stripping comments and string/char literals while preserving line structure."""
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue
        if ch == "'" and i + 2 < n:
            if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    if block_depth != 0:
        raise VerificationError("UNCLOSED_LEAN_BLOCK_COMMENT")
    return "".join(out)


def audit_lean_static(lean_dir):
    """Static Pure-Init Lean 4.36.0 hygiene check on lakefile.toml, lake-manifest.json, and *.lean."""
    findings = []
    tc_text, _ = safe_read_text(os.path.join(lean_dir, "lean-toolchain"))
    if tc_text.strip() != "leanprover/lean4:v4.36.0":
        findings.append("BAD_TOOLCHAIN: " + tc_text.strip())

    man_text, _ = safe_read_text(os.path.join(lean_dir, "lake-manifest.json"))
    manifest = strict_json_loads(man_text)
    pkgs = manifest.get("packages")
    if not isinstance(pkgs, list) or len(pkgs) != 0:
        findings.append("NON_EMPTY_LAKE_PACKAGES")

    lf_text, _ = safe_read_text(os.path.join(lean_dir, "lakefile.toml"))
    for raw_line in lf_text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line == "[[lean_lib]]":
            continue
        if "=" in line:
            key = line.split("=", 1)[0].strip()
            if key not in ALLOWED_LAKEFILE_KEYS:
                findings.append("FORBIDDEN_LAKEFILE_KEY: " + key)
        else:
            findings.append("UNRECOGNIZED_LAKEFILE_LINE: " + line)

    lib_path = os.path.join(lean_dir, "OmniRollerOperators.lean")
    lib_src, _ = safe_read_text(lib_path)
    cleaned = clean_lean_source(lib_src)

    banned_patterns = (
        (r"\bsorry\b", "LEAN_SORRY"),
        (r"\baxiom\b", "LEAN_AXIOM"),
        (r"\bopaque\b", "LEAN_OPAQUE"),
        (r"\bunsafe\b", "LEAN_UNSAFE"),
        (r"\bnoncomputable\b", "LEAN_NONCOMPUTABLE"),
        (r"\bnative_decide\b", "LEAN_NATIVE_DECIDE"),
        (r"\bbv_decide\b", "LEAN_BV_DECIDE"),
        (r"\bbv_check\b", "LEAN_BV_CHECK"),
        (r"\bset_option\b", "LEAN_SET_OPTION"),
        (r"\brun_cmd\b", "LEAN_RUN_CMD"),
        (r"\brun_elab\b", "LEAN_RUN_ELAB"),
        (r"#eval\b", "LEAN_HASH_EVAL"),
        (r"\bimport\s+", "LEAN_IMPORT_IN_PURE_INIT_LIB"),
        (r"\bpropext\b", "LEAN_PROPEXT_REF"),
        (r"\bClassical\.choice\b", "LEAN_CLASSICAL_REF"),
        (r"\bQuot\.sound\b", "LEAN_QUOT_SOUND_REF"),
        (r"\bmacro\b", "LEAN_MACRO"),
        (r"\belab\b", "LEAN_ELAB"),
        (r"\bsyntax\b", "LEAN_SYNTAX"),
        (r"\battribute\b", "LEAN_ATTRIBUTE"),
        (r"\bnotation\b", "LEAN_NOTATION"),
        (r"\bsimp\b", "LEAN_SIMP"),
        (r"\bdsimp\b", "LEAN_DSIMP"),
        (r"\bgrind\b", "LEAN_GRIND"),
        (r"\bomega\b", "LEAN_OMEGA"),
        (r"\bprivate\s+theorem\b", "LEAN_PRIVATE_THEOREM"),
        (r"\bprotected\s+theorem\b", "LEAN_PROTECTED_THEOREM"),
    )
    for pat, code in banned_patterns:
        if re.search(pat, cleaned):
            findings.append(code)

    thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", cleaned)
    sec1_marker = "## Section 1 (R1)"
    if sec1_marker not in lib_src:
        findings.append("MISSING_SECTION_1_MARKER")
        domain_thms = []
    else:
        sec1_clean = clean_lean_source(lib_src[lib_src.index(sec1_marker):])
        domain_thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", sec1_clean)

    va_path = os.path.join(lean_dir, "VerifyAxioms.lean")
    va_src, _ = safe_read_text(va_path)
    va_clean = clean_lean_source(va_src)
    va_imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)", va_clean)
    if va_imports != ["OmniRollerOperators"]:
        findings.append("BAD_VERIFY_AXIOMS_IMPORTS: " + str(va_imports))
    va_printed = re.findall(r"(?m)^#print\s+axioms\s+OmniRollerOperators\.([A-Za-z0-9_']+)", va_clean)
    if set(va_printed) != set(thms) or len(va_printed) != len(thms):
        findings.append("VERIFY_AXIOMS_THEOREM_SET_MISMATCH")

    return {
        "static_ok": len(findings) == 0,
        "findings": findings,
        "total_theorems": len(thms),
        "domain_theorems": len(domain_thms),
        "theorem_names": thms,
        "packages_count": len(pkgs) if isinstance(pkgs, list) else -1,
    }


def run_live_lean_verification(lean_dir, expected_theorem_names):
    """Run isolated temp lake build (0 warnings) + live #print axioms ([]) + leanchecker --fresh RC=0."""
    leanchecker = shutil.which("leanchecker")
    if not leanchecker or not os.access(leanchecker, os.X_OK):
        raise VerificationError("LEANCHECKER_BINARY_NOT_FOUND")
    if os.path.exists(os.path.join(lean_dir, ".lake")):
        raise VerificationError("FORBIDDEN_DOT_LAKE_IN_SOURCE_DIR")

    with tempfile.TemporaryDirectory(prefix="omni_roller_lean_") as td:
        dst = os.path.join(td, "lean_pkg")
        shutil.copytree(lean_dir, dst)
        proc = subprocess.run(
            ["lake", "build"],
            cwd=dst,
            capture_output=True,
            text=True,
            timeout=240,
        )
        combined = proc.stdout + "\n" + proc.stderr
        warn_count = 0
        empty_axioms = set()
        nonempty_axioms = []
        for line in combined.splitlines():
            low = line.lower()
            if "warning:" in low:
                warn_count += 1
            m_empty = re.search(r"'OmniRollerOperators\.([A-Za-z0-9_']+)' does not depend on any axioms", line)
            if m_empty:
                empty_axioms.add(m_empty.group(1))
            elif "depends on axioms:" in line:
                nonempty_axioms.append(line.strip())

        lc = subprocess.run(
            ["lake", "env", leanchecker, "--fresh", "OmniRollerOperators"],
            cwd=dst,
            capture_output=True,
            text=True,
            timeout=240,
        )
        all_empty = (
            proc.returncode == 0
            and warn_count == 0
            and len(nonempty_axioms) == 0
            and empty_axioms == set(expected_theorem_names)
        )
        return {
            "live_lean_ran": True,
            "lake_build_rc": proc.returncode,
            "lake_warnings": warn_count,
            "live_empty_axiom_count": len(empty_axioms),
            "expected_theorem_count": len(expected_theorem_names),
            "nonempty_axiom_lines": nonempty_axioms,
            "all_literal_empty_axioms": all_empty,
            "leanchecker_fresh_rc": lc.returncode,
            "leanchecker_fresh_ok": (lc.returncode == 0 and lc.stdout == "" and lc.stderr == ""),
        }


def audit_workspace_hygiene(study_dir):
    """Single os.walk(followlinks=False) rejecting symlinks, non-regular files, leaks, CRLF, and rogue .py."""
    findings = []
    for entry in os.listdir(study_dir):
        full = os.path.join(study_dir, entry)
        if os.path.islink(full):
            findings.append("SYMLINK_ROOT: " + entry)
        if entry.endswith(".py") and entry not in ALLOWED_ROOT_PY:
            findings.append("ROGUE_ROOT_PY: " + entry)
        if entry in (".lake", "__pycache__"):
            findings.append("FORBIDDEN_CACHE_DIR: " + entry)

    for root, dirs, files in os.walk(study_dir, followlinks=False):
        for d in list(dirs):
            full_d = os.path.join(root, d)
            if os.path.islink(full_d):
                findings.append("SYMLINK_DIR: " + os.path.relpath(full_d, study_dir))
            if d in (".lake", "__pycache__"):
                findings.append("FORBIDDEN_DIR: " + os.path.relpath(full_d, study_dir))
        for fname in files:
            full_f = os.path.join(root, fname)
            rel = os.path.relpath(full_f, study_dir)
            if os.path.islink(full_f):
                findings.append("SYMLINK_FILE: " + rel)
                continue
            low = fname.lower()
            if any(low.endswith(ext) for ext in FORBIDDEN_EXTS):
                findings.append("FORBIDDEN_BINARY_OR_CACHE: " + rel)
                continue
            raw, _ = safe_read_bytes(full_f)
            if raw.startswith(b"\x7fELF"):
                findings.append("ELF_BINARY_DETECTED: " + rel)
            if b"\r" in raw:
                findings.append("CRLF_DETECTED: " + rel)
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError:
                findings.append("NON_UTF8_FILE: " + rel)
                continue
            for pat in FORBIDDEN_PATH_PATTERNS:
                if pat.search(text):
                    findings.append("HOST_PATH_LEAK: " + rel)
    return len(findings) == 0, findings


def load_verified_oracle(study_dir):
    """Fail-closed oracle loader: audits AST and inode BEFORE importing."""
    oracle_audited = False
    oracle_path = os.path.join(study_dir, "omni_roller_oracle.py")
    if not os.path.exists(oracle_path) or os.path.islink(oracle_path):
        raise VerificationError("ORACLE_MISSING_OR_SYMLINK")
    src, st = safe_read_text(oracle_path)
    ast_ok, ast_violations = audit_pure_q_oracle_ast(src)
    if not ast_ok:
        raise VerificationError("ORACLE_AST_VIOLATIONS: " + "; ".join(ast_violations))
    oracle_audited = True

    spec = importlib.util.spec_from_file_location("omni_roller_oracle_verified", oracle_path)
    if spec is None or spec.loader is None:
        raise VerificationError("ORACLE_SPEC_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod_file = getattr(mod, "__file__", None)
    if not mod_file or os.lstat(mod_file).st_ino != st.st_ino:
        raise VerificationError("ORACLE_INODE_SHADOW_MISMATCH")
    return mod, oracle_audited, ast_violations


def load_benchmarks_module(study_dir):
    bench_path = os.path.join(study_dir, "omni_roller_benchmarks.py")
    if not os.path.exists(bench_path) or os.path.islink(bench_path):
        raise VerificationError("BENCHMARKS_MISSING_OR_SYMLINK")
    _, st = safe_read_text(bench_path)
    spec = importlib.util.spec_from_file_location("omni_roller_benchmarks_verified", bench_path)
    if spec is None or spec.loader is None:
        raise VerificationError("BENCHMARKS_SPEC_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod_file = getattr(mod, "__file__", None)
    if not mod_file or os.lstat(mod_file).st_ino != st.st_ino:
        raise VerificationError("BENCHMARKS_INODE_SHADOW_MISMATCH")
    return mod


def _parse_frac_str(s):
    if type(s) is not str or "/" not in s:
        raise VerificationError("INVALID_FRACTION_STRING: " + repr(s))
    parts = s.split("/")
    if len(parts) != 2:
        raise VerificationError("INVALID_FRACTION_STRING: " + repr(s))
    return Fraction(int(parts[0]), int(parts[1]))


def evaluate_all_gates(study_dir, static_lean_only=False):
    hygiene_ok, hygiene_findings = audit_workspace_hygiene(study_dir)
    oracle_mod, oracle_audited, ast_violations = load_verified_oracle(study_dir)
    bench_mod = load_benchmarks_module(study_dir)

    lean_dir = os.path.join(study_dir, "lean")
    lean_static = audit_lean_static(lean_dir)
    if static_lean_only:
        lean_live = {
            "live_lean_ran": False,
            "lake_build_rc": -1,
            "lake_warnings": -1,
            "live_empty_axiom_count": 0,
            "expected_theorem_count": lean_static["total_theorems"],
            "nonempty_axiom_lines": ["STATIC_LEAN_MODE_NO_LIVE_EXECUTION"],
            "all_literal_empty_axioms": False,
            "leanchecker_fresh_rc": -1,
            "leanchecker_fresh_ok": False,
        }
    else:
        lean_live = run_live_lean_verification(lean_dir, lean_static["theorem_names"])

    benches = bench_mod.run_all_benchmarks(oracle_mod)
    r1 = benches["bench_r1"]
    r2 = benches["bench_r2"]
    r3 = benches["bench_r3"]
    r4 = benches["bench_r4"]

    # lean: Pure-Init Lean 4.36.0
    lean_checks = (
        lean_static["static_ok"],
        lean_static["domain_theorems"] >= 120,
        lean_static["packages_count"] <= 0,
        lean_live["live_lean_ran"],
        lean_live["all_literal_empty_axioms"],
        lean_live["leanchecker_fresh_ok"],
    )

    # kinematics: Bench R1
    r1_ex = r1["exact_q"]
    r1_s2 = r1["exact_q_s2"]
    r1_num = r1["numerical"]
    kinematics_checks = (
        r1_ex["pfaffian_headings_count"] >= 5,
        r1_ex["pfaffian_all_ok"],
        r1_ex["omni3_pyth_ok"],
        r1_ex["omni3_qsqrt3_ok"],
        r1_ex["omni3_qsqrt3_isotropy_energy_ok"],
        r1_ex["mecanum_synthesis_ok"],
        r1_ex["two_arc_all_ok"],
        _parse_frac_str(r1_ex["two_arc_d256_ratio"]) >= 32,
        r1_ex["commutator_all_ok"],
        _parse_frac_str(r1_ex["commutator_e32_ratio"]) >= 100,
        r1_num["two_arc_y_err"] <= 1e-06,
        r1_num["two_arc_penalty"] >= 20.0,
        r1_num["four_arc_target_err"] <= 1e-06,
        r1_num["four_arc_penalty"] >= 20.0,
        r1_s2["cayley_s2_all_ok"],
        r1_num["sphere_holonomic_advantage"] >= 10.0,
    )

    # nullspace: Bench R2
    r2_ex = r2["exact_q"]
    r2_pc = r2["pcwsc_empirical"]
    nullspace_checks = (
        r2_ex["mecanum_full_rank"] == 3,
        r2_ex["mp_identities_ok"],
        r2_ex["pythagorean_all_ok"],
        r2_ex["zero_scrub_at_alpha0_ok"],
        r2_ex["strict_optimality_all_ok"],
        r2_ex["projector_algebra_ok"],
        r2_ex["wrong_null_control_ok"],
        r2_ex["singularity_all_ok"],
        r2_ex["singularity_count"] >= 5,
        r2_pc["benign_leakage_projected"] <= 1e-12,
        r2_pc["isotropic_benign_leakage_mean"] >= 0.4,
        r2_pc["parseval_err"] <= 1e-12,
    )

    # preload: Bench R3
    r3_ex = r3["exact_q"]
    r3_sim = r3["backlash_sim"]
    preload_checks = (
        r3_ex["centers_sum_zero_ok"],
        r3_ex["diag_elimination_ok"],
        r3_ex["over_violates_kamm"],
        r3_ex["empty_window_ok"],
        r3_ex["forced_neg_ok"],
        r3_ex["counterexample_alpha0_feasible"],
        r3_ex["kamm_2d_rejects_scalar_safe"],
        r3_sim["rmse_drop_ratio"] >= 10.0,
        r3_sim["controlled_preload"]["deadzone_hits"] == 0,
        r3_sim["controlled_preload"]["kamm_clips"] == 0,
        r3_sim["over_preload_kamm_clip"]["tracking_rmse"] > r3_sim["controlled_preload"]["tracking_rmse"],
    )

    # roller_bed: Bench R4
    r4_ex = r4["exact_q"]
    r4_ms = r4["multi_step_sorting"]
    r4_null = r4["r5_matched_nulls"]
    roller_bed_checks = (
        r4_ex["eisenstein_and_rot60_ok"],
        r4_ex["disjoint_21_cells_ok"],
        r4_ex["radial_stretch_zero_ok"],
        r4_ex["tangential_identity_ok"],
        r4_ex["centroid_vel_zero_err_ok"],
        r4_ex["rosette_inertia_24_ok"],
        r4_ex["torque_inertia_exact_ok"],
        r4_ex["intra_footprint_scrub_zero_ok"],
        r4_ex["cayley_se2_10step_zero_drift"],
        r4_ex["euler_drifts"],
        r4_ex["handoff_leak_witness_ok"],
        r4_ex["overlap_k2_ok"],
        r4_ex["overlap_k3_ok"],
        r4_ex["aligned_1dof_ok"],
        r4_ms["separation_positive"],
        r4_null["uniform_belt_fails"],
        r4_null["random_null_trials"] >= 256,
        r4_null["random_null_mean_scrub"] >= 10.0,
        r4_null["random_null_mean_omega_err_ratio"] >= 0.5,
        r4_null["random_null_max_energy_mismatch"] <= 1e-12,
        r4_null["random_null_max_mean_vel_mismatch"] <= 1e-12,
        r4_null["aligned_1dof_lateral_loss_fraction"] == 1.0,
    )

    # hygiene: Hardened Verification & Hygiene
    hygiene_checks = (
        oracle_audited is True,
        len(ast_violations) == 0,
        hygiene_ok is True,
        len(hygiene_findings) == 0,
    )

    checks = {
        "lean": lean_checks,
        "kinematics": kinematics_checks,
        "nullspace": nullspace_checks,
        "preload": preload_checks,
        "roller_bed": roller_bed_checks,
        "hygiene": hygiene_checks,
    }
    gates = {name: all(group) for name, group in checks.items()}
    overall_pass = all(gates.values())

    lean_summary = {
        "static_ok": lean_static["static_ok"],
        "findings": lean_static["findings"],
        "total_theorems": lean_static["total_theorems"],
        "domain_theorems": lean_static["domain_theorems"],
        "core_theorems": lean_static["total_theorems"] - lean_static["domain_theorems"],
        "packages_count": lean_static["packages_count"],
        "live": lean_live,
    }

    payload = {
        "schema": "omni_roller_operators.v1",
        "verification_mode": "STATIC_LEAN_FAIL_CLOSED" if static_lean_only else "LIVE_LEAN_KERNEL_VERIFIED",
        "oracle_audited": oracle_audited,
        "hygiene_ok": hygiene_ok,
        "hygiene_findings": hygiene_findings,
        "gates": gates,
        "overall_pass": overall_pass,
        "checks": sum(map(len, checks.values())),
        "failures": sum(not ok for group in checks.values() for ok in group),
        "lean": lean_summary,
        "benchmarks": benches,
    }
    payload_sha256 = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return {
        "payload": payload,
        "payload_sha256": payload_sha256,
    }


def main():
    parser = argparse.ArgumentParser(description="Verify omni-roller operators")
    parser.add_argument("--static-lean", action="store_true", help="Fail-closed static Lean mode (exits RC=1)")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON to stdout")
    args = parser.parse_args()

    doc = evaluate_all_gates(STUDY_DIR, static_lean_only=args.static_lean)

    if args.json:
        sys.stdout.write(canonical_json_bytes(doc).decode("utf-8") + "\n")
    else:
        sys.stdout.write(
            f"CHECKS={doc['payload']['checks']} FAILURES={doc['payload']['failures']} "
            f"CERT_SHA256={doc['payload_sha256']}\n"
        )

    if not doc["payload"]["overall_pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
