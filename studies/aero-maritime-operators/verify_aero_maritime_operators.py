"""Check the exact oracle, numerical benchmarks, Lean proofs and negative tests."""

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
import unittest
import tempfile

STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
ALLOWED_ROOT_PY = frozenset(
    {
        "aero_maritime_oracle.py",
        "aero_maritime_benchmarks.py",
        "verify_aero_maritime_operators.py",
        "test_aero_maritime_operators.py",
    }
)
ALLOWED_LAKEFILE_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
FORBIDDEN_PATH_PATTERNS = (
    re.compile(r"/ho" + r"me/[A-Za-z0-9_.-]+"),
    re.compile(r"/Us" + r"ers/[A-Za-z0-9_.-]+"),
    re.compile(r"C:\\Us" + r"ers\\[A-Za-z0-9_.-]+"),
)
FORBIDDEN_EXTS = (".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pt", ".pth", ".bin", ".safetensors", ".gguf", ".so")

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


def _open_nofollow_dir_chain(path):
    """Walk ancestor directories with O_DIRECTORY|O_NOFOLLOW to prevent symlink traversal."""
    abs_path = os.path.abspath(path)
    parts = [p for p in abs_path.split(os.sep) if p]
    dir_fd = os.open(os.sep, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        for seg in parts[:-1]:
            nxt = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
            os.close(dir_fd)
            dir_fd = nxt
        leaf = parts[-1] if parts else "."
        return dir_fd, leaf
    except BaseException:
        os.close(dir_fd)
        raise


def safe_read_bytes(path):
    """Read a regular file safely via O_DIRECTORY|O_NOFOLLOW ancestor walk + O_NOFOLLOW|O_NONBLOCK + fstat."""
    dir_fd, leaf = _open_nofollow_dir_chain(path)
    fd = -1
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        fd = os.open(leaf, flags, dir_fd=dir_fd)
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise VerificationError("NON_REGULAR_FILE: " + os.path.basename(path))
        chunks = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        st2 = os.fstat(fd)
        if not stat.S_ISREG(st2.st_mode) or st2.st_ino != st.st_ino:
            raise VerificationError("FILE_INODE_CHANGED: " + os.path.basename(path))
        return b"".join(chunks), st
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dir_fd)


def safe_read_text(path):
    raw, st = safe_read_bytes(path)
    if b"\r" in raw:
        raise VerificationError("CRLF_OR_CR_DETECTED: " + os.path.basename(path))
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

    # Duplicate def check across nested scopes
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
            violations.append("FORBIDDEN_MOD_OR_PCT_FORMAT")
        elif isinstance(node, ast.JoinedStr):
            violations.append("FORBIDDEN_FSTRING")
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
        elif isinstance(node, ast.Call):
            for kw in node.keywords:
                if kw.arg is None:
                    violations.append("FORBIDDEN_KWARGS_UNPACK")
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                violations.append("FORBIDDEN_BUILTIN_POW")
    return len(violations) == 0, violations


def clean_lean_source(src):
    """Stateful char-by-char Lean 4 lexer stripping comments and string/char literals."""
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
    # Check toolchain
    tc_text, _ = safe_read_text(os.path.join(lean_dir, "lean-toolchain"))
    if tc_text.strip() != "leanprover/lean4:v4.36.0":
        findings.append("BAD_TOOLCHAIN: " + tc_text.strip())

    # Check lake-manifest.json
    man_text, _ = safe_read_text(os.path.join(lean_dir, "lake-manifest.json"))
    manifest = strict_json_loads(man_text)
    pkgs = manifest.get("packages")
    if not isinstance(pkgs, list) or len(pkgs) != 0:
        findings.append("NON_EMPTY_LAKE_PACKAGES")

    # Check lakefile.toml key whitelist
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

    # Scan AeroMaritimeOperators.lean
    lib_path = os.path.join(lean_dir, "AeroMaritimeOperators.lean")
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
    sec1_marker = "## Section 1 (A1)"
    if sec1_marker not in lib_src:
        findings.append("MISSING_SECTION_1_MARKER")
        domain_thms = []
    else:
        sec1_clean = clean_lean_source(lib_src[lib_src.index(sec1_marker):])
        domain_thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", sec1_clean)

    # Scan VerifyAxioms.lean
    va_path = os.path.join(lean_dir, "VerifyAxioms.lean")
    va_src, _ = safe_read_text(va_path)
    va_clean = clean_lean_source(va_src)
    va_imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)", va_clean)
    if va_imports != ["AeroMaritimeOperators"]:
        findings.append("BAD_VERIFY_AXIOMS_IMPORTS: " + str(va_imports))
    va_printed = re.findall(r"(?m)^#print\s+axioms\s+AeroMaritimeOperators\.([A-Za-z0-9_']+)", va_clean)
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

    with tempfile.TemporaryDirectory(prefix="aero_maritime_lean_") as td:
        dst = os.path.join(td, "lean_pkg")
        shutil.copytree(lean_dir, dst)
        proc = subprocess.run(
            ["lake", "build"],
            cwd=dst,
            capture_output=True,
            text=True,
            timeout=180,
        )
        combined = proc.stdout + "\n" + proc.stderr
        warn_count = 0
        empty_axioms = set()
        nonempty_axioms = []
        for line in combined.splitlines():
            low = line.lower()
            if "warning:" in low:
                warn_count += 1
            m_empty = re.search(r"'AeroMaritimeOperators\.([A-Za-z0-9_']+)' does not depend on any axioms", line)
            if m_empty:
                empty_axioms.add(m_empty.group(1))
            elif "depends on axioms:" in line:
                nonempty_axioms.append(line.strip())

        lc = subprocess.run(
            ["lake", "env", leanchecker, "--fresh", "AeroMaritimeOperators"],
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
            "leanchecker_fresh_ok": lc.returncode == 0,
        }


def audit_workspace_hygiene(study_dir):
    """Single os.walk(followlinks=False) rejecting symlinks, non-regular files, leaks, CRLF, and rogue .py."""
    findings = []
    # Root .py allowlist check
    for entry in os.listdir(study_dir):
        full = os.path.join(study_dir, entry)
        if os.path.islink(full):
            findings.append("SYMLINK_ROOT: " + entry)
        if entry.endswith(".py") and entry not in ALLOWED_ROOT_PY:
            findings.append("ROGUE_ROOT_PY: " + entry)
        if entry == ".lake" or entry == "__pycache__":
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
    oracle_path = os.path.join(study_dir, "aero_maritime_oracle.py")
    if not os.path.exists(oracle_path) or os.path.islink(oracle_path):
        raise VerificationError("ORACLE_MISSING_OR_SYMLINK")
    src, st = safe_read_text(oracle_path)
    ast_ok, ast_violations = audit_pure_q_oracle_ast(src)
    if not ast_ok:
        raise VerificationError("ORACLE_AST_VIOLATIONS: " + "; ".join(ast_violations))
    oracle_audited = True

    spec = importlib.util.spec_from_file_location("aero_maritime_oracle_verified", oracle_path)
    if spec is None or spec.loader is None:
        raise VerificationError("ORACLE_SPEC_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod_file = getattr(mod, "__file__", None)
    if not mod_file or os.lstat(mod_file).st_ino != st.st_ino:
        raise VerificationError("ORACLE_INODE_SHADOW_MISMATCH")
    return mod, oracle_audited, ast_violations


def _parse_frac_str(s):
    if type(s) is not str or "/" not in s:
        raise VerificationError("INVALID_FRACTION_STRING: " + repr(s))
    parts = s.split("/")
    if len(parts) != 2:
        raise VerificationError("INVALID_FRACTION_STRING: " + repr(s))
    return Fraction(int(parts[0]), int(parts[1]))


THRESHOLDS = {
    "lean": {
        "min_theorems": 120,
        "max_packages": 0,
    },
    "drag_and_compression": {
        "max_wall_violation_count": 0,
        "min_hydrofoil_v10_drag_ratio": 100.0,
        "require_sub_takeoff_penalty": True,
        "require_exact_oswatitsch_zero_residual": True,
        "require_unequal_and_overhead_obstructions": True,
        "min_multistage_n4_gain": 10.0,
        "min_multistage_n8_gain": 40.0,
        "require_whitcomb_exact_zero": True,
    },
    "waves_and_isolation": {
        "min_coprime_amp_drop": 8.0,
        "min_coprime_tonal_power_drop": 10.0,
        "min_two_stage_w10_amp_gain": 90.0,
        "min_coupled_resonance_penalty_ratio": 10.0,
        "require_exact_impedance_conservation": True,
        "require_planform_zero_protected_leakage": True,
        "max_pcwsc_benign_leakage": 1e-12,
        "min_isotropic_benign_leakage": 0.4,
        "max_parseval_err": 1e-12,
        "require_quarter_wave_identities": True,
    },
    "stability": {
        "require_exact_rss_drag_dominance": True,
        "exact_r_one_fifth_drag_ratio": '9/4',
        "require_over_relaxation_penalty": True,
        "max_stabilized_rss_tail": 0.0001,
        "max_bode_integral_rel_err": 0.02,
        "min_bode_waterbed_peak": 1.25,
        "min_cliff_blowup_ratio": 10.0,
        "require_discrete_overgain_witness": True,
    },
    "yield_and_arrays": {
        "require_exact_coherent_n_ratio": True,
        "max_null_steering_magnitude": 1e-12,
        "max_nyquist_safe_sidelobe_ratio": 0.06,
        "min_grating_lobe_power_ratio": 0.999999,
        "max_random_phase_null_rel_err": 0.15,
        "min_random_phase_collapse_ratio": 10.0,
    },
    "verification": {
        "min_controls": 16,
    },
}


def run_controls(study_dir):
    path = os.path.join(study_dir, "test_aero_maritime_operators.py")
    spec = importlib.util.spec_from_file_location("operator_tests", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    result = unittest.TextTestRunner(verbosity=0).run(suite)
    if not result.wasSuccessful() or result.skipped:
        raise VerificationError("Control tests failed or skipped")
    return result.testsRun


def evaluate_gates(thresholds, lean_static, lean_live, exact_q, empirical, oracle_audited, hygiene_ok, control_count):
    # Lean 4.36.0 Pure-Init
    g1 = thresholds["lean"]
    lean_passed = (
        lean_static["static_ok"] is True
        and lean_static["packages_count"] <= g1["max_packages"]
        and lean_static["domain_theorems"] >= g1["min_theorems"]
        and lean_live["live_lean_ran"] is True
        and lean_live["lake_build_rc"] == 0
        and lean_live["lake_warnings"] == 0
        and lean_live["all_literal_empty_axioms"] is True
        and lean_live["leanchecker_fresh_ok"] is True
    )

    # Bench S1
    g2 = thresholds["drag_and_compression"]
    s1q = exact_q["s1_exact_q"]
    s1e = empirical["s1_empirical"]
    v10_ratio = _parse_frac_str(s1q["v10_drag_ratio"])
    drag_and_compression_passed = (
        s1q["subcritical_all_amp"] is True
        and s1e["subcritical_all_exceed_one"] is True
        and s1q["gap_witness_ok"] is True
        and s1q["wall_violation_count"] <= g2["max_wall_violation_count"]
        and s1e["wall_sweep_violations"] <= g2["max_wall_violation_count"]
        and (s1q["sub_takeoff_penalty"] is True if g2["require_sub_takeoff_penalty"] else True)
        and v10_ratio >= g2["min_hydrofoil_v10_drag_ratio"]
        and (s1q["oswatitsch_zero_residual"] is True if g2["require_exact_oswatitsch_zero_residual"] else True)
        and (
            (s1q["unequal_obstruction_ok"] is True and s1q["overhead_obstruction_ok"] is True)
            if g2["require_unequal_and_overhead_obstructions"]
            else True
        )
        and s1e["multistage_n4_gain"] >= g2["min_multistage_n4_gain"]
        and s1e["multistage_n8_gain"] >= g2["min_multistage_n8_gain"]
        and (s1q["whitcomb_exact_zero"] is True if g2["require_whitcomb_exact_zero"] else True)
    )

    # Bench S2
    g3 = thresholds["waves_and_isolation"]
    s2q = exact_q["s2_exact_q"]
    s2e = empirical["s2_empirical"]
    coprime_amp = _parse_frac_str(s2q["coprime_amp_drop"])
    w10_casc = _parse_frac_str(s2q["w10_casc_gain"])
    w10_dof = _parse_frac_str(s2q["w10_dof_gain"])
    res_pen = _parse_frac_str(s2q["coupled_resonance_penalty"])
    waves_and_isolation_passed = (
        coprime_amp >= g3["min_coprime_amp_drop"]
        and s2e["coprime_vs_sync_tonal_suppression"] >= g3["min_coprime_tonal_power_drop"]
        and w10_casc >= g3["min_two_stage_w10_amp_gain"]
        and w10_dof >= g3["min_two_stage_w10_amp_gain"]
        and res_pen > g3["min_coupled_resonance_penalty_ratio"]
        and (s2q["impedance_all_ok"] is True if g3["require_exact_impedance_conservation"] else True)
        and (s2q["planform_conservation_ok"] is True if g3["require_planform_zero_protected_leakage"] else True)
        and s2e["pcwsc_benign_leakage"] <= g3["max_pcwsc_benign_leakage"]
        and s2e["isotropic_mean_benign_leakage"] >= g3["min_isotropic_benign_leakage"]
        and s2e["pcwsc_parseval_err"] <= g3["max_parseval_err"]
        and (s2q["quarter_wave_ok"] is True if g3["require_quarter_wave_identities"] else True)
    )

    # Bench S3
    g4 = thresholds["stability"]
    s3q = exact_q["s3_exact_q"]
    s3e = empirical["s3_empirical"]
    stability_passed = (
        (s3q["rss_dominance_all"] is True if g4["require_exact_rss_drag_dominance"] else True)
        and s3q["r_one_fifth_drag_ratio"] == g4["exact_r_one_fifth_drag_ratio"]
        and (s3q["over_relaxation_penalty"] is True if g4["require_over_relaxation_penalty"] else True)
        and s3q["routh_cases_ok"] is True
        and s3e["stabilized_rss_tail"] <= g4["max_stabilized_rss_tail"]
        and s3e["bode_integral_rel_err"] <= g4["max_bode_integral_rel_err"]
        and s3e["bode_waterbed_peak_s"] >= g4["min_bode_waterbed_peak"]
        and s3e["bandwidth_cliff_peak"] >= g4["min_cliff_blowup_ratio"]
        and s3e["low_gain_cliff_peak"] >= g4["min_cliff_blowup_ratio"]
        and (s3q["discrete_overgain_ok"] is True if g4["require_discrete_overgain_witness"] else True)
    )

    # Bench S4
    g5 = thresholds["yield_and_arrays"]
    s4q = exact_q["s4_exact_q"]
    s4e = empirical["s4_empirical"]
    yield_and_arrays_passed = (
        s4q["yield_gates_ok"] is True
        and (s4q["coherent_exact_n_ok"] is True if g5["require_exact_coherent_n_ratio"] else True)
        and s4q["exact_alt_null_ok"] is True
        and s4q["nyquist_witness_ok"] is True
        and s4e["max_dft_null_magnitude"] <= g5["max_null_steering_magnitude"]
        and s4e["nyquist_d05_max_sidelobe_ratio"] <= g5["max_nyquist_safe_sidelobe_ratio"]
        and s4e["alias_d075_phantom_power_ratio"] >= g5["min_grating_lobe_power_ratio"]
        and s4e["broadside_d15_plus_ratio"] >= g5["min_grating_lobe_power_ratio"]
        and s4e["broadside_d15_minus_ratio"] >= g5["min_grating_lobe_power_ratio"]
        and s4e["random_phase_rel_err_vs_n"] <= g5["max_random_phase_null_rel_err"]
        and s4e["random_phase_collapse_ratio"] >= g5["min_random_phase_collapse_ratio"]
    )

    # Hardened Verification
    g6 = thresholds["verification"]
    verification_passed = (
        oracle_audited is True
        and hygiene_ok is True
        and _is_strict_int(control_count)
        and control_count >= g6["min_controls"]
        and lean_live["live_lean_ran"] is True
    )

    gates = {
        "lean": lean_passed,
        "drag_and_compression": drag_and_compression_passed,
        "waves_and_isolation": waves_and_isolation_passed,
        "stability": stability_passed,
        "yield_and_arrays": yield_and_arrays_passed,
        "verification": verification_passed,
    }
    all_pass = all(gates.values())
    return gates, all_pass


def build_verdict_payload(study_dir, run_live_lean=True):
    """Execute full deterministic audit and build canonical verdict dict."""
    hygiene_ok, hygiene_findings = audit_workspace_hygiene(study_dir)
    oracle_mod, oracle_audited, _ = load_verified_oracle(study_dir)
    exact_q = oracle_mod.run_all_exact_q_oracles()

    bench_path = os.path.join(study_dir, "aero_maritime_benchmarks.py")
    spec = importlib.util.spec_from_file_location("aero_maritime_benchmarks_verified", bench_path)
    if spec is None or spec.loader is None:
        raise VerificationError("BENCHMARKS_SPEC_LOAD_FAILED")
    bench_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bench_mod)
    empirical = bench_mod.run_all_empirical_benchmarks()

    lean_dir = os.path.join(study_dir, "lean")
    lean_static = audit_lean_static(lean_dir)
    if run_live_lean:
        lean_live = run_live_lean_verification(lean_dir, lean_static["theorem_names"])
        axiom_mode = "LIVE_LEAN_LITERAL_EMPTY"
    else:
        lean_live = {
            "live_lean_ran": False,
            "lake_build_rc": -1,
            "lake_warnings": -1,
            "live_empty_axiom_count": 0,
            "expected_theorem_count": lean_static["total_theorems"],
            "nonempty_axiom_lines": [],
            "all_literal_empty_axioms": False,
            "leanchecker_fresh_rc": -1,
            "leanchecker_fresh_ok": False,
        }
        axiom_mode = "STATIC_ONLY_UNPROMOTABLE"

    control_count = run_controls(study_dir) if run_live_lean else 0
    gates, overall_pass = evaluate_gates(
        thresholds=THRESHOLDS,
        lean_static=lean_static,
        lean_live=lean_live,
        exact_q=exact_q,
        empirical=empirical,
        oracle_audited=oracle_audited,
        hygiene_ok=hygiene_ok,
        control_count=control_count,
    )

    body = {
        "schema": "aero_maritime_operators_verdict.v1",
        "thresholds": THRESHOLDS,
        "axiom_verification_mode": axiom_mode,
        "oracle_audited": oracle_audited,
        "workspace_hygiene_ok": hygiene_ok,
        "workspace_hygiene_findings": hygiene_findings,
        "controls_passed": control_count,
        "lean_static": {
            "static_ok": lean_static["static_ok"],
            "findings": lean_static["findings"],
            "total_theorems": lean_static["total_theorems"],
            "domain_theorems": lean_static["domain_theorems"],
            "packages_count": lean_static["packages_count"],
        },
        "lean_live": lean_live,
        "exact_q": exact_q,
        "empirical": empirical,
        "gates": gates,
        "overall_pass": overall_pass,
    }
    payload_sha256 = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    verdict = dict(body)
    verdict["payload_sha256"] = payload_sha256
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print the full certificate")
    parser.add_argument("--static-lean", action="store_true", help="Skip live proofs and controls (always exits 1)")
    args = parser.parse_args()
    verdict = build_verdict_payload(STUDY_DIR, run_live_lean=not args.static_lean)
    if args.json:
        print(json.dumps(verdict, sort_keys=True, allow_nan=False))
    else:
        gates = verdict["gates"]
        failed = [name for name, passed in gates.items() if not passed]
        print(f"CHECKS={len(gates)} FAILURES={len(failed)} CONTROLS={verdict['controls_passed']}")
        print(f"CERT_SHA256={verdict['payload_sha256']}")
        if failed:
            print("Failed checks", ", ".join(failed))
    return 0 if verdict["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
