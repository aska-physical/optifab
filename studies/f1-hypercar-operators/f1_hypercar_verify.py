#!/usr/bin/env python3
"""Check the certificate, negative controls and live Lean proofs."""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unicodedata
import unittest
from typing import Any

STUDY_DIR = pathlib.Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

ROOT_PY_ALLOWLIST = frozenset({
    "f1_hypercar_oracle.py",
    "f1_hypercar_runner.py",
    "f1_hypercar_verify.py",
    "test_f1_hypercar_operators.py",
})

BANNED_FILE_EXTS = frozenset({".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pickle", ".so", ".o", ".olean"})
HOME_NEEDLE = "/" + "ho" + "me/"
USERS_NEEDLE = "/" + "Us" + "ers/"

ORACLE_ALLOWED_IMPORTS = {
    "fractions": frozenset({"Fraction"}),
    "math": frozenset({"gcd", "isqrt"}),
}

ORACLE_FORBIDDEN_NAMES = frozenset({
    "float", "complex", "round", "divmod", "eval", "exec", "compile", "__import__",
    "open", "input", "breakpoint", "globals", "locals", "vars", "dir", "getattr",
    "setattr", "delattr", "hasattr", "builtins", "__builtins__", "type", "object",
    "memoryview", "bytearray", "bytes", "format",
})

ORACLE_FORBIDDEN_ATTRS = frozenset({
    "format", "format_map", "__globals__", "__builtins__", "__subclasses__",
    "__class__", "__base__", "__bases__", "__mro__", "__dict__", "__getattribute__",
    "__reduce__", "__reduce_ex__", "__new__", "__truediv__", "__rtruediv__",
    "__itruediv__", "__pow__", "__float__", "read_text", "write_text",
    "read_bytes", "write_bytes", "stat", "lstat",
})

LEAN_ALLOWED_TOML_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})

LEAN_BANNED_LINE_PATTERNS = [
    (r"\bimport\s+Lean\b", "LEAN_IMPORT_LEAN"),
    (r"\bimport\s+Mathlib\b", "LEAN_IMPORT_MATHLIB"),
    (r"\bsorry\b", "LEAN_SORRY"),
    (r"\baxiom\b", "LEAN_AXIOM"),
    (r"\bnative_decide\b", "LEAN_NATIVE_DECIDE"),
    (r"\bbv_decide\b", "LEAN_BV_DECIDE"),
    (r"\bbv_check\b", "LEAN_BV_CHECK"),
    (r"\bGrind\.BVDecide\b", "LEAN_GRIND_BV"),
    (r"\bdecide\s*\(\s*config\b", "LEAN_DECIDE_CONFIG"),
    (r"\brun_cmd\b", "LEAN_RUN_CMD"),
    (r"\brun_elab\b", "LEAN_RUN_ELAB"),
    (r"#eval\b", "LEAN_HASH_EVAL"),
    (r"\baddDecl\b", "LEAN_ADD_DECL"),
    (r"\battribute\b", "LEAN_ATTRIBUTE"),
    (r"\binstance\b", "LEAN_INSTANCE"),
    (r"\bexport\b", "LEAN_EXPORT"),
    (r"\bnotation\b", "LEAN_NOTATION"),
    (r"\bset_option\b", "LEAN_SET_OPTION"),
    (r"\bdsimp\b", "LEAN_DSIMP"),
    (r"\bsimp\b", "LEAN_SIMP"),
    (r"\bopaque\b", "LEAN_OPAQUE"),
    (r"\bmacro\b", "LEAN_MACRO"),
    (r"\belab\b", "LEAN_ELAB"),
    (r"\bsyntax\b", "LEAN_SYNTAX"),
    (r"\bunsafe\b", "LEAN_UNSAFE"),
    (r"\bgrind\b", "LEAN_GRIND"),
    (r"\bvariable\b", "LEAN_VARIABLE"),
    (r"\binclude\b", "LEAN_INCLUDE"),
    (r"\bprivate\b", "LEAN_PRIVATE"),
    (r"\bprotected\b", "LEAN_PROTECTED"),
    (r"\bnoncomputable\b", "LEAN_NONCOMPUTABLE"),
    (r"\bomega\b", "LEAN_OMEGA"),
]


class VerifyError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifyError(code, message)


# --- Symlink-Safe Regular File I/O ---

def _open_dir_chain_nofollow(root: pathlib.Path, rel_parts: tuple[str, ...]) -> int:
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(str(root), dir_flags)
    try:
        for part in rel_parts:
            require_ok(part not in ("", ".", ".."), "PATH_TRAVERSAL", f"Invalid segment: {part!r}")
            nxt = os.open(part, dir_flags, dir_fd=fd)
            os.close(fd)
            fd = nxt
        return fd
    except Exception:
        os.close(fd)
        raise


def read_regular_bytes_nofollow(root: pathlib.Path, rel_path: pathlib.Path) -> tuple[bytes, os.stat_result]:
    parts = rel_path.parts
    require_ok(len(parts) >= 1 and not rel_path.is_absolute(), "BAD_REL_PATH", f"Not relative: {rel_path}")
    dir_fd = _open_dir_chain_nofollow(root, parts[:-1])
    file_fd = -1
    try:
        file_fd = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
        st1 = os.fstat(file_fd)
        require_ok(stat.S_ISREG(st1.st_mode), "NON_REGULAR_FILE", f"Not regular file: {rel_path}")
        chunks: list[bytes] = []
        while True:
            buf = os.read(file_fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        st2 = os.fstat(file_fd)
        require_ok(stat.S_ISREG(st2.st_mode) and st1.st_ino == st2.st_ino and st1.st_dev == st2.st_dev,
                   "FSTAT_DRIFT", f"File identity changed during read: {rel_path}")
        return b"".join(chunks), st2
    except OSError as exc:
        raise VerifyError("SYMLINK_OR_IO_REFUSED", f"Refused opening {rel_path}: {exc}") from exc
    finally:
        if file_fd >= 0:
            os.close(file_fd)
        os.close(dir_fd)


def read_utf8_lf_nofollow(root: pathlib.Path, rel_path: pathlib.Path) -> tuple[str, os.stat_result]:
    raw, st = read_regular_bytes_nofollow(root, rel_path)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte found in {rel_path}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifyError("UTF8_DECODE_ERROR", f"Invalid UTF-8 in {rel_path}: {exc}") from exc
    return text, st


# --- Strict JSON Parsing & Equality ---

def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerifyError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_float_finite(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise VerifyError("JSON_NONFINITE_FLOAT", f"Non-finite float token: {token!r}")
    if val == 0.0:
        mantissa = token.lower().split("e", 1)[0].lstrip("+-").replace(".", "")
        if any(ch != "0" for ch in mantissa):
            raise VerifyError("JSON_UNDERFLOW_ZERO", f"Float underflowed to zero: {token!r}")
    return val


def _parse_constant_reject(token: str) -> Any:
    raise VerifyError("JSON_NONFINITE_CONST", f"Forbidden JSON constant: {token!r}")


def loads_strict_json(text: str) -> Any:
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_float=_parse_float_finite,
            parse_constant=_parse_constant_reject,
        )
    except VerifyError:
        raise
    except Exception as exc:
        raise VerifyError("JSON_PARSE_ERROR", str(exc)) from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return (
        json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
        + "\n"
    ).encode("utf-8")


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    return a == b


# --- Pure-Q Oracle AST Audit ---

def _check_dup_defs_in_block(stmts: list[ast.stmt], scope_label: str) -> None:
    seen: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(stmt.name not in seen, "AST_DUP_DEF", f"Duplicate def {stmt.name!r} in {scope_label}")
            seen.add(stmt.name)
            _check_dup_defs_in_block(stmt.body, f"{scope_label}.{stmt.name}")
        elif isinstance(stmt, ast.If):
            _check_dup_defs_in_block(stmt.body, f"{scope_label}.if")
            _check_dup_defs_in_block(stmt.orelse, f"{scope_label}.else")
        elif isinstance(stmt, (ast.For, ast.AsyncFor, ast.While)):
            _check_dup_defs_in_block(stmt.body, f"{scope_label}.loop")
            _check_dup_defs_in_block(stmt.orelse, f"{scope_label}.loop_else")
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _check_dup_defs_in_block(stmt.body, f"{scope_label}.with")
        elif isinstance(stmt, ast.Try):
            _check_dup_defs_in_block(stmt.body, f"{scope_label}.try")
            for h in stmt.handlers:
                _check_dup_defs_in_block(h.body, f"{scope_label}.except")
            _check_dup_defs_in_block(stmt.orelse, f"{scope_label}.try_else")
            _check_dup_defs_in_block(stmt.finalbody, f"{scope_label}.finally")
        elif isinstance(stmt, ast.Match):
            for c in stmt.cases:
                _check_dup_defs_in_block(c.body, f"{scope_label}.match")


def audit_pure_q_oracle_ast(study_dir: pathlib.Path, oracle_rel: pathlib.Path = pathlib.Path("f1_hypercar_oracle.py")) -> dict[str, Any]:
    oracle_audited = False
    # 1. Verify root .py allowlist (blocks rogue stdlib-shadowing files)
    root_py = sorted(p.name for p in study_dir.iterdir() if p.suffix == ".py")
    unexpected_py = [name for name in root_py if name not in ROOT_PY_ALLOWLIST]
    require_ok(len(unexpected_py) == 0, "ROGUE_PY_FILE", f"Unexpected root .py files: {unexpected_py}")

    # 2. Symlink-safe read + inode lock
    src, st_disk = read_utf8_lf_nofollow(study_dir, oracle_rel)
    tree = ast.parse(src, filename=str(oracle_rel))
    _check_dup_defs_in_block(tree.body, "module")

    top_level_imports = {id(n) for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom))}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            raise VerifyError("ORACLE_FORBIDDEN_IMPORT", "Bare `import` forbidden in pure-Q oracle")
        if isinstance(node, ast.ImportFrom):
            require_ok(id(node) in top_level_imports, "ORACLE_NESTED_IMPORT", "Local nested import forbidden")
            require_ok(node.level == 0 and node.module in ORACLE_ALLOWED_IMPORTS,
                       "ORACLE_FORBIDDEN_IMPORT", f"Forbidden import from {node.module!r}")
            allowed_names = ORACLE_ALLOWED_IMPORTS[node.module]
            for alias in node.names:
                require_ok(alias.name != "*" and alias.name in allowed_names and alias.asname is None,
                           "ORACLE_FORBIDDEN_IMPORT_NAME", f"Forbidden import name {alias.name!r} as {alias.asname!r}")
        elif isinstance(node, ast.Constant):
            require_ok(type(node.value) not in (float, complex),
                       "ORACLE_FLOAT_CONSTANT", f"Float/complex literal forbidden: {node.value!r}")
        elif isinstance(node, (ast.Div, ast.JoinedStr, ast.FormattedValue, ast.Assert)):
            raise VerifyError("ORACLE_FORBIDDEN_OP", f"Forbidden AST node: {type(node).__name__}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            raise VerifyError("ORACLE_FORBIDDEN_MOD", "Modulo/string-% forbidden in pure-Q oracle")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            raise VerifyError("ORACLE_FORBIDDEN_POW", "Power operator forbidden in pure-Q oracle (use bit-shift or mul)")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise VerifyError("ORACLE_FORBIDDEN_AUGOP", f"Forbidden AugAssign: {type(node.op).__name__}")
        elif isinstance(node, ast.Name):
            require_ok(node.id not in ORACLE_FORBIDDEN_NAMES,
                       "ORACLE_FORBIDDEN_NAME", f"Forbidden identifier: {node.id!r}")
        elif isinstance(node, ast.Attribute):
            require_ok(node.attr not in ORACLE_FORBIDDEN_ATTRS,
                       "ORACLE_FORBIDDEN_ATTR", f"Forbidden attribute: {node.attr!r}")
        elif isinstance(node, ast.Call):
            for kw in node.keywords:
                require_ok(kw.arg is not None, "ORACLE_FORBIDDEN_KWARGS", "**kwargs unpacking forbidden")
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                raise VerifyError("ORACLE_FORBIDDEN_POW", "pow() forbidden in pure-Q oracle")

    oracle_audited = True
    require_ok(oracle_audited is True, "ORACLE_NOT_AUDITED", "Oracle audit flag not set")
    return {
        "oracle_audited": oracle_audited,
        "oracle_file": str(oracle_rel),
        "oracle_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
        "oracle_inode": [int(st_disk.st_dev), int(st_disk.st_ino)],
        "zero_floats_ast_ok": True,
        "root_py_allowlist_ok": True,
    }


# --- Pure-Init Lean 4.36.0 Stateful Char-by-Char Lexer & Audit ---

def lex_lean_strip_comments_and_strings(src: str) -> str:
    """Char-by-char Lean 4 lexer stripping nested /- ... -/ comments, -- comments, strings, chars."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        ch = src[i]
        # Reject hidden Unicode format / bidi characters
        cat = unicodedata.category(ch)
        require_ok(cat != "Cf", "LEAN_HIDDEN_UNICODE", f"Forbidden Unicode Cf char U+{ord(ch):04X}")

        if block_depth > 0:
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        # Block comment start
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        # Line comment
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        # Raw string r#"..."#
        if ch == "r" and i + 1 < n and src[i + 1] in ("#", '"'):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                end_delim = '"' + ("#" * hashes)
                end_idx = src.find(end_delim, j)
                require_ok(end_idx >= 0, "LEAN_UNTERMINATED_RAW_STR", "Unterminated raw string")
                span = end_idx + len(end_delim) - i
                for k in range(i, i + span):
                    out.append("\n" if src[k] == "\n" else " ")
                i += span
                continue
        # Double-quoted string
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if c == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        # Char literal ('a' or '\'')
        if ch == "'" and i + 2 < n:
            if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if src[i + 1] != "'" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        out.append(ch)
        i += 1

    require_ok(block_depth == 0, "LEAN_UNCLOSED_COMMENT", "Unclosed block comment")
    return "".join(out)


def _extract_lean_theorems_and_check_vacuity(cleaned_src: str) -> tuple[list[str], list[str]]:
    theorems: list[str] = []
    domain_theorems: list[str] = []
    # Find theorem declarations (start of line)
    pattern = re.compile(r"^theorem\s+([A-Za-z0-9_]+)\b(.*?):=", flags=re.M | re.S)
    for m in pattern.finditer(cleaned_src):
        name = m.group(1)
        sig = m.group(2)
        require_ok(name not in theorems, "LEAN_DUP_THEOREM", f"Duplicate theorem: {name}")
        # Fail closed on signature-level local bindings (let/have/suffices/open)
        require_ok(re.search(r"\b(?:let|letI|have|haveI|suffices|open)\b", sig) is None,
                   "FAIL_TYPE_SIG_LOCAL_BINDING", f"Local binding in signature of {name}")
        # Check non-vacuous conclusion (not bare `: True`)
        colon_idx = sig.rfind(":")
        if colon_idx >= 0:
            concl = sig[colon_idx + 1:].strip()
            require_ok(concl != "True", "LEAN_VACUOUS_TRUE", f"Vacuous True conclusion in {name}")
        theorems.append(name)
        if not name.startswith("core_"):
            domain_theorems.append(name)
    return theorems, domain_theorems


def audit_lean_library(study_dir: pathlib.Path, lean_limits: dict[str, Any], run_live: bool = True) -> dict[str, Any]:
    lean_rel = pathlib.Path("lean")
    # 1. Whitelist lakefile.toml & verify lake-manifest.json has 0 packages
    toml_text, _ = read_utf8_lf_nofollow(study_dir, lean_rel / "lakefile.toml")
    toml_data = tomllib.loads(toml_text)
    extra_keys = set(toml_data.keys()) - LEAN_ALLOWED_TOML_KEYS
    require_ok(len(extra_keys) == 0, "LAKEFILE_UNWHITELISTED_KEY", f"Unwhitelisted lakefile.toml keys: {extra_keys}")
    require_ok("leanOptions" not in toml_text and "moreLeanArgs" not in toml_text,
               "LAKEFILE_BANNED_OPTS", "leanOptions/moreLeanArgs forbidden in lakefile.toml")

    manifest_text, _ = read_utf8_lf_nofollow(study_dir, lean_rel / "lake-manifest.json")
    manifest = loads_strict_json(manifest_text)
    require_ok(isinstance(manifest.get("packages"), list) and len(manifest["packages"]) == int(lean_limits["max_packages"]),
               "LEAN_EXTERNAL_PACKAGES", f"Expected 0 packages, got {manifest.get('packages')}")

    toolchain_text, _ = read_utf8_lf_nofollow(study_dir, lean_rel / "lean-toolchain")
    require_ok(toolchain_text.strip() == "leanprover/lean4:v4.36.0",
               "LEAN_TOOLCHAIN_MISMATCH", f"Unexpected toolchain: {toolchain_text.strip()!r}")

    # 2. Static char-by-char lexer audit on F1HypercarOperators.lean & VerifyAxioms.lean
    lib_text, _ = read_utf8_lf_nofollow(study_dir, lean_rel / "F1HypercarOperators.lean")
    va_text, _ = read_utf8_lf_nofollow(study_dir, lean_rel / "VerifyAxioms.lean")

    lib_clean = lex_lean_strip_comments_and_strings(lib_text)
    va_clean = lex_lean_strip_comments_and_strings(va_text)

    # Zero imports allowed in F1HypercarOperators.lean (pure Init!)
    require_ok(re.search(r"^\s*import\b", lib_clean, flags=re.M) is None,
               "LEAN_NON_INIT_IMPORT", "F1HypercarOperators.lean must have zero explicit imports (Pure-Init)")
    # Only `import F1HypercarOperators` allowed in VerifyAxioms.lean
    va_imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", va_clean, flags=re.M)
    require_ok(va_imports == ["F1HypercarOperators"],
               "LEAN_VA_BAD_IMPORTS", f"Unexpected VerifyAxioms imports: {va_imports}")

    for pat, err_code in LEAN_BANNED_LINE_PATTERNS:
        require_ok(re.search(pat, lib_clean) is None, err_code, f"Banned pattern {pat!r} in F1HypercarOperators.lean")
        require_ok(re.search(pat, va_clean) is None, err_code, f"Banned pattern {pat!r} in VerifyAxioms.lean")

    theorems, domain_theorems = _extract_lean_theorems_and_check_vacuity(lib_clean)
    require_ok(len(theorems) >= int(lean_limits["min_theorems"]),
               "LEAN_TOO_FEW_THEOREMS", f"Found {len(theorems)} < {lean_limits['min_theorems']}")
    require_ok(len(domain_theorems) >= int(lean_limits["min_domain_theorems"]),
               "LEAN_TOO_FEW_DOMAIN_THEOREMS", f"Found {len(domain_theorems)} < {lean_limits['min_domain_theorems']}")

    # Check VerifyAxioms covers every theorem
    va_printed = re.findall(r"^#print\s+axioms\s+F1HypercarOperators\.([A-Za-z0-9_]+)\s*$", va_clean, flags=re.M)
    require_ok(set(va_printed) == set(theorems) and len(va_printed) == len(theorems),
               "LEAN_VA_COVERAGE_MISMATCH", f"VerifyAxioms prints {len(va_printed)}/{len(theorems)} theorems")

    base_res: dict[str, Any] = {
        "toolchain": toolchain_text.strip(),
        "packages_count": len(manifest["packages"]),
        "total_theorem_count": len(theorems),
        "domain_theorem_count": len(domain_theorems),
        "core_theorem_count": len(theorems) - len(domain_theorems),
        "lib_sha256": hashlib.sha256(lib_text.encode("utf-8")).hexdigest(),
        "verify_axioms_sha256": hashlib.sha256(va_text.encode("utf-8")).hexdigest(),
        "static_clean": True,
    }

    if not run_live:
        base_res.update({
            "axiom_verification_mode": "STATIC_ONLY_UNVERIFIED",
            "lake_build_rc": None,
            "lake_build_warnings": None,
            "verify_axioms_rc": None,
            "verified_empty_axiom_count": None,
            "leanchecker_fresh_rc": None,
            "live_verified": False,
        })
        return base_res

    with tempfile.TemporaryDirectory(prefix="f1_hypercar_lean_") as td:
        work = pathlib.Path(td) / "lean"
        shutil.copytree(study_dir / "lean", work, ignore=shutil.ignore_patterns(".lake"))
        res_build = subprocess.run(["lake", "build"], cwd=work, capture_output=True, text=True, timeout=180)
        warns = [
            ln for ln in (res_build.stdout + "\n" + res_build.stderr).splitlines()
            if "warning:" in ln or "error:" in ln
        ]
        require_ok(res_build.returncode == 0 and len(warns) == 0,
                   "LAKE_BUILD_FAILED", f"lake build rc={res_build.returncode}, warnings={len(warns)}")

        res_va = subprocess.run(["lake", "env", "lean", "VerifyAxioms.lean"], cwd=work, capture_output=True, text=True, timeout=120)
        require_ok(res_va.returncode == 0, "VERIFY_AXIOMS_FAILED", f"VerifyAxioms rc={res_va.returncode}")
        ok_names: list[str] = []
        for ln in res_va.stdout.splitlines():
            st_ln = ln.strip()
            if not st_ln:
                continue
            m_ok = re.match(r"^'F1HypercarOperators\.([A-Za-z0-9_]+)' does not depend on any axioms$", st_ln)
            require_ok(m_ok is not None, "AXIOM_LEAK", f"Unexpected axiom output: {st_ln!r}")
            ok_names.append(m_ok.group(1))
        require_ok(set(ok_names) == set(theorems) and len(ok_names) == len(theorems),
                   "AXIOM_COVERAGE_MISMATCH", f"Verified {len(ok_names)}/{len(theorems)} theorems")

        res_lc = subprocess.run(["lake", "env", "leanchecker", "--fresh", "F1HypercarOperators"],
                                cwd=work, capture_output=True, text=True, timeout=300)
        require_ok(res_lc.returncode == 0 and res_lc.stderr.strip() == "",
                   "LEANCHECKER_FAILED", f"leanchecker --fresh rc={res_lc.returncode} err={res_lc.stderr[:200]!r}")

    base_res.update({
        "axiom_verification_mode": "LIVE_LEAN_LITERAL_EMPTY",
        "lake_build_rc": 0,
        "lake_build_warnings": 0,
        "verify_axioms_rc": 0,
        "verified_empty_axiom_count": len(ok_names),
        "leanchecker_fresh_rc": 0,
        "live_verified": True,
    })
    return base_res


# --- Recursive Workspace Hygiene Scan ---

GENERATED_OUTPUT_FILES = frozenset({"certificate.json", "SHA256SUMS"})


def audit_workspace_hygiene(study_dir: pathlib.Path) -> dict[str, Any]:
    source_file_count = 0
    for dirpath, dirnames, filenames in os.walk(study_dir, followlinks=False):
        dp = pathlib.Path(dirpath)
        for dname in list(dirnames):
            full_d = dp / dname
            st_d = os.lstat(full_d)
            require_ok(not stat.S_ISLNK(st_d.st_mode), "HYGIENE_SYMLINK_DIR", f"Symlink dir: {full_d.name}")
            require_ok(stat.S_ISDIR(st_d.st_mode), "HYGIENE_NON_DIR", f"Non-dir entry: {full_d.name}")
            if full_d == study_dir / "lean" / ".lake":
                dirnames.remove(dname)
                continue
            require_ok(dname not in (".lake", "__pycache__", ".pytest_cache"),
                       "HYGIENE_BANNED_DIR", f"Banned directory present: {dname}")
        for fname in filenames:
            full_f = dp / fname
            st_f = os.lstat(full_f)
            require_ok(not stat.S_ISLNK(st_f.st_mode), "HYGIENE_SYMLINK_FILE", f"Symlink file: {fname}")
            require_ok(stat.S_ISREG(st_f.st_mode), "HYGIENE_NON_REG_FILE", f"Non-regular file: {fname}")
            require_ok(full_f.suffix.lower() not in BANNED_FILE_EXTS,
                       "HYGIENE_BANNED_EXT", f"Banned extension: {fname}")
            rel = full_f.relative_to(study_dir)
            raw, _ = read_regular_bytes_nofollow(study_dir, rel)
            require_ok(not raw.startswith(b"\x7fELF"), "HYGIENE_ELF_BINARY", f"ELF binary found: {rel}")
            require_ok(b"\r" not in raw, "HYGIENE_CRLF", f"CRLF byte found in {rel}")
            text = raw.decode("utf-8")
            require_ok(HOME_NEEDLE not in text, "HYGIENE_HOME_LEAK", f"Home path leak in {rel}")
            require_ok(USERS_NEEDLE not in text, "HYGIENE_USERS_LEAK", f"Users path leak in {rel}")
            if str(rel) not in GENERATED_OUTPUT_FILES:
                source_file_count += 1
    return {
        "hygiene_pass": True,
        "source_files_scanned": source_file_count,
        "zero_symlinks": True,
        "zero_pycache": True,
        "zero_host_paths": True,
    }


CRITERIA = {
    "required_controls": [f"{n:02d}" for n in range(1, 17)],
    "gates": {
        "lean": {
            "min_theorems": 243,
            "min_domain_theorems": 146,
            "max_packages": 0
        },
        "ignition_and_valves": {
            "exact_covering_ratio_m1_to_m8": 8,
            "knock_cutoff_steps": 12,
            "min_clustered_null_radius": 80,
            "min_dag_reachability_m8": 0.9,
            "min_dag_gain_m8_vs_m1": 3.0,
            "min_dag_gain_m8_vs_clustered": 2.5,
            "exact_freevalve_vs_triangle_ratio": 2,
            "min_freevalve_vs_sine_ratio": 1.5,
            "exact_pneumatic_stiffness_mass_ratio": 4
        },
        "allocation": {
            "require_zero_improving_swaps": True,
            "min_quantisation_distortion_reduction": 3.0,
            "min_lap_utility_gain": 1.5,
            "require_harvest_deadband_zero": True,
            "require_homogeneous_null_exact_zero_gain": True,
            "min_inverted_distortion_penalty": 2.0
        },
        "inerter": {
            "require_exact_q_action_reaction_zero": True,
            "require_exact_q_translation_invariance": True,
            "min_tid_peak_reduction": 4.0,
            "min_tid_settling_reduction": 3.0,
            "max_tid_common_mode_drift": 1e-12,
            "min_grounded_common_mode_drift": 0.1,
            "require_undamped_inerter_obstruction": True
        },
        "traction_and_flow": {
            "exact_kamm_pythagorean_ratio_num": 5,
            "exact_kamm_pythagorean_ratio_den": 2,
            "exact_kamm_alpha34_ratio": 4,
            "require_kamm_symmetric_null_zero": True,
            "require_kamm_saturation_open_diff_zero": True,
            "max_discrete_clamped_residual": 1e-06,
            "max_ode_stable_tail_amp": 0.0001,
            "min_ode_porpoise_tail_amp": 0.15,
            "max_ode_cured_tail_amp": 0.0001,
            "exact_helmholtz_energy_ratio_n8": 8,
            "require_axial_flux_slender_obstruction": True
        },
        "integrity": {
            "min_controls": 16
        }
    },
}


def _q_ratio_float(rec: dict[str, Any]) -> float:
    return float(rec["num"]) / float(rec["den"])


def evaluate_all_gates(
    criteria: dict[str, Any],
    metrics: dict[str, Any],
    oracle_audit: dict[str, Any],
    lean_audit: dict[str, Any],
    hygiene_audit: dict[str, Any],
    controls_passed: list[str],
) -> dict[str, Any]:
    limits = criteria["gates"]

    # lean: Pure-Init Lean 4.36.0
    g1 = limits["lean"]
    lean_pass = bool(
        lean_audit["live_verified"] is True
        and lean_audit["axiom_verification_mode"] == "LIVE_LEAN_LITERAL_EMPTY"
        and lean_audit["packages_count"] == int(g1["max_packages"])
        and lean_audit["total_theorem_count"] >= int(g1["min_theorems"])
        and lean_audit["domain_theorem_count"] >= int(g1["min_domain_theorems"])
        and lean_audit["verified_empty_axiom_count"] == lean_audit["total_theorem_count"]
        and lean_audit["lake_build_rc"] == 0
        and lean_audit["lake_build_warnings"] == 0
        and lean_audit["leanchecker_fresh_rc"] == 0
    )

    # ignition_and_valves: Bench M1 (TJI + Proof-DAG + Freevalve)
    g2 = limits["ignition_and_valves"]
    m1 = metrics["m1_tji_and_freevalve"]
    f1_q = m1["exact_f1_tji"]
    f2_q = m1["exact_f2_freevalve"]
    dag = m1["proof_dag_ensemble"]
    fv_sin = m1["freevalve_vs_half_sine"]
    ignition_and_valves_pass = bool(
        f1_q["ratio_center_m1_to_m8"]["num"] == int(g2["exact_covering_ratio_m1_to_m8"])
        and f1_q["ratio_center_m1_to_m8"]["den"] == 1
        and f1_q["tau_knock"] == int(g2["knock_cutoff_steps"])
        and f1_q["knock_separation_exact"] is True
        and f1_q["clustered_fails_knock"] is True
        and int(f1_q["configs"]["m8_clustered"]["max_cover_radius"]) >= int(g2["min_clustered_null_radius"])
        and float(dag["reachability_rates"]["m8_equi"]) >= float(g2["min_dag_reachability_m8"])
        and float(dag["gain_m8_vs_m1"]) >= float(g2["min_dag_gain_m8_vs_m1"])
        and float(dag["gain_m8_vs_clustered"]) >= float(g2["min_dag_gain_m8_vs_clustered"])
        and f2_q["ratio_bb_to_tri"]["num"] == int(g2["exact_freevalve_vs_triangle_ratio"])
        and f2_q["ratio_bb_to_tri"]["den"] == 1
        and float(fv_sin["ratio_bang_bang_to_sine"]) >= float(g2["min_freevalve_vs_sine_ratio"])
        and f2_q["slew_obstruction_positive"] is True
        and f2_q["pneumatic_freq_sq_ratio"]["num"] == int(g2["exact_pneumatic_stiffness_mass_ratio"])
        and f2_q["pneumatic_freq_sq_ratio"]["den"] == 1
    )

    # allocation: Bench M2 (KKT Co-State lambda* Water-Filling)
    g3 = limits["allocation"]
    m2 = metrics["m2_kkt_costate"]
    f3_q = m2["exact_f3_kkt_costate"]
    m2_sum = m2["summary"]
    allocation_pass = bool(
        (not g3["require_zero_improving_swaps"] or int(m2_sum["total_improving_swaps"]) == 0)
        and f3_q["lap_16seg"]["kkt_threshold_holds"] is True
        and f3_q["quantisation_32layer"]["kkt_threshold_holds"] is True
        and _q_ratio_float(f3_q["quantisation_32layer"]["distortion_reduction_ratio"]) >= float(g3["min_quantisation_distortion_reduction"])
        and _q_ratio_float(f3_q["lap_16seg"]["gain_ratio"]) >= float(g3["min_lap_utility_gain"])
        and f3_q["harvest_deploy_eta_4_5"]["profitable_positive"] is True
        and (not g3["require_harvest_deadband_zero"] or f3_q["harvest_deploy_eta_4_5"]["deadband_blocks_arbitrage"] is True)
        and (not g3["require_homogeneous_null_exact_zero_gain"] or f3_q["homogeneous_null"]["exact_zero_gain"] is True)
        and _q_ratio_float(f3_q["quantisation_32layer"]["inverted_penalty_ratio"]) >= float(g3["min_inverted_distortion_penalty"])
    )

    # inerter: Bench M3 (Malcolm Smith Inerter vs Grounded Mass)
    g4 = limits["inerter"]
    m3 = metrics["m3_smith_inerter"]
    f4_q = m3["exact_f4_smith_inerter"]
    fr = m3["frequency_response"]
    td = m3["time_domain"]
    inerter_pass = bool(
        (not g4["require_exact_q_action_reaction_zero"] or f4_q["action_reaction_exact_zero"] is True)
        and (not g4["require_exact_q_translation_invariance"] or f4_q["translation_invariance_exact_zero"] is True)
        and f4_q["grounded_mass_breaks_invariance"] is True
        and float(fr["tid_peak_reduction_ratio"]) >= float(g4["min_tid_peak_reduction"])
        and float(td["tid_settling_reduction_ratio"]) >= float(g4["min_tid_settling_reduction"])
        and float(td["tid_max_common_mode_drift"]) <= float(g4["max_tid_common_mode_drift"])
        and float(td["grounded_mass_max_common_mode_drift"]) >= float(g4["min_grounded_common_mode_drift"])
        and (not g4["require_undamped_inerter_obstruction"] or (
            fr["undamped_freq_lowered"] is True and fr["undamped_fails_peak_reduction"] is True
        ))
    )

    # traction_and_flow: Bench M4 (Kamm TV + Venturi Porpoising + Helmholtz + Axial-Flux)
    g5 = limits["traction_and_flow"]
    m4 = metrics["m4_kamm_venturi_helmholtz_axial"]
    f5_q = m4["exact_f5_kamm_tv"]
    f6_q = m4["exact_f6_venturi_helmholtz_axial"]
    ode = m4["venturi_continuous_ode"]
    traction_and_flow_pass = bool(
        f5_q["pythagorean_witness"]["circle_l_exact"] is True
        and f5_q["pythagorean_witness"]["circle_r_exact"] is True
        and f5_q["pythagorean_witness"]["ratio"]["num"] == int(g5["exact_kamm_pythagorean_ratio_num"])
        and f5_q["pythagorean_witness"]["ratio"]["den"] == int(g5["exact_kamm_pythagorean_ratio_den"])
        and f5_q["alpha34_ratio"]["num"] == int(g5["exact_kamm_alpha34_ratio"])
        and f5_q["alpha34_ratio"]["den"] == 1
        and (not g5["require_kamm_symmetric_null_zero"] or f5_q["symmetric_null_zero_excess"] is True)
        and (not g5["require_kamm_saturation_open_diff_zero"] or (
            f5_q["lateral_saturation"]["open_choked_to_zero"] is True
            and f5_q["lateral_saturation"]["tv_retains_outer_capacity"] is True
        ))
        and f6_q["venturi_discrete"]["unclamped_porpoises_forever"] is True
        and f6_q["venturi_discrete"]["clamped_fixed_point_residual"]["num"] == 0
        and _q_ratio_float(f6_q["venturi_discrete"]["damped_30step_residual"]) <= float(g5["max_discrete_clamped_residual"])
        and float(ode["low_gain_stable"]["tail_amp"]) <= float(g5["max_ode_stable_tail_amp"])
        and float(ode["high_gain_porpoising"]["tail_amp"]) >= float(g5["min_ode_porpoise_tail_amp"])
        and float(ode["active_damping_cure"]["tail_amp"]) <= float(g5["max_ode_cured_tail_amp"])
        and float(ode["floor_clamp_cure"]["tail_amp"]) <= float(g5["max_ode_cured_tail_amp"])
        and f6_q["helmholtz_phase"]["energy_ratio"]["num"] == int(g5["exact_helmholtz_energy_ratio_n8"])
        and f6_q["helmholtz_phase"]["energy_ratio"]["den"] == 1
        and f6_q["helmholtz_phase"]["alternating_cancels_zero"] is True
        and f6_q["axial_flux_leverage"]["pancake_dominates"] is True
        and f6_q["axial_flux_leverage"]["square_equal"] is True
        and (not g5["require_axial_flux_slender_obstruction"] or f6_q["axial_flux_leverage"]["slender_obstruction_radial_wins"] is True)
    )

    # integrity: Hardened Verification
    g6 = limits["integrity"]
    req = list(criteria["required_controls"])
    integrity_pass = bool(
        oracle_audit["oracle_audited"] is True
        and oracle_audit["zero_floats_ast_ok"] is True
        and oracle_audit["root_py_allowlist_ok"] is True
        and hygiene_audit["hygiene_pass"] is True
        and len(controls_passed) >= int(g6["min_controls"])
        and set(req).issubset(set(controls_passed))
        and lean_audit["live_verified"] is True
    )

    gates = {
        "lean": lean_pass,
        "ignition_and_valves": ignition_and_valves_pass,
        "allocation": allocation_pass,
        "inerter": inerter_pass,
        "traction_and_flow": traction_and_flow_pass,
        "integrity": integrity_pass,
    }
    all_pass = all(gates.values())
    verdict_label = "CONFIRMED" if all_pass else ("PARTIAL" if any(gates.values()) else "FALSIFIED")
    return {
        "gates": gates,
        "all_gates_pass": all_pass,
        "scientific_verdict": verdict_label,
    }


def verify_sha256sums(study_dir: pathlib.Path) -> dict[str, Any]:
    sums_text, _ = read_utf8_lf_nofollow(study_dir, pathlib.Path("SHA256SUMS"))
    checked = set()
    for raw_ln in sums_text.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        m = re.match(r"^([0-9a-f]{64})  (.+)$", ln)
        require_ok(m is not None, "SHA256SUMS_FORMAT", f"Malformed SHA256SUMS line: {ln!r}")
        expected_hex, rel_str = m.group(1), m.group(2)
        raw, _ = read_regular_bytes_nofollow(study_dir, pathlib.Path(rel_str))
        actual_hex = hashlib.sha256(raw).hexdigest()
        require_ok(actual_hex == expected_hex, "SHA256_MISMATCH", f"Hash mismatch for {rel_str}")
        require_ok(rel_str not in checked, "DUPLICATE_ENTRY", rel_str)
        checked.add(rel_str)
    expected = ROOT_PY_ALLOWLIST | {".gitignore", "README.md", "certificate.json",
                                    "lean/F1HypercarOperators.lean", "lean/VerifyAxioms.lean",
                                    "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain"}
    require_ok(checked == expected, "MANIFEST_COVERAGE", str(checked ^ expected))
    return {"sha256sums_ok": True, "checked_files": len(checked)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify all six gates")
    parser.add_argument("--static-lean", action="store_true", help="Inspect Lean sources only (always exits 1)")
    args = parser.parse_args()
    if args.static_lean:
        audit_lean_library(STUDY_DIR, CRITERIA["gates"]["lean"], run_live=False)
        print("STATIC_LEAN_FAIL_CLOSED")
        return 1

    study_dir = STUDY_DIR
    verify_sha256sums(study_dir)
    hygiene = audit_workspace_hygiene(study_dir)
    oracle_audit = audit_pure_q_oracle_ast(study_dir)
    # Lock imported oracle module inode against audited file inode
    import f1_hypercar_oracle as oracle_mod
    mod_path = pathlib.Path(oracle_mod.__file__).resolve()
    mod_st = os.lstat(mod_path)
    require_ok([int(mod_st.st_dev), int(mod_st.st_ino)] == oracle_audit["oracle_inode"],
               "ORACLE_INODE_MISMATCH", "Imported oracle module does not match audited file inode")

    import f1_hypercar_runner as runner_mod
    rederived_metrics = runner_mod.run_all_benchmarks()

    raw, _ = read_regular_bytes_nofollow(study_dir, pathlib.Path("certificate.json"))
    require_ok(_strict_json_eq(loads_strict_json(raw.decode()), rederived_metrics)
               and raw == canonical_json_bytes(rederived_metrics),
               "CERTIFICATE_MISMATCH", "Recomputed benchmarks differ from certificate.json")

    import test_f1_hypercar_operators as tests
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(tests.TestF1HypercarOperators)
    controls = [test.id().split(".")[-1].split("_")[1] for test in suite]
    result = unittest.TextTestRunner().run(suite)
    require_ok(result.wasSuccessful() and not result.skipped and result.testsRun == len(controls),
               "CONTROL_FAILED", "Negative controls did not all pass")
    lean = audit_lean_library(study_dir, CRITERIA["gates"]["lean"])
    verdict = evaluate_all_gates(CRITERIA, rederived_metrics, oracle_audit, lean, hygiene, controls)
    gates = verdict["gates"]
    require_ok(all(gates.values()), "GATE_FAILED", str(gates))
    print(f"CHECKS={len(gates) + result.testsRun} FAILURES=0")
    print(f"CERT_SHA256={hashlib.sha256(raw).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
