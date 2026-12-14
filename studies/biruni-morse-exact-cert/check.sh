#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export HF_HUB_OFFLINE=1
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

RUN_LEAN=1
RUN_SHA=1
RUN_C_MUTATIONS=1
for arg in "$@"; do
  case "$arg" in
    --no-lean) RUN_LEAN=0 ;;
    --skip-sha) RUN_SHA=0 ;;
    --fast) RUN_C_MUTATIONS=0 ;;
    *)
      echo "unknown option: $arg" >&2
      echo "usage: ./check.sh [--no-lean] [--skip-sha] [--fast]" >&2
      exit 2
      ;;
  esac
done

TMPD="$(mktemp -d)"
trap 'rm -rf "$TMPD"' EXIT

echo "[1/7] Python AST hygiene check (0 bare asserts, stdlib-only)"
python3 -I -B - << 'PY'
import ast
from pathlib import Path
import sys

forbidden_imports = {"numpy", "scipy", "torch", "sympy", "mpmath"}
for path in sorted(Path("python").glob("*.py")):
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            print(f"bare assert found in {path}:{node.lineno}", file=sys.stderr)
            sys.exit(1)
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".", 1)[0]
                if top in forbidden_imports:
                    print(f"forbidden import {top} in {path}:{node.lineno}", file=sys.stderr)
                    sys.exit(1)
        if isinstance(node, ast.ImportFrom) and node.module:
            top = node.module.split(".", 1)[0]
            if top in forbidden_imports:
                print(f"forbidden import {top} in {path}:{node.lineno}", file=sys.stderr)
                sys.exit(1)
print("  AST_HYGIENE PASS (0 bare asserts, 0 external numeric imports)")
PY

echo "[2/7] Python 3-mode verification parity (-I -B, -I -O -B, -I -B -W error)"
python3 -I -B python/verify_biruni_morse.py certificate.json >"$TMPD/py_ib.out" 2>"$TMPD/py_ib.err"
test ! -s "$TMPD/py_ib.err"
python3 -I -O -B python/verify_biruni_morse.py certificate.json >"$TMPD/py_iob.out" 2>"$TMPD/py_iob.err"
test ! -s "$TMPD/py_iob.err"
python3 -I -B -W error python/verify_biruni_morse.py certificate.json >"$TMPD/py_ibw.out" 2>"$TMPD/py_ibw.err"
test ! -s "$TMPD/py_ibw.err"
cmp -s "$TMPD/py_ib.out" "$TMPD/py_iob.out"
cmp -s "$TMPD/py_ib.out" "$TMPD/py_ibw.out"
PY_DIGEST="$(tail -n 1 "$TMPD/py_ib.out")"
echo "  PY_3MODE_PARITY PASS ($PY_DIGEST)"

echo "[3/7] Python 3-mode mutation suite (28 JSON mutants + 10 API guards)"
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  # shellcheck disable=SC2086
  out="$(python3 $flags python/test_mutations.py certificate.json 2>"$TMPD/mut.err")"
  test ! -s "$TMPD/mut.err"
  echo "  [$flags] $out"
done

echo "[4/7] Independent C11 -O3 oracle build and byte-identical parity"
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic src/biruni_morse_cert.c -o "$TMPD/cert_o3"
"$TMPD/cert_o3" certificate.json >"$TMPD/c_o3.out" 2>"$TMPD/c_o3.err"
test ! -s "$TMPD/c_o3.err"
cmp -s "$TMPD/py_ib.out" "$TMPD/c_o3.out"
echo "  C11_O3_PARITY PASS (byte-identical stdout & digest)"

echo "[5/7] Independent C11 ASan/UBSan oracle parity and mutation checks"
cc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror -pedantic \
  src/biruni_morse_cert.c -o "$TMPD/cert_asan"
"$TMPD/cert_asan" certificate.json >"$TMPD/c_asan.out" 2>"$TMPD/c_asan.err"
test ! -s "$TMPD/c_asan.err"
cmp -s "$TMPD/py_ib.out" "$TMPD/c_asan.out"
if [ "$RUN_C_MUTATIONS" -eq 1 ]; then
  out_cmut="$(python3 -I -B python/test_mutations.py certificate.json --c-binary "$TMPD/cert_asan" 2>"$TMPD/cmut.err")"
  test ! -s "$TMPD/cmut.err"
  echo "  C11_ASAN_PARITY PASS ($out_cmut)"
else
  out_cmut="$(python3 -I -B python/test_mutations.py certificate.json --c-binary "$TMPD/cert_o3" 2>"$TMPD/cmut.err")"
  test ! -s "$TMPD/cmut.err"
  echo "  C11_ASAN_AND_O3_MUTATIONS PASS ($out_cmut)"
fi

echo "[6/7] Pure-Init Lean 4 build, zero-axiom audit, and leanchecker --fresh"
if [ "$RUN_LEAN" -eq 0 ]; then
  echo "  LEAN SKIPPED (--no-lean)"
elif ! command -v lake >/dev/null 2>&1; then
  echo "  LEAN SKIPPED (lake not in PATH)"
else
  LEAN_CMD=(bash -lc '
    set -euo pipefail
    cd lean
    LEAN_NUM_THREADS=1 lake build
    python3 -I -B - << "PY"
import os, re, subprocess, sys
from pathlib import Path

modules = ["BiruniMorse/Arith.lean", "BiruniMorse/Biruni.lean", "BiruniMorse/Sylvester.lean"]
forbidden_re = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b")

def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

def extract_qualified_theorems(clean: str) -> list[str]:
    ns_stack: list[str] = []
    thms: list[str] = []
    for line in clean.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^\s*theorem\s+([A-Za-z0-9_'"'"'.]+)", line)
        if m_thm:
            prefix = ".".join(ns_stack)
            name = m_thm.group(1)
            thms.append(f"{prefix}.{name}" if prefix else name)
    return thms

lines = ["import BiruniMorse"]
total = 0
for m in modules:
    clean = strip_lean_comments(Path(m).read_text(encoding="utf-8"))
    bad = forbidden_re.findall(clean)
    if bad:
        print(f"forbidden Lean tokens in {m}: {bad}", file=sys.stderr)
        sys.exit(1)
    thms = extract_qualified_theorems(clean)
    total += len(thms)
    for t in thms:
        lines.append(f"#print axioms {t}")

env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").resolve()))
proc = subprocess.run(["lean", "--stdin"], input="\n".join(lines) + "\n", text=True, capture_output=True, env=env)
if proc.returncode != 0:
    print(proc.stderr, proc.stdout[:1000], file=sys.stderr)
    sys.exit(proc.returncode)
ok = sum(1 for ln in proc.stdout.splitlines() if "does not depend on any axioms" in ln)
bad_ax = [ln for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
if bad_ax or ok != total:
    print(f"axiom audit failed: ok={ok} total={total} bad={bad_ax[:5]}", file=sys.stderr)
    sys.exit(1)
print(f"  LEAN_ZERO_AXIOM_AUDIT PASS ({ok}/{total} public theorems depend on [] axioms)")
PY
    LEANCHECKER_BIN=""
    if command -v leanchecker >/dev/null 2>&1; then
      LEANCHECKER_BIN="$(command -v leanchecker)"
    elif [ -x "$HOME/.local/bin/leanchecker" ]; then
      LEANCHECKER_BIN="$HOME/.local/bin/leanchecker"
    fi
    if [ -n "$LEANCHECKER_BIN" ]; then
      LEAN_PATH=.lake/build/lib/lean "$LEANCHECKER_BIN" --fresh BiruniMorse
      echo "  LEANCHECKER_FRESH PASS (RC=0)"
    else
      echo "  LEANCHECKER SKIPPED (leanchecker not found)"
    fi
  ')
  if command -v flock >/dev/null 2>&1; then
    flock /tmp/lean_build.lock "${LEAN_CMD[@]}"
  else
    "${LEAN_CMD[@]}"
  fi
fi

echo "[7/7] SHA256SUMS integrity check"
if [ "$RUN_SHA" -eq 0 ]; then
  echo "  SHA256SUMS SKIPPED (--skip-sha)"
elif [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS --quiet
  echo "  SHA256SUMS PASS"
else
  echo "  SHA256SUMS MISSING" >&2
  exit 1
fi

echo "ALL CHECKS PASSED"
