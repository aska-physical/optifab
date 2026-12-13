#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CERT="$SCRIPT_DIR/certificate.json"
PY_VERIFY="$SCRIPT_DIR/python/verify_athermal_tolerance.py"
PY_MUT="$SCRIPT_DIR/python/test_mutations.py"
C_SRC="$SCRIPT_DIR/src/athermal_tolerance_cert.c"
LEAN_DIR="$SCRIPT_DIR/lean"
LOCK_FILE="${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/athermal_check.XXXXXX")"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

export PYTHONDONTWRITEBYTECODE=1

echo "== [1/6] Python 3-mode verification & read-only parity =="
BEFORE_SHA="$(sha256sum "$CERT" | awk '{print $1}')"
python3 -I -B "$PY_VERIFY" "$CERT" > "$TMP_DIR/py_base.out"
python3 -I -O -B "$PY_VERIFY" "$CERT" > "$TMP_DIR/py_opt.out"
python3 -I -B -W error "$PY_VERIFY" "$CERT" > "$TMP_DIR/py_werr.out"
AFTER_SHA="$(sha256sum "$CERT" | awk '{print $1}')"

if [ "$BEFORE_SHA" != "$AFTER_SHA" ]; then
  echo "FAIL: certificate.json modified during read-only verification" >&2
  exit 1
fi
diff -u "$TMP_DIR/py_base.out" "$TMP_DIR/py_opt.out"
diff -u "$TMP_DIR/py_base.out" "$TMP_DIR/py_werr.out"
echo "PASS: Python 3-mode parity + read-only SHA-256 unchanged ($BEFORE_SHA)"

echo "== [2/6] Python mutation-kill suite (3-mode) =="
python3 -I -B "$PY_MUT" > "$TMP_DIR/mut_base.out"
python3 -I -O -B "$PY_MUT" > "$TMP_DIR/mut_opt.out"
python3 -I -B -W error "$PY_MUT" > "$TMP_DIR/mut_werr.out"
diff -u "$TMP_DIR/mut_base.out" "$TMP_DIR/mut_opt.out"
diff -u "$TMP_DIR/mut_base.out" "$TMP_DIR/mut_werr.out"
cat "$TMP_DIR/mut_base.out"

echo "== [3/6] Strict C11 (-O3 -Wall -Wextra -Werror -pedantic) parity & benchmark =="
C_BIN="$TMP_DIR/athermal_tolerance_cert"
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic "$C_SRC" -lm -o "$C_BIN"
"$C_BIN" "$CERT" > "$TMP_DIR/c_o3.out"
diff -u "$TMP_DIR/py_base.out" "$TMP_DIR/c_o3.out"
echo "PASS: C11 -O3 byte-identical to Python"
"$C_BIN" --bench 2000000

echo "== [4/6] Strict C11 ASan + UBSan + LeakSanitizer parity & C mutation cross-check =="
C_SAN="$TMP_DIR/athermal_tolerance_cert_san"
gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic "$C_SRC" -lm -o "$C_SAN"
ASAN_OPTIONS=detect_leaks=1 "$C_SAN" "$CERT" > "$TMP_DIR/c_san.out"
diff -u "$TMP_DIR/py_base.out" "$TMP_DIR/c_san.out"
ASAN_OPTIONS=detect_leaks=1 python3 -I -B "$PY_MUT" --c-binary "$C_SAN" > "$TMP_DIR/c_mut.out"
cat "$TMP_DIR/c_mut.out"
echo "PASS: C11 ASan/UBSan parity + all JSON certificate mutants killed"

echo "== [5/6] Pure-Init Lean 4 build, axiom-free audit, and leanchecker --fresh =="
if ! command -v lake >/dev/null 2>&1; then
  echo "FAIL: lake not found on PATH" >&2
  exit 1
fi
flock "$LOCK_FILE" bash -c '
  set -euo pipefail
  cd "$1"
  lake build > "$2/lean_build.log" 2>&1
  lake env lean AthermalTolerance.lean > "$2/lean_axioms.log" 2>&1
  lake env leanchecker --fresh AthermalTolerance > "$2/leanchecker.log" 2>&1
' _ "$LEAN_DIR" "$TMP_DIR"

AXIOM_FREE="$(grep -c "does not depend on any axioms" "$TMP_DIR/lean_axioms.log" || true)"
WITH_AXIOMS="$(grep -c "depends on axioms:" "$TMP_DIR/lean_axioms.log" || true)"
WARNINGS_BUILD="$(grep -c "^warning:" "$TMP_DIR/lean_build.log" || true)"
WARNINGS_AXIOM="$(grep -c "^warning:" "$TMP_DIR/lean_axioms.log" || true)"
WARNINGS=$((WARNINGS_BUILD + WARNINGS_AXIOM))
SORRY_COUNT="$(python3 -I -B - "$LEAN_DIR" << 'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
hits = []
for p in sorted(root.rglob("*.lean")):
    if ".lake" in p.parts:
        continue
    text = p.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    for lineno, line in enumerate(text.splitlines(), 1):
        code = line.split("--", 1)[0]
        if code.lstrip().startswith("#print axioms"):
            continue
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
            hits.append(f"{p.name}:{lineno}:{code.strip()}")
for h in hits:
    print(h)
PY
)"

if [ "$WITH_AXIOMS" -ne 0 ]; then
  echo "FAIL: Lean theorems depend on axioms ($WITH_AXIOMS)" >&2
  grep "depends on axioms:" "$TMP_DIR/lean_build.log" >&2
  exit 1
fi
if [ "$AXIOM_FREE" -ne 89 ]; then
  echo "FAIL: expected 89 axiom-free theorems, got $AXIOM_FREE" >&2
  exit 1
fi
if [ "$WARNINGS" -ne 0 ]; then
  echo "FAIL: Lean build emitted $WARNINGS warning(s)" >&2
  grep "^warning:" "$TMP_DIR/lean_build.log" >&2
  exit 1
fi
if [ -n "$SORRY_COUNT" ]; then
  echo "FAIL: forbidden proof token found in Lean sources:" >&2
  echo "$SORRY_COUNT" >&2
  exit 1
fi
echo "PASS: Lean 4 built cleanly (89/89 axiom-free [], 0 warnings, leanchecker --fresh RC=0)"

echo "== [6/6] Canonical certificate regeneration check =="
python3 -I -B "$PY_VERIFY" --write "$TMP_DIR/regen.json" > /dev/null
diff -u "$CERT" "$TMP_DIR/regen.json"
echo "PASS: certificate.json matches canonical generator byte-for-byte"
echo "ALL_CHECKS=PASS"
