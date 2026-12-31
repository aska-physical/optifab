#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

cleanup() {
  (
    cd lean
    lake clean >/dev/null 2>&1 || true
  )
  rmdir lean/.lake 2>/dev/null || true
  rm -f cayley_atlas_cert cayley_atlas_cert_san \
    .check-python-1.out .check-python-2.out .check-python-3.out \
    .check-c.out .check-c-san.out .check-bench.out .check-tampered.json \
    .check-lake.log .check-lean.log
}
trap cleanup EXIT

before_sha="$(sha256sum certificate.json | awk '{print $1}')"

python3 -I -B python/verify_cayley_atlas.py certificate.json > .check-python-1.out
python3 -I -O -B python/verify_cayley_atlas.py certificate.json > .check-python-2.out
python3 -I -B -W error python/verify_cayley_atlas.py certificate.json > .check-python-3.out
cmp .check-python-1.out .check-python-2.out
cmp .check-python-1.out .check-python-3.out

after_sha="$(sha256sum certificate.json | awk '{print $1}')"
if [ "$before_sha" != "$after_sha" ]; then
  echo "certificate.json was modified during read-only verification" >&2
  exit 1
fi

sed 's/"handoffs": 2/"handoffs": 3/' certificate.json > .check-tampered.json
if python3 -I -B python/verify_cayley_atlas.py .check-tampered.json >/dev/null 2>&1; then
  echo "Python verifier unexpectedly accepted a tampered certificate" >&2
  exit 1
fi

cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic \
  src/cayley_atlas_cert.c -o cayley_atlas_cert
./cayley_atlas_cert certificate.json > .check-c.out
cmp .check-python-1.out .check-c.out
if ./cayley_atlas_cert .check-tampered.json >/dev/null 2>&1; then
  echo "C11 verifier unexpectedly accepted a tampered certificate" >&2
  exit 1
fi
./cayley_atlas_cert certificate.json --bench > .check-bench.out
grep -q '^c_benchmark_rotations_per_second=[1-9][0-9]*$' .check-bench.out

cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic \
  src/cayley_atlas_cert.c -o cayley_atlas_cert_san
ASAN_OPTIONS=detect_leaks=1 ./cayley_atlas_cert_san certificate.json > .check-c-san.out
cmp .check-python-1.out .check-c-san.out

(
  cd lean
  lake build > ../.check-lake.log 2>&1
  lake env leanchecker --fresh CayleyAtlas > ../.check-lean.log 2>&1
)
if grep -q 'depends on axioms:' .check-lake.log; then
  echo "Lean build reported non-empty axiom dependency" >&2
  exit 1
fi
axiom_free_count="$(grep -c 'does not depend on any axioms' .check-lake.log)"
if [ "$axiom_free_count" -ne 146 ]; then
  echo "Expected 146 axiom-free Lean theorems, got $axiom_free_count" >&2
  exit 1
fi

echo "cayley_atlas_end_to_end=PASS"
