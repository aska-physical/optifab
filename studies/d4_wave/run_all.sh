#!/bin/sh
# Regenerate every result. The largest sparse solves use several GB per worker.
# Usage: PYTHON=python3 JOBS=2 sh run_all.sh
set -eu
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
J="${JOBS:-2}"
case "$J" in
    ''|*[!0-9]*) echo 'JOBS must be a positive integer' >&2; exit 2 ;;
esac
if [ "$J" -lt 1 ]; then echo 'JOBS must be a positive integer' >&2; exit 2; fi
export CUDA_VISIBLE_DEVICES='' OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p results
D4_WAVE_SHARDS=$(mktemp -d)
export D4_WAVE_SHARDS
trap 'rm -r -- "$D4_WAVE_SHARDS"' EXIT
run() {
    script=$1
    shift
    "$PY" -I -B "benchmarks/$script" "$@"
}
wait_all() {
    status=0
    for p in $pids; do wait "$p" || status=1; done
    return "$status"
}
shard() {
    pids=""
    i=0
    while [ "$i" -lt "$J" ]; do
        run "$1" "$2" "$i" "$J" & pids="$pids $!"
        i=$((i + 1))
    done
    wait_all
}
shard bench2_photonics.py design
run bench2_photonics.py collect
shard bench2_photonics.py study
run bench2_photonics.py collect_study
for e in smooth sharp; do
    for t in axial steered; do run bench3_ultrasound.py phases "$e" "$t"; done
done
shard bench3_ultrasound.py judge
shard bench3_ultrasound.py predict
run bench3_ultrasound.py collect
# Timed runs, one at a time.
run bench1_dispersion.py table
run bench1_dispersion.py time
run bench1_dispersion.py freq
run bench2_photonics.py timing
run bench3_ultrasound.py envelope
run make_tables.py
