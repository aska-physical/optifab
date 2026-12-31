"""Build two untrusted proposal generators and check their output over Q."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import defocus
import fold
import optics
import poses


def build(directory, name, sanitize):
    flags = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"]
    if sanitize:
        flags += ["-O1", "-g", "-fsanitize=address,undefined",
                  "-fno-omit-frame-pointer", "-fno-sanitize-recover=all"]
        if sys.platform.startswith("linux"):
            flags += ["-fno-pie", "-no-pie"]
    else:
        flags += ["-O3"]
    binary = Path(directory) / name
    subprocess.run([os.environ.get("CC", "cc"), *flags, str(HERE / (name+".c")),
                    "-lm", "-o", str(binary)], check=True)
    return binary


def run(sanitize=False, boxes=False):
    elapsed = {}

    def propose(key, binary, data, *args):
        start = perf_counter_ns()
        result = subprocess.run([binary, *args], input=data, text=True,
                                stdout=subprocess.PIPE, check=True)
        elapsed[key] = elapsed.get(key, 0) + (perf_counter_ns()-start)
        return result.stdout

    with TemporaryDirectory() as directory:
        hexapod = build(directory, "poses", sanitize)
        rays = build(directory, "rays", sanitize)
        assemblies = poses.run(lambda data: propose("poses", hexapod, data), boxes)
        pairs = list(optics.targets())
        beam = propose("focused", rays, optics.stream(pairs))
        probes = propose("probes", rays, optics.probe_stream(), "--probe")
        offset = propose("defocused", rays, optics.stream([(defocus.T, defocus.H)]), "--defocus")
        report = {"hexapods": assemblies, "fold": fold.check(),
                  "defocused": defocus.check(offset, boxes),
                  "focused": optics.benchmark(beam, pairs, boxes, probes)}
    print("C wall time (ns, including process and I/O)", elapsed, file=sys.stderr)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true", help="compile with ASan and UBSan")
    parser.add_argument("--boxes", action="store_true", help="include rational isolating boxes")
    args = parser.parse_args()
    print(json.dumps(run(args.sanitize, args.boxes), indent=2, sort_keys=True))
