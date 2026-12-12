"""Solve one JSON load case and emit the exact coordinates of an admitted design."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from optifab.lattice import members
from studies.lattice.inverse import Target, design, python_kernel
from studies.lattice.native import Native
from verify_guards import strict_read_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path, help="JSON with frame, loads and desired matrices")
    parser.add_argument("--native", action="store_true", help="compile and use the C11 kernel")
    args = parser.parse_args()
    try:
        data = strict_read_json(args.case)
        if type(data) is not dict or data.keys() != {"frame", "loads", "desired"}:
            raise ValueError("expected frame, loads and desired")
        for matrix in data.values():
            if (type(matrix) is not list or len(matrix) != 3 or
                    any(type(row) is not list or len(row) != 3 or
                        any(type(v) not in (int, float) for v in row) for row in matrix)):
                raise ValueError("expected numeric 3 × 3 matrices")
        x = design(Target(**data), Native() if args.native else python_kernel)
    except (ArithmeticError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps({
        "period": [4, 4, 4],
        "a": list(map(str, x[:3])),
        "t": list(map(str, x[3:])),
        "members": [dict(offset=list(map(str, bar.offset)), pinned=bar.pinned,
                         stiffness=str(bar.stiffness), rest_ratio=str(bar.rest_ratio))
                    for bar in members(x)],
    }, indent=2))


if __name__ == "__main__":
    main()
