"""Compile and load the C11 lattice evaluator in a private temporary directory."""

import ctypes
import os
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from optifab.lattice import B, B0, C

_LINKS = tuple(map(float, (B, C, B0)))


class Native:
    """Build once and reuse across designs. The compiler runs only on construction."""

    def __init__(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "lattice.so"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-Wall", "-Wextra",
                            "-Werror", "-pedantic", "-fPIC", "-shared", Path(__file__).with_name("kernel.c"),
                            "-lm", "-o", output], check=True)
            func = ctypes.CDLL(str(output)).lattice
        func.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_double, ctypes.c_double,
                         ctypes.c_double, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
        func.restype = ctypes.c_int
        self._evaluate = func

    def _run(self, theta, phases, split):
        if type(phases) is not int or phases not in (1, 2, 4):
            raise ValueError("expected 1, 2 or 4 phases")
        x = np.asarray(theta)
        if x.shape != (6,) or x.dtype.kind not in "fiu":
            raise ValueError("expected six real design coordinates")
        if x.dtype != np.float64 or not (x.flags.c_contiguous and x.flags.aligned):
            x = np.require(x, dtype=np.float64, requirements=["C", "A"])
        blocks = np.empty((phases**3, 3, 3))
        out = np.empty_like(blocks) if split else np.empty(7)
        status = self._evaluate(phases, x.ctypes.data, *_LINKS, blocks.ctypes.data,
                                out.ctypes.data if split else None, None if split else out.ctypes.data)
        if status == 1:
            raise np.linalg.LinAlgError("nonpositive Bloch pivot")
        if status:
            raise ValueError("invalid lattice parameters or nonfinite result")
        return blocks, out

    def assemble(self, theta, phases):
        """Return the separate material and geometric blocks, including unstable cases."""
        return self._run(theta, phases, True)

    def __call__(self, theta, phases):
        """Return the combined blocks, negative mean log determinant and its gradient."""
        blocks, out = self._run(theta, phases, False)
        return blocks, out[0], out[1:]
