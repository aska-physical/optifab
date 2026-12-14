#!/usr/bin/env python3
"""Deterministic read-only verifier and certificate writer for biruni-morse-exact-cert.

Usage:
  python3 -I -B verify_biruni_morse.py <certificate.json>
  python3 -I -B verify_biruni_morse.py --write <certificate.json>

Zero bare assert statements; zero floating-point arithmetic in verification;
produces canonical ASCII lines and a SHA-256 verification digest matching the
independent C11 oracle byte-for-byte.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from fractions import Fraction as Q
import morse_biruni_cert as mb


def _mat_to_json(mat: list[list[Q]]) -> list[list[list[str]]]:
    return [[mb.q_to_pair(v) for v in row] for row in mat]


def _mat_from_json(raw: Any, dim: int) -> list[list[Q]]:
    if not isinstance(raw, list) or len(raw) != dim:
        raise ValueError(f"expected {dim}x{dim} matrix")
    out: list[list[Q]] = []
    for row in raw:
        if not isinstance(row, list) or len(row) != dim:
            raise ValueError(f"expected row of length {dim}")
        out.append([mb.pair_to_q(cell) for cell in row])
    return out


def _vec_from_json(raw: Any, length: int) -> list[Q]:
    if not isinstance(raw, list) or len(raw) != length:
        raise ValueError(f"expected vector of length {length}")
    return [mb.pair_to_q(cell) for cell in raw]


def _int_triple(raw: Any) -> tuple[int, int, int]:
    if not isinstance(raw, list) or len(raw) != 3:
        raise ValueError("expected inertia triple of 3 ints")
    vals: list[int] = []
    for x in raw:
        if type(x) is not int or x < 0:
            raise ValueError("inertia entry must be a non-negative integer")
        vals.append(x)
    return (vals[0], vals[1], vals[2])


def _strict_str(raw: Any, field: str) -> str:
    if type(raw) is not str or not raw:
        raise ValueError(f"field {field} must be a non-empty string")
    return raw


def _strict_int(raw: Any, field: str) -> int:
    if type(raw) is not int:
        raise ValueError(f"field {field} must be an integer")
    return raw


def build_certificate_dict() -> dict[str, Any]:
    data = mb.build_full_study_data()
    pose_json = []
    for c in data["pose_cases"]:
        pose_json.append(
            {
                "name": c["name"],
                "H": _mat_to_json(c["H"]),
                "Q_cong": _mat_to_json(c["Q_cong"]),
                "inertia": c["inertia"],
                "morse_index": c["morse_index"],
                "det_H": mb.q_to_pair(c["det_H"]),
                "float64_min_eig": c["float64_min_eig"],
                "float64_raw_inertia": c["float64_raw_inertia"],
                "float64_tol1e12_inertia": c["float64_tol1e12_inertia"],
            }
        )

    box_json = []
    for b in data["box_cases"]:
        box_json.append(
            {
                "name": b["name"],
                "H_mid": _mat_to_json(b["H_mid"]),
                "rad": mb.q_to_pair(b["rad"]),
                "status": b["status"],
                "inertia": b["inertia"],
                "morse_index": b["morse_index"],
            }
        )

    null_json = []
    for nc in data["null_cases"]:
        null_json.append(
            {
                "name": nc["name"],
                "regime": nc["regime"],
                "H": _mat_to_json(nc["H"]),
                "Q_cong": _mat_to_json(nc["Q_cong"]),
                "inertia": nc["inertia"],
                "morse_index": nc["morse_index"],
            }
        )

    b1_json = [
        {"s": mb.q_to_pair(r["s"]), "h": mb.q_to_pair(r["h"]), "s_dual": mb.q_to_pair(r["s_dual"])}
        for r in data["biruni_1d"]
    ]
    b2_json = [
        {"u": mb.q_to_pair(r["u"]), "v": mb.q_to_pair(r["v"]), "h": mb.q_to_pair(r["h"]), "regime": r["regime"]}
        for r in data["biruni_2d"]
    ]
    b3_json = [{"u": [mb.q_to_pair(v) for v in r["u"]]} for r in data["biruni_3d"]]

    osb = data["optics_symmetry_break"]
    optics_json = {
        "u_north": mb.q_to_pair(osb["u_north"]),
        "u_south": mb.q_to_pair(osb["u_south"]),
        "inc_north": [mb.q_to_pair(v) for v in osb["inc_north"]],
        "inc_south": [mb.q_to_pair(v) for v in osb["inc_south"]],
        "res_north_2": mb.q_to_pair(osb["res_north_2"]),
        "res_south_2": mb.q_to_pair(osb["res_south_2"]),
        "cavity_breaks_flip": bool(osb["cavity_breaks_flip"]),
    }

    return {
        "schema_version": "biruni-morse-exact-cert-v1",
        "matrix_dim": 6,
        "pose_cases": pose_json,
        "box_cases": box_json,
        "null_cases": null_json,
        "biruni_1d": b1_json,
        "biruni_2d": b2_json,
        "biruni_3d": b3_json,
        "optics_symmetry_break": optics_json,
        "empirical_telemetry": data["telemetry"],
    }


def _sign_char(q: Q) -> str:
    if q > 0:
        return "+"
    if q < 0:
        return "-"
    return "0"


def verify_certificate_dict(cert: Any) -> list[str]:
    """Independently verify all exact claims and emit canonical transcript lines."""
    if not isinstance(cert, dict):
        raise ValueError("certificate root must be a JSON object")
    if cert.get("schema_version") != "biruni-morse-exact-cert-v1":
        raise ValueError("unexpected schema_version")
    dim = _strict_int(cert.get("matrix_dim"), "matrix_dim")
    if dim != 6:
        raise ValueError("matrix_dim must be 6")

    lines: list[str] = ["SCHEMA biruni-morse-exact-cert-v1 DIM 6"]

    # 1. Pose stiffness cases
    pose_cases = cert.get("pose_cases")
    if not isinstance(pose_cases, list) or len(pose_cases) < 15:
        raise ValueError("pose_cases must be a list of at least 15 entries")
    seen_pose: set[str] = set()
    for item in pose_cases:
        if not isinstance(item, dict):
            raise ValueError("pose_case must be an object")
        name = _strict_str(item.get("name"), "pose.name")
        if name in seen_pose:
            raise ValueError(f"duplicate pose case {name}")
        seen_pose.add(name)
        h_mat = _mat_from_json(item.get("H"), dim)
        q_cong = _mat_from_json(item.get("Q_cong"), dim)
        claimed_inertia = _int_triple(item.get("inertia"))
        claimed_morse = _strict_int(item.get("morse_index"), "pose.morse_index")
        claimed_det = mb.pair_to_q(item.get("det_H"))
        if sum(claimed_inertia) != dim or claimed_inertia[2] != claimed_morse:
            raise ValueError(f"inconsistent claimed inertia on {name}")

        det_q = mb.bareiss_det(q_cong)
        if det_q != Q(1) and det_q != Q(-1):
            raise ValueError(f"Q_cong is not unimodular on {name}")

        res = mb.congruent_diagonalize(h_mat)
        if res["inertia"] != claimed_inertia:
            raise ValueError(f"inertia mismatch on {name}: got {res['inertia']} expected {claimed_inertia}")
        if res["det_H"] != claimed_det:
            raise ValueError(f"det_H mismatch on {name}")

        h_cong = mb.congruence_transform(h_mat, q_cong)
        res_cong = mb.congruent_diagonalize(h_cong)
        if res_cong["inertia"] != claimed_inertia:
            raise ValueError(f"Sylvester congruence invariance failed on {name}")
        if res_cong["det_H"] != claimed_det:
            raise ValueError(f"congruence determinant invariance failed on {name}")

        ip, iz, ineg = res["inertia"]
        lines.append(
            f"POSE {name} INERTIA {ip},{iz},{ineg} MORSE {ineg} "
            f"DET_SGN {_sign_char(res['det_H'])} CONG_OK 1"
        )

    # 2. Interval-box Sylvester-Gershgorin cases
    box_cases = cert.get("box_cases")
    if not isinstance(box_cases, list) or len(box_cases) < 5:
        raise ValueError("box_cases must be a list of at least 5 entries")
    for item in box_cases:
        if not isinstance(item, dict):
            raise ValueError("box_case must be an object")
        name = _strict_str(item.get("name"), "box.name")
        h_mid = _mat_from_json(item.get("H_mid"), dim)
        rad = mb.pair_to_q(item.get("rad"))
        if rad <= 0:
            raise ValueError(f"box radius must be > 0 on {name}")
        claimed_status = _strict_str(item.get("status"), "box.status")
        if claimed_status not in ("CERTIFIED", "UNDECIDED"):
            raise ValueError(f"invalid box status on {name}")

        h_lo = [[v - rad for v in row] for row in h_mid]
        h_hi = [[v + rad for v in row] for row in h_mid]
        bres = mb.certify_morse_box(h_mid, h_lo, h_hi)
        if bres["status"] != claimed_status:
            raise ValueError(f"box status mismatch on {name}: got {bres['status']} expected {claimed_status}")
        if claimed_status == "CERTIFIED":
            claimed_inertia = _int_triple(item.get("inertia"))
            claimed_morse = _strict_int(item.get("morse_index"), "box.morse_index")
            if bres["inertia"] != claimed_inertia or bres["morse_index"] != claimed_morse:
                raise ValueError(f"box inertia mismatch on {name}")
            ip, iz, ineg = bres["inertia"]
            lines.append(f"BOX {name} STATUS CERTIFIED INERTIA {ip},{iz},{ineg} MORSE {ineg}")
        else:
            if item.get("inertia") is not None or item.get("morse_index") is not None:
                raise ValueError(f"UNDECIDED box {name} must not claim inertia or morse_index")
            lines.append(f"BOX {name} STATUS UNDECIDED INERTIA NONE MORSE NONE")

    # 3. Matched random symmetric-matrix null
    null_cases = cert.get("null_cases")
    if not isinstance(null_cases, list) or len(null_cases) < 60:
        raise ValueError("null_cases must have at least 60 entries")
    null_sum_pos = 0
    null_sum_zero = 0
    null_sum_neg = 0
    for item in null_cases:
        if not isinstance(item, dict):
            raise ValueError("null_case must be an object")
        name = _strict_str(item.get("name"), "null.name")
        h_mat = _mat_from_json(item.get("H"), dim)
        q_cong = _mat_from_json(item.get("Q_cong"), dim)
        claimed_inertia = _int_triple(item.get("inertia"))
        claimed_morse = _strict_int(item.get("morse_index"), "null.morse_index")
        if sum(claimed_inertia) != dim or claimed_inertia[2] != claimed_morse:
            raise ValueError(f"inconsistent null claimed inertia on {name}")

        det_q = mb.bareiss_det(q_cong)
        if det_q != Q(1) and det_q != Q(-1):
            raise ValueError(f"null Q_cong not unimodular on {name}")

        res = mb.congruent_diagonalize(h_mat)
        if res["inertia"] != claimed_inertia:
            raise ValueError(f"null inertia mismatch on {name}")
        res_cong = mb.congruent_diagonalize(mb.congruence_transform(h_mat, q_cong))
        if res_cong["inertia"] != claimed_inertia or res_cong["det_H"] != res["det_H"]:
            raise ValueError(f"null Sylvester invariance failed on {name}")
        null_sum_pos += res["inertia"][0]
        null_sum_zero += res["inertia"][1]
        null_sum_neg += res["inertia"][2]
    lines.append(
        f"NULL_SUMMARY COUNT {len(null_cases)} SUM_INERTIA "
        f"{null_sum_pos},{null_sum_zero},{null_sum_neg} SYLVESTER_OK {len(null_cases)}"
    )

    # 4. Al-Biruni 1D shadow involution (100 rational pairs)
    b1_list = cert.get("biruni_1d")
    if not isinstance(b1_list, list) or len(b1_list) < 100:
        raise ValueError("biruni_1d must have at least 100 entries")
    b1_fixed = 0
    b1_short = 0
    b1_long = 0
    for idx, item in enumerate(b1_list):
        if not isinstance(item, dict):
            raise ValueError("biruni_1d entry must be an object")
        s_val = mb.pair_to_q(item.get("s"))
        h_val = mb.pair_to_q(item.get("h"))
        claimed_dual = mb.pair_to_q(item.get("s_dual"))
        if s_val <= 0 or h_val <= 0:
            raise ValueError(f"biruni_1d shadow and gnomon must be strictly positive at {idx}")
        s_dual = mb.biruni_shadow_dual(s_val, h_val)
        if s_dual != claimed_dual:
            raise ValueError(f"biruni_1d dual mismatch at {idx}")
        if s_val * s_dual != h_val * h_val:
            raise ValueError(f"biruni_1d product s*s' != h^2 at {idx}")
        if mb.biruni_shadow_dual(s_dual, h_val) != s_val:
            raise ValueError(f"biruni_1d double involution failed at {idx}")
        if s_val == h_val:
            if s_dual != h_val:
                raise ValueError(f"biruni_1d fixed point violated at {idx}")
            b1_fixed += 1
        elif s_val > 0 and s_val < h_val:
            if not (s_dual > h_val):
                raise ValueError(f"biruni_1d order reversal violated at {idx}")
            b1_short += 1
        elif s_val > h_val:
            if not (0 < s_dual < h_val):
                raise ValueError(f"biruni_1d order reversal violated at {idx}")
            b1_long += 1
    lines.append(
        f"BIRUNI_1D COUNT {len(b1_list)} FIXED {b1_fixed} SHORT {b1_short} LONG {b1_long}"
    )

    # 5. Al-Biruni 2D stereographic pole-flip isomorphism (100 rational pairs + pole guard)
    b2_list = cert.get("biruni_2d")
    if not isinstance(b2_list, list) or len(b2_list) < 100:
        raise ValueError("biruni_2d must have at least 100 entries")
    n_north = 0
    n_south = 0
    n_eq = 0
    for idx, item in enumerate(b2_list):
        if not isinstance(item, dict):
            raise ValueError("biruni_2d entry must be an object")
        u_val = mb.pair_to_q(item.get("u"))
        v_val = mb.pair_to_q(item.get("v"))
        h_val = mb.pair_to_q(item.get("h"))
        claimed_regime = _strict_str(item.get("regime"), "biruni_2d.regime")
        r_val = u_val * u_val + v_val * v_val
        if r_val <= 0 or h_val <= 0:
            raise ValueError(f"invalid 2D stereographic input at {idx}")
        u_inv, v_inv = mb.biruni_2d_involution(u_val, v_val, h_val)
        r_inv = u_inv * u_inv + v_inv * v_inv
        if r_val * r_inv != h_val**4:
            raise ValueError(f"biruni_2d radius product R*R' != h^4 at {idx}")
        u_back, v_back = mb.biruni_2d_involution(u_inv, v_inv, h_val)
        if u_back != u_val or v_back != v_val:
            raise ValueError(f"biruni_2d double involution failed at {idx}")
        n1 = mb.stereographic_normal(u_val, v_val, h_val)
        n2 = mb.stereographic_normal(u_inv, v_inv, h_val)
        if mb.dot(n1, n1) != Q(1) or mb.dot(n2, n2) != Q(1):
            raise ValueError(f"unit sphere norm violated at {idx}")
        if n2[0] != n1[0] or n2[1] != n1[1] or n2[2] != -n1[2]:
            raise ValueError(f"pole-flip equivariance violated at {idx}")
        if r_val == h_val * h_val:
            if n1[2] != 0 or u_inv != u_val or v_inv != v_val:
                raise ValueError(f"equator invariant violated at {idx}")
            regime = "equator"
            n_eq += 1
        else:
            if n1[2] * n2[2] >= 0:
                raise ValueError(f"hemisphere sign flip violated at {idx}")
            if n1[2] > 0:
                regime = "north"
                n_north += 1
            else:
                regime = "south"
                n_south += 1
        if regime != claimed_regime:
            raise ValueError(f"biruni_2d regime mismatch at {idx}: got {regime} expected {claimed_regime}")

    # Verify pole singularity rejection independently
    pole_caught = False
    try:
        mb.biruni_2d_involution(Q(0), Q(0), Q(1))
    except ValueError:
        pole_caught = True
    if not pole_caught or mb.stereographic_normal(Q(0), Q(0), Q(1)) != (Q(0), Q(0), Q(1)):
        raise ValueError("singular pole guard check failed")
    lines.append(
        f"BIRUNI_2D COUNT {len(b2_list)} NORTH {n_north} EQUATOR {n_eq} SOUTH {n_south} POLE_GUARD 1"
    )

    # 6. 3D SO(3) stereographic chart-switch check (40 vectors)
    b3_list = cert.get("biruni_3d")
    if not isinstance(b3_list, list) or len(b3_list) < 40:
        raise ValueError("biruni_3d must have at least 40 entries")
    for idx, item in enumerate(b3_list):
        if not isinstance(item, dict):
            raise ValueError("biruni_3d entry must be an object")
        u3 = _vec_from_json(item.get("u"), 3)
        u3_inv = mb.biruni_3d_involution(u3, Q(1))
        rot0, q0 = mb.poses_frame(0, u3)
        rot1, q1 = mb.poses_frame(1, u3_inv)
        if mb.dot(q0, q0) != Q(1):
            raise ValueError(f"3D quaternion norm failed at {idx}")
        if q0 != q1 or rot0 != rot1:
            raise ValueError(f"3D chart-switch identity failed at {idx}")
    lines.append(f"BIRUNI_3D COUNT {len(b3_list)} CHART_SWITCH_OK {len(b3_list)}")

    # 7. Optics two-mirror cavity symmetry-breaking check
    osb = cert.get("optics_symmetry_break")
    if not isinstance(osb, dict):
        raise ValueError("optics_symmetry_break must be an object")
    u_north = mb.pair_to_q(osb.get("u_north"))
    u_south = mb.pair_to_q(osb.get("u_south"))
    if u_north <= 0 or u_north * u_south != Q(1):
        raise ValueError("optics_symmetry_break u_north * u_south != 1")
    t_opt, h_opt = Q(125, 2197) - Q(1, 10**6), Q(1314, 2197)
    r_north = u_north * u_north
    x_north = (2 * u_north) / (1 + r_north)
    inc_n = mb.optics_spherical_incidence(x_north, Q(0), u_north, Q(0), t_opt, h_opt)
    inc_s = mb.optics_spherical_incidence(x_north, Q(0), u_south, Q(0), t_opt, h_opt)
    res_n = mb.optics_focused_residual(x_north, Q(0), u_north, Q(0), t_opt, h_opt)
    res_s = mb.optics_focused_residual(x_north, Q(0), u_south, Q(0), t_opt, h_opt)
    claimed_inc_n = _vec_from_json(osb.get("inc_north"), 2)
    claimed_inc_s = _vec_from_json(osb.get("inc_south"), 2)
    claimed_res_n2 = mb.pair_to_q(osb.get("res_north_2"))
    claimed_res_s2 = mb.pair_to_q(osb.get("res_south_2"))
    if list(inc_n) != claimed_inc_n or list(inc_s) != claimed_inc_s:
        raise ValueError("optics incidence mismatch")
    if res_n[2] != claimed_res_n2 or res_s[2] != claimed_res_s2:
        raise ValueError("optics focused residual mismatch")
    breaks = all(v > 0 for v in inc_n) and any(v <= 0 for v in inc_s) and res_n[2] != res_s[2]
    if osb.get("cavity_breaks_flip") is not True or not breaks:
        raise ValueError("optics cavity symmetry-breaking check failed")
    lines.append("OPTICS_CAVITY_BREAK 1")

    payload = ("\n".join(lines) + "\n").encode("ascii")
    digest = hashlib.sha256(payload).hexdigest()
    lines.append(f"VERIFICATION_SHA256 {digest}")
    return lines


def _reject_float(token: str) -> Any:
    raise ValueError(f"floating-point JSON literal rejected in exact certificate: {token}")


def main(argv: list[str]) -> int:
    if len(argv) == 3 and argv[1] == "--write":
        out_path = Path(argv[2])
        cert = build_certificate_dict()
        # Verify before writing
        lines = verify_certificate_dict(cert)
        out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        sys.stdout.write("\n".join(lines) + "\n")
        return 0
    if len(argv) == 2 and not argv[1].startswith("-"):
        in_path = Path(argv[1])
        cert = json.loads(
            in_path.read_text(encoding="utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
        lines = verify_certificate_dict(cert)
        sys.stdout.write("\n".join(lines) + "\n")
        return 0
    sys.stderr.write("usage: verify_biruni_morse.py [--write] <certificate.json>\n")
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
