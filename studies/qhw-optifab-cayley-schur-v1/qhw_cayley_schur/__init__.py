"""Clean-room exact Q[i] Cayley-Schur scattering certifier, Foster residue sum-rule
verifier, 0-pi qubit fabrication-tolerance certifier, and Caves-Friis-SQL readout
noise analyzer for EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1.

Strict zero-copy clean-room implementation of canonical circuit-QED / microwave
network theorems (Schur 1917, Foster 1924, Friis 1944, Kurokawa 1965, Caves 1982,
Brooks-Kitaev-Preskill 2013, Braginsky-Khalili SQL), extending aska-physical/optifab
exact-Q Thomson-Schur verification to complex AC/RF quantum hardware networks.
"""

from .exact_qi_certifier import (
    Qi,
    cayley_from_admittance_qi,
    cayley_from_impedance_qi,
    caves_added_noise_q,
    caves_variance_ratio_q,
    certify_foster_two_node_qi,
    certify_zero_pi_fabrication_q,
    friis_cascade_q,
    generate_certificate,
    schur_eliminate_admittance_qi,
    sql_excess_ratio_q,
)

__all__ = [
    "Qi",
    "cayley_from_admittance_qi",
    "cayley_from_impedance_qi",
    "caves_added_noise_q",
    "caves_variance_ratio_q",
    "certify_foster_two_node_qi",
    "certify_zero_pi_fabrication_q",
    "friis_cascade_q",
    "generate_certificate",
    "schur_eliminate_admittance_qi",
    "sql_excess_ratio_q",
]
