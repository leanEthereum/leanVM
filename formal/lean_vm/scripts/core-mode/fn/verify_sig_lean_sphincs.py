"""`verify_sig_lean_sphincs`'s contract (`sigc.py`)."""
from sigseed import sig, cell, num, run

# `verify_sig_lean_sphincs(signer, byte_bits)`: reads the claim's `CLAIM_CELLS` cells at `signer` (and stores its first
# value's tail cell where it already is) and the byte table `byte_bits[g^v]`, `v < 256`; it returns nothing.
_claim = [cell(k, [(2, 1)]) for k in range(6)]
_bytes = [run(cell(0, [(3, 1)]), num(0), num(256), 1, 0)]
CONTRACTS = {'verify_sig_lean_sphincs': sig(range(4), None, [], pre=_claim, preR=_bytes, post=_claim, postR=_bytes)}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/B1/Sig/Sphincs*.lean',
    'LeanVM/Guest/B1/Sig/SpAddress.lean',
]
