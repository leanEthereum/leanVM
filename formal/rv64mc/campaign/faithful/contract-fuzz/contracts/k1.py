# Wave K1's contracts (track K, `ProofF/Keccak/`): each `contracts/k1_<fn>.py` defines `CONTRACTS`, a dict from a
# `capture.py --contracts` key to a list of `Contract`s; this module gathers them. Standard library only.
import os, importlib

CONTRACTS = {}
for f in sorted(os.listdir(os.path.dirname(os.path.abspath(__file__)))):
    if f.startswith('k1_') and f.endswith('.py'):
        CONTRACTS.update(importlib.import_module('contracts.' + f[:-3]).CONTRACTS)
