# Track K's contracts and cut predicates (`ProofF/Keccak/`): each `contracts/k1_<fn>.py` or `contracts/k2_<fn>.py`
# defines `CONTRACTS`, a dict from a `capture.py --contracts` key to a list of `Contract`s, and may define `CUTS`, a
# dict from a `capture.py --cut` name to `(module, pc, pred)` as `capture.py`'s `CUTS`; this module gathers them.
# Standard library only.
import os, importlib

CONTRACTS, CUTS = {}, {}
for f in sorted(os.listdir(os.path.dirname(os.path.abspath(__file__)))):
    if (f.startswith('k1_') or f.startswith('k2_')) and f.endswith('.py'):
        mod = importlib.import_module('contracts.' + f[:-3])
        CONTRACTS.update(getattr(mod, 'CONTRACTS', {}))
        CUTS.update(getattr(mod, 'CUTS', {}))
