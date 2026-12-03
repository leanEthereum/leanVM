# Track T's contracts (`ProofF/Mem`, `Hash`, `Runtime`, `Transcript`): `CONTRACTS`, a dict from a `capture.py
# --contracts` key to a list of `Contract`s. A new T contract is registered here, never in `capture.py`.
from contracts import t1, t2, t2b, t2c, t3

CONTRACTS = {'memmove': [t1.MemmoveGH()], 'memcmp': [t1.MemcmpH()], 'keccakf': [t1.KeccakFC()],
             'aborts': [t1.AbortsH()],
             'duplex': [t2.DuplexC()], 'sample': [t2.SampleC()], 'nextscalar': [t2.NextScalarC()],
             'grind': [t2.GrindCheckC()], 'nextscalars': [t2.NextScalarsC()],
             'concatvec': [t2c.ConcatVecEC()], 'concatslice': [t2c.ConcatSliceEC()],
             'fromelemopt': [t2c.FromElemOptEC()],
             'merkle': [t2b.MerkleC()], 'sumcheck': [t2b.SumcheckC()],
             'box': [t3.BoxNewUninitC()], 'clone3': [t3.CloneEC()], 'fromelem': [t3.FromElemEC()],
             'frob': [t3.Frobenius8C()]}
