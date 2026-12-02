# `capture.py` with wave F2's `ScaledMulC` and `MultilinearEvalKC` (`contracts/field_f2b.py`) added: same options,
# `--contracts` among scaled_mul, mle_k and capture's own; mutations `f2b-scaled`, `f2b-mlek`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f2b

capture.CONTRACTS.update(field_f2b.ALL)

if __name__ == '__main__':
    capture.main()
