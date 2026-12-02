# `capture.py` with wave F1's contracts (`contracts/field_f1.py`) added: same options, `--contracts` among
# clmul, epow, poly_eval, dot, eq_eval, index_mle (and capture's own), mutation `f1-reduce`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f1

capture.CONTRACTS.update(field_f1.ALL)

if __name__ == '__main__':
    capture.main()
