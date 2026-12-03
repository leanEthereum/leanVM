# `capture.py` with wave F1's contracts (`contracts/field_f1.py`) added: same options, `--contracts` among
# clmul, epow, poly_eval, dot, eq_eval, index_mle, and wave F2's kinv, esum_chain (`contracts/field_f2.py`), and
# capture's own; mutations `f1-reduce`, `f2-kinv`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f1, field_f2

capture.CONTRACTS.update(field_f1.ALL)
capture.CONTRACTS.update(field_f2.ALL)

if __name__ == '__main__':
    capture.main()
