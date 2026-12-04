# `capture.py` with track F's `multilinear_eval::<E>` cut predicates (`contracts/f5mle.py`, wave F5) added: same
# options, `--contracts mle_e-cuts` and `--cut mle-hd,mle-tl,...` (one `--cut` per name); mutations in `f5mle.py`'s
# header.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f3, f5mle

capture.CONTRACTS.update(field_f3.ALL)
capture.CONTRACTS.update(f5mle.CONTRACTS)
capture.CUTS.update(f5mle.CUTS)

if __name__ == '__main__':
    capture.main()
