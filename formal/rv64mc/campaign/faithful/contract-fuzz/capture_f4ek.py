# `capture.py` with track F's `eq_kernel` cut predicates (`contracts/f4ek.py`, wave F4) added: same options,
# `--contracts eq_kernel-cuts` and `--cut ek-hd,ek-tl,...` (one `--cut` per name); mutations in `f4ek.py`'s header.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f3, f4ek

capture.CONTRACTS.update(field_f3.ALL)
capture.CONTRACTS.update(f4ek.CONTRACTS)
capture.CUTS.update(f4ek.CUTS)

if __name__ == '__main__':
    capture.main()
