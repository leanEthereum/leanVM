# `capture.py` with track F's drafted contracts of wave F3 (`contracts/field_f3b.py`) added: same options,
# `--contracts` among stack_point, stack_claims_drop, extend_claims; mutations `f3b-sp-sel`, `f3b-sp-P`,
# `f3b-sp-noapart`, `drops-own-short`, `f3b-ext-cap`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f3b

capture.CONTRACTS.update(field_f3b.ALL)

if __name__ == '__main__':
    capture.main()
