# `capture.py` with track F's drafted contracts of wave F3 (`contracts/field_f3b.py`) added: same options,
# `--contracts` among stack_point, stack_claims_drop; mutations `f3b-sp-sel`, `f3b-sp-P`, `drops-own-short`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f3b

capture.CONTRACTS.update(field_f3b.ALL)

if __name__ == '__main__':
    capture.main()
