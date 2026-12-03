# `capture.py` with track F's contracts of waves F3 and F4 (`contracts/field_f3.py`) added: same options,
# `--contracts` among stack_offsets, powers, eq_above, eq_kernel, mle_e; mutations `f3-so-log`, `f3-pow-P`,
# `f3-eqa-sel`, `f3-eqk-P`, `f3-mle-ref`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f3

capture.CONTRACTS.update(field_f3.ALL)

if __name__ == '__main__':
    capture.main()
