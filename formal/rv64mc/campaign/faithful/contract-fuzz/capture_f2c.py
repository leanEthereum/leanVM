# `capture.py` with wave F2's `ScalerNewC` (`contracts/field_f2c.py`) added: same options, `--contracts scaler_new`;
# mutations `f2c-table`, `f2c-P`, `f2c-own`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import field_f2c

capture.CONTRACTS.update(field_f2c.ALL)

if __name__ == '__main__':
    capture.main()
