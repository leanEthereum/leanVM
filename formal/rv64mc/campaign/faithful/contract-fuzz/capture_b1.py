# `capture.py` with wave B1's contracts (`contracts/bus_b1.py`) added: same options, `--contracts` among claim,
# claims_from, try_map, shifted, constraints, form_eval (and capture's own); mutations `b1-claim-value`,
# `b1-shift-nobeta`, `b1-form-first`.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import bus_b1

capture.CONTRACTS.update(bus_b1.ALL)

if __name__ == '__main__':
    capture.main()
