# `capture.py` with wave B2's contracts (`contracts/bus_b2.py`) added: same options, `--contracts` among
# from_elem_form, from_elem_forms, bus_layout, framework, selectors, drop_claims, drop_bus_layout, drop_sides,
# evaluate, table_sumcheck (and capture's own); the mutations are listed in `contracts/bus_b2.py`'s header.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import bus_b2

capture.CONTRACTS.update(bus_b2.ALL)

if __name__ == '__main__':
    capture.main()
