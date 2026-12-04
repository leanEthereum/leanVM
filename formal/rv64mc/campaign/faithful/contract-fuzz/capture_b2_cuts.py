# `capture.py` with wave B2's `verify_bus_balance` added (`contracts/bus_b2_cuts.py`): same options; `--contracts vbb`
# checks the contract `VerifyBusBalanceC` with its exact stop, `--cut NAME` (or `--cut vbb-all`) the cut predicates
# of `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/Cut.lean`; mutations in `contracts/bus_b2_cuts.py`'s header.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import bus_b2, bus_b2_cuts

capture.CONTRACTS.update(bus_b2.ALL)
capture.CONTRACTS.update(bus_b2_cuts.ALL)
capture.CUTS.update(bus_b2_cuts.CUTS)
bus_b2_cuts.install(capture)

if __name__ == '__main__':
    if '--cut' in sys.argv and sys.argv[sys.argv.index('--cut') + 1] == 'vbb-all':
        k = sys.argv.index('--cut')
        sys.argv[k:k + 2] = [w for n in sorted(bus_b2_cuts.CUTS) for w in ('--cut', n)]
    sys.exit(capture.main())
