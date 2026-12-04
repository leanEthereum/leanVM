# `capture.py` with `GluedWeight::evaluate`'s cut predicates (`contracts/gluedeval_cuts.py`, wave W2) added: same
# options, `--contracts whir2` and `--cut ge-g0 --cut ge-g2 ...` (one `--cut` per name; `ge-g0` first, it records the
# call's entry); mutations in `gluedeval_cuts.py`'s header.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import gluedeval_cuts

capture.CUTS.update(gluedeval_cuts.CUTS)

if __name__ == '__main__':
    sys.exit(capture.main())
