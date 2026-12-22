"""The sizes the guest's generators cut their checks at, in one place.

The windows below keep a module of the long functions' checks under the gate's memory cap (`formal/AGENTS.md`).
"""

# the heap certificates' windows (`core-mode/heapwin.py`): a check estimated above `HEAP_BUDGET` thousand heartbeats is
# windowed, each window estimated at most `HEAP_WIN` and at most `HEAP_ATOMS` atoms (the kernel's memory grows with the
# atoms a window's pass and ghost check go through); a window's statements' share of its estimate at most
# `HEAP_WIN - HEAP_FIXW` (the rest reads the context's tries); characters of a context literal's definitions
# (`HEAP_CXPART`), of the certificate's lists one module's equations read (`HEAP_CXDEC`), of state literals
# (`HEAP_SPART`) in one module; top-level statements in one window at most `HEAP_STMTS` (the kernel's recursion
# goes through a window's statement list)
HEAP_BUDGET, HEAP_WIN, HEAP_ATOMS, HEAP_FIXW = 90000, 100000, 15000, 40000
HEAP_STMTS = 2000
HEAP_CXPART, HEAP_CXDEC, HEAP_SPART = 250000, 150000, 250000
# the loop helpers' range checks (`core-mode/loopcheck.py`): thousand heartbeats per range at most
RANGE_BUDGET = 800000
