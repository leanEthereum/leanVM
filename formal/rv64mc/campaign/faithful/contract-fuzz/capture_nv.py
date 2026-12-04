# `capture.py` with `novel_eval`'s cut predicates (`contracts/novel_eval_cuts.py`, wave W2) added: same options,
# `--contracts whir2` and `--cut nv-n0 --cut nv-n1 ...` (one `--cut` per name; `nv-n0` first, it records the call's
# entry); mutations in `novel_eval_cuts.py`'s header. The bound-carrying mode charges `do_reserve_and_handle` its new
# buffer (`DoReserveSpecT`), the stand-in `nv_charges` adds.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capture
from contracts import novel_eval_cuts
from contracts.common import CHARGES, _align

DO_RESERVE = 'Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal'


def nv_charges():
    """`DoReserveSpecT`'s charge: `alignSize (a3 * max (max (2 cap) (a1 + a2)) 4)`, `cap` the header's first word."""
    CHARGES[DO_RESERVE] = lambda regs, peek: _align(regs[13] * max(2 * peek(regs[10]), regs[11] + regs[12], 4))


capture.CUTS.update(novel_eval_cuts.CUTS)
nv_charges()

if '--bound-cuts' in sys.argv:
    # `--bound-cuts`: the cuts' bound-carrying twin (`common.bound_cut`, as `fuzz_nv.py --bound`) in every run; capture's
    # own `--bound` is wave B2's hook. Each run prints its count of checked cut-to-cut segments.
    import collections
    sys.argv.remove('--bound-cuts')
    _init, _run_one, _last = capture.Cap.__init__, capture.run_one, []

    def _init_b(self, *a, **k):
        _init(self, *a, **k)
        self.bound_on()
        self.bound_n = collections.Counter()
        _last[:] = [self]

    def _run_one_b(args):
        res = _run_one(args)
        print('bound-carrying %s: %d cut-to-cut segments checked' % (args[0], sum(_last[0].bound_n.values())),
              flush=True)
        return res

    capture.Cap.__init__, capture.run_one = _init_b, _run_one_b

if __name__ == '__main__':
    sys.exit(capture.main())
