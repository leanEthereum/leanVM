"""A heap certificate's residuals as `CoreMode.resOk_of_THK` checks them: the disjunct of `CoreMode.resFamG` each takes
(`hint`, `CoreMode.resFamHint`), the constants its tries store (`rc_bits`, `CoreMode.constTS`), and the hints as a Lean
list (`hints_text`). `k` is a function's stable name, a residual a tuple of `infer.py`'s (`('lt', ('val', x), ('num',
n))`, ...)."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import callc  # noqa: E402
import callcres  # noqa: E402
import fnrules  # noqa: E402


def body(k):
    return I.CORE[k][1]


def cheap(k, r):
    """A residual `e(x) < n` that `CoreMode.cheapT` decides by lookups: `x` range checked below `N ≤ n` (`Res.rcBound`)
    or a top-level selector of at most `n` arms (`Res.topSels`)."""
    if not (r[0] == 'lt' and r[1][0] == 'val' and r[2][0] == 'num'):
        return False
    x, n = r[1][1], r[2][1]
    if not (n < 2 ** 62 and x + 1 < 2 ** 20):
        return False
    N = callcres.rc_bound_top(body(k), x)
    return (N is not None and N <= n) or any(y == x and a <= n for y, a in callc.top_sels(body(k)))


def rc_bits(k, res):
    """The bounds' values of the first range checks of the values the cheap residuals among `res` bound, as a bitset:
    the constants `CoreMode.constTS` stores."""
    first = {}
    for a in callcres.top_atoms(body(k)):
        if a[0] == 'rangeCheck' and a[1] not in first:
            first[a[1]] = a[5]
    return sum(1 << b for b in {first.get(r[1][1]) for r in res if cheap(k, r)} if isinstance(b, int))


def expq_b(k, x):
    """`CoreMode.expQB`: the mirror's `expq_bound` without a function's own bounds (`exp_bound`, its own family's), None
    where one answers first."""
    b = callcres.expq0(k, x)
    if b is None and fnrules.first('exp_bound', k, x) is not None:
        return None
    return b if b is not None else callcres.expq_bound(k, x)


def res_q(k, r):
    """`CoreMode.resQ`: an exponent fact's bound (`expQB`) or a dimension fact (`dimLt`), under branch conditions."""
    if r[0] == 'under':
        return res_q(k, r[2])
    if r[0] != 'lt':
        return False
    a, b = r[1], r[2]

    def one(i):
        return i[0] == 'mono' and len(i[1][0]) == 1 and i[1][0][0][1] == 1
    if a[0] == 'val' and b[0] == 'num':
        B = expq_b(k, a[1])
        return b[1] < callcres.CAPE and B is not None and B <= b[1]
    if one(a) and b[0] == 'num':
        B = expq_b(k, a[1][0][0][0])
        return b[1] < callcres.CAPE and B is not None and B + a[1][1] <= b[1]
    if a[0] == 'num' and one(b):
        B = expq_b(k, b[1][0][0][0])
        return a[1] < b[1][1] and B is not None and B + b[1][1] < callcres.CAPE
    if a[0] == 'val' and one(b):
        return callcres.dim_ok(k, a[1], 0, b[1][0][0][0], b[1][1])
    if one(a) and one(b):
        return callcres.dim_ok(k, a[1][0][0][0], a[1][1], b[1][0][0][0], b[1][1])
    return False


def hint(k, r):
    """The disjunct of `resFamG` the mirrors find to hold of the residual `r` (`CoreMode.resFamHint`): `1` `resFam`
    over the indexed atoms (`CoreMode.resFamX`), `2` `resQ`, `3` `rcPts`, `4` `rcTab`, `5` the function's own family,
    `6` a ghost family; `0`, `resFamG`'s order, for one `cheapT` takes or none the mirrors see."""
    if cheap(k, r):
        return 0
    if all(v < I.GB for v in callcres.vals(r)):
        if res_q(k, r):
            return 2
        fam = callcres.res_fam(k, r)
        # the mirror's `resFam` takes a function's own exponent bounds (`exp_bound`), which are its own family's
        if fam and not any(fnrules.first('exp_bound', k, v) is not None for v in callcres.vals(r)):
            return 1
        if callcres.rc_pts(k, r):
            return 3
        if callcres.rc_tab(k, r):
            return 4
        if fnrules.some('fam', k, r):
            return 5
        if fam:
            return 1
    return 6 if (r[0] == 'sub' and callcres.st_sub(k, r[1]) == r) or fnrules.some('ghost', k, r) else 0


def hints_text(hs):
    """A list of hints (`0` past its last nonzero one) as a Lean list, or as its runs (`CoreMode.hintRuns`) when that is
    shorter."""
    hs = list(hs)
    while hs and not hs[-1]:
        hs.pop()
    runs = []
    for h in hs:
        if runs and runs[-1][0] == h:
            runs[-1][1] += 1
        else:
            runs.append([h, 1])
    flat = f'[{", ".join(map(str, hs))}]'
    rl = f'(CoreMode.hintRuns [{", ".join(f"({h}, {n})" for h, n in runs)}])'
    return rl if len(rl) < len(flat) else flat
