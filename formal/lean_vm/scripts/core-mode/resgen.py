"""Shared by the core route's whole-program checks (`anylink.py`, `carry.py`, `termcall.py`, `monocall.py`, `down.py`):
where they write (`Guest/CoreMode/Gen`), the number of core functions and the ranges the facts carried to callees take."""
import os, sys
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import coredata  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest'))
OUT = os.path.join(ROOT, 'CoreMode', 'Gen')


def coreCount():
    return coredata.name_strings(os.path.join(ROOT, 'Data'))[1]

# the facts carried to callees, every family's check in one walk (`down.py`, `Gen/Down{k}.lean`), by ranges of
# functions sized by their statements (`main_loop2` alone, in windows): the kernel's memory grows over a range. Each
# range runs from its first function, by stable name, to the next range's
DOWN_RANGES = ['main', 'main_loop2', 'main_loop3', 'block_selector__L9', 'open_stacked__L5', 'open_stacked__L7',
               'open_stacked__L9', 'level_residual__L6_L4_L2', 'level_queries__L32_L0_L4_L16_L16_L4_L0_L0_L0_L0',
               'level_positions__L15_L3_loop0']
# a range of one function walked in windows (`down.py`, `Res.downWins`): its function, the number of windows
DOWN_WINDOWS = {'main_loop2': 2}


def down_ranges():
    """`DOWN_RANGES`, each `(first, count)` by function index."""
    n = coreCount()
    at = {k: j for j, k in enumerate(coredata.keys(os.path.join(ROOT, 'Data')))}
    missing = [k for k in DOWN_RANGES if k not in at]
    assert not missing, 'DOWN_RANGES: no such function %s' % missing
    firsts = [at[k] for k in DOWN_RANGES] + [n]
    out = [(a, b - a) for a, b in zip(firsts, firsts[1:])]
    assert firsts[0] == 0 and all(m > 0 for _, m in out), out
    return out


def down_windows():
    """`DOWN_WINDOWS` by function index."""
    keys = coredata.keys(os.path.join(ROOT, 'Data'))
    return {keys.index(k): w for k, w in DOWN_WINDOWS.items()}


def down_mods():
    """The module of the families' range theorems over `DOWN_RANGES`."""
    return ['LeanVM.Guest.CoreMode.Gen.DownOk']
