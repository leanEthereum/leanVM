"""The frame walk's inputs, read from the generated data (`compiled.py`): each function's code, hints, executor facts
(`Check.Cert.facts` in its `Bundle`), callee frame signatures (the frame layout's) and table targets."""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import compiled as C  # noqa: E402

ROOT = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest'))


def sym(s):
    m = re.fullmatch(r'\(\.(gp|fpg) (\d+)\)', s.strip())
    if m: return (m.group(1), int(m.group(2)))
    assert s.strip() == '.zero', s
    return ('z',)


def facts():
    """`Check.Cert.facts` of each function: env, fpOne, arms, scaled."""
    out = {}
    for nsn, (_, blk) in C.BD.bundle_blocks().items():
        name = C.BD.code_of(blk)[0]
        fm = re.search(r'facts := \{ env := \[(.*?)\], fpOne := (\w+), arms := \[(.*?)\],(?: armsT := \w+,)? '
                       r'scaled := \[(.*?)\] \}', blk)
        env = {int(o): sym(v) for o, v in re.findall(r'\((\d+), (\([^()]*\)|\.zero)\)', fm.group(1))}
        arms = {int(o): [int(x) for x in ts.split(',') if x.strip()]
                for o, ts in re.findall(r'\((\d+), \[([^\]]*)\]\)', fm.group(3))}
        out[name] = dict(env=env, fpOne=fm.group(2) == 'true', arms=arms,
                         scaled=[int(x) for x in fm.group(4).split(',') if x.strip()])
    return out


def own_ptrs(ops):
    """The cells a function writes its own frame pointer to: `DEREF .fp` through a cell, then that cell's target read
    back into the frame."""
    return [b[1][2] for a, b in zip(ops, ops[1:])
            if a[0] == b[0] == 'deref' and a[1][3] == '.fp' and b[1][3] == '.cell' and a[1][:2] == b[1][:2] == (a[1][0], 0)]


def load():
    """The walks' inputs. Every function is on the core route, whose pairing gives its oracle and whose own walk its
    residual divisors (`frame_gen.py`). A walk also tracks the products of the frame pointer's own copies
    (`own_ptrs`), the pointers to the frame's own cells."""
    D = dict(C.code(), facts=facts())
    for f in D['fns'].values():
        fx = D['facts'][f['name']]
        fx['scaled'] = sorted(set(fx['scaled']) | set(own_ptrs(f['ops'])))
    return D
