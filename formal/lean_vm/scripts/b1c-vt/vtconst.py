# Library: the guest's constants (`Data/Consts.lean`: `const(name)`, `arr(name)`), `verify_tables`' parameters by name
# (`P`, from `Data/Source.lean`), the table count `NT`, and, from its body (vt_ir.txt or $VT_IR), the values of
# `kappa_base` (`KB[i]`: `kb[0] = 1`, then `dims_g`'s words).
import ast, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', '..', 'LeanVM', 'Guest', 'Data')
_CONSTS = open(os.path.join(DATA, 'Consts.lean')).read()


def const(name):
    return int(re.search(rf'^def const_{name} : Nat := (\d+)$', _CONSTS, re.M).group(1))


def arr(name):
    m = re.search(rf'def arr_{name} : List \(Nat × Nat\) :=\n\s*data% (\[.*?\])\n', _CONSTS, re.S)
    return [x[0] for x in ast.literal_eval(m.group(1))]


def _params():
    src = open(os.path.join(DATA, 'Source.lean')).read()
    m = re.search(r'def fn_verify_tables : Func :=\n  data% ⟨"verify_tables", \[(.*?)\], ', src)
    return {n: i for i, n in enumerate(re.findall(r'⟨"(\w+)", ', m.group(1)))}


P = _params()
NT = const('N_TABLES')


def _kb():
    irf = os.environ.get('VT_IR', os.path.join(HERE, 'vt_ir.txt'))
    ir = {}
    for line in open(irf).read().splitlines():
        k, _, s = line.partition(': ')
        if k != 'params':
            ir[int(k)] = s.strip().removesuffix(' ::')
    m = re.match(r'\.atom \(\.const \(\.n (\d+)\) \(word 1 0\)\)$', ir[0])
    kb = [int(m.group(1))]
    for t in range(NT + 1):
        m = re.match(r'\.atom \(\.load \(\.n (\d+)\) \(\.n %d\) %d\)$' % (P['dims_g'], t), ir[1 + t])
        kb.append(int(m.group(1)))
    return kb


KB = _kb()
