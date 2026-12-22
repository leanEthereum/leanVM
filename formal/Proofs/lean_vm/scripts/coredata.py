"""The core IR as `guest-core` writes it, read back for the scripts.

`LeanVM/Guest/Data/Core.lean` lists the functions in the compiler's order (`coreFunctions`, each
`Fn.«key».core`), and function `key`'s definitions sit, in its namespace `LeanVM.Guest.Fn.«key»`, in
its pack `LeanVM/Guest/Pack/P<k>/Core.lean` (`packs.pack_of`), or, for a long function, in its own
`LeanVM/Guest/Pack/<key>/Core*.lean` (`PackHash.packCount`, `guest-core`'s `ownSize`); an old snapshot may
hold them in `LeanVM/Guest/Fn/<key>/Core*.lean`.
`legacy_texts(data)` gives each function's text in the form the packed `Data/Core{k}.lean` held
before (function `j` as `core{j}`, its definitions in `namespace core{j}`), which the readers parse;
a data directory still in that form (an old snapshot) is read as it is.
The core IR names a function by its index (`FnId`): core function `j` (from `0`) has the index `j + 1`, its name the
`j`-th of `fn_names(data)`.
"""
import functools
import re
from pathlib import Path

# the guest's data, `guest-core`'s
GUEST_DATA = Path(__file__).resolve().parent.parent / 'LeanVM' / 'Guest' / 'Data'


@functools.cache
def const(name):
    """The guest's constant `name` (`Data/Consts.lean`'s `const_NAME`)."""
    m = re.search(rf'^def const_{name} : Nat := (\d+)$', (GUEST_DATA / 'Consts.lean').read_text(encoding='utf-8'), re.M)
    if m is None:
        raise SystemExit(f'the guest has no constant {name}')
    return int(m.group(1))


# the guest's source, `guest_fn`s in the DSL
GUEST_PROGRAM = Path(__file__).resolve().parent.parent / 'LeanVM' / 'Guest' / 'Program'
_SIG = re.compile(r'^guest_fn\s+(\w+)(?:\s+named\s+"([^"]+)")?((?:\s*\((?:[^()]|\([^()]*\))*\))*)\s*:', re.M)
_PARAMS = {}


def snake(s):
    """The core name of a Lean name (`Dsl.snakeName`): `verifyMerkleCap` is `verify_merkle_cap`."""
    return ''.join('_' + c.lower() if c.isupper() else c for c in s)


def params(f):
    """Guest function `f`'s one-cell parameters by snake-case name, each its cell: the position of its value among the
    core function's parameters (`f.paramCells`, which `guest_fn` writes and `param%` reads), up to the first cell that
    is not a numeral."""
    if not _PARAMS:
        for src in sorted(GUEST_PROGRAM.glob('*.lean')):
            for name, named, bs in _SIG.findall(src.read_text(encoding='utf-8')):
                cells, cell = {}, 0
                for b in re.findall(r'\(((?:[^()]|\([^()]*\))*)\)', bs):
                    xs, _, ty = b.partition(':')
                    ty = ty.strip()
                    for x in xs.split():
                        if ty == 'Nat':
                            continue
                        m = re.fullmatch(r'StackBuf\s+(\S+)', ty)
                        if cell is None:
                            break
                        if m:
                            cell = cell + int(m.group(1)) if m.group(1).isdigit() else None
                        else:
                            cells[snake(x)] = cell
                            cell += 1
                _PARAMS[named or snake(name)] = cells
    if f not in _PARAMS:
        raise SystemExit(f'the guest has no function {f}')
    return _PARAMS[f]


def keys(data):
    """The functions' stable names, in the compiler's order, from the glue `Core.lean` in `data`."""
    t = (Path(data) / 'Core.lean').read_text(encoding='utf-8')
    i = t.find('def coreFunctions')
    if i < 0:
        return None
    return re.findall(r'Fn\.«([^»]+)»\.core', t[i:t.index(' []', i)])


def plain(p):
    """A generated pack file's text, its data literals' `data% ` (`Guest/DataLit.lean`) dropped."""
    return p.read_text(encoding='utf-8').replace('data% ', '')


_PACKED = {}


def packed(data):
    """The packed functions' texts, by stable name: each one's namespace in its pack, and the pack's
    module."""
    top = Path(data).parent / 'Pack'
    if top not in _PACKED:
        out = {}
        for p in sorted(top.glob('P[0-9]*/Core.lean')):
            mod = f'LeanVM.Guest.Pack.{p.parent.name}.Core'
            for m in re.finditer(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»\n(.*?)^end LeanVM\.Guest\.Fn\.«\1»$',
                                 plain(p), re.M | re.S):
                out[m.group(1)] = (m.group(2), mod)
        _PACKED[top] = out
    return _PACKED[top]


def fn_module(data, key):
    """The module holding function `key`'s definition."""
    return packed(data)[key][1] if key in packed(data) else f'LeanVM.Guest.Pack.{key}.Core'


def fn_text(data, key):
    """Function `key`'s text: its namespace in its pack, or its own files, the continuations first."""
    if key in packed(data):
        return packed(data)[key][0]
    for top in ('Pack', 'Fn'):
        d = Path(data).parent / top / key
        files = sorted(d.glob('Core*.lean'), key=lambda p: (p.stem == 'Core', int(p.stem[4:] or 0)))
        if files:
            return ''.join(plain(p) for p in files)
    return ''


def legacy(text, j):
    """A function's text with its definitions named as function `j`'s."""
    text = re.sub(r'^namespace core$', f'namespace core{j}', text, flags=re.M)
    text = re.sub(r'^end core$', f'end core{j}', text, flags=re.M)
    text = re.sub(r'^noncomputable def core : Core\.Fn where$', f'noncomputable def core{j} : Core.Fn where', text,
                  flags=re.M)
    return re.sub(r'^  body := core\.body$', f'  body := core{j}.body', text, flags=re.M)


def legacy_texts(data):
    """Each function's text as the packed `Data/Core{k}.lean` held it, in the compiler's order (an old
    snapshot: its files' texts)."""
    ks = keys(data)
    if ks is None or not ks:
        return [p.read_text(encoding='utf-8') for p in sorted(Path(data).glob('Core[0-9]*.lean'))]
    return [legacy(fn_text(data, k), j) for j, k in enumerate(ks)]


def name_strings(data):
    """`NameStrings.lean` in `data`: each function's stable name with its compiler name, in order, and the number of
    core functions (`coreCount`)."""
    t = (Path(data) / 'NameStrings.lean').read_text(encoding='utf-8')
    pairs = re.findall(r'abbrev «([^»]+)» : String := "([^"]*)"', t)
    return pairs, int(re.search(r'abbrev coreCount : Nat := (\d+)', t).group(1))


def fn_names(data):
    """The core functions' compiler names, in order: function `FnId` `f` is the `f - 1`-th."""
    return [c for _, c in name_strings(data)[0]]
