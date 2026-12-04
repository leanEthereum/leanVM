#!/usr/bin/env python3
"""Write every module `scripts/b1c-vt` generates from `verify_tables`' core IR and the guest's
constants: `Guest/Functions/Tables/VerifyTables/*` (the templates `FormsT*`, `SortT`, `SharedT`, the totals,
the selectors, the forms' data) and their completeness twins in `Tables/VerifyTablesComplete/`. Run from `apps/aggregation`
after `guest-core` (`regen-guest.sh`, step `vt`):

    python3 -I scripts/b1c-vt/all.py [--check]

The generators run in a scratch mirror of `Tables/` (the body dumped by `dump.py` there, nothing
left in this directory), in dependency order; `--check` writes nothing and fails naming each stale
module. A module written whole gets a "do not edit" line in its header and is marked generated (`genfiles.mark`); three modules are partly
written (the data definitions of `VerifyTables/FormsData`, `VerifyTables/FormsPad` and `VerifyTables/EvalsT`).
The generators read the body at fixed statement positions, so a change to `verify_tables` itself
is a change to them.
"""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TABLES = Path('Guest/Functions/Tables')
sys.path.insert(0, str(HERE.parent))
import genfiles  # noqa: E402
NOTE = '  Do not edit: `scripts/b1c-vt/all.py` writes it (`regen-guest.sh`, step `vt`).\n'

# (generator and its arguments, the modules it writes whole, the module its stdout is)
JOBS = [
    (['gendiff.py'], ['VerifyTables/FormsDiff'], None),
    (['genbterms.py'], [], None),
    (['genevals.py'], [], None),
    (['genfdata.py'], ['VerifyTablesComplete/FDataD'], None),
    (['gensel.py'], ['VerifyTables/SelBlocks'], None),
    (['genshared.py'], ['VerifyTables/SharedT'], None),
    (['gensort.py'], ['VerifyTables/SortT'], None),
    (['gentotal.py'], ['VerifyTables/PushPad', 'VerifyTables/PushFw', 'VerifyTables/PullTotal', 'VerifyTables/CountTotal'], None),
    (['genpull.py'], ['VerifyTables/PullSels'], None),
] + [(['mk.py', str(t)], [f'VerifyTables/FormsT{t}'], None) for t in range(5)] + [
    (['-c', 'import mk; mk.gen_t5()'], ['VerifyTables/FormsT5a', 'VerifyTables/FormsT5b', 'VerifyTables/FormsT5'], None),
    (['genair.py'], ['VerifyTables/Air'], None),
    (['gencsort.py'], ['VerifyTablesComplete/SGrpT'], None),
    (['gentwins.py'], [f'VerifyTablesComplete/F{b}' for b in
                       ['Forms0', 'Forms1', 'Forms2', 'Forms3', 'Forms4', 'Forms5', 'Forms5a', 'Forms5b', 'Air']], None),
    (['genbtwin.py'], [], 'VerifyTablesComplete/BTwin'),
    (['genaux.py'], [], 'VerifyTablesComplete/RcReads'),
    (['genbglue.py'], [], 'VerifyTablesComplete/BGlueGen'),
    (['genstores.py'], [], 'VerifyTablesComplete/Stores'),
]
PARTLY = ['VerifyTables/FormsData', 'VerifyTables/FormsPad', 'VerifyTables/EvalsT']


def noted(text):
    """The module with the "do not edit" line closing its header."""
    if NOTE in text:
        return text
    i = text.index('-/\n')
    return text[:i] + '\n' + NOTE + text[i:]


def main(check):
    whole = [m for _, ms, out in JOBS for m in ms + ([out] if out else [])]
    with tempfile.TemporaryDirectory() as tmp:
        mirror = Path(tmp)
        gen = mirror / 'scripts' / 'b1c-vt'
        shutil.copytree(HERE, gen, ignore=shutil.ignore_patterns('vt_ir.txt', '__pycache__'))
        shutil.copytree(ROOT / TABLES, mirror / TABLES)
        (mirror / 'Guest/Data').symlink_to(ROOT / 'Guest/Data')
        (mirror / 'Guest/Pack').symlink_to(ROOT / 'Guest/Pack')
        shutil.copy(HERE.parent / 'coredata.py', mirror / 'scripts' / 'coredata.py')
        def run(args, out=None):
            r = subprocess.run([sys.executable, '-I', *args], cwd=gen, capture_output=True, text=True)
            if r.returncode:
                sys.exit(f'b1c-vt: {" ".join(args)} failed:\n{r.stderr}')
            if out:
                (mirror / TABLES / f'{out}.lean').write_text(r.stdout)
        run(['dump.py', '../../Guest/Data', 'vt_ir.txt'])
        for args, _, out in JOBS:
            # `-c` runs with this directory on the path, as a run of the script itself would
            run(['-c', f'import sys; sys.path.insert(0, "."); {args[1]}'] if args[0] == '-c' else args, out)
        for m in whole:
            p = mirror / TABLES / f'{m}.lean'
            p.write_text(genfiles.mark(noted(p.read_text())))
        stale = []
        for m in whole + PARTLY:
            new = (mirror / TABLES / f'{m}.lean').read_text()
            dst = ROOT / TABLES / f'{m}.lean'
            if not dst.exists() or dst.read_text() != new:
                stale.append(m)
                if not check:
                    dst.write_text(new)
        for m in stale:
            print(f'{"stale" if check else "w"} {TABLES / m}.lean')
        print(f'b1c-vt: {len(whole) + len(PARTLY)} modules, {len(stale)} {"stale" if check else "written"}')
        return 1 if check and stale else 0


if __name__ == '__main__':
    args = sys.argv[1:]
    if args not in ([], ['--check']):
        sys.exit('usage: python3 -I scripts/b1c-vt/all.py [--check]')
    sys.exit(main(args == ['--check']))
