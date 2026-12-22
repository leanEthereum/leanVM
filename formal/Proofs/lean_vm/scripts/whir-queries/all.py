"""Regenerate the WHIR queries' per-specialization Lean files from the guest's data.

    python3 -I scripts/whir-queries/all.py LEAN_VM

`gen.py` reads the core IR (through `scripts/coredata.py`); the others write
`B1/Bits/QueryWindowsBody0-1.lean` and `QueryWindowsData.lean` (`genqwdata`), `B1/Opening/QueriesBody0-3.lean` and
`QueriesFns.lean`'s cases (`genoq`), `B1/Opening/Level0Body0-3.lean` and `Level0Fns.lean`'s cases (`genl0`), `Guest/WalkOqAll.lean`, `WalkOqOk0-3.lean` (`genwalkoq`),
`Guest/WalkLqAll.lean`, `WalkLqOk0-3.lean`, `WalkOsAll.lean`, `WalkOsOk0-3.lean`, `WalkPcsAll.lean`, `WalkPcsOk.lean`
(`genwalklqos`), and the
specializations' lists in `QueryWindowsT.lean` and `QueriesLoops.lean` (`lists`).
Functions are named by their stable names (`Guest/CoreRef.lean`, `fn_idx%` for an index, `FnId`), read from
`Data/NameStrings.lean`.
"""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
for g in ['lists', 'genqwdata', 'genoq', 'genl0', 'genwalkoq', 'genwalklqos']:
    subprocess.run([sys.executable, '-I', os.path.join(here, g + '.py'), sys.argv[1]], check=True,
                   stdout=subprocess.DEVNULL)
