"""Writes `Guest/CoreMode/Gen/MonoWalkOk.lean`: the callers' check of `child_claim_list_mono` and its callees over
the whole program (`Res.monoCallers`, from the ranges `down.py` checks, `Gen/Down{k}.lean`) and the gap walk's
other checks at each entry size (`EndExec.MonoOk W`, `mono_ok`), which the core route's `ml` family reads. `--check`
writes nothing and fails when a file differs.
Usage: python3 -I scripts/core-mode/monocall.py [--check]"""
import sys, os

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import resgen
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402

OUT = resgen.OUT


header = genfiles.header('core-mode/monocall.py')


def render():
    files = {}
    ranges = resgen.down_ranges()
    mod = 'LeanVM.Guest.CoreMode.Gen.MonoWalkOk'
    t = [header(mod, 'The gap walk\'s checks.')]
    t.append(''.join('public import %s\n' % m for m in resgen.down_mods()))
    t.append('public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMR\n\n'
             'namespace LeanVM.Guest.EndExec\n\nopen LeanVM.Core LeanVM.Guest LeanVM.Guest.Res LeanVM.Core.Memory LeanVM.Guest.Memory\n\n'
             'public section\n\n')
    app = 'monoCallers_0'
    for a, m in ranges[1:]: app = '(%s.append monoCallers_%d)' % (app, a)
    t.append('/-- **The callers\' check of `monoCallers`, every function.** -/\n'
             'theorem monoCallers_all : RangeOk (fun _ fn => callersG monoCallers fn) 0 coreProgram.length := by\n'
             '  have h := %s\n  rw [coreProgram_length]\n  exact h\n\n' % app)
    # the entry sizes compiled, as `B1.Digest.listFnsAll` lists them (`listFns{cells}`)
    import fnrules
    sizes = fnrules.rule('claim_list_chain').SIZES
    for cc in sizes:
        t.append('/-- **The gap walk\'s checks** at `%d` cells an entry. -/\n'
                 'theorem mono_ok%d : MonoOk B1.Digest.listFns%d where\n'
                 '  origin := by decide +kernel\n  loop0 := by decide +kernel\n'
                 '  loop1 := by decide +kernel\n  ml := by decide +kernel\n  digest := by decide +kernel\n'
                 '  callers := rangeOk_all monoCallers_all\n\n' % (cc, cc, cc))
    t.append('/-- **The gap walk\'s checks**, at every entry size. -/\n'
             'theorem mono_ok : ∀ W ∈ B1.Digest.listFnsAll, MonoOk W :=\n  B1.Digest.forall_listFnsAll %s\n\n'
             'end\n\nend LeanVM.Guest.EndExec\n' % ' '.join('mono_ok%d' % cc for cc in sizes))
    files[mod] = ''.join(t)
    return {os.path.join(OUT, m.split('.')[-1] + '.lean'): v for m, v in files.items()}


def main(argv):
    files = render()
    bad = genfiles.sync(files, (), '--check' in argv)
    genfiles.fail_if_stale(bad, '--check' in argv)
    print('MonoWalk: %d files, %s' % (len(files), 'unchanged' if not bad else ('stale' if '--check' in argv else 'written')))


if __name__ == '__main__':
    main(sys.argv[1:])
