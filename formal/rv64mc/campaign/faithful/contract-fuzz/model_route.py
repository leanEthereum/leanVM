# The Model route for references that are not Python ports (`waves.md` 2.1, `RunModel.lean`'s route): the captured
# arguments, as lines of Nats, go to one Lean program per batch that evaluates a Model function on each line
# (`lake env lean --run FILE DATA` from `formal/rv64mc`, in a `lean-slot.sh` slot, with a timeout); its output lines
# are compared with what the image returned. Standard library only.
import os, subprocess


def run_batch(root, workdir, name, imports, src, items, timeout=1800):
    """Evaluate `f` (`src` defines `f : List Nat → String` over `imports`) on every argument tuple of `items`
    (a list of `(args, want)`). Returns `(checked, failures, error)`, `failures` a list of `(args, want, got)`."""
    os.makedirs(workdir, exist_ok=True)
    name = '%s_%d' % (name, os.getpid())  # concurrent runs may share the work directory
    lean = os.path.join(workdir, name + '.lean')
    data = os.path.join(workdir, name + '.data')
    with open(lean, 'w') as fh:
        fh.write(''.join('import %s\n' % m for m in imports))
        fh.write(src + '\n\n')
        fh.write('def main (args : List String) : IO Unit := do\n'
                 '  for l in (← IO.FS.lines (args.headD "")) do\n'
                 '    IO.println (f ((l.splitOn " ").map String.toNat!))\n')
    with open(data, 'w') as fh:
        for args, _ in items:
            fh.write(' '.join(str(a) for a in args) + '\n')
    env = dict(os.environ)
    env.setdefault('LEAN_SLOT_DIR', '/tmp/rv64mc-lean-slots')
    env.setdefault('LEAN_SLOT_MIN_FREE', '60')
    env.setdefault('LEAN_SLOTS', '6')
    if subprocess.run(['systemd-run', '--user', '--scope', '-q', 'true'], capture_output=True).returncode != 0:
        env['LEAN_SLOT_NOSCOPE'] = '1'  # no user systemd: run without the memory cap
    cmd = [os.path.join(root, 'campaign/scripts/lean-slot.sh'), '--timeout', str(timeout),
           'lake', 'env', 'lean', '--run', lean, data]
    p = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=timeout + 600)
    if p.returncode != 0:
        return 0, [], 'lean exit %d: %s' % (p.returncode, (p.stderr or p.stdout)[-2000:])
    got = p.stdout.splitlines()
    if len(got) != len(items):
        return 0, [], 'lean printed %d lines for %d items' % (len(got), len(items))
    fails = [(a, w, g) for (a, w), g in zip(items, got) if w != g]
    return len(items), fails, None
