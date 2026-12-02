# frontier_now.py STATUS: the functions whose callees are all available.
#
# Two ledgers. The legacy one (`notes/total-status.md`, call graph `campaign/cg.json`): a function is available when
# total, and the frontier is every function not total whose callees all are. The faithful one
# (`campaign/faithful/status.md`, call graph `campaign/faithful/cg.json`, `WFcommon.md` section 10): a callee is
# available for a proof once its contract is frozen (`frozen` or any later state), and for an image theorem with no
# callee hypothesis once it is `image` or `closed`; it prints, by track and wave, the functions not yet proved whose
# callees all have a frozen contract (ready to prove), and those proved but not `closed` whose callees are all
# `closed` (ready to close).
import json, sys, os
here = os.path.dirname(os.path.abspath(__file__))
status = sys.argv[1]
lines = open(status).read().splitlines()
if any(l.startswith('| function | track |') for l in lines):
    cg = json.load(open(os.path.join(here, '..', 'faithful', 'cg.json')))
    bymod = {f['mod']: f for f in cg}
    rows = {}
    for l in lines:
        c = [x.strip() for x in l.split('|')[1:-1]]
        if len(c) == 11 and c[0].startswith('`') and c[0] != '`function`':
            rows[c[0].strip('`')] = dict(track=c[1], wave=c[2], state=c[7].split()[0] if c[7] else 'todo')
    order = ['todo', 'frozen', 'fuzzed', 'parts', 'proved', 'image', 'closed']
    rank = lambda s: order.index(s) if s in order else 0
    def avail(m, at):
        r = rows.get(m)
        return r is not None and (r['track'] == 'P1' or rank(r['state']) >= rank(at))
    prove, close = [], []
    for m, r in rows.items():
        f = bymod.get(m, {'callees': ['Main'], 'n': 10, 'h': 17, 'loops': 0})  # `_start` is not in cg.json
        if rank(r['state']) < rank('proved') and r['track'] != 'P1':
            if all(avail(c, 'frozen') for c in f['callees']):
                prove.append((m, r, f))
        elif r['state'] != 'closed' and all(rows.get(c, {}).get('state') == 'closed' for c in f['callees']):
            close.append((m, r, f))
    for title, xs in (('ready to prove', prove), ('ready to close', close)):
        xs.sort(key=lambda x: ('TFWBKLEP'.index(x[1]['track'][0]), x[1]['wave'], x[2]['h'], x[0]))
        print('%s: %d functions, %d instructions' % (title, len(xs), sum(x[2]['n'] for x in xs)))
        for m, r, f in xs:
            print(f"  {r['track']:2} {r['wave']:>2} h{f['h']:<2} n={f['n']:4} be={f['loops']:2} {r['state']:7} {m}")
    sys.exit(0)
cg = json.load(open(os.path.join(here, '..', 'cg.json')))
bymod = {f['mod']: f for f in cg}
total = set()
for line in lines:
    c = line.split('|')
    if len(c) > 8 and c[2].strip().isdigit() and 'yes' in c[6]:
        total.add(int(c[2]))
# also stated (225) counts as available
part = {}
for line in lines:
    c = line.split('|')
    if len(c) > 8 and c[2].strip().isdigit(): part[int(c[2])] = c[5].strip()
rem = [f for f in cg if f['idx'] not in total]
def ready(f, extra=set()):
    return all(bymod[c]['idx'] in total | extra or bymod[c]['idx'] == 225 for c in f['callees'])
fr = [f for f in rem if ready(f)]
fr.sort(key=lambda f: (f['h'], f['idx']))
print('frontier now:', len(fr), sum(f['n'] for f in fr))
for f in fr: print(f"{f['idx']:5} h{f['h']} {part.get(f['idx'],'?')} n={f['n']:4} loops={f['loops']} {f['key'][:80]}")
