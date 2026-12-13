import os, sys
# usage: python3 -I genpull.py  writes Tables/VerifyTables/PullSels.lean (the pull side's selectors are the push side's:
# on the window `VtP` and as `VtPullSelsH`) and Tables/VerifyTablesComplete/APull.lean (`VtPullSelsH` on the honest valuation).
# First run: python3 -I dump.py ../../Guest/Data/Core00.lean vt_ir.txt (from this directory).
import sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from genforms import *
import vtconst as VC
Dall=defs_window(0,WHI)
out=[]
pairs=[]  # per table: the pull and push selectors, the copies' positions
for t in range(NT):
    chP,_=chain(FV[str(t)][0],D); chQ,_=chain(D[FV[str(t)][1]][2][1],D)
    sp=[c[0] for c in chP]; sq=[c[0] for c in chQ]
    L=[f'theorem vtPullSels{t} {{rd : Reader}} {{σ : Val}} (h : VtP rd σ) :']
    L.append('    ['+', '.join(f'σ (.n {v})' for v in sq)+'] =')
    L.append('      ['+', '.join(f'σ (.n {v})' for v in sp)+'] := by')
    names=[]; ps=[]
    for a,b in zip(sq,sp):
        p,op,args=Dall[a]; assert op=='copy' and args[0]==b,(t,a,b,op,args)
        L.append(f'  have a{p} := h.atomAt {p} {RAW[p][len(".atom "):]} (by decide +kernel)')
        names.append(f'a{p}'); ps.append((p,a,b))
    L.append('  simp only [Atom.Holds] at '+' '.join(names))
    L.append('  rw ['+', '.join(names)+']')
    out.append('\n'.join(L))
    pairs.append((sq,sp,ps))

def wraps(head, toks, sep, tail='', width=118):
    """`head` and the tokens joined by `sep`, then `tail`, broken before `width` columns."""
    out, line = [], head
    for i, t in enumerate(toks):
        piece = t + (sep.rstrip() if i + 1 < len(toks) else tail)
        if len(line) + len(piece) + 1 > width:
            out.append(line.rstrip()); line = '    '
        line += piece + (' ' if i + 1 < len(toks) else '')
    out.append(line)
    return '\n'.join(out)

def side(head, vs, tail):
    return wraps(head, [f'σ (.n {v})' for v in vs], ', ', tail)

H=[f'/-- The pull blocks\' selectors are their push twins\' (`vtPullSels0 .. {NT - 1}`). -/',
   'def VtPullSelsH (σ : Val) : Prop :=']
H.append(' ∧\n'.join(side('  ([', sq, '] =') + '\n' + side('    [', sp, '])') for sq,sp,_ in pairs))
out.append('\n'.join(H))
PROTO = 'open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters\n'
# PullSels reads the guest's statements alone: no protocol namespace is in scope.
open(os.path.join(VT_LEAN, 'PullSels.lean'), 'w').write(HDR.replace(PROTO, '') % dict(mod='PullSels', doc="The pull side's table block selectors are the push side's, copied.", imp='Guest.Functions.Tables.VerifyTables.Base') + '\n\n'.join(out) + '\n' + FTR)

# The honest valuation: each copy holds there (`vt_goodL`).
gs=[f'g{p}' for _,_,ps in pairs for p,_,_ in ps]
P=['section', 'variable {rd : Reader} {w : ℕ → E} {args : List E}', '',
   '/-- **The pull side\'s selectors are the push side\'s**, honestly. -/',
   f'theorem vt_pull_good (hl : args.length = {len(VC.P)}) : VtPullSelsH (vtσ rd w args) := by']
for _,_,ps in pairs:
    for p,a,b in ps:
        P.append(f'  have g{p} := (vt_goodL (rd := rd) (w := w) hl {p} [.atom (.copy (.n {a}) (.n {b}))]')
        P.append('    (by rw [vtPre_drop]; decide +kernel)).1')
P.append('  generalize vtσ rd w args = σ at *')
P.append('  simp only [GoodS, fixNe, Good] at *')
P.append(wraps('  simp only [VtPullSelsH, ', gs + ['and_self'], ', ', ']'))
P.append('\nend')
hdr = HDR.replace('Tables.VerifyTables.%(mod)s', 'Tables.VerifyTablesComplete.%(mod)s') % dict(
    mod='APull', doc="The pull side's selectors are the push side's on the honest valuation (`vt_goodL`).",
    imp='Guest.Functions.Tables.VerifyTablesComplete.Hon\npublic import Guest.Functions.Tables.VerifyTables.PullSels')
hdr = hdr.replace(PROTO, 'open LeanVM.Guest.Functions.ForwardEval\n')
open(os.path.join(VT_LEAN, '..', 'VerifyTablesComplete', 'APull.lean'), 'w').write(hdr + '\n'.join(P) + '\n' + FTR)
