#!/usr/bin/env python3
"""A map_collect wrapper over a standard slots family: X86/Auto/MC<Name>Cuts.lean (the skeleton), MC<Name>.lean (the
code record, its decision, the contract by MCW.specStdI), X86/Pilot/AutoMC<Name>Program.lean (at its address).
Usage: gen_mc.py [options] Name fnhash es alloc al fsz taskModule rust [taskThm TP TQ taskImport]
With the task's program theorem (`Spec (Host.addrOf task.offset) TP TQ`, from module taskImport), also MC<Name>.lean's
`specT` and X86/Pilot/AutoMC<Name>TProgram.lean: the wrapper over the task's own contract (`MCPreT`, PoolTask.lean),
no hypothesis but the items' locality. `taskThm` may carry named arguments (`eqSumsTask (hlibc := hlibc)`).
Options:
  --nozt        no `n = 0` test (`n > 0` the caller's, `MCPre.npos`)
  --zl L        the `n = 0` path's label (default `_1`)
  --cb N        the closure's bytes (default 32; 0: the buffer's pointer alone)
  --cp          the closure is the word RDX itself (cb 8), not copied
  --ov A        an overflow test before the allocation (a trap leaf): Rust's bound `es n <= 2^63 - A`
  --zs          the zero test is on the byte size `es n`, not on `n`
  --aln A       `__rust_alloc`'s alignment argument (default 8)
  --dropreg R   the template after `dispatch` forgets register R (a callee-saved register one path leaves unset)
  --hyp 'TEXT'  an extra hypothesis of the T program theorem (e.g. `(hal : P)`), repeatable
"""
import os
import sys
import textwrap

args = sys.argv[1:]


def flag(name):
    global args
    if name in args:
        args = [a for a in args if a != name]
        return True
    return False


def opt(name, default):
    global args
    if name in args:
        k = args.index(name)
        v = args[k + 1]
        del args[k:k + 2]
        return v
    return default


def multi(name):
    global args
    out = []
    while name in args:
        k = args.index(name)
        out.append(args[k + 1])
        del args[k:k + 2]
    return out


nozt = flag("--nozt")
cp = flag("--cp")
zs = flag("--zs")
zl = opt("--zl", "1")
cb = int(opt("--cb", "32"))
ov = int(opt("--ov", "0"))
aln = int(opt("--aln", "8"))
hyps = multi("--hyp")
dropregs = multi("--dropreg")
name, fn, es, alloc, al, fsz, task, rust = args[0:8]
es = int(es)
if cp:
    cb = 8
tthm = args[8:12]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
auto = os.path.join(ROOT, "X86", "Auto") + "/"
pilot = os.path.join(ROOT, "X86", "Pilot") + "/"
F = f"X86.Code.F.Stable_parallel_map_collect_{fn}"
ALC = "MCW.rustAllocL" if rust == "true" else '"malloc"'
cpb = "true" if cp else "false"
fam = "S %s %d task ro Rd R%s" % (es, cb, " true" if cp else "")
famc = ("%s %d" % (es, cb))
regions = "[(5, 24)]" if (cp or cb == 0) else f"[(5, 24), (3, {cb})]"
nb = 2 ** 63 - ov + 1 if ov else 2 ** 64
nlim = (nb + es - 1) // es if ov else 0
zdef = "" if nozt else f'def zL : Nat := labelAt code ".LStable_parallel_map_collect_{fn}_{zl}"\n\n'


def wrap(text, indent="", width=120):
    return textwrap.fill(text, width=width, initial_indent=indent, subsequent_indent=indent,
                         break_long_words=False, break_on_hyphens=False)


def doc(text, width=120):
    """A docstring `/-- ... -/` of one paragraph, wrapped."""
    body = textwrap.fill("/-- " + text, width=width, break_long_words=False, break_on_hyphens=False)
    return body + " -/" if len(body.split("\n")[-1]) + 3 <= width else body + "\n-/"


cd_expr = "cD"
for r in dropregs:
    cd_expr = "{ %s with regs := %s.regs.filter fun p => p.1 != Reg64.%s }" % (cd_expr, cd_expr, r)
cuts_trap = ""
if ov:
    cuts_trap = f'''
/-- The entry as `MCW.cE` has it, for the overflow test's trap leaf. -/
def e0 : Cut2H := {{ toCut2 := Cut2.entry {fsz} (MCW.rest {cb} {cpb}) [] [] cE.ret }}

trap_conds trapC := run code jumps sk.stops e0.i e0.toCut2.S
'''
open(auto + f"MC{name}Cuts.lean", "w").write(f'''module

public import X86.Auto.Cuts
public import X86.Auto.PoolWrap
public import {F}
public import X86.Code.Loc.Stable_parallel_map_collect_{fn}
public meta import {F}
public meta import X86.Code.Loc.Stable_parallel_map_collect_{fn}
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.PoolWrap

/-! # `map_collect` (`Stable_parallel_map_collect_{fn}`): the skeleton (`PoolWrap.lean`'s shape) -/

namespace X86.Auto.MC{name}

open X86 X86.Sym X86.Cfg {F}

@[expose] public section

{zdef}auto_cut cE := entryCut code jumps {fsz} {regions} {"[]" if nozt else "[zL]"}

def sk : Skel where
  code := code
  jumps := jumps
  fsz := {fsz}
  entry := cE
  named := MCW.named
  regions := {regions}
  dirty := [(1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs {ALC}) [(.rax, 19)] (some [MCW.blk {es}]), .heapDrop 1,
    .call 2 []{"" if nozt else ", .stop zL"}]

auto_cuts {"[cA, cB, cD]" if nozt else "[cA, cB, cD, cZ]"} := sk
{cuts_trap}
end

end X86.Auto.MC{name}
''')
alloc_h = ('(hra : Spec (Labels.label W.alloc) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))' if rust == "true"
           else '(hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))')
alloc_a = '(fun h => nomatch h) (fun _ => hra)' if rust == "true" else '(fun _ => hmal) (fun h => nomatch h)'
cpa = " true" if cp else ""
ro_s = f"(MCPreT W S {es} {cb} task ro TP TQ R D)"
specT = f'''
/-- **`map_collect`** on one thread over the task's own contract (`TP`, `TQ`): from the task's program theorem. -/
theorem specT [XHost] [AllocModel] {{k D S : Nat}} {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{TP : MachineData → Prop}} {{TQ : MachineData → MachineData → Prop}}
    {{R : MachineData → Nat → DataMem → BitVec 64 → Prop}} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (ht : Spec (Labels.label task) TP TQ)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < {es}, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    {alloc_h} :
    Spec (Host.addrOf k) (MCPreT W S {es} {cb} task ro TP TQ R D) (MCPostL {es} {al} {fsz} (D + S) R) :=
  MCW.specT hp hx ok hd ht hR {alloc_a}
''' if tthm else ""
trap_defs = ""
if ov:
    trap_defs = f'''
/-- The overflow test's trap leaf is unreachable below `nlim`. -/
theorem trapRef [Labels] (env : Env) (hb : (env.vars 4).toNat < {nlim}) : ¬ CondsOk env trapC := by
  intro h
  unfold trapC at h
  simp only [CondsOk, AllOf, and_true] at h
  ov_tac env h

'''
w_extra = ""
if cp:
    w_extra += "  cp := true\n"
if zs:
    w_extra += "  zs := true\n"
if aln != 8:
    w_extra += f"  aln := {aln}\n"
if ov:
    w_extra += f"  nb := {nb}\n  nlim := {nlim}\n  trap := trapC\n  trapRef := trapRef\n"
allocname = "__rust_alloc" if rust == "true" else "malloc"
cdesc = ("the closure the word RDX itself" if cp else
         (f"the closure's {cb} bytes copied" if cb else "no closure"))
open(auto + f"MC{name}.lean", "w").write(f'''module

public import X86.Auto.MC{name}Cuts{chr(10) + "public import X86.Auto.PoolTask" if True else ""}
public meta import X86.Auto.MC{name}Cuts
public meta import X86.Auto.PoolWrap

/-!
# `Stable_parallel_map_collect_{fn}` (`map_collect`) by the generic wrapper

Elements of {es} bytes, {cdesc}, `{allocname}`{", an overflow test" if ov else ""}; the
tasks' family the standard one (`SlotsFam.std`), its facts (`MCW.StdFam`: the tasks' contracts at the closure, the
items) the caller's.
-/

namespace X86.Auto.MC{name}

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel {F} X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section
{trap_defs}
/-- The wrapper's code. -/
def W : MCW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := {fsz}
  ret0 := cE.ret
  alloc := {ALC}
  rust := {rust}
  al := {al}
  cA := cA
  cD := {cd_expr}
  cZ := {"cA" if nozt else "cZ"}{chr(10) + "  zt := false" if nozt else ""}
{w_extra}
/-- The task's code. -/
abbrev task : Label := {task}.sym

theorem ok : W.ok {es} {cb} task = true := by decide +kernel

/-- **`map_collect`** on one thread, for any items `R`, from the family's facts. -/
theorem specI [XHost] [AllocModel] {{k D S : Nat}} {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam {es} {cb} task D S ro Rd R)
    {alloc_h} :
    Spec (Host.addrOf k) (MCPreI W (SlotsFam.std {fam}) D) (MCPostL {es} {al} {fsz} (D + S) R) :=
  MCW.specStdI hp hx ok hd hF {alloc_a}
{specT}
end

end X86.Auto.MC{name}
''')
alloc_p = ('''(Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))'''
           if rust == "true" else "hlibc.mallocOk")
imp = "public import X86.Pilot.RustAllocNN\n" if rust == "true" else ""
open(pilot + f"AutoMC{name}Program.lean", "w").write(f'''module

public import X86.Auto.MC{name}
{imp}public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_{fn}` in the program (X86/Auto generic wrapper)

`X86.Auto.MC{name}.specI` at its address: `dispatch`'s single-thread contract proved of the code
(`dispatchSpecI_of`, `144 ≤ D`), the allocator libc's; the family's facts (`MCW.StdFam`) the caller's.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MC{name} in
/-- **`map_collect` (`{fn}`) on one thread.** -/
theorem mapCollect{name}I [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {{D S : Nat}} (hD : 144 ≤ D) {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}} (hF : W.StdFam {es} {cb} task D S ro Rd R) :
    Spec (Host.addrOf {F}.offset)
      (MCPreI W (SlotsFam.std {fam}) D) (MCPostL {es} {al} {fsz} (D + S) R) :=
  specI ({F}.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD) hF
    {alloc_p}

end

end X86.Pilot
''')

if tthm:
    thm, tp, tq, timp = tthm
    tF = task.replace("X86.Code.F.", "")
    hyp_s = "".join(f"\n    {h}" for h in hyps)
    hdr = wrap(f"`{F.split('.')[-1]}`'s task", "") if False else ""
    dtop = wrap(
        f"`X86.Auto.MC{name}.specT` at its address, over the task's own contract: the task's program theorem "
        f"`{thm}`; the precondition `MCPreT` (`MCPreI` and the caller's `TaskOk`) over `{tp}` and `{tq}`; no other "
        f"hypothesis" + (" but the hypotheses stated." if hyps else "."))
    dthm = doc(f"**`map_collect` (`{fn}`) on one thread**, its task's contract `{tp}`/`{tq}`.")
    stmt_pre = f"(MCPreT W S {es} {cb} task ro {tp} {tq} R D)"
    pre_line = f"      {stmt_pre} (MCPostL {es} {al} {fsz} (D + S) R) :="
    if len(pre_line) > 120:
        pre_line = (f"      (MCPreT W S {es} {cb} task ro {tp}\n        {tq} R D)\n"
                    f"      (MCPostL {es} {al} {fsz} (D + S) R) :=")
    open(pilot + f"AutoMC{name}TProgram.lean", "w").write(f'''module

public import X86.Auto.MC{name}
public import {timp}
{imp}public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_{fn}` in the program over its task's contract (X86/Auto generic wrapper)

{dtop}
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MC{name} in
{dthm}
theorem mapCollect{name}T [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc){hyp_s}
    {{D S : Nat}} (hD : 144 ≤ D) {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{R : MachineData → Nat → DataMem → BitVec 64 → Prop}}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < {es}, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf {F}.offset)
{pre_line}
  specT ({F}.placed h) hlibc.fsKept
    (DispatchKit.dispatchSpecI_of h hlibc hD)
    (Spec.at_entry ({task}.placed h) {task}.entry_at
      ({thm} h)) hR
    {alloc_p}

end

end X86.Pilot
''')
