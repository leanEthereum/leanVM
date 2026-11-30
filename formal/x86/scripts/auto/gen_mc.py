#!/usr/bin/env python3
"""A map_collect wrapper over a standard slots family: X86/Auto/MC<Name>Cuts.lean (the skeleton), MC<Name>.lean (the
code record, its decision, the contract by MCW.specStdI), X86/Pilot/AutoMC<Name>Program.lean (at its address).
Usage: gen_mc.py Name fnhash es alloc al fsz taskModule rust"""
import sys
name, fn, es, alloc, al, fsz, task, rust = sys.argv[1:9]
import os
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
auto = os.path.join(ROOT, "X86", "Auto") + "/"
pilot = os.path.join(ROOT, "X86", "Pilot") + "/"
F = f"X86.Code.F.Stable_parallel_map_collect_{fn}"
ALC = "MCW.rustAllocL" if rust == "true" else '"malloc"'
fam = "S %s 32 task ro Rd R" % es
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

def zL : Nat := labelAt code ".LStable_parallel_map_collect_{fn}_1"

auto_cut cE := entryCut code jumps {fsz} [(5, 24), (3, 32)] [zL]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := {fsz}
  entry := cE
  named := MCW.named
  regions := [(5, 24), (3, 32)]
  dirty := [(1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs {ALC}) [(.rax, 19)] (some [MCW.blk {es}]), .heapDrop 1,
    .call 2 [], .stop zL]

auto_cuts [cA, cB, cD, cZ] := sk

end

end X86.Auto.MC{name}
''')
alloc_h = ('(hra : Spec (Labels.label W.alloc) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))' if rust == "true"
           else '(hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))')
alloc_a = '(fun h => nomatch h) (fun _ => hra)' if rust == "true" else '(fun _ => hmal) (fun h => nomatch h)'
open(auto + f"MC{name}.lean", "w").write(f'''module

public import X86.Auto.MC{name}Cuts
public meta import X86.Auto.MC{name}Cuts
public meta import X86.Auto.PoolWrap

/-!
# `Stable_parallel_map_collect_{fn}` (`map_collect`) by the generic wrapper

Elements of {es} bytes, the closure's 32 bytes copied, `{"__rust_alloc" if rust == "true" else "malloc"}`; the
tasks' family the standard one (`SlotsFam.std`), its facts (`MCW.StdFam`: the tasks' contracts at the copied
closure, the items) the caller's.
-/

namespace X86.Auto.MC{name}

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel {F} X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section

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
  cD := cD
  cZ := cZ

/-- The task's code. -/
abbrev task : Label := {task}.sym

theorem ok : W.ok {es} 32 task = true := by decide +kernel

/-- **`map_collect`** on one thread, for any items `R`, from the family's facts. -/
theorem specI [XHost] [AllocModel] {{k D S : Nat}} {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam {es} 32 task D S ro Rd R)
    {alloc_h} :
    Spec (Host.addrOf k) (MCPreI W (SlotsFam.std {fam}) D) (MCPost {es} {al} {fsz} (D + S) R) :=
  MCW.specStdI hp hx ok hd hF {alloc_a}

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
    (hx : X86.Sym.ExtFs) {{D S : Nat}} (hD : 144 ≤ D) {{ro : MachineData → List (BitVec 64 × Nat)}}
    {{Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}} (hF : W.StdFam {es} 32 task D S ro Rd R) :
    Spec (Host.addrOf {F}.offset)
      (MCPreI W (SlotsFam.std {fam}) D) (MCPost {es} {al} {fsz} (D + S) R) :=
  specI ({F}.placed h) hx (DispatchKit.dispatchSpecI_of h hlibc hD) hF
    {alloc_p}

end

end X86.Pilot
''')
