/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Defs

  **What `Flushes::counted`'s parts share** (`Rv64mc.GenF.Verifier.Layout.Flushes.Counted`, 183 instructions, frame
  `0xd0`): the contract's arguments (`Args`), the frame's base `sp = top - 0xd0` (`spC`), the return continuation the
  contract gives (`Rets`), the run's fixed facts (`Ok`), the saves (`Saved`, `KS`), and the common part of every cut
  before the pushes (`Cut`: the ghost heap `HA`, the memory written only where `Wc` allows: the stack below the entry,
  the allocator, the heap outside the entry's blocks in use but `counter`'s). The entry (`Ent`), the state at an
  instruction (`At`), the stops (`Stops`), `HA` and `Img` are `state_derived`'s, which do not depend on the frame.

  ## Main definitions

  * `Args`, `spC`, `Rets`, `Ok`, `Saved`, `KS`, `Wc`, `Cut`, `PC`

  ## Main results

  * `Ok.fr`, `slC_toNat`, `slC_win`, `slC_al`, `Ok.toImg`, `blkC`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push123
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Layout.Flushes.Counted

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA Img blk_img)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

/-- **The contract's arguments**: the `Flushes`, `prefix`, `counter`, `suffix`, and the blocks the precondition
names. -/
structure Args where
  f : Flushes
  pre : List Form
  counter : Form
  suffix : List Form
  ebs : List Hole
  pbs : List Hole
  cbs : List Hole
  sbs : List Hole

/-- The frame's base, `top - 0xd0`. -/
def spC (V : Ent) : Word := V.top + 0xffffffffffffff30#64

/-- `count`, the entry's `a3`. -/
abbrev cntC (V : Ent) : Nat := (V.R0 .x13).toNat

/-- **The peak and drift** of the call. -/
abbrev PK (V : Ent) (A : Args) : Nat :=
  countedP A.f.push.length A.f.pull.length A.pre A.counter (cntC V) A.suffix

/-- **The return continuation** the contract gives. -/
def Rets (V : Ent) (A : Args) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live V.own V.τ
        (countedP A.f.push.length A.f.pull.length A.pre A.counter (regs .x13).toNat A.suffix)
        (CountedPost A.f A.pre A.counter A.suffix A.ebs A.pbs A.cbs A.sbs V.live V.own V.τ regs m r' m') m')
      (HeapW V.env V.live V.own FlushesOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The run's fixed facts**: the template and its link, the image's allocator, the callees' contracts, the stack,
the entry's registers and memory, the precondition, the ghost allocator at entry, the stop and the return. -/
structure Ok (V : Ent) (L : Link) (nK nD nC nG : Nat) (A : Args) : Prop where
  hp : V.p[V.i]? = some (tmpl L)
  hL : L.WF V.p
  hae : V.env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hcat : ConcatFormC V.env V.p L.concat.idx nK
  hdea : DeallocSpecTC V.env V.p L.deallocate.idx nD
  hcol : ColC V.env V.p L.col.idx nC
  hgrow : GrowOneSpecT V.env 8 24 V.p L.growOne.idx nG
  stkK : V.env.stackLimit.toNat + 0xd0 + nK ≤ V.top.toNat
  stkD : V.env.stackLimit.toNat + 0xd0 + nD ≤ V.top.toNat
  stkC : V.env.stackLimit.toNat + 0xd0 + nC ≤ V.top.toNat
  stkG : V.env.stackLimit.toNat + 0xd0 + nG ≤ V.top.toNat
  al : V.top.toNat % 16 = 0
  win : WindowsH V.env V.top V.m0
  hsp : V.R0 .x2 = V.top
  hra : V.R0 .x1 = V.ret
  st : V.env.Static V.m0
  pre : CountedPre A.f A.pre A.counter A.suffix A.ebs A.pbs A.cbs A.sbs V.live V.own V.τ V.R0 V.m0
  hheap : HeapPre V.env.alloc V.live V.own V.τ V.m0
  hk : Rets V A
  hstop : Stops V (PK V A)

/-- **The saves** of the prologue: `ra` at `sp + 0xc8`, then `s0`, `s1`, `s2` to `s9`. -/
def Saved (V : Ent) (M : MachineState) : Prop :=
  M.getMem (spC V + 0xc8#64) = V.ret ∧ M.getMem (spC V + 0xc0#64) = V.R0 .x8 ∧
    M.getMem (spC V + 0xb8#64) = V.R0 .x9 ∧ M.getMem (spC V + 0xb0#64) = V.R0 .x18 ∧
    M.getMem (spC V + 0xa8#64) = V.R0 .x19 ∧ M.getMem (spC V + 0xa0#64) = V.R0 .x20 ∧
    M.getMem (spC V + 0x98#64) = V.R0 .x21 ∧ M.getMem (spC V + 0x90#64) = V.R0 .x22 ∧
    M.getMem (spC V + 0x88#64) = V.R0 .x23 ∧ M.getMem (spC V + 0x80#64) = V.R0 .x24 ∧
    M.getMem (spC V + 0x78#64) = V.R0 .x25

/-- **The callee-saved registers the code never writes**, as at entry. -/
def KS (V : Ent) (r : Reg → Word) : Prop := r .x26 = V.R0 .x26 ∧ r .x27 = V.R0 .x27

/-- **The words a cut before the pushes may have written**: the stack below the entry, the allocator's static, the
heap outside the entry's blocks in use but `counter`'s. -/
def Wc (V : Ent) (cbs : List Hole) : Word → Prop :=
  MayWriteH V.env.stackLimit V.env.alloc V.live cbs V.top fun _ => False

/-- **What every cut before the pushes says**: `sp`, the saves, the callee-saved registers, the ghost heap at drift
`D` with the blocks `B`, the memory written only where `Wc` allows, the static data and the code. -/
structure Cut (V : Ent) (cbs : List Hole) (D : Nat) (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop where
  hsp : r .x2 = spC V
  saved : Saved V M
  ks : KS V r
  heap : HA V D B M g lv
  frame : FrameW (Wc V cbs) V.m0 M
  static : V.env.Static M
  code : M.code = V.m0.code

/-- **What every cut of the pushes says**: `Cut`'s, the memory written where the contract's `HeapW` allows. -/
structure PC (V : Ent) (D : Nat) (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop where
  hsp : r .x2 = spC V
  saved : Saved V M
  ks : KS V r
  heap : HA V D B M g lv
  frame : FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) V.m0 M
  static : V.env.Static M
  code : M.code = V.m0.code

section Ok

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

/-- **The frame's numbers**: `sp + 0xd0 = top`, the stack window. -/
theorem Ok.fr (hO : Ok V L nK nD nC nG A) :
    (spC V).toNat + 0xd0 = V.top.toNat ∧ V.env.stackLimit.toNat + 0xd0 ≤ V.top.toNat ∧ V.top.toNat ≤ 0xc0000000 ∧
      0xa0000000 ≤ V.env.stackLimit.toNat := by
  have hs := hO.stkC
  have ht := hO.win.top_le
  have hl := hO.win.stackLimit_ge
  have e : (spC V).toNat + 0xd0 = V.top.toNat := by
    unfold spC; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  omega

/-- The image's allocator, as numbers. -/
theorem Ok.img (hO : Ok V L nK nD nC nG A) :
    V.env.alloc.heap = 0xa0002008 ∧ V.env.alloc.statSize = 48 ∧ V.env.alloc.bottom = 0x20000000 ∧
      V.env.alloc.top = 0x78000000 := by
  rw [hO.hae]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem slC_toNat (hO : Ok V L nK nD nC nG A) {o : Nat} (ho : o < 0xd0) :
    (spC V + BitVec.ofNat 64 o).toNat = (spC V).toNat + o := by
  have := hO.fr; exact toNat_add_ofNat (by omega)

/-- A frame slot is in the stack window. -/
theorem slC_win (hO : Ok V L nK nD nC nG A) {o w : Nat} (ho : o + w ≤ 0xd0) :
    inWindow (spC V + BitVec.ofNat 64 o) w = true := by
  have hf := hO.fr
  have e : (spC V + BitVec.ofNat 64 o).toNat = (spC V).toNat + o := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by omega)

/-- A frame slot at an 8-aligned offset is 8-aligned. -/
theorem slC_al (hO : Ok V L nK nD nC nG A) {o : Nat} (ho : o < 0xd0) (h8 : o % 8 = 0) :
    (spC V + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have := slC_toNat hO ho; have := hO.al; have := hO.fr; omega

/-- **The image's facts** at `counted`'s entry. -/
theorem Ok.toImg (hO : Ok V L nK nD nC nG A) : Img V := by
  obtain ⟨g, hA, hown, hτ⟩ := hO.hheap
  have h := hO.pre.2.2.1.1
  rw [hO.hsp] at h
  exact ⟨hO.hae, hO.hsp, hO.win.top_le, hO.win.stackLimit_ge, by have := hO.stkC; omega, h, ⟨g, hA, hτ⟩, hown⟩

/-- **A block in use lies in the image's heap.** -/
theorem blkC (hO : Ok V L nK nD nC nG A) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.addr % 8 = 0 ∧ 0 < b.size :=
  blk_img hO.hae hA hb

end Ok

end Rv64mc.ProofF.Layout.Counted
