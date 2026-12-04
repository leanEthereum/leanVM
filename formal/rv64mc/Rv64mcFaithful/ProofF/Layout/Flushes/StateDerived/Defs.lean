/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Defs

  **What `Flushes::state_derived`'s parts share** (`Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived`, 168
  instructions, frame `0x70`): the call's entry (`Ent`, the frame's base `sp = top - 0x70`), the state at an
  instruction (`At`), the stop and the return continuation the contract gives (`Stops`, `Rets`), the run's fixed facts
  (`Ok`), and the common part of every cut (`Base` before the pushes: the saves, the ghost heap `HA`, the memory
  written only where `StepW` of the entry allows, the static data, the code; `PB` during the pushes, the memory
  written where the contract's `HeapW` allows).

  ## Main definitions

  * `Ent`, `Ent.sp`, `At`, `Stops`, `Rets`, `Ok`, `Saved`, `KS`, `HA`, `Base`, `PB`

  ## Main results

  * `Ok.fr`, `sl_toNat`, `sl_win`, `sl_al`: the frame's numbers
  * `blk_heap`, `Ok.not_stepW_live`, `Ok.not_stepW_above`: what `StepW` of the entry misses
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Lemmas
import Rv64mcFaithful.ProofF.Layout.Concat.Defs
import Rv64mcFaithful.ProofF.Auto.SiteGrow
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic
import Rv64mc.GenF.Tmpl.Verifier.Layout.Flushes.StateDerived

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

/-- **The call's entry**: the program and the function's index, the continuation's goal `Q`, the frame it returns
to, the entry's registers and memory, the ghost live set, the blocks the call owns and the bound. -/
structure Ent where
  env : EnvH
  p : Lprog (Op Reg) Reg
  i : Nat
  Q : State rvIsa → Prop
  ret : Word
  top : Word
  rest : List Frame
  R0 : Reg → Word
  m0 : MachineState
  live : List Hole
  own : List Hole
  τ : Nat

/-- The frame's base, `top - 0x70`. -/
def Ent.sp (V : Ent) : Word := V.top + 0xffffffffffffff90#64

/-- A frame slot: `sp + o`. -/
abbrev sl (sp : Word) (o : Nat) : Word := sp + BitVec.ofNat 64 o

/-- **The state at instruction `pc`**, with registers `r` and memory `M`. -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨⟨V.i, pc, V.ret, V.top⟩ :: V.rest, r, M⟩

/-- **A stop**: `a0 = 2` without `Room` for `P` above `τ`. -/
def Stops (V : Ent) (P : Nat) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ ¬ Room V.env.alloc V.τ P →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** the contract gives. -/
def Rets (V : Ent) (f : Flushes) (npc nfp : Form) (ebs nbs fbs : List Hole) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live V.own V.τ (stateDerivedP f.push.length f.pull.length)
        (StateDerivedPost f npc nfp ebs nbs fbs V.live V.own V.τ regs m r' m') m')
      (HeapW V.env V.live V.own FlushesOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The run's fixed facts**: the template and its link, the image's allocator, the callees' contracts, the stack,
the entry's registers and memory, the precondition, the ghost allocator at entry, the stop and the return. -/
structure Ok (V : Ent) (L : Link) (needC needG : Nat) (f : Flushes) (npc nfp : Form) (ebs nbs fbs : List Hole) :
    Prop where
  hp : V.p[V.i]? = some (tmpl L)
  hL : L.WF V.p
  hae : V.env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  haff : AffSpecT V.env V.p L.allocateFirstFit.idx
  hcol : ColC V.env V.p L.col.idx needC
  hgrow : GrowOneSpecT V.env 8 24 V.p L.growOne.idx needG
  hhalt : HaltH V.env V.p L.halt.idx
  stkC : V.env.stackLimit.toNat + 0x70 + needC ≤ V.top.toNat
  stkG : V.env.stackLimit.toNat + 0x70 + needG ≤ V.top.toNat
  al : V.top.toNat % 16 = 0
  win : WindowsH V.env V.top V.m0
  hsp : V.R0 .x2 = V.top
  hra : V.R0 .x1 = V.ret
  st : V.env.Static V.m0
  pre : StateDerivedPre f npc nfp ebs nbs fbs V.live V.own V.τ V.R0 V.m0
  hheap : HeapPre V.env.alloc V.live V.own V.τ V.m0
  hk : Rets V f npc nfp ebs nbs fbs
  hstop : Stops V (stateDerivedP f.push.length f.pull.length)

/-- **The saves** of the prologue: `ra` at `sp + 0x68`, then `s0`, `s1`, `s2` to `s6`. -/
def Saved (V : Ent) (M : MachineState) : Prop :=
  M.getMem (sl V.sp 0x68) = V.ret ∧ M.getMem (sl V.sp 0x60) = V.R0 .x8 ∧ M.getMem (sl V.sp 0x58) = V.R0 .x9 ∧
    M.getMem (sl V.sp 0x50) = V.R0 .x18 ∧ M.getMem (sl V.sp 0x48) = V.R0 .x19 ∧
    M.getMem (sl V.sp 0x40) = V.R0 .x20 ∧ M.getMem (sl V.sp 0x38) = V.R0 .x21 ∧ M.getMem (sl V.sp 0x30) = V.R0 .x22

/-- **The callee-saved registers the code never writes**, as at entry. -/
def KS (V : Ent) (r : Reg → Word) : Prop :=
  r .x23 = V.R0 .x23 ∧ r .x24 = V.R0 .x24 ∧ r .x25 = V.R0 .x25 ∧ r .x26 = V.R0 .x26 ∧ r .x27 = V.R0 .x27

/-- **The ghost heap at a cut**, at drift `D` with the blocks `B`: the allocator in memory, its blocks in use `B` and
the entry's that the call does not own, each block of `B` owned at entry or new (outside the entry's live set, ending
by `τ + D`), the top at most `τ + D`. -/
def HA (V : Ent) (D : Nat) (B : List Hole) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  AllocAt V.env.alloc M g lv ∧ lv.Perm (B ++ V.live.diff V.own) ∧
    (∀ b ∈ B, b ∈ V.own ∨ (b ∉ V.live ∧ b.stop ≤ V.τ + D)) ∧ g.list.hi ≤ V.τ + D

/-- **What every cut before the pushes says**: `sp`, the saves, the callee-saved registers, the ghost heap, the memory
written only where `StepW` of the entry allows (the frame, the allocator and its holes: never the entry's blocks in
use or the caller's stack), the static data and the code. -/
structure Base (V : Ent) (D : Nat) (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop where
  hsp : r .x2 = V.sp
  saved : Saved V M
  ks : KS V r
  heap : HA V D B M g lv
  frame : FrameW (StepW V.env V.live V.top) V.m0 M
  static : V.env.Static M
  code : M.code = V.m0.code

/-- **What every cut of the pushes says**: `Base`, the memory written where the contract's `HeapW` allows (the
`Flushes`' header and its owned buffers besides). -/
structure PB (V : Ent) (D : Nat) (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop where
  hsp : r .x2 = V.sp
  saved : Saved V M
  ks : KS V r
  heap : HA V D B M g lv
  frame : FrameW (HeapW V.env V.live V.own FlushesOut V.R0 V.m0) V.m0 M
  static : V.env.Static M
  code : M.code = V.m0.code

section Ok

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- **The frame's numbers**: `sp + 0x70 = top`, the stack window. -/
theorem Ok.fr (hO : Ok V L needC needG f npc nfp ebs nbs fbs) :
    V.sp.toNat + 0x70 = V.top.toNat ∧ V.env.stackLimit.toNat + 0x70 ≤ V.top.toNat ∧ V.top.toNat ≤ 0xc0000000 ∧
      0xa0000000 ≤ V.env.stackLimit.toNat := by
  have hs := hO.stkC
  have ht := hO.win.top_le
  have hl := hO.win.stackLimit_ge
  have e : V.sp.toNat + 0x70 = V.top.toNat := by
    unfold Ent.sp; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  omega

theorem sl_toNat (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {o : Nat} (ho : o < 0x70) :
    (sl V.sp o).toNat = V.sp.toNat + o := by
  have := hO.fr; exact toNat_add_ofNat (by omega)

/-- A frame slot is in the stack window. -/
theorem sl_win (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {o w : Nat} (ho : o + w ≤ 0x70) :
    inWindow (V.sp + BitVec.ofNat 64 o) w = true := by
  have hf := hO.fr
  have e : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by omega)

/-- A frame slot at an 8-aligned offset is 8-aligned. -/
theorem sl_al (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {o : Nat} (ho : o < 0x70) (h8 : o % 8 = 0) :
    (V.sp + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have := sl_toNat hO ho; have := hO.al; have := hO.fr; unfold sl at *; omega

/-- The image's allocator, as numbers. -/
theorem Ok.img (hO : Ok V L needC needG f npc nfp ebs nbs fbs) :
    V.env.alloc.heap = 0xa0002008 ∧ V.env.alloc.statSize = 48 ∧ V.env.alloc.bottom = 0x20000000 ∧
      V.env.alloc.top = 0x78000000 := by
  rw [hO.hae]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A block in use lies in the image's heap.** -/
theorem blk_heap (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.addr % 8 = 0 ∧ 0 < b.size := by
  have hk := hA.1.2.2.1.block b hb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hi := hO.img
  have : 0 < minSize := by decide
  simp only [Hole.stop] at hk
  omega

/-- **A word of the stack at or above the entry `sp` is not in `StepW` of the entry.** -/
theorem Ok.not_stepW_above (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {lv : List Hole} {a : Word}
    (h : V.top.toNat ≤ a.toNat) : ¬ StepW V.env lv V.top a := by
  have hi := hO.img
  have hf := hO.fr
  have := V.env.stat_le_stack
  rintro (h' | h' | h' | h')
  · omega
  · exact h'
  · omega
  · omega

/-- **A word of a block in `lv` is not in `StepW` of `lv`.** -/
theorem Ok.not_stepW_live (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {M : MachineState} {g : LHeap}
    {lv : List Hole} (hA : AllocAt V.env.alloc M g lv) {a : Word} {b : Hole} (hb : b ∈ lv) (hm : b.Mem a.toNat) :
    ¬ StepW V.env lv V.top a := by
  have hi := hO.img
  have hf := hO.fr
  have := blk_heap hO hA hb
  simp only [Hole.Mem, Hole.stop] at hm
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

end Ok

end Rv64mc.ProofF.Layout.StateDerived
