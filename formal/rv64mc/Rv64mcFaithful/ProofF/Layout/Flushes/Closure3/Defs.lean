/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Defs

  **What `flushes_keccak`'s closure 3's parts share** (`Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3`, 322
  instructions, frame `0xb0`): the contract's arguments (`Args`, the limb's lanes `Args.a`, `Args.b`), the frame's base
  `sp = top - 0xb0` (`spX`), the return continuation the contract gives (`Rets`), the run's fixed facts (`Ok`), the
  saves (`Saved`, all of `ra` and `s0` to `s11`), and the common part of every cut before the result's slot is written
  (`Cut`: the ghost heap `HA`, the memory written only where `StepW` of the entry allows). The entry (`Ent`), the state
  at an instruction (`At`), the stops (`Stops`) and `HA` are `state_derived`'s, which do not depend on the frame.

  ## Main definitions

  * `Args`, `spX`, `PK`, `Rets`, `Ok`, `Saved`, `Cut`, `KpX`

  ## Main results

  * `Ok.fr`, `slX_toNat`, `slX_win`, `slX_al`, `Ok.live_heap`, `cut_entry`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Drop1
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Layout.FlushesKeccak.Closure3

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocAt_frame keepA_out)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

/-- **The contract's arguments**: `lanes`, `flag`, `missing`, `e`, `o`. -/
structure Args where
  lanes : Nat
  flag : Nat
  missing : Option Nat
  e : Option Nat
  o : Option Nat

/-- The limb's even lane, `lane(e).or(missing)`. -/
abbrev Args.a (A : Args) : Option Nat := (A.e.map (A.lanes + ·)).or A.missing

/-- The limb's odd lane, `lane(o).or(missing)`. -/
abbrev Args.b (A : Args) : Option Nat := (A.o.map (A.lanes + ·)).or A.missing

/-- The frame's base, `top - 0xb0`. -/
def spX (V : Ent) : Word := V.top + 0xffffffffffffff50#64

/-- **The peak and drift** of the call. -/
abbrev PK (A : Args) : Nat := closure3P A.a A.b

/-- **The return continuation** the contract gives. -/
def Rets (V : Ent) (A : Args) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live V.own V.τ (PK A)
        (Closure3Post A.lanes A.flag A.missing A.e A.o V.live V.own V.τ regs m r' m') m')
      (HeapW V.env V.live V.own FormOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The run's fixed facts**: the template and its link, the image's allocator, the callees' contracts, the stack,
the entry's registers and memory, the precondition, the ghost allocator at entry, the stop and the return. -/
structure Ok (V : Ent) (L : Link) (nC nP nS nD : Nat) (A : Args) : Prop where
  hp : V.p[V.i]? = some (tmpl L)
  hL : L.WF V.p
  hae : V.env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64
  hcol : ColC V.env V.p L.col.idx nC
  hprod : ProdC V.env V.p L.prod.idx nP
  has : AddScaledC V.env V.p L.addScaled.idx nS
  hdea : DeallocSpecTC V.env V.p L.deallocate.idx nD
  haff : AffSpecT V.env V.p L.allocateFirstFit.idx
  hhalt : HaltH V.env V.p L.halt.idx
  stkC : V.env.stackLimit.toNat + 0xb0 + nC ≤ V.top.toNat
  stkP : V.env.stackLimit.toNat + 0xb0 + nP ≤ V.top.toNat
  stkS : V.env.stackLimit.toNat + 0xb0 + nS ≤ V.top.toNat
  stkD : V.env.stackLimit.toNat + 0xb0 + nD ≤ V.top.toNat
  al : V.top.toNat % 16 = 0
  win : WindowsH V.env V.top V.m0
  hsp : V.R0 .x2 = V.top
  hra : V.R0 .x1 = V.ret
  st : V.env.Static V.m0
  pre : Closure3Pre A.lanes A.flag A.missing A.e A.o V.live V.own V.τ V.R0 V.m0
  hheap : HeapPre V.env.alloc V.live V.own V.τ V.m0
  hk : Rets V A
  hstop : Stops V (PK A)

/-- **The saves** of the prologue: `ra` at `sp + 0xa8`, then `s0`, `s1`, `s2` to `s11`. -/
def Saved (V : Ent) (M : MachineState) : Prop :=
  M.getMem (spX V + 0xa8#64) = V.ret ∧ M.getMem (spX V + 0xa0#64) = V.R0 .x8 ∧
    M.getMem (spX V + 0x98#64) = V.R0 .x9 ∧ M.getMem (spX V + 0x90#64) = V.R0 .x18 ∧
    M.getMem (spX V + 0x88#64) = V.R0 .x19 ∧ M.getMem (spX V + 0x80#64) = V.R0 .x20 ∧
    M.getMem (spX V + 0x78#64) = V.R0 .x21 ∧ M.getMem (spX V + 0x70#64) = V.R0 .x22 ∧
    M.getMem (spX V + 0x68#64) = V.R0 .x23 ∧ M.getMem (spX V + 0x60#64) = V.R0 .x24 ∧
    M.getMem (spX V + 0x58#64) = V.R0 .x25 ∧ M.getMem (spX V + 0x50#64) = V.R0 .x26 ∧
    M.getMem (spX V + 0x48#64) = V.R0 .x27

/-- **What every cut before the result's slot is written says**: `sp`, the saves, the ghost heap at drift `D` with
the blocks `B`, the memory written only where `StepW` of the entry allows (the stack below the entry, the allocator
and the heap outside the entry's blocks in use), the static data and the code. -/
structure Cut (V : Ent) (D : Nat) (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop where
  hsp : r .x2 = spX V
  saved : Saved V M
  heap : HA V D B M g lv
  frame : FrameW (StepW V.env V.live V.top) V.m0 M
  static : V.env.Static M
  code : M.code = V.m0.code

/-- **The frame slots outside `[o, o + n)` and the words of the blocks `lv`** as in `Ms`: what a call whose `Out`
is those slots keeps. -/
def KpX (V : Ent) (lv : List Hole) (o n : Nat) (Ms M : MachineState) : Prop :=
  (∀ o', o' < 0xb0 → (o' < o ∨ o + n ≤ o') → M.getMem (spX V + BitVec.ofNat 64 o') =
    Ms.getMem (spX V + BitVec.ofNat 64 o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

section Ok

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- **The frame's numbers**: `sp + 0xb0 = top`, the stack window. -/
theorem Ok.fr (hO : Ok V L nC nP nS nD A) :
    (spX V).toNat + 0xb0 = V.top.toNat ∧ V.env.stackLimit.toNat + 0xb0 ≤ V.top.toNat ∧
      V.top.toNat ≤ 0xc0000000 ∧
      0xa0000000 ≤ V.env.stackLimit.toNat := by
  have hs := hO.stkD
  have ht := hO.win.top_le
  have hl := hO.win.stackLimit_ge
  have e : (spX V).toNat + 0xb0 = V.top.toNat := by
    unfold spX; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  omega

/-- The image's allocator, as numbers. -/
theorem Ok.img (hO : Ok V L nC nP nS nD A) :
    V.env.alloc.heap = 0xa0002008 ∧ V.env.alloc.statSize = 48 ∧ V.env.alloc.bottom = 0x20000000 ∧
      V.env.alloc.top = 0x78000000 := by
  rw [hO.hae]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem slX_toNat (hO : Ok V L nC nP nS nD A) {o : Nat} (ho : o < 0xb0) :
    (spX V + BitVec.ofNat 64 o).toNat = (spX V).toNat + o := by
  have := hO.fr; exact toNat_add_ofNat (by omega)

/-- A frame slot is in the stack window. -/
theorem slX_win (hO : Ok V L nC nP nS nD A) {o w : Nat} (ho : o + w ≤ 0xb0) :
    inWindow (spX V + BitVec.ofNat 64 o) w = true := by
  have hf := hO.fr
  have e : (spX V + BitVec.ofNat 64 o).toNat = (spX V).toNat + o := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by omega)

/-- A frame slot at an 8-aligned offset is 8-aligned. -/
theorem slX_al (hO : Ok V L nC nP nS nD A) {o : Nat} (ho : o < 0xb0) (h8 : o % 8 = 0) :
    (spX V + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have := slX_toNat hO ho; have := hO.al; have := hO.fr; omega

/-- The call owns nothing. -/
theorem Ok.own (hO : Ok V L nC nP nS nD A) : V.own = [] := hO.pre.1

/-- **A block of the entry** lies in the image's heap and ends by `τ`. -/
theorem Ok.live_heap (hO : Ok V L nC nP nS nD A) {b : Hole} (hb : b ∈ V.live) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.stop ≤ V.τ := by
  obtain ⟨g, hA, -, hτ⟩ := hO.hheap
  have h1 := blk_img hO.hae hA hb
  have h2 := hA.1.2.2.1.stop_le_hi hb
  exact ⟨h1.1, h1.2.1, by omega⟩

/-- A save's slot below the entry's top is in the stack window. -/
theorem wtopX (hO : Ok V L nC nP nS nD A) {c : Word} (h1 : 18446744073709551440 ≤ c.toNat)
    (h2 : c.toNat ≤ 18446744073709551608) : inWindow (V.top + c) 8 = true := by
  have hf := hO.fr
  have e : (V.top + c).toNat = V.top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
  exact inWindow_iff.2 (.inr ⟨by rw [e]; omega, by rw [e]; omega⟩)

/-- A frame slot from the frame's top. -/
theorem slX_top (V : Ent) (o : Nat) :
    spX V + BitVec.ofNat 64 o = V.top + BitVec.ofNat 64 (2 ^ 64 - 0xb0 + o) := by
  unfold spX
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The frame's top: `sp + 0xb0`. -/
theorem spX_top (V : Ent) : spX V + 176#64 = V.top := by
  simp only [spX, BitVec.add_assoc]; exact BitVec.add_zero _

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s11` stored below `top`. -/
abbrev memPX (V : Ent) : MachineState :=
  ((((((((((((V.m0.setMem (V.top + 18446744073709551608#64) V.ret).setMem (V.top + 18446744073709551600#64)
    (V.R0 .x8)).setMem (V.top + 18446744073709551592#64) (V.R0 .x9)).setMem (V.top + 18446744073709551584#64)
    (V.R0 .x18)).setMem (V.top + 18446744073709551576#64) (V.R0 .x19)).setMem (V.top + 18446744073709551568#64)
    (V.R0 .x20)).setMem (V.top + 18446744073709551560#64) (V.R0 .x21)).setMem (V.top + 18446744073709551552#64)
    (V.R0 .x22)).setMem (V.top + 18446744073709551544#64) (V.R0 .x23)).setMem (V.top + 18446744073709551536#64)
    (V.R0 .x24)).setMem (V.top + 18446744073709551528#64) (V.R0 .x25)).setMem (V.top + 18446744073709551520#64)
    (V.R0 .x26)).setMem (V.top + 18446744073709551512#64) (V.R0 .x27)

set_option hygiene false in
/-- Two words below the frame's top apart (with `hs` and the word's bounds in scope). -/
local macro "nevX" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat
  first
  | rw [hs _ (by decide) (by decide), hs _ (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; omega
  | rw [hs _ (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; omega))

/-- **`Cut` after the prologue**, at drift `0` with no block, the live set the entry's. -/
theorem cut_entry (hO : Ok V L nC nP nS nD A) {r : Reg → Word} (h2 : r .x2 = spX V) :
    ∃ g, Cut V 0 [] r (memPX V) g V.live ∧
      ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) →
        (memPX V).getMem a = V.m0.getMem a := by
  have hfr := hO.fr
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hl := V.env.layout
  obtain ⟨g, hA, -, hτ⟩ := hO.hheap
  have hs : ∀ c : Word, 18446744073709551440 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      (V.top + c).toNat = V.top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => toNat_neg (by omega) (by omega)
  have hk : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) →
      (memPX V).getMem a = V.m0.getMem a := fun a ha => by
    unfold memPX
    simp (disch := nevX) only [MachineState.getMem_setMem_ne]
  have hF : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) V.m0 (memPX V) := hk
  refine ⟨g, ⟨h2, ?_, ⟨allocAt_frame hA hF fun a h => keepA_out hA.1 ⟨by omega, by omega⟩,
    by rw [hO.own, List.diff_nil, List.nil_append], fun b hb => absurd hb (List.not_mem_nil), by omega⟩,
    fun a ha => hk a fun h => ha (StepW.stack h.1 h.2),
    EnvH.static_frameW hO.st hF fun a h => .inr (by omega), by simp only [MachineState.code_setMem]⟩, hk⟩
  unfold Saved memPX
  simp only [slX_top V 0xa8, slX_top V 0xa0, slX_top V 0x98, slX_top V 0x90, slX_top V 0x88, slX_top V 0x80,
    slX_top V 0x78, slX_top V 0x70, slX_top V 0x68, slX_top V 0x60, slX_top V 0x58, slX_top V 0x50,
    slX_top V 0x48]
  simp (disch := nevX) only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_eq, and_self]

/-- **The saves kept** by a memory agreeing on the frame's slots from `0x48`. -/
theorem savedX_slots {M M' : MachineState} (hS : Saved V M)
    (hk : ∀ o', 0x48 ≤ o' → o' < 0xb0 →
      M'.getMem (spX V + BitVec.ofNat 64 o') = M.getMem (spX V + BitVec.ofNat 64 o')) : Saved V M' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hS
  exact ⟨(hk 0xa8 (by omega) (by omega)).trans s1, (hk 0xa0 (by omega) (by omega)).trans s2,
    (hk 0x98 (by omega) (by omega)).trans s3, (hk 0x90 (by omega) (by omega)).trans s4,
    (hk 0x88 (by omega) (by omega)).trans s5, (hk 0x80 (by omega) (by omega)).trans s6,
    (hk 0x78 (by omega) (by omega)).trans s7, (hk 0x70 (by omega) (by omega)).trans s8,
    (hk 0x68 (by omega) (by omega)).trans s9, (hk 0x60 (by omega) (by omega)).trans s10,
    (hk 0x58 (by omega) (by omega)).trans s11, (hk 0x50 (by omega) (by omega)).trans s12,
    (hk 0x48 (by omega) (by omega)).trans s13⟩

/-- **The saves kept** by a memory agreeing on the frame. -/
theorem savedX_keep (hO : Ok V L nC nP nS nD A) {M M' : MachineState} (hS : Saved V M)
    (hk : ∀ y : Word, (spX V).toNat ≤ y.toNat → y.toNat < V.top.toNat → M'.getMem y = M.getMem y) :
    Saved V M' := by
  have hf := hO.fr
  exact savedX_slots hS fun o h1 h2 => by have := slX_toNat hO h2; exact hk _ (by omega) (by omega)

end Ok

end Rv64mc.ProofF.Layout.Closure3
