/-
  Rv64mcFaithful.ProofF.Runtime.ConcatVec.Defs

  **What `[Vec<E>; 2]::concat`'s parts share** (`Rv64mc.GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat`, 112
  instructions, wave T3): `ConcatVecEC`'s precondition (`VPre`) and the run's fixed facts (`Fx`); its state once the
  buffer is allocated is `Runtime.VecStg`.

  ## Main definitions

  * `VPre`, `Fx`

  ## Main results

  * `evec_src`: a `Vec<E>` in use as a source of `memcpy`
  * `Fx.hdr_kept`, `Fx.hdr_win`, `Fx.xs_at`, `Fx.ys_at`: what the run reads of the entry
-/

import Rv64mcFaithful.ProofF.Runtime.VecStage
import Rv64mcFaithful.ProofF.Shared.Lemmas.Concat
import Rv64mc.GenF.Tmpl.Alloc.Slice.SliceVecE.AsConcatE.Concat

namespace Rv64mc.ProofF.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat (Link tmpl)

/-- **`ConcatVecEC`'s precondition** after `own = []`. -/
def VPre (env : EnvH) (xs ys : List (Word × Word)) (bx by' : List Hole) (live : List Hole) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  (regs .x11).toNat % 8 = 0 ∧ EVecAtH m (regs .x11) xs bx ∧
    EVecAtH m (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Vec.byteSize) ys by' ∧
    (∀ b ∈ bx ++ by', b ∈ live) ∧ ReadOk env (regs .x2) (regs .x11) (2 * vecB) ∧
    OffFree env live (regs .x11) (2 * vecB) ∧ SretOk env live regs ∧
    Apart (regs .x10) vecB (regs .x11) (2 * vecB) ∧ eB * (xs.length + ys.length) ≤ 2 ^ 63 - 1

/-- **A `Vec<E>` whose blocks are in use, as a source**: its pointer and length words, its elements, and when
nonempty its buffer 8-aligned inside a block in use. -/
theorem evec_src {m M : MachineState} {a : Word} {xs : List (Word × Word)} {bs lv : List Hole} {ae : AllocEnv}
    {g : LHeap} (hv : EVecAtH m a xs bs) (hbs : ∀ b ∈ bs, b ∈ lv) (hA : AllocAt ae M g lv) :
    ∃ P : Word, m.getMem (a + BitVec.ofNat 64 8) = P ∧ m.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 xs.length ∧
      xs.length < 2 ^ 64 ∧ P.toNat + 16 * xs.length < 2 ^ 64 ∧
      (∀ t (ht : t < xs.length), EAtH m (P + BitVec.ofNat 64 (16 * t)) xs[t]) ∧
      (xs ≠ [] → P.toNat % 8 = 0 ∧ ∃ b ∈ lv, b.addr = P.toNat ∧ P.toNat + 16 * xs.length ≤ b.stop) := by
  obtain ⟨cap, ptr, buf, ebs, -, h1, h2, hle, hcap, hpt, hB, hebs, hel, rfl⟩ := hv
  simp only [GenF.Layouts.E.byteSize] at hpt hB hel
  refine ⟨ptr, h1, h2, by omega, by omega, fun t ht => (hel t ht (by omega)).1, fun hne => ?_⟩
  have hpos : 0 < xs.length := List.length_pos_iff.2 hne
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  have hb : b ∈ lv := hbs b (List.mem_append_left _ (List.mem_singleton_self _))
  obtain ⟨-, h8, -⟩ := hA.1.2.2.1.block b hb
  have := le_alignSize (16 * cap)
  exact ⟨by omega, b, hb, hba, by simp only [Hole.stop]; omega⟩

/-- **The run's fixed facts**: the template and its callees' contracts, the frame's bound, the windows, the
precondition and the allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (top : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live : List Hole) (τ : Nat) (xs ys : List (Word × Word))
    (bx by' : List Hole) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  haff : AffSpecT env p L.allocateFirstFit.idx
  hcpy : MemcpyGH env p L.memcpy.idx needC
  hhalt : HaltH env p L.halt.idx
  stk : env.stackLimit.toNat + 96 + needC ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  pre : VPre env xs ys bx by' live R0 m0
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ h.list.hi ≤ τ

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {xs ys : List (Word × Word)}
  {bx by' : List Hole}

/-- **The headers' bytes**: readable and `OffFree`, below `2^32`. -/
theorem Fx.hdr_facts (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') :
    inWindow (R0 .x11) 48 = true ∧ ((R0 .x11).toNat + 48 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (R0 .x11).toNat) ∧
      OffFree env live (R0 .x11) 48 := by
  obtain ⟨h8, -, -, -, hr, ho, -⟩ := F.pre
  have e1 : (R0 .x11).toNat / 8 * 8 = (R0 .x11).toNat := by omega
  have e2 : ((R0 .x11).toNat + 48 + 7) / 8 * 8 = (R0 .x11).toNat + 48 := by omega
  rcases hr with hr | ⟨hw, hr⟩
  · simp only [vecB, GenF.Layouts.Vec.byteSize] at hr; omega
  simp only [vecB, GenF.Layouts.Vec.byteSize] at hw hr ho
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left] at hw
  rw [e1, e2, F.hsp] at hr
  exact ⟨hw, hr, ho⟩

theorem Fx.hdr_lt (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') : (R0 .x11).toNat + 48 ≤ 0xc0000000 := by
  have := inWindow_iff.1 F.hdr_facts.1
  omega

/-- **A word of the headers is not written** by a step of the run. -/
theorem Fx.hdr_not (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {y : Word}
    (h1 : (R0 .x11).toNat ≤ y.toNat) (h2 : y.toNat < (R0 .x11).toNat + 48) : ¬ StepW env live top y := by
  obtain ⟨_, hA0, -⟩ := F.hheap
  obtain ⟨-, hs, ho⟩ := F.hdr_facts
  exact Concat.not_stepW_in hA0 hs ho h1 h2

/-- **The headers are kept** by a memory written only where `StepW` says. -/
theorem Fx.hdr_kept (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {c : Nat} (hc : c + 8 ≤ 48) :
    M.getMem (R0 .x11 + BitVec.ofNat 64 c) = m0.getMem (R0 .x11 + BitVec.ofNat 64 c) := by
  have hl := F.hdr_lt
  have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
  exact hf _ (F.hdr_not (by omega) (by omega))

/-- **A word of the headers is in a window.** -/
theorem Fx.hdr_win (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {c : Nat} (hc : c + 8 ≤ 48) :
    inWindow (R0 .x11 + BitVec.ofNat 64 c) 8 = true := by
  have hw := inWindow_iff.1 F.hdr_facts.1
  have hl := F.hdr_lt
  have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by rw [e]; omega)

/-- `xs` as a source, at entry. -/
theorem Fx.xs_at (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') :
    ∃ P : Word, m0.getMem (R0 .x11 + BitVec.ofNat 64 8) = P ∧
      m0.getMem (R0 .x11 + BitVec.ofNat 64 16) = BitVec.ofNat 64 xs.length ∧
      xs.length < 2 ^ 64 ∧ P.toNat + 16 * xs.length < 2 ^ 64 ∧
      (∀ t (ht : t < xs.length), EAtH m0 (P + BitVec.ofNat 64 (16 * t)) xs[t]) ∧
      (xs ≠ [] → P.toNat % 8 = 0 ∧ ∃ b ∈ live, b.addr = P.toNat ∧ P.toNat + 16 * xs.length ≤ b.stop) := by
  obtain ⟨-, hx, -, hb, -⟩ := F.pre
  obtain ⟨h, hA, -⟩ := F.hheap
  exact evec_src hx (fun b h => hb b (List.mem_append_left _ h)) hA

/-- `ys` as a source, at entry. -/
theorem Fx.ys_at (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') :
    ∃ P : Word, m0.getMem (R0 .x11 + BitVec.ofNat 64 32) = P ∧
      m0.getMem (R0 .x11 + BitVec.ofNat 64 40) = BitVec.ofNat 64 ys.length ∧
      ys.length < 2 ^ 64 ∧ P.toNat + 16 * ys.length < 2 ^ 64 ∧
      (∀ t (ht : t < ys.length), EAtH m0 (P + BitVec.ofNat 64 (16 * t)) ys[t]) ∧
      (ys ≠ [] → P.toNat % 8 = 0 ∧ ∃ b ∈ live, b.addr = P.toNat ∧ P.toNat + 16 * ys.length ≤ b.stop) := by
  obtain ⟨-, -, hy, hb, -⟩ := F.pre
  obtain ⟨h, hA, -⟩ := F.hheap
  have := evec_src hy (fun b h => hb b (List.mem_append_right _ h)) hA
  simp only [GenF.Layouts.Vec.byteSize, addK_addK] at this
  exact this

/-- **The total in bytes is at most `isize::MAX`.** -/
theorem Fx.total_le (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') :
    16 * (xs.length + ys.length) ≤ 2 ^ 63 - 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := F.pre
  simpa [eB, GenF.Layouts.E.byteSize] using h

end Fx

end Rv64mc.ProofF.Runtime.ConcatVec
