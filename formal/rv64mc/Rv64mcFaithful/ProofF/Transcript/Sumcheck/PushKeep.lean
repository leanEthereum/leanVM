/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.PushKeep

  **What the point's push keeps** (labels 436 to 438): the code stores the challenge into the point's buffer and the
  point's length at `0x98`; the write set `WQ` (the point's buffer, the slot `0x98`) is inside the entry's write set
  (the buffer is a block in use that is not one of the entry's) and misses the frame's other words, the allocator's
  state, the equalities, the transcript and every other block in use.

  ## Main definitions

  * `WQ`: the push's write set

  ## Main results

  * `unwritten_lv`, `wQ_wrU`, `wQ_s`, `wQ_static`, `Fx.pushQ`, `Eqs.pushQ`, `HpP.pushQ`, `Poly.pushQ`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.CallKeep

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.ProofF.Runtime.FromElemOpt (Unwritten)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **The push's write set**: the point's buffer at `Q` (`n` elements), the slot `0x98`. -/
def WQ (X : Ctx) (Q y : Word) : Prop :=
  (Q.toNat ≤ y.toNat ∧ y.toNat < Q.toNat + 16 * X.n) ∨ y = X.at_ 0x98

/-- `unwritten_of` over a ghost whose blocks include `live`. -/
theorem unwritten_lv {env : EnvH} {live lv : List Hole} {g : LHeap} (hg : GhostOk env.alloc g lv)
    (hl : ∀ b ∈ live, b ∈ lv) {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat}
    (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ (regs .x2).toNat ≤ a.toNat) (ho : OffFree env live a n) :
    Unwritten env live regs m a n := by
  have hao := env.alloc_ok.2.2.1
  intro y h1 h2 hw
  rcases hw with ⟨hw1, hw2⟩ | hw | ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
  · omega
  · exact hw
  · rcases ho with ho | ⟨-, ho⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · have hk := hg.2.2.1.block b (hl b hb)
      rw [hg.1, hg.2.1] at hk
      simp only [Hole.stop] at hk
      omega
  · rcases ho with ho | ⟨ho, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact hw3 ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- The equalities are outside the entry's write set, over a ghost whose blocks include the entry's. -/
theorem eqsU_lv {r : Reg → Word} {M : MachineState} (F : Fr X r M) {g : LHeap} {lv : List Hole}
    (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) :
    Unwritten X.env X.live X.regs X.m (X.regs .x15) (24 * X.n) := by
  have hP := F.1
  rcases Nat.eq_zero_or_pos X.n with h0 | hpos
  · intro y h1 h2; rw [h0] at h2; omega
  have hw := (eqs_win hP).resolve_left (by omega)
  obtain ⟨-, -, -, -, -, -, ⟨hR, hO, -⟩, -⟩ := hP
  simp only [GenF.Layouts.OptionE.byteSize] at hR hO
  unfold Ctx.n at hw hpos ⊢
  refine unwritten_lv hg hl ?_ hO
  rcases hR with h | ⟨-, h | h⟩
  · omega
  · left; omega
  · right; omega

section
variable (O : X.Ok need) {Q : Word} {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv)
  (hl : ∀ b ∈ X.live, b ∈ lv) (hQ : X.pb Q ∈ lv) (hQl : X.pb Q ∉ X.live)
include O hg hl hQ hQl

theorem wQ_wrU {r : Reg → Word} {M : MachineState} (F : Fr X r M) {y : Word} (h : WQ X Q y) : WrU X y := by
  rcases h with ⟨h1, h2⟩ | rfl
  · have := le_alignSize (16 * X.n)
    exact heapW_of_mem hg hQ hQl hl (by unfold Ctx.pb; exact h1)
      (by unfold Ctx.pb; simp only [GenF.Layouts.E.byteSize]; omega)
  · exact loc_wrU O F (loc_at O (by decide))

omit hl hQl in
theorem wQ_s {y : Word} (h : WQ X Q y) : y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := by
  have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  rcases h with ⟨h1, h2⟩ | rfl
  · have hk := hg.2.2.1.block _ hQ
    rw [hg.1, hg.2.1] at hk
    have := le_alignSize (16 * X.n)
    unfold Ctx.pb at hk; simp only [Hole.stop, GenF.Layouts.E.byteSize] at hk
    omega
  · have := O.at_toNat (o := 0x98) (by decide); omega

omit hl hQl in
theorem wQ_static {y : Word} (h : WQ X Q y) :
    y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat := by
  have := O.room'; have := X.env.layout; have := X.env.alloc_ok
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts; unfold WinFacts at hwf
  rcases h with ⟨h1, h2⟩ | rfl
  · have hk := hg.2.2.1.block _ hQ
    rw [hg.1, hg.2.1] at hk
    have := le_alignSize (16 * X.n)
    unfold Ctx.pb at hk; simp only [Hole.stop, GenF.Layouts.E.byteSize] at hk
    omega
  · have := O.at_toNat (o := 0x98) (by decide); omega

omit hl hQl in
/-- A frame slot other than `0x98` is outside `WQ`. -/
theorem slot_wQ {o : Nat} (ho : o < 0x150) (h98 : o ≠ 0x98) : ¬ WQ X Q (X.at_ o) := by
  have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  rintro (⟨h1, h2⟩ | h)
  · have hk := hg.2.2.1.block _ hQ
    rw [hg.1, hg.2.1] at hk
    have := le_alignSize (16 * X.n)
    have := O.at_toNat ho
    unfold Ctx.pb at hk; simp only [Hole.stop, GenF.Layouts.E.byteSize] at hk
    omega
  · exact at_ne O ho (by decide) h98 h

omit hl hQl in
/-- A word of another block in use is outside `WQ`. -/
theorem blk_wQ {b : Hole} (hb : b ∈ lv) (hbQ : b ≠ X.pb Q) {y : Word} (h1 : b.addr ≤ y.toNat)
    (h2 : y.toNat < b.addr + b.size) : ¬ WQ X Q y := by
  have hk := hg.2.2.1.block _ hb
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  rintro (⟨h3, h4⟩ | rfl)
  · have := le_alignSize (16 * X.n)
    exact hbQ (hg.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hQ)
      (x := y.toNat) (by simp only [Hole.Mem, Hole.stop]; omega)
      (by unfold Ctx.pb; simp only [Hole.Mem, Hole.stop, GenF.Layouts.E.byteSize]; omega))
  · have := O.at_toNat (o := 0x98) (by decide); omega

variable {M M' : MachineState} (hf : FrameW (WQ X Q) M M')
include hf

omit hl hQl in
theorem Fx.pushQ (h : Fx X M) : Fx X M' := by
  obtain ⟨h0, h8, h10, h18, h20, h28, h30, h38, h58, h68⟩ := h
  exact ⟨(hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h0,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h8,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h10,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h18,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h20,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h28,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h30,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h38,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h58,
    (hf _ (slot_wQ O hg hQ (by decide) (by decide))).trans h68⟩

theorem Eqs.pushQ {r : Reg → Word} {M₀ : MachineState} (F : Fr X r M₀) (hE : Eqs X M) : Eqs X M' :=
  eqs_keep F.1 (fun y h1 h2 => hf y fun h => eqsU_lv F hg hl y h1 h2 (wQ_wrU O hg hl hQ hQl F h)) hE

omit hl hQl in
theorem allocAt_pushQ (hA : AllocAt X.env.alloc M g lv) : AllocAt X.env.alloc M' g lv := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have := O.room'
  refine Auto.allocAt_frame hA hf fun a ha => ?_
  rcases ha with ⟨h1, h2⟩ | rfl
  · have hk := hg.2.2.1.block _ hQ
    rw [hg.1, hg.2.1] at hk
    have := le_alignSize (16 * X.n)
    unfold Ctx.pb at hk; simp only [Hole.stop, GenF.Layouts.E.byteSize] at hk
    exact Auto.keepA_live hA.1 (by omega) hQ
      (by unfold Ctx.pb; simp only [Hole.Mem, Hole.stop, GenF.Layouts.E.byteSize]; omega)
  · have := O.at_toNat (o := 0x98) (by decide)
    exact Auto.keepA_out hA.1 (by omega)

end

end Rv64mc.ProofF.Transcript.Sumcheck
