/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Frame

  **What a run that writes only the frame's local words keeps** (`sp .. sp + 0xe8`, below the saves): the frame
  (`Fr`), the transcript (`Tr`), the equalities (`Eqs`), the allocator in memory; and the equalities against any
  run that misses their bytes. Every part ends its run with stores
  to these words; this is their frame lemma, once.

  ## Main definitions

  * `Loc`: the frame's local words; `WrU`: the entry's write set but `Out`; `WrT`: but the slot

  ## Main results

  * `eqs_win`, `eqs_keep`, `eqsU`: the equalities' window, kept by any run that misses them, unwritten at the
    entry
  * `at_lit`, `at_ne`, `at_ne_A`, `rd_slot`, `loc_at`, `Fr.loc`, `Tr.loc`, `Eqs.loc`,
    `allocAt_loc`: runs writing only `Loc`
  * `wrU_wr`, `loc_wrU`, `Fr.keepU`, `Tr.keepU`, `Eqs.keepU`: runs inside the entry's write set (`WrU`)
  * `wrT_wr`, `Fr.keepT`, `Eqs.keepT`: runs that also write the transcript (`WrT`)
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.OkExit

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.ProofF.Runtime.FromElemOpt (Unwritten unwritten_of)

variable {X : Ctx} {need : Nat}

/-! ## The equalities -/

/-- **The equalities' `24 n` bytes lie in a window** (or there is no round). -/
theorem eqs_win (hP : Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m) :
    X.n = 0 ∨ (X.regs .x15).toNat + 24 * X.n ≤ 0xc0000000 := by
  obtain ⟨-, -, -, -, -, -, ⟨hR, -⟩, -⟩ := hP
  rcases hR with h | ⟨h, -⟩
  · simp only [GenF.Layouts.OptionE.byteSize] at h; unfold Ctx.n; omega
  · rw [inWindow_iff, BitVec.toNat_ofNat] at h
    simp only [GenF.Layouts.OptionE.byteSize] at h
    unfold Ctx.n
    right
    have := (X.regs .x15).isLt
    rcases h with h | h <;>
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega

/-- **The equalities are kept** by any run that keeps their `24 n` bytes. -/
theorem eqs_keep (hP : Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m) {M M' : MachineState}
    (h : ∀ y : Word, (X.regs .x15).toNat ≤ y.toNat → y.toNat < (X.regs .x15).toNat + 24 * X.n →
      M'.getMem y = M.getMem y) (hE : Eqs X M) : Eqs X M' := by
  intro j hj
  have hw := eqs_win hP
  have e : ∀ o, o < 24 → (X.eqAt j + BitVec.ofNat 64 o).toNat = (X.regs .x15).toNat + 24 * j + o := fun o ho => by
    unfold Ctx.eqAt
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have k : ∀ o, o < 24 → M'.getMem (X.eqAt j + BitVec.ofNat 64 o) = M.getMem (X.eqAt j + BitVec.ofNat 64 o) :=
    fun o ho => h _ (by rw [e o ho]; omega) (by rw [e o ho]; omega)
  have hj' := hE j hj
  cases hx : X.eqs[j] with
  | none =>
    rw [hx] at hj'
    exact (k 0 (by decide)).trans hj'
  | some v =>
    rw [hx] at hj'
    obtain ⟨h1, h2, h3⟩ := hj'
    refine ⟨(k 0 (by decide)).trans h1, ?_, ?_⟩
    · simp only [GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0, BitVec.add_assoc, BitVec.reduceAdd] at h2 ⊢
      exact (k 8 (by decide)).trans h2
    · simp only [GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd] at h3 ⊢
      exact (k 16 (by decide)).trans h3

/-- **The equalities are outside the entry's write set** (its `Out` aside). -/
theorem eqsU (hP : Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m) {g : LHeap}
    (hg : GhostOk X.env.alloc g X.live) : Unwritten X.env X.live X.regs X.m (X.regs .x15) (24 * X.n) := by
  rcases Nat.eq_zero_or_pos X.n with h0 | hpos
  · intro y h1 h2; rw [h0] at h2; omega
  have hw := (eqs_win hP).resolve_left (by omega)
  obtain ⟨-, -, -, -, -, -, ⟨hR, hO, -⟩, -⟩ := hP
  simp only [GenF.Layouts.OptionE.byteSize] at hR hO
  unfold Ctx.n at hw hpos ⊢
  refine unwritten_of hg ?_ hO
  rcases hR with h | ⟨-, h | h⟩
  · omega
  · left; omega
  · right; omega

/-! ## The frame's local words -/


/-- **The frame's local words**: `sp .. sp + 0xe8`, below the thirteen saves. -/
def Loc (X : Ctx) (y : Word) : Prop := X.sp.toNat ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xe8

/-- **A frame slot as the executor writes it**, `top` plus a literal. -/
theorem at_lit (X : Ctx) {o k : Nat} (h : (0xfffffffffffffeb0 + o) % 2 ^ 64 = k) :
    X.top + BitVec.ofNat 64 k = X.at_ o := by
  rw [Ctx.at_eq]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Two frame slots at distinct offsets. -/
theorem at_ne (O : X.Ok need) {o o' : Nat} (ho : o < 0x150) (ho' : o' < 0x150) (h : o ≠ o') : X.at_ o ≠ X.at_ o' :=
  Tactic.ne_of_toNat (by rw [O.at_toNat ho, O.at_toNat ho']; omega)

/-- A frame slot is not the allocator's static. -/
theorem at_ne_A (O : X.Ok need) {o : Nat} (ho : o < 0x150) : X.at_ o ≠ allocA := by
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [O.alloc]; rfl
  have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  exact Tactic.ne_of_toNat (by rw [O.at_toNat ho, hAd]; omega)

/-- **A read of a frame slot through stores** to other frame slots and to the allocator's `used`. -/
macro "rd_slot" O:term : tactic => `(tactic| simp (disch := first
  | (apply at_ne $O <;> decide)
  | (apply at_ne_A $O; decide)) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])

theorem loc_at (O : X.Ok need) {o : Nat} (ho : o < 0xe8) : Loc X (X.at_ o) := by
  unfold Loc; rw [O.at_toNat (by omega), O.sp_toNat]; omega

/-- **The frame is kept** by a run writing only `Loc`. -/
theorem Fr.loc (O : X.Ok need) {r r' : Reg → Word} {M M' : MachineState} (F : Fr X r M)
    (hf : FrameW (Loc X) M M') (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨hPre, hx2t, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hroom := O.room'
  have hsp := O.sp_toNat
  have hsv : ∀ o, 0xe8 ≤ o → o < 0x150 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hf _ fun h => by have := O.at_toNat h2; unfold Loc at h; omega
  have hW : ∀ y, Loc X y → X.Wr y := fun y h => HeapW.stack (by unfold Loc at h; omega)
    (by unfold Loc at h; rw [hx2t]; omega)
  exact ⟨hPre, hx2t, r2, (hsv _ (by omega) (by omega)).trans s1, (hsv _ (by omega) (by omega)).trans s2,
    (hsv _ (by omega) (by omega)).trans s3, (hsv _ (by omega) (by omega)).trans s4,
    (hsv _ (by omega) (by omega)).trans s5, (hsv _ (by omega) (by omega)).trans s6,
    (hsv _ (by omega) (by omega)).trans s7, (hsv _ (by omega) (by omega)).trans s8,
    (hsv _ (by omega) (by omega)).trans s9, (hsv _ (by omega) (by omega)).trans s10,
    (hsv _ (by omega) (by omega)).trans s11, (hsv _ (by omega) (by omega)).trans s12,
    (hsv _ (by omega) (by omega)).trans s13, hFr.trans hf hW,
    X.env.static_frameW hSt hf fun a ha => by unfold Loc at ha; have := X.env.layout; omega, hc.trans hcd⟩

/-- **The transcript is kept** by a run writing only `Loc`. -/
theorem Tr.loc (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {t : Model.TState}
    {M M' : MachineState} (T : Tr X t M) (hf : FrameW (Loc X) M M') : Tr X t M' := by
  have hroom := O.room'
  have hsp := O.sp_toNat
  have hAst := C.ast
  have hQs := C.qs
  have hQ8 := C.q8
  have hT8 := T.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hT8
  have hq : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := T.2
  have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := hf _ fun h => by
    unfold Loc at h
    simp only [GenF.Layouts.Transcript.proof] at h
    rw [toNat_add_ofNat (by omega)] at h
    omega
  refine ⟨T.1.keep hf (fun x h1 h2 h => ?_) (fun x h1 h2 h => ?_) fun b hb x h1 h2 h => ?_, hpa.trans T.2⟩
  · unfold Loc at h; simp only [GenF.Layouts.Transcript.byteSize] at h2; omega
  · unfold Loc at h; rw [hq] at h1 h2; simp only [GenF.Layouts.Proof.byteSize] at h2; omega
  · unfold Loc at h; have := T.1.proof.heap b hb; unfold InHeapB at this
    have := X.env.alloc_ok; have := X.env.layout; have := O.win.winFacts; unfold WinFacts at this; omega

/-- **The equalities are kept** by a run writing only `Loc`. -/
theorem Eqs.loc (O : X.Ok need) {r : Reg → Word} {M₀ : MachineState} (F : Fr X r M₀) {g : LHeap}
    (hg : GhostOk X.env.alloc g X.live) {M M' : MachineState} (hE : Eqs X M) (hf : FrameW (Loc X) M M') :
    Eqs X M' := by
  have hU := eqsU F.1 hg
  have hsp := O.sp_toNat
  have hroom := O.room'
  refine eqs_keep F.1 (fun y h1 h2 => hf y fun h => hU y h1 h2 (HeapW.stack ?_ ?_)) hE
  · unfold Loc at h; omega
  · unfold Loc at h; rw [F.2.1]; omega

/-- **The allocator is kept** by a run writing only `Loc`. -/
theorem allocAt_loc (O : X.Ok need) {M M' : MachineState} {h : LHeap} {lv : List Hole}
    (hA : AllocAt X.env.alloc M h lv) (hf : FrameW (Loc X) M M') : AllocAt X.env.alloc M' h lv := by
  have hsp := O.sp_toNat
  have hroom := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  exact Auto.allocAt_frame hA hf fun a ha => Auto.keepA_out hA.1 (by unfold Loc at ha; omega)

/-! ## Runs inside the entry's write set -/

/-- The entry's write set but `Out`. -/
abbrev WrU (X : Ctx) : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

theorem wrU_wr {y : Word} (h : WrU X y) : X.Wr y := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem loc_wrU (O : X.Ok need) {r : Reg → Word} {M : MachineState} (F : Fr X r M) {y : Word} (h : Loc X y) :
    WrU X y := by
  have := O.sp_toNat; have := O.room'
  unfold Loc at h
  exact HeapW.stack (by omega) (by rw [F.2.1]; omega)

/-- **The frame is kept** by a run inside the entry's write set (`Out` aside) that misses the saves. -/
theorem Fr.keepU (O : X.Ok need) {r r' : Reg → Word} {M M' : MachineState} (F : Fr X r M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ y, W y → WrU X y)
    (hs : ∀ y, W y → y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat) (hst : X.env.Static M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨hPre, hx2t, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, -, hcd⟩ := F
  have hsv : ∀ o, 0xe8 ≤ o → o < 0x150 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hf _ fun h => by have := hs _ h; have := O.at_toNat h2; have := O.room'; omega
  exact ⟨hPre, hx2t, r2, (hsv _ (by omega) (by omega)).trans s1, (hsv _ (by omega) (by omega)).trans s2,
    (hsv _ (by omega) (by omega)).trans s3, (hsv _ (by omega) (by omega)).trans s4,
    (hsv _ (by omega) (by omega)).trans s5, (hsv _ (by omega) (by omega)).trans s6,
    (hsv _ (by omega) (by omega)).trans s7, (hsv _ (by omega) (by omega)).trans s8,
    (hsv _ (by omega) (by omega)).trans s9, (hsv _ (by omega) (by omega)).trans s10,
    (hsv _ (by omega) (by omega)).trans s11, (hsv _ (by omega) (by omega)).trans s12,
    (hsv _ (by omega) (by omega)).trans s13, hFr.trans hf fun y h => wrU_wr (hW y h), hst, hc.trans hcd⟩

/-- **The transcript is kept** by a run inside the entry's write set (`Out` aside). -/
theorem Tr.keepU (C : Cx X.env X.live X.bs X.top X.regs X.m) {t : Model.TState} {M M' : MachineState}
    (T : Tr X t M) {W : Word → Prop} (hf : FrameW W M M') (hW : ∀ y, W y → WrU X y) : Tr X t M' := by
  have hT8 := T.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hT8
  have hq : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := T.2
  have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := hf _ fun h => C.uT _
    (by simp only [GenF.Layouts.Transcript.proof]; rw [toNat_add_ofNat (by omega)]; omega)
    (by simp only [GenF.Layouts.Transcript.proof]; rw [toNat_add_ofNat (by omega)]; omega) (hW _ h)
  refine ⟨T.1.keep hf (fun x h1 h2 h => C.uT x h1 (by simpa using h2) (hW x h)) (fun x h1 h2 h => ?_)
    fun b hb x h1 h2 h => ?_, hpa.trans T.2⟩
  · rw [hq] at h1 h2
    exact C.uQ x (by have := C.q8; omega) (by simpa using h2) (hW x h)
  · have hb' := T.1.proof.heap b hb
    unfold InHeapB at hb'
    have := X.env.alloc_ok.2.2.1; have := X.env.layout
    rcases hW x h with h' | h' | h' | ⟨-, -, hp⟩
    · omega
    · exact h'
    · omega
    · exact hp ⟨b, C.bl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The equalities are kept** by a run inside the entry's write set (`Out` aside). -/
theorem Eqs.keepU {r : Reg → Word} {M₀ : MachineState} (F : Fr X r M₀) {g : LHeap}
    (hg : GhostOk X.env.alloc g X.live) {M M' : MachineState} (hE : Eqs X M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ y, W y → WrU X y) : Eqs X M' :=
  eqs_keep F.1 (fun y h1 h2 => hf y fun h => eqsU F.1 hg y h1 h2 (hW y h)) hE

/-! ## Runs that also write the transcript -/

/-- The entry's write set but the slot: `WrU` and the transcript's 360 bytes. -/
def WrT (X : Ctx) (y : Word) : Prop :=
  WrU X y ∨ ((X.regs .x11).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

theorem wrT_wr {y : Word} (h : WrT X y) : X.Wr y :=
  h.elim wrU_wr fun h => HeapW.out (.inr h)

/-- **The frame is kept** by a run inside the entry's write set but the slot, missing the saves. -/
theorem Fr.keepT (O : X.Ok need) {r r' : Reg → Word} {M M' : MachineState} (F : Fr X r M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ y, W y → WrT X y)
    (hs : ∀ y, W y → y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat) (hst : X.env.Static M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨hPre, hx2t, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, -, hcd⟩ := F
  have hsv : ∀ o, 0xe8 ≤ o → o < 0x150 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hf _ fun h => by have := hs _ h; have := O.at_toNat h2; have := O.room'; omega
  exact ⟨hPre, hx2t, r2, (hsv _ (by omega) (by omega)).trans s1, (hsv _ (by omega) (by omega)).trans s2,
    (hsv _ (by omega) (by omega)).trans s3, (hsv _ (by omega) (by omega)).trans s4,
    (hsv _ (by omega) (by omega)).trans s5, (hsv _ (by omega) (by omega)).trans s6,
    (hsv _ (by omega) (by omega)).trans s7, (hsv _ (by omega) (by omega)).trans s8,
    (hsv _ (by omega) (by omega)).trans s9, (hsv _ (by omega) (by omega)).trans s10,
    (hsv _ (by omega) (by omega)).trans s11, (hsv _ (by omega) (by omega)).trans s12,
    (hsv _ (by omega) (by omega)).trans s13, hFr.trans hf fun y h => wrT_wr (hW y h), hst, hc.trans hcd⟩

/-- **The equalities are kept** by a run inside the entry's write set but the slot (`InputOk` keeps them apart
from the transcript). -/
theorem Eqs.keepT {r : Reg → Word} {M₀ : MachineState} (F : Fr X r M₀) {g : LHeap}
    (hg : GhostOk X.env.alloc g X.live) {M M' : MachineState} (hE : Eqs X M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ y, W y → WrT X y) : Eqs X M' := by
  have hap := F.1.2.2.2.2.2.2.1.2.2
  refine eqs_keep F.1 (fun y h1 h2 => hf y fun h => ?_) hE
  rcases hW y h with h | ⟨h3, h4⟩
  · exact eqsU F.1 hg y h1 h2 h
  · rcases hap with h0 | hap
    · unfold Ctx.n at h2; simp only [GenF.Layouts.OptionE.byteSize] at h0; omega
    · unfold Rv64mc.Spec.Transcript.Apart at hap
      simp only [GenF.Layouts.OptionE.byteSize, GenF.Layouts.Transcript.byteSize] at hap h4
      unfold Ctx.n at h2
      omega

end Rv64mc.ProofF.Transcript.Sumcheck
