/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.P2Post

  **R2's returns, by the words the stores leave**: the `Ok` at label 122 (`ok_post`: `absorb`'s push into the empty
  queue, the header and the value in the slot) and the `Err` at labels 127 and 139 (`err_post0`, `err_postF`: the
  niche and `StreamExhausted` in the slot, the samples' buffer freed unless empty), each as `Fr` and `ReadOodC`'s heap
  post for `epi`.

  ## Main definitions

  * `okMem`, `okFin`, `SR`, `errMem`

  ## Main results

  * `restK_zero`, `restK_zero_none`, `okMem_eq`, `ok_post`
  * `errMem_rg`, `errMem_words`, `err_spec`, `err_post0`, `err_postF`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.P2Lemmas

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.TranscriptStep (base base_ne slot_addr nextScalar_noDuplex nextScalar_push run_none)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-! ## The Model -/

theorem restK_zero {zs : List E} {t t₂ : Model.TState} {v : E} (h : Model.TM.nextScalar.run t = some (v, t₂)) :
    (restK 0 zs).run t = some ((zs, v), t₂) := by
  simp [restK, Model.TM.samples, h]

theorem restK_zero_none {zs : List E} {t : Model.TState} (h : Model.TM.nextScalar.run t = none) :
    (restK 0 zs).run t = none := by
  simp [restK, Model.TM.samples, h]

/-! ## The `Ok` -/

/-- **The memory at label 122**, as the executor leaves it: `absorb`'s four stores into the slot of the count `c`
loaded at label 98, then the `Ok`'s header and value in the slot `s`. -/
abbrev okMem (M : MachineState) (a s : Word) (w9 w19 w20 w21 w22 : Word) : MachineState :=
  ((((((((M.setMem (a + (M.getMem (a + 320#64) <<< 4 + M.getMem (a + 320#64) <<< 3) + 224#64) w21).setMem
    (a + (M.getMem (a + 320#64) <<< 4 + M.getMem (a + 320#64) <<< 3) + 232#64) w22).setMem
    (a + (M.getMem (a + 320#64) <<< 4 + M.getMem (a + 320#64) <<< 3) + 240#64) 1#64).setMem (a + 320#64)
    ((M.setMem (a + (M.getMem (a + 320#64) <<< 4 + M.getMem (a + 320#64) <<< 3) + 224#64) w21).getMem
      (a + 320#64) + 1#64)).setMem s w20).setMem (s + 8#64) w19).setMem (s + 16#64) w9).setMem (s + 24#64)
    w21).setMem (s + 32#64) w22

/-- **The same memory with the count `0`**: `Proof.Transcript.pushMem` into slot `0`, then the slot's stores. -/
abbrev okFin (M : MachineState) (a s : Word) (w9 w19 w20 c0 c1 : Word) : MachineState :=
  (((((Proof.Transcript.pushMem M a 0 c0 c1 1#64).setMem s w20).setMem (s + 8#64) w19).setMem (s + 16#64)
    w9).setMem (s + 24#64) c0).setMem (s + 32#64) c1

theorem okMem_eq {M : MachineState} {a s w9 w19 w20 w21 w22 : Word} (hc : M.getMem (a + 320#64) = 0#64)
    (ha : a.toNat + 360 < 2 ^ 64) : okMem M a s w9 w19 w20 w21 w22 = okFin M a s w9 w19 w20 w21 w22 := by
  unfold okMem
  rw [hc, slot_addr a 0 224, slot_addr a 0 232, slot_addr a 0 240,
    MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 360) ha (by decide) (by decide) (by decide)),
    hc]

/-- **The slot's five words** after its stores. -/
theorem okFin_slot {M : MachineState} {a s w9 w19 w20 c0 c1 : Word} (hs : s.toNat + 40 < 2 ^ 64) :
    (okFin M a s w9 w19 w20 c0 c1).getMem s = w20 ∧ (okFin M a s w9 w19 w20 c0 c1).getMem (s + 8#64) = w19 ∧
      (okFin M a s w9 w19 w20 c0 c1).getMem (s + 16#64) = w9 ∧
      (okFin M a s w9 w19 w20 c0 c1).getMem (s + 24#64) = c0 ∧
      (okFin M a s w9 w19 w20 c0 c1).getMem (s + 32#64) = c1 := by
  have e : ∀ k, k < 40 → (s + BitVec.ofNat 64 k).toNat = s.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have ne : ∀ j k, j < 40 → k < 40 → j ≠ k → s + BitVec.ofNat 64 j ≠ s + BitVec.ofNat 64 k := fun j k hj hk h =>
    Tactic.ne_of_toNat (by rw [e j hj, e k hk]; omega)
  have ne0 : ∀ k, 0 < k → k < 40 → s ≠ s + BitVec.ofNat 64 k := fun k h0 hk =>
    Tactic.ne_of_toNat (by rw [e k hk]; omega)
  unfold okFin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne0 32 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne0 24 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne0 16 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne0 8 (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 8 32 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 8 24 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 8 16 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 16 32 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 16 24 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 24 32 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

/-- The slot's 40 bytes. -/
def SR (s : Word) (y : Word) : Prop := s.toNat ≤ y.toNat ∧ y.toNat < s.toNat + 40

/-- **The slot's stores** write only the slot. -/
theorem okFin_frame {M : MachineState} {a s w9 w19 w20 c0 c1 : Word} (hs : s.toNat + 40 < 2 ^ 64) :
    FrameW (SR s) (Proof.Transcript.pushMem M a 0 c0 c1 1#64) (okFin M a s w9 w19 w20 c0 c1) := by
  have e : ∀ k, k < 40 → SR s (s + BitVec.ofNat 64 k) := fun k hk => by
    unfold SR; rw [toNat_add_ofNat (by omega)]; omega
  exact (((((FrameW.refl _ _).setMem ⟨le_rfl, by omega⟩).setMem (e 8 (by decide))).setMem
    (e 16 (by decide))).setMem (e 24 (by decide))).setMem (e 32 (by decide))

variable {X : Ctx} {top : Word}

/-- **The `Ok`'s stores** write only the region. -/
theorem okFin_rg (N : Nums X top) {M : MachineState} {w9 w19 w20 c0 c1 : Word} :
    FrameW (Rg X) M (okFin M (X.regs .x11) (X.regs .x10) w9 w19 w20 c0 c1) := by
  have hs : Rg X (X.regs .x10) := by
    have := N.sw; have := N.wf; unfold WinFacts at this; unfold Rg; omega
  have h1 := (FrameW.refl (Rg X) M).setMem (v := c0) (rg_tr N (k := 24 * 0 + 224) (by decide))
  have h2 := h1.setMem (v := c1) (rg_tr N (k := 24 * 0 + 232) (by decide))
  have h3 := h2.setMem (v := 1#64) (rg_tr N (k := 24 * 0 + 240) (by decide))
  have h4 := h3.setMem (v := BitVec.ofNat 64 0 + 1#64) (rg_tr N (k := 320) (by decide))
  have h5 := h4.setMem (v := w20) hs
  have h6 := h5.setMem (v := w19) (rg_slot N (k := 8) (by decide))
  have h7 := h6.setMem (v := w9) (rg_slot N (k := 16) (by decide))
  have h8 := h7.setMem (v := c0) (rg_slot N (k := 24) (by decide))
  exact h8.setMem (rg_slot N (k := 32) (by decide))

/-- **A buffer's `Vec` header**: the capacity, the pointer and the length words at `h`, from `BodyE`. -/
theorem evec_of_body {M : MachineState} {h : Word} {cap : Nat} {ptr : Word} {zs : List E} {bP : List Hole}
    (hB : BodyE M cap ptr zs bP) (hc : M.getMem h = BitVec.ofNat 64 cap) (hp : M.getMem (h + 8#64) = ptr)
    (hl : M.getMem (h + 16#64) = BitVec.ofNat 64 zs.length) (hcap : cap < 2 ^ 64) :
    EVecAtH M h (zs.map Model.limbs) bP := by
  obtain ⟨hle, hw, hbuf, hE⟩ := hB
  refine ⟨cap, ptr, bP, List.replicate zs.length [], ?_, hp, ?_, by simpa using hle, hcap, hw, hbuf, by simp,
    fun k hk hk' => ⟨hE.2 k hk, by simp⟩, by simp⟩
  · simpa [GenF.Layouts.Vec.cap] using hc
  · simpa using hl

/-- The argument `vars` as the word it came in. -/
theorem x12_eq (X : Ctx) : X.regs .x12 = BitVec.ofNat 64 X.vars := by
  apply BitVec.eq_of_toNat_eq; simp [Ctx.vars]

/-- The transcript's proof reference, kept by `absorb`'s push into slot `0`. -/
theorem push_proof {M : MachineState} {a c0 c1 : Word} (ha : a.toNat + 360 < 2 ^ 64) :
    (Proof.Transcript.pushMem M a 0 c0 c1 1#64).getMem (a + 328#64) = M.getMem (a + 328#64) := by
  unfold Proof.Transcript.pushMem
  rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl,
    MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 360) ha (by decide) (by decide) (by decide)),
    MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 360) ha (by decide) (by decide) (by decide)),
    MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 360) ha (by decide) (by decide) (by decide)),
    MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 360) ha (by decide) (by decide) (by decide))]

/-- **The `Ok` at label 122**: the frame, and `ReadOodPost`'s `some` arm under the heap post, the live set the
allocator's (the caller's blocks and the samples' buffer). -/
theorem ok_post (N : Nums X top) {zs : List E} {t' : Model.TState} {v : E} {r r' : Reg → Word}
    {M : MachineState} (h : S98 X zs t' v r M) (e2 : r' .x2 = X.sp) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    Fr X r' (okMem M (X.regs .x11) (X.regs .x10) (r .x9) (r .x19) (r .x20) (r .x21) (r .x22)) ∧
      HeapPost X.env.alloc X.live [] X.τ (readOodP X.vars) (fun live' => ReadOodPost X.env X.t X.bs X.live X.regs
        X.m (okMem M (X.regs .x11) (X.regs .x10) (r .x9) (r .x19) (r .x20) (r .x21) (r .x22)) live')
        (okMem M (X.regs .x11) (X.regs .x10) (r .x9) (r .x19) (r .x20) (r .x21) (r .x22)) := by
  obtain ⟨hFr, ⟨-, k9, -⟩, hlen, h21, h22, hv, hg, hnp, bP, ⟨b20, hB⟩, hHp, ⟨hT, hpa⟩, hRest⟩ := h
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hs40 : (X.regs .x10).toNat + 40 < 2 ^ 64 := by
    have := N.sw; have := N.wf; unfold WinFacts at this; omega
  have hcnt : M.getMem (X.regs .x11 + 320#64) = 0#64 := by
    rw [hT.count.1]; simp [hnp]
  rw [okMem_eq hcnt hAn, h21, h22, k9, b20]
  have hf := okFin_rg N (M := M) (w9 := X.regs .x12) (w19 := r .x19) (w20 := X.regs .x12)
    (c0 := (Model.limbs v).1) (c1 := (Model.limbs v).2)
  have hFr' := fr_keep N hFr hf (rg_fr N) (rg_static N hFr hf) (by simp only [okFin, MachineState.code_setMem]) e2
    e24 e25 e26 e27
  have hB' := body_keep N hB hHp hf
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := hp_keep N hHp hf
  -- the transcript: the push, then the slot's stores
  have hb4 : t'.sponge.nPending ≠ 4 := by omega
  have hbs : ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x11).toNat ∨
      (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := fun b hb => (N.bsa b hb).2.1
  obtain ⟨hrun, hT3⟩ := nextScalar_push (nextScalar_noDuplex (o := t'.streamOffset + 1) hT hb4) hbs hv hg
  rw [base_ne hb4] at hrun hT3
  rw [hnp] at hT3
  have hpa2 : proofAddr (Proof.Transcript.pushMem M (X.regs .x11) 0 (Model.limbs v).1 (Model.limbs v).2 1#64)
      (X.regs .x11) = proofAddr X.m (X.regs .x11) := (push_proof hAn).trans hpa
  have hq8 := N.q8
  have hqsa := N.qsa
  have hsa := N.sa
  have hT4 := hT3.keep (okFin_frame (w9 := X.regs .x12) (w19 := r .x19) (w20 := X.regs .x12) hs40)
    (fun x h1 h3 hx => by unfold SR at hx; simp only [GenF.Layouts.Transcript.byteSize] at h3; omega)
    (fun x h1 h3 hx => by
      rw [hpa2] at h1 h3; unfold SR at hx; simp only [GenF.Layouts.Proof.byteSize] at h3; omega)
    (fun b hb x h1 h3 hx => by have := N.bsa b hb; unfold SR at hx; omega)
  have hpa4 : proofAddr (okFin M (X.regs .x11) (X.regs .x10) (X.regs .x12) (r .x19) (X.regs .x12)
      (Model.limbs v).1 (Model.limbs v).2) (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
    refine Eq.trans ?_ hpa2
    unfold proofAddr
    refine okFin_frame hs40 _ fun hx => ?_
    unfold SR at hx
    simp only [GenF.Layouts.Transcript.proof] at hx
    rw [toNat_add_ofNat (by omega)] at hx
    omega
  obtain ⟨w0, w8, w16, w24, w32⟩ := okFin_slot (M := M) (a := X.regs .x11) (w9 := X.regs .x12) (w19 := r .x19)
    (w20 := X.regs .x12) (c0 := (Model.limbs v).1) (c1 := (Model.limbs v).2) hs40
  refine ⟨hFr', g, lv, hA, ⟨fun b hb _ => hperm.symm.subset (List.mem_append_right _ hb),
    fun b hb _ => (hA.1.2.2.1.stop_le_hi hb).trans hhi⟩, ?_⟩
  unfold ReadOodPost
  rw [show (Model.readOodRust (X.regs .x12).toNat readOodBits).run X.t = X.run from rfl, hRest, restK_zero hrun]
  refine ⟨bP, hperm, hfr, ?_, ?_, ?_, hT4, hpa4⟩
  · rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0 = X.regs .x10 from BitVec.add_zero _]
    refine evec_of_body hB' (w0.trans (x12_eq X)) w8 (w16.trans ?_) ?_
    · rw [x12_eq X, hlen]
    · have := (X.regs .x12).isLt; unfold Ctx.vars; omega
  · rw [show X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.VecEE.f0 + GenF.Layouts.Vec.cap) = X.regs .x10 from
      BitVec.add_zero _]
    exact w0
  · simp only [EAtH, GenF.Layouts.VecEE.f1, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero,
      BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨w24, w32⟩

/-! ## The `Err` -/

/-- **An `Err` stored in the slot `s`**: the niche, then the error's word `w` (`StreamExhausted` after labels 123 to
126). -/
abbrev errMem (M : MachineState) (s w : Word) : MachineState :=
  (M.setMem s 18446744073709551615#64).setMem (s + 8#64) w

theorem errMem_rg (N : Nums X top) {M : MachineState} {w : Word} :
    FrameW (Rg X) M (errMem M (X.regs .x10) w) := by
  have hs : Rg X (X.regs .x10) := by
    have := N.sw; have := N.wf; unfold WinFacts at this; unfold Rg; omega
  exact ((FrameW.refl _ _).setMem hs).setMem (rg_slot N (k := 8) (by decide))

theorem errMem_words (N : Nums X top) {M : MachineState} {w : Word} :
    (errMem M (X.regs .x10) w).getMem (X.regs .x10) = 18446744073709551615#64 ∧
      (errMem M (X.regs .x10) w).getMem (X.regs .x10 + 8#64) = w := by
  have hs : (X.regs .x10).toNat + 40 < 2 ^ 64 := by
    have := N.sw; have := N.wf; unfold WinFacts at this; omega
  refine ⟨?_, MachineState.getMem_setMem_eq⟩
  rw [MachineState.getMem_setMem_ne (Proof.Transcript.ne_add_self (n := 40) hs (by decide) (by decide)),
    MachineState.getMem_setMem_eq]

/-- `next_scalar` failed on an exhausted stream: no panic. -/
theorem not_fail_of {t' : Model.TState} (hPR : PRest X (restFail 0) t')
    (hn : t'.proof.stream[t'.streamOffset]? = none) : ¬ readOodFail X.vars X.t := fun hf => by
  obtain ⟨z, t₂, h1, h2⟩ := hPR.1 hf
  have h1' : some ([], t') = some (z, t₂) := h1
  cases h1'
  exact absurd h2.1 (by rw [hn]; decide)

/-- **`ReadOodPost`'s `none` arm** from the words the `Err` leaves, at the live set `live'` the caller's. -/
theorem err_spec {zs : List E} {t' : Model.TState} {M' : MachineState} {live' : List Hole}
    (hRest : Rest X (restK 0 zs) t') (hPR : PRest X (restFail 0) t')
    (hn : t'.proof.stream[t'.streamOffset]? = none) (hl : live'.Perm X.live)
    (w0 : M'.getMem (X.regs .x10) = 18446744073709551615#64) (w8 : M'.getMem (X.regs .x10 + 8#64) = 2#64) :
    ReadOodPost X.env X.t X.bs X.live X.regs X.m M' live' := by
  unfold ReadOodPost
  rw [show (Model.readOodRust (X.regs .x12).toNat readOodBits).run X.t = X.run from rfl, hRest,
    restK_zero_none (run_none hn)]
  refine ⟨hl, ?_, ?_, not_fail_of hPR hn⟩
  · rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset = X.regs .x10 from
      BitVec.add_zero _, w0]
  · unfold ErrWordOk
    rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0 = X.regs .x10 + 8#64 from rfl, w8]
    decide

/-- **The `Err` at label 127, no samples' buffer** (`vars = 0`): the frame and the heap post, the live set the
entry's. -/
theorem err_post0 (N : Nums X top) {zs : List E} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (h : S123 X zs t' r M) (hv0 : X.vars = 0) (e2 : r' .x2 = X.sp) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    Fr X r' (errMem M (X.regs .x10) 2#64) ∧
      HeapPost X.env.alloc X.live [] X.τ (readOodP X.vars) (fun live' => ReadOodPost X.env X.t X.bs X.live X.regs
        X.m (errMem M (X.regs .x10) 2#64) live') (errMem M (X.regs .x10) 2#64) := by
  obtain ⟨hFr, -, -, hn, bP, ⟨-, hB⟩, hHp, hRest, hPR⟩ := h
  have hf := errMem_rg N (M := M) (w := 2#64)
  obtain ⟨g, lv, hA, hperm, -, -⟩ := hp_keep N hHp hf
  have hbP : bP = [] := by
    rcases hB.2.2.1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hv0] at h; simp at h
  subst hbP
  obtain ⟨w0, w8⟩ := errMem_words N (M := M) (w := 2#64)
  refine ⟨fr_keep N hFr hf (rg_fr N) (rg_static N hFr hf) (by simp only [errMem, MachineState.code_setMem]) e2 e24
    e25 e26 e27, g, lv, hA,
    ⟨fun b hb _ => hperm.symm.subset hb, fun b hb hbl => absurd (hperm.subset hb) hbl⟩,
    err_spec hRest hPR hn hperm w0 w8⟩

/-- **`deallocate`'s write set** (a step's at the frame's `sp`, the samples' block gone) within the entry's. -/
theorem stepW_wr (N : Nums X top) {lv' : List Hole} (hl : ∀ c ∈ X.live, c ∈ lv') {y : Word}
    (h : StepW X.env lv' X.sp y) : X.Wr y := by
  have hsp := N.sp
  have hx2 := N.x2
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl ⟨h.1, by rw [hx2]; omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hn, hm⟩ => h3 ⟨c, hl c hc, hn, hm⟩⟩))

/-- The region is outside a step's write set at the frame's `sp`, the caller's blocks in use. -/
theorem rg_notStep (N : Nums X top) {lv' : List Hole} (hl : ∀ c ∈ X.live, c ∈ lv') {y : Word} (hy : Rg X y) :
    ¬ StepW X.env lv' X.sp y := by
  have hsp := N.sp
  have hroom := N.room
  have hwf := N.wf
  unfold WinFacts at hwf
  have hr := rg_num N hy
  have hoT := N.oT
  have hoS := N.oS
  rintro (h | h | h | ⟨h1, h2, h3⟩)
  · omega
  · exact h
  · omega
  · refine h3 ?_
    rcases hy with hy | hy
    · rcases hoT with h0 | ⟨h4, -⟩ | ⟨c, hc, hc1, hc2⟩
      · omega
      · omega
      · exact ⟨c, hl c hc, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · rcases hoS with h0 | ⟨h4, -⟩ | ⟨c, hc, hc1, hc2⟩
      · omega
      · omega
      · exact ⟨c, hl c hc, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The `Err` at label 139, the samples' block `b` freed**: the frame and the heap post, the live set the entry's
(`lv` without `b`). -/
theorem err_postF (N : Nums X top) {zs : List E} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (hFr : Fr X r M) (hn : t'.proof.stream[t'.streamOffset]? = none) (hRest : Rest X (restK 0 zs) t')
    (hPR : PRest X (restFail 0) t') {b : Hole} {g' : LHeap} {lv : List Hole}
    (hperm : lv.Perm ([b] ++ X.live)) {A : Word}
    (hAd : A.toNat = X.env.alloc.heap) {m1 : MachineState} {w : Word}
    (hf : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = (errMem M (X.regs .x10) 2#64).getMem a)
    (hst : X.env.Static m1) (hA' : Auto.AllocAtS X.env (m1.setMem A w) g' (lv.erase b))
    (hc : m1.code = (errMem M (X.regs .x10) 2#64).code) (e2 : r' .x2 = X.sp) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    Fr X r' (m1.setMem A w) ∧
      HeapPost X.env.alloc X.live [] X.τ (readOodP X.vars) (fun live' => ReadOodPost X.env X.t X.bs X.live X.regs
        X.m (m1.setMem A w) live') (m1.setMem A w) := by
  have hsp := N.sp
  have hroom := N.room
  have hwf := N.wf
  unfold WinFacts at hwf
  have hpe : (lv.erase b).Perm X.live := by simpa using hperm.erase b
  have hl : ∀ c ∈ X.live, c ∈ lv.erase b := fun c hc => hpe.symm.subset hc
  have hfe := errMem_rg N (M := M) (w := 2#64)
  -- off `A`, `m1` is `errMem` outside the step's set
  have hA1 : ∀ y : Word, y.toNat ≠ X.env.alloc.heap → ¬ StepW X.env (lv.erase b) X.sp y →
      (m1.setMem A w).getMem y = (errMem M (X.regs .x10) 2#64).getMem y := fun y h1 h2 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hf y h2
  obtain ⟨-, s1, s8, s9, s18, s19, s20, s21, s22, s23, h24, h25, h26, h27, hFW, -, hcode⟩ := hFr
  have hs : ∀ o, o < 96 → (m1.setMem A w).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    have e : (X.at_ o).toNat = X.sp.toNat + o := at_toNat N ho
    rw [hA1 _ (by omega) (by
      rintro (h | h | h | ⟨h1, h2, -⟩)
      · omega
      · exact h
      · omega
      · omega)]
    exact hfe _ fun hr => by have := rg_num N hr; omega
  obtain ⟨w0, w8⟩ := errMem_words N (M := M) (w := 2#64)
  have hw : ∀ k, k < 40 → (m1.setMem A w).getMem (X.regs .x10 + BitVec.ofNat 64 k) =
      (errMem M (X.regs .x10) 2#64).getMem (X.regs .x10 + BitVec.ofNat 64 k) := fun k hk => by
    have hr := rg_slot N (k := k) hk
    have := rg_num N hr
    exact hA1 _ (by omega) (rg_notStep N hl hr)
  have h0 : (m1.setMem A w).getMem (X.regs .x10) = 18446744073709551615#64 := by
    have := hw 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, w0]
  refine ⟨⟨e2, (hs _ (by decide)).trans s1, (hs _ (by decide)).trans s8, (hs _ (by decide)).trans s9,
    (hs _ (by decide)).trans s18, (hs _ (by decide)).trans s19, (hs _ (by decide)).trans s20,
    (hs _ (by decide)).trans s21, (hs _ (by decide)).trans s22, (hs _ (by decide)).trans s23, e24.trans h24,
    e25.trans h25, e26.trans h26, e27.trans h27, fun y hy => ?_, EnvH.static_setMem hst (by omega), ?_⟩,
    g', lv.erase b, hA'.get, ⟨fun c hc _ => hl c hc, fun c hc hcl => absurd (hpe.subset hc) hcl⟩,
    err_spec hRest hPR hn hpe h0 ((hw 8 (by decide)).trans w8)⟩
  · have hyA : y.toNat ≠ X.env.alloc.heap := fun e => hy (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    rw [hA1 y hyA fun h => hy (stepW_wr N hl h)]
    exact (hfe y fun h => hy (rg_wr h)).trans (hFW y hy)
  · rw [MachineState.code_setMem, hc]
    simp only [errMem, MachineState.code_setMem]
    exact hcode

end Rv64mc.ProofF.Whir.ReadOod
