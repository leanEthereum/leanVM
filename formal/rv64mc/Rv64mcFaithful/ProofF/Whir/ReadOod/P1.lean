/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.P1

  **Part R1 of `read_ood`** (labels 72 to 84, 67 to 71): one sample of the inlined `Transcript::samples`. From R1 at
  sample `k`, the ground's limbs and tag read, the tag cleared (75); a ground sample goes to 67 at once, else
  `duplex` and the state's lanes 0 and 1 (78 to 84). At 67 (`S67`, the state after the sample) the sample is stored
  at `ptr + 16 k`, the cursor and the count step, and the loop goes to R1 at `k + 1` or to R2.

  ## Main definitions

  * `S67`: the state at label 67, the sample `z` drawn, the transcript at the Model's next state

  ## Main results

  * `buf_blk`, `push_keep`: the buffer's block, and what the sample's two stores keep
  * `r1_tail`: labels 67 to 71, from `S67` to R1 at `k + 1` or R2
  * `arm_ground`, `arm_duplex`, `r1_head`: labels 72 to 84, from R1 to `S67`
  * `r1_proof`: `R1Goal`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Keep

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The state at label 67**: R1's facts at sample `k` with the sample `z` in `a1`, `a2` and the transcript at
the Model's next state `t₂`, the rest from `t₂` with `z` drawn. -/
def S67 (X : Ctx) (k : Nat) (zs : List E) (z : E) (t₂ : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ k < X.vars ∧ zs.length = k ∧
    r .x21 = r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧ r .x22 = BitVec.ofNat 64 (X.vars - k) ∧
    r .x10 = M.getMem (X.regs .x11) ∧ r .x11 = (Model.limbs z).1 ∧ r .x12 = (Model.limbs z).2 ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧ Tr X M t₂ ∧ t₂.sponge.nPending = 0 ∧
      Rest X (restK (X.vars - (k + 1)) (zs ++ [z])) t₂ ∧ PRest X (restFail (X.vars - (k + 1))) t₂

/-- **The samples' buffer's block** for `vars > 0`: at the pointer, `alignSize (16 vars)` bytes, in the heap,
8-aligned, owned by the function. -/
theorem buf_blk {r : Reg → Word} {M : MachineState} {bP : List Hole} {zs : List E} {δ : Nat}
    (hBuf : Buf X r M bP zs) (hHp : Hp X M bP δ) (hv : 0 < X.vars) :
    ∃ g lv b, AllocAt X.env.alloc M g lv ∧ lv.Perm (bP ++ X.live) ∧ (∀ c ∈ bP, c ∉ X.live) ∧
      g.list.hi ≤ X.τ + δ ∧ bP = [b] ∧ b.addr = (r .x19).toNat ∧ b.size = alignSize (16 * X.vars) ∧
      X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top ∧ b.addr % 8 = 0 ∧ b.size % 8 = 0 := by
  obtain ⟨g, lv, hA, hp, hfr, hhi⟩ := hHp
  obtain ⟨-, -, hB, -⟩ := hBuf.2
  simp only [GenF.Layouts.E.byteSize] at hB
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  have hbl : b ∈ lv := hp.symm.subset (by simp)
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
  have h8 := (hA.1.2.2.1.block b hbl).2.2.1
  exact ⟨g, lv, b, hA, hp, hfr, hhi, rfl, ha, hs, c1, c2, c3, Nat.mod_eq_zero_of_dvd h8⟩

/-- **The sample's two stores** (labels 68, 69, at `ptr + 16 k` and `+ 8`, inside the buffer's block) keep the
frame and the transcript's tag word and append the sample to the buffer. -/
theorem push_keep (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E} {z : E}
    {t₂ : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S67 X k zs z t₂ r M) {r' : Reg → Word}
    (r2 : r' .x2 = X.sp) (r19 : r' .x19 = r .x19) (r20 : r' .x20 = r .x20) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) :
    Fr X r' ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
        (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2) ∧
      ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
        (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2).getMem (X.regs .x11) =
        M.getMem (X.regs .x11) ∧
      ∃ bP, Buf X r' ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
          (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2) bP (zs ++ [z]) ∧
        Hp X ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
          (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2) bP (readOodP X.vars) ∧
        Tr X ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
          (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2) t₂ := by
  obtain ⟨hFr, -, hk, hzl, -, -, -, -, -, bP, hBuf, hHp, hTr, -⟩ := hC
  obtain ⟨g, lv, b, hA, hp, hfr, hhi, rfl, hba, hbs, c1, c2, c3, c4⟩ := buf_blk hBuf hHp (by omega)
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hl := X.env.layout
  have hsz := le_alignSize (16 * X.vars)
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hb64 : (r .x19).toNat + 16 * X.vars < 2 ^ 64 := by
    have := hBuf.2.2.1; simp only [GenF.Layouts.E.byteSize] at this; exact this
  set A0 := r .x19 + BitVec.ofNat 64 (16 * k) with hA0
  set A1 := r .x19 + BitVec.ofNat 64 (16 * k + 8) with hA1
  have e0 : A0.toNat = (r .x19).toNat + 16 * k := toNat_add_ofNat (by omega)
  have e1 : A1.toNat = (r .x19).toNat + 16 * k + 8 := toNat_add_ofNat (by omega)
  set M' := (M.setMem A0 (Model.limbs z).1).setMem A1 (Model.limbs z).2 with hM'
  let W : Word → Prop := fun x => x = A0 ∨ x = A1
  have hf : FrameW W M M' := ((FrameW.refl W M).setMem (.inl rfl)).setMem (.inr rfl)
  have hbm : ∀ x, W x → b.Mem x.toNat ∧ b.addr ≤ x.toNat ∧ x.toNat + 8 ≤ b.addr + b.size := by
    rintro x (rfl | rfl) <;> simp only [Hole.Mem, Hole.stop] <;> omega
  have hob : ∀ x, W x → X.env.alloc.bottom ≤ x.toNat ∧ x.toNat < X.env.alloc.top ∧
      ∀ b0 ∈ X.live, ¬ b0.Mem x.toNat := fun x hx => own_byte hA hp hfr (List.mem_singleton_self _) (hbm x hx).1
  have hTS := tslot hE
  have hlv : ∀ c ∈ X.live, c ∈ lv := fun c hc => hp.symm.subset (List.mem_append_right _ hc)
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ (List.mem_singleton_self _))
  have hbn := hfr b (List.mem_singleton_self _)
  have hnot : ∀ {a : Word} {sz : Nat}, 0 < sz → OffFree X.env X.live a sz → ∀ x, W x →
      a.toNat / 8 * 8 ≤ x.toNat → x.toNat < a.toNat + sz → False := by
    intro a sz hz hO x hx h1 h2
    obtain ⟨hm, hb1, hb2⟩ := hbm x hx
    rcases Nat.lt_or_ge x.toNat a.toNat with h | h
    · exact off_block rfl hA.1 hlv hbl hbn hO (y := a.toNat) (Nat.le_refl _) (by omega)
        ⟨by omega, by simp only [Hole.stop]; omega⟩
    · exact off_block rfl hA.1 hlv hbl hbn hO h h2 hm
  refine ⟨fr_keep (nums_of F hE) hFr hf (fun x hx => ⟨HeapW.free (hob x hx).1 (hob x hx).2.1 (hob x hx).2.2,
      .inl (by have := (hob x hx).2.1; omega)⟩)
      (EnvH.static_frameW hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf fun x hx => .inl (by
        have := (hob x hx).2.1; omega)) (by simp only [hM', MachineState.code_setMem]) r2 r24 r25 r26 r27, ?_, [b],
      ?_, ?_, ?_⟩
  · exact hf.getMem fun hx => hnot (by decide) hTS.2.2.1 _ hx (by omega) (by
      simp only [GenF.Layouts.Transcript.byteSize]; omega)
  · obtain ⟨hb20, hlen, hbnd, hB, hEl⟩ := hBuf
    have hs := elist_snoc (by simp only [List.length_map]; omega) hEl (Model.limbs z)
    simp only [List.length_map, hzl, ← List.map_singleton, ← List.map_append] at hs
    refine ⟨r20.trans hb20, by simp only [List.length_append, List.length_singleton]; omega,
      by rw [r19]; exact hbnd, by rw [r19]; exact hB, by rw [r19]; exact hs⟩
  · exact ⟨g, lv, Auto.allocAt_frame hA hf fun x hx => Auto.keepA_live hA.1 (.inl (by
      have := (hob x hx).2.1; omega)) (hp.symm.subset (by simp)) (hbm x hx).1, hp, hfr, hhi⟩
  · have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
      unfold proofAddr
      refine hf.getMem fun hx => hnot (by decide) hTS.2.2.1 _ hx ?_ ?_ <;>
        rw [toNat_add_ofNat (by have := hTS.2.1.1.nowrap; simp only [GenF.Layouts.Transcript.byteSize,
          GenF.Layouts.Transcript.proof] at this ⊢; omega)] <;>
        simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] <;> omega
    refine ⟨hTr.1.keep hf (fun x h1 h2 hx => hnot (by decide) hTS.2.2.1 x hx (by omega) h2)
      (fun x h1 h2 hx => hnot (by decide) hTS.2.2.2.1 x hx (by rw [← hTr.2]; exact h1) (by rw [← hTr.2]; exact h2))
      (fun b0 hb0 x h1 h2 hx => ?_), hpa.trans hTr.2⟩
    have hb0 := hTS.1 b0 hb0
    have h80 := (allocAt_block hA (hp.symm.subset (List.mem_append_right _ hb0))).2.2
    exact (hob x hx).2.2 b0 hb0 ⟨by omega, by simp only [Hole.stop]; omega⟩

/-- `n - 1` as the code's `n + (2^64 - 1)`. -/
theorem dec1 {a : Nat} (h1 : 1 ≤ a) (h2 : a < 2 ^ 64) :
    (BitVec.ofNat 64 a + 18446744073709551615#64).toNat = a - 1 := by
  rw [toNat_neg (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2]

/-- **R2 after the last sample** (`vars - k = 1`), from `S67` and the sample's two stores. -/
theorem tail_r2 (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E} {z : E}
    {t₂ : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S67 X k zs z t₂ r M) (hv : X.vars - k = 1)
    {r' : Reg → Word} (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r19 : r' .x19 = r .x19) (r20 : r' .x20 = r .x20) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) :
    R2At X (zs ++ [z]) t₂ r' ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
      (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2) := by
  obtain ⟨hF', -, bP', hB', hH', hT'⟩ := push_keep F hE hC r2 r19 r20 r24 r25 r26 r27
  obtain ⟨-, ⟨k8, k9, k18⟩, hk, hzl, -, -, -, -, -, -, -, -, -, hnp, hRs, hPRs⟩ := hC
  have h0 : X.vars - (k + 1) = 0 := by omega
  rw [h0] at hRs hPRs
  exact ⟨hF', ⟨r8.trans k8, r9.trans k9, r18.trans k18⟩,
    by simp only [List.length_append, List.length_singleton]; omega, bP', hB', hH', hT', hnp, hRs, hPRs⟩

/-- **R1 at `k + 1`** (`vars - k ≠ 1`), from `S67`, the sample's two stores and the stepped cursor and count. -/
theorem tail_r1 (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E} {z : E}
    {t₂ : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S67 X k zs z t₂ r M) (hv : X.vars - k ≠ 1)
    {r' : Reg → Word} (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r19 : r' .x19 = r .x19) (r20 : r' .x20 = r .x20) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r10 : r' .x10 = r .x10)
    (r21 : r' .x21 = r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) + 16#64)
    (r22 : r' .x22 = BitVec.ofNat 64 (X.vars - k) + 18446744073709551615#64) :
    R1At X (k + 1) (zs ++ [z]) t₂ r' ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * k)) (Model.limbs z).1).setMem
      (r .x19 + BitVec.ofNat 64 (16 * k + 8)) (Model.limbs z).2) := by
  obtain ⟨hF', hx, bP', hB', hH', hT'⟩ := push_keep F hE hC r2 r19 r20 r24 r25 r26 r27
  obtain ⟨-, ⟨k8, k9, k18⟩, hk, hzl, -, -, h10, -, -, -, -, -, -, hnp, hRs, hPRs⟩ := hC
  have hv64 : X.vars < 2 ^ 64 := (X.regs .x12).isLt
  refine ⟨hF', ⟨r8.trans k8, r9.trans k9, r18.trans k18⟩, by omega,
    by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, by rw [r10, h10, hx], bP', hB', hH', hT',
    hnp, hRs, hPRs⟩
  · rw [r21, r19, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize]
    omega
  · rw [r22]
    apply BitVec.eq_of_toNat_eq
    rw [dec1 (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Labels 67 to 71**: the sample stored at `ptr + 16 k`, the cursor and the count stepped, to R1 at `k + 1`
(72) or R2 (85). -/
theorem r1_tail (X : Ctx) Q ret top rest k zs z t₂ (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ z t' r M, R1At X (k + 1) (zs ++ [z]) t' r M → AtV p i Q ret top rest 144 r M)
    (k2 : ∀ z t' r M, R2At X (zs ++ [z]) t' r M → AtV p i Q ret top rest 170 r M)
    (r : Reg → Word) (M : MachineState) (hC : S67 X k zs z t₂ r M) : AtV p i Q ret top rest 134 r M := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hC' := hC
  obtain ⟨hFr, ⟨k8, k9, k18⟩, hk, hzl, h21, h22, h10, h11, h12, bP, hBuf, hHp, hTr, hnp, hRs, hPRs⟩ := hC'
  obtain ⟨g, lv, b, hA, -, -, -, -, hba, hbs, c1, c2, c3, c4⟩ := buf_blk hBuf hHp (by omega)
  have hsz := le_alignSize (16 * X.vars)
  have hb64 : (r .x19).toNat + 16 * X.vars < 2 ^ 64 := by
    have := hBuf.2.2.1; simp only [GenF.Layouts.E.byteSize] at this; exact this
  have hWM : WindowsH X.env top M := F.win.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwh := hWM.heapEnd_le
  have hwb := hWM.heap_ge
  have e1 : (r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8)).toNat = (r .x19).toNat + 16 * k + 8 := by
    simp only [GenF.Layouts.E.byteSize]; exact toNat_add_ofNat (by omega)
  have e0 : (r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) + 18446744073709551608#64).toNat =
      (r .x19).toNat + 16 * k := by
    rw [toNat_neg (k := 8) rfl (by omega), e1]; omega
  have hA0 : r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) + 18446744073709551608#64 =
      r .x19 + BitVec.ofNat 64 (16 * k) :=
    BitVec.eq_of_toNat_eq (by rw [e0, toNat_add_ofNat (by omega)])
  have hA1 : r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) = r .x19 + BitVec.ofNat 64 (16 * k + 8) :=
    rfl
  have w0 : inWindow (r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) + 18446744073709551608#64) 8 =
      true := inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  have w1 : inWindow (r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8)) 8 = true :=
    inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  have hR := And.intro hFr.1 (And.intro h21 (And.intro h22 (And.intro h11 h12)))
  clear hBuf hHp hTr hRs hPRs hA hFr
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [144, 170] with [hL]
  · exact w0
  · rw [e0]; omega
  · exact hWM.noCodeAt w0 (by decide)
  · exact w1
  · rw [e1]; omega
  · exact (hWM.after MachineState.code_setMem).noCodeAt w1 (by decide)
  · have hv1 : X.vars - k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [dec1 (by omega) (by have := (X.regs .x12).isLt; unfold Ctx.vars; omega)] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    rw [hA0]
    exact k2 z t₂ _ _ (tail_r2 F hE hC hv1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
  · have hv1 : X.vars - k ≠ 1 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq
      rw [dec1 (by omega) (by have := (X.regs .x12).isLt; unfold Ctx.vars; omega)]
      simp [h])
    rw [hA0]
    exact k1 z t₂ _ _ (tail_r1 F hE hC hv1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x10 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..))

/-- One `sample` bound, run from `t`. -/
theorem sample_bind {α : Type} (f : E → Model.TM α) (t : Model.TState) :
    (Model.TM.sample >>= f).run t = (f t.sponge.sample.1).run { t with sponge := t.sponge.sample.2 } := rfl

/-- **One sample moves the rest** from `n + 1` samples left to `n`. -/
theorem rest_step {n : Nat} {zs : List E} {t' : Model.TState} (h : Rest X (restK (n + 1) zs) t')
    (hp : PRest X (restFail (n + 1)) t') :
    Rest X (restK n (zs ++ [t'.sponge.sample.1])) { t' with sponge := t'.sponge.sample.2 } ∧
      PRest X (restFail n) { t' with sponge := t'.sponge.sample.2 } := by
  constructor
  · simp only [Rest, restK, Model.TM.samples, bind_assoc] at h ⊢
    rw [h, sample_bind]
    simp [List.append_assoc]
  · simp only [PRest, restFail, Model.TM.samples] at hp ⊢
    rw [hp, sample_bind]
    constructor
    · rintro ⟨z, t₂, h1, h2⟩
      revert h1
      cases hs : (Model.TM.samples n).run _ with
      | none => simp [hs]
      | some q =>
        intro h1
        simp [hs] at h1
        obtain ⟨-, rfl⟩ := h1
        exact ⟨_, _, rfl, h2⟩
    · rintro ⟨z, t₂, h1, h2⟩
      exact ⟨t'.sponge.sample.1 :: z, t₂, by simp [h1], h2⟩

/-- **The state at 67 from R1** after a change inside the frame's callee stack and the transcript, the sample drawn:
the registers as the code leaves them. -/
theorem s67_mk (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : R1At X k zs t' r M) {r' : Reg → Word}
    {M' : MachineState} (hf : FrameW (TW X) M M') (hst : X.env.Static M') (hc : M'.code = M.code)
    (hT : Tr X M' { t' with sponge := t'.sponge.sample.2 }) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8)
    (r9 : r' .x9 = r .x9) (r18 : r' .x18 = X.regs .x11) (r19 : r' .x19 = r .x19) (r20 : r' .x20 = r .x20)
    (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r10 : r' .x10 = M'.getMem (X.regs .x11))
    (r11 : r' .x11 = (Model.limbs t'.sponge.sample.1).1) (r12 : r' .x12 = (Model.limbs t'.sponge.sample.1).2) :
    S67 X k zs t'.sponge.sample.1 { t' with sponge := t'.sponge.sample.2 } r' M' := by
  obtain ⟨hFr, ⟨k8, k9, -⟩, hk, hzl, h21, h22, -, bP, hBuf, hHp, -, hnp, hRs, hPRs⟩ := hC
  obtain ⟨hF', hH', hB⟩ := tw_keep F hE hFr hHp hf r2 r24 r25 r26 r27 hst hc
  have hv : X.vars - k = X.vars - (k + 1) + 1 := by omega
  rw [hv] at hRs hPRs
  obtain ⟨hR', hP'⟩ := rest_step hRs hPRs
  refine ⟨hF', ⟨r8.trans k8, r9.trans k9, r18⟩, hk, hzl, by rw [r21, r19, h21], by rw [r22, h22], r10, r11, r12,
    bP, ⟨r20.trans hBuf.1, by rw [r19]; exact hB hBuf.2⟩, hH', hT, sample_nPending hnp, hR', hP'⟩

/-- **The ground arm** (labels 72 to 76, a challenge waiting): its limbs read, the tag cleared, to 67. -/
theorem arm_ground (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : R1At X k zs t' r M)
    (hc : ¬ M.getMem (X.regs .x11) &&& 1#64 = 0#64) {r' : Reg → Word} (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8)
    (r9 : r' .x9 = r .x9) (r18 : r' .x18 = X.regs .x11) (r19 : r' .x19 = r .x19) (r20 : r' .x20 = r .x20)
    (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r10 : r' .x10 = 0#64)
    (r11 : r' .x11 = M.getMem (X.regs .x11 + 8#64)) (r12 : r' .x12 = M.getMem (X.regs .x11 + 16#64)) :
    S67 X k zs t'.sponge.sample.1 { t' with sponge := t'.sponge.sample.2 } r' (M.setMem (X.regs .x11) 0#64) := by
  obtain ⟨hFr, -, -, -, -, -, -, -, -, -, hTr, -⟩ := id hC
  rcases TranscriptStep.ground_word (TranscriptStep.sponge0 hTr.1) with ⟨-, hw⟩ | ⟨hg, -⟩
  · rw [hw] at hc
    exact absurd rfl hc
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hg
  obtain ⟨h8, h16, hT'⟩ := tr_take (nums_of F hE) hTr he
  have hpl := tr_place hE
  have hl := X.env.layout
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have htw : TW X (X.regs .x11) := .inr ⟨le_rfl, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩
  exact s67_mk F hE hC ((FrameW.refl _ M).setMem htw)
    (EnvH.static_setMem hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)) MachineState.code_setMem hT' r2 r8 r9 r18
    r19 r20 r21 r22 r24 r25 r26 r27 (by rw [r10, MachineState.getMem_setMem_eq]) (r11.trans h8) (r12.trans h16)

open Rv64mc.Spec.Transcript (SpongeAt) in
/-- **`duplex`'s precondition** where no challenge waits (label 79): the tag cleared, the sponge at `a1`, writable
from the frame's `sp`. -/
theorem dx_pre (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : R1At X k zs t' r M)
    (hc : M.getMem (X.regs .x11) &&& 1#64 = 0#64) :
    t'.sponge.ground = none ∧ Tr X (M.setMem (X.regs .x11) 0#64) t' ∧
      X.env.Static (M.setMem (X.regs .x11) 0#64) ∧ SpongeAt (M.setMem (X.regs .x11) 0#64) (X.regs .x11) t'.sponge ∧
      DstOk X.env X.sp (X.regs .x11) GenF.Layouts.Sponge.byteSize := by
  obtain ⟨hFr, -, -, -, -, -, -, -, -, -, hTr, -⟩ := id hC
  rcases TranscriptStep.ground_word (TranscriptStep.sponge0 hTr.1) with ⟨hg, -⟩ | ⟨-, hw⟩
  swap
  · rw [hw] at hc
    exact absurd hc (by decide)
  have hpl := tr_place hE
  have hl := X.env.layout
  have hal := tr_al hTr
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hT1 := tr_clear (nums_of F hE) hTr hg
  refine ⟨hg, hT1, EnvH.static_setMem hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega),
    TranscriptStep.sponge0 hT1.1, ?_⟩
  unfold DstOk
  simp only [GenF.Layouts.Sponge.byteSize]
  omega

open Rv64mc.Spec.Transcript (SpongeAt) in
/-- **The `duplex` arm** (labels 77 to 84): the tag cleared, `duplex`, the challenge's limbs from lanes 0 and 1, to
67. -/
theorem arm_duplex (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {k : Nat} {zs : List E}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : R1At X k zs t' r M)
    (hc : M.getMem (X.regs .x11) &&& 1#64 = 0#64) {r' : Reg → Word} {m1 : MachineState}
    (hf : ∀ a, ¬ StackW X.env X.sp (fun a => (X.regs .x11).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x11).toNat + GenF.Layouts.Sponge.byteSize) a →
      m1.getMem a = (M.setMem (X.regs .x11) 0#64).getMem a)
    (hst : X.env.Static m1) (hs : SpongeAt m1 (X.regs .x11) t'.sponge.duplex)
    (hcd : m1.code = (M.setMem (X.regs .x11) 0#64).code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8)
    (r9 : r' .x9 = r .x9) (r18 : r' .x18 = X.regs .x11) (r19 : r' .x19 = r .x19) (r20 : r' .x20 = r .x20)
    (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) (r10 : r' .x10 = m1.getMem (X.regs .x11))
    (r11 : r' .x11 = m1.getMem (X.regs .x11 + 24#64)) (r12 : r' .x12 = m1.getMem (X.regs .x11 + 32#64)) :
    S67 X k zs t'.sponge.sample.1 { t' with sponge := t'.sponge.sample.2 } r' m1 := by
  obtain ⟨hg, hT1, -, -, -⟩ := dx_pre F hE hC hc
  have hf' : FrameW (StackW X.env X.sp fun a => (X.regs .x11).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x11).toNat + GenF.Layouts.Sponge.byteSize) (M.setMem (X.regs .x11) 0#64) m1 := hf
  obtain ⟨h24, h32, hT2⟩ := tr_duplex F hE hT1 hg hs hf'
  have htw : TW X (X.regs .x11) := .inr ⟨le_rfl, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩
  have hW : FrameW (TW X) M m1 := ((FrameW.refl _ M).setMem htw).trans hf' fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize] at h2 ⊢; omega⟩
  exact s67_mk F hE hC hW hst (hcd.trans MachineState.code_setMem) hT2 r2 r8 r9 r18 r19 r20 r21 r22 r24 r25 r26 r27
    r10 (r11.trans h24) (r12.trans h32)

/-- **Labels 72 to 84**: the sample drawn (ground or `duplex`), to 67. -/
theorem r1_head (X : Ctx) Q ret top rest k zs (hH : Hyp env p i L n need X Q ret top)
    (k67 : ∀ z t₂ r M, S67 X k zs z t₂ r M → AtV p i Q ret top rest 134 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : R1At X k zs t' r M) :
    AtV p i Q ret top rest 144 r M := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hC' := hC
  obtain ⟨hFr, ⟨k8, k9, k18⟩, hk, hzl, h21, h22, h10, bP, hBuf, hHp, hTr, hnp, hRs, hPRs⟩ := hC'
  have hWM : WindowsH X.env top M := F.win.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR := And.intro hFr.1 (And.intro k18 h10)
  have hDx := F.hDx
  obtain ⟨w8, e8⟩ := tr_win F hE (c := 8) (by decide)
  obtain ⟨w16, e16⟩ := tr_win F hE (c := 16) (by decide)
  obtain ⟨w0, e0⟩ := tr_win F hE (c := 0) (by decide)
  have hal := tr_al hTr
  have w0' : inWindow (X.regs .x11) 8 = true := by simpa using w0
  obtain ⟨w24, -⟩ := tr_win F hE (c := 24) (by decide)
  obtain ⟨w32, -⟩ := tr_win F hE (c := 32) (by decide)
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hroom := F.room
  have hal16 := F.al
  have hrm : X.env.stackLimit.toNat + n ≤ X.sp.toNat := by rw [hx2] at hs2 hs3 hs1; omega
  have hsp16 : X.sp.toNat % 16 = 0 := by rw [hx2] at hs1; omega
  have hWs : WindowsH X.env X.sp (M.setMem (X.regs .x11) 0#64) :=
    (hWM.callee (by rw [hx2] at hs1; omega)).after MachineState.code_setMem
  have stash := StashR.mk (And.intro hC (And.intro hE (And.intro F k67)))
  clear hBuf hHp hRs hPRs hC hE F k67 hFr hTr
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [134] with [hL] using [hDx t'.sponge]
  · exact w8
  · exact w16
  · exact w0'
  · exact hWM.noCodeAt w0' (by decide)
  · obtain ⟨hC, hE, F, k67⟩ := stash.out
    exact k67 _ _ _ _ (arm_ground F hE hC hc (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..))
  · obtain ⟨hC, hE, F, -⟩ := stash.out
    exact (dx_pre F hE hC hc).2.2.1
  · obtain ⟨hC, hE, F, -⟩ := stash.out
    exact (dx_pre F hE hC hc).2.2.2.1
  · obtain ⟨hC, hE, F, -⟩ := stash.out
    exact (dx_pre F hE hC hc).2.2.2.2
  · exact w0'
  · exact w24
  · exact w32
  · obtain ⟨hC, hE, F, k67⟩ := stash.out
    exact k67 _ _ _ _ (arm_duplex F hE hC hc hret1_14 hret1_15 hret1_16 hret1_17 (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x10 ..)
      (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..))

/-- **`R1Goal`**: one sample, from R1 at `k` through 67 to R1 at `k + 1` or R2. -/
theorem r1_proof : R1Goal env p i L n need := fun X Q ret top rest k zs hH k1 k2 t' r M hC =>
  r1_head X Q ret top rest k zs hH (fun z t₂ r M h => r1_tail X Q ret top rest k zs z t₂ hH k1 k2 r M h) t' r M hC

end Rv64mc.ProofF.Whir.ReadOod

/-- info: 'Rv64mc.ProofF.Whir.ReadOod.r1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.ReadOod.r1_proof
