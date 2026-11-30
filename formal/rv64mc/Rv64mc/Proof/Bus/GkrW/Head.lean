/-
  Rv64mc.Proof.Bus.GkrW.Head

  The layer loop's head of `verify_gkr_grand_products` with values (`GkrT.hd_ok`'s instructions 81 to 123): from the
  loop's head (`HInvF`) through `grind_check` of `0` bits (which keeps the transcript's state, so its `Err` path is
  refuted), the combiner's sample, the claim (`poly_eval` over the values), the equalities (`from_iter` over the
  point) and `sumcheck`, to `sumcheck`'s `Ok` (`SInvF`) or its `Err` (`XInvF`, the mirror failing).

  ## Main definitions

  * `SInvF`

  ## Main results

  * `hd_okF`
-/

import Rv64mc.Proof.Bus.GkrW.HeadCalls

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (BaseM Ctx HInv SInv XInv SlOk VecOk GcPre TrPost FiPre FiPost ScPre ScPost base_slot
  base_none srcT_of)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After `sumcheck`'s `Ok` with values** (instruction 123): `SInv`; the grind slot `sp + 0x38` still `0`; the
    combiner `cb` (its limbs at `sp + 0x50` and in `x22`), the claim `cl` (its limbs at `sp + 0xa0`, `sp + 0xa8`)
    and the challenges `x` (the vector `(x10, x21, x25)`, its buffer fresh since the entry) with the transcript at
    `tj`, `G` the rest of the run from the three children on (`afterSumcheck`). -/
def SInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  SInv env ret top regs m layer R M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    ∃ cb cl x tj, G t regs = finR (cntR R) (RestL layer.toNat (afterSumcheck layer.toNat cb cl x) tj) ∧
      TrW env t regs M tj ∧ M.getMem (top + 18446744073709551280#64) = (Model.limbs cb).1 ∧
      R .x22 = (Model.limbs cb).2 ∧ M.getMem (top + 18446744073709551360#64) = (Model.limbs cl).1 ∧
      M.getMem (top + 18446744073709551368#64) = (Model.limbs cl).2 ∧ VecW env m M (R .x10) (R .x21) (R .x25) x

variable {env : Env} {m : MachineState}

/-- A fresh vector's first word is not `Err`'s niche. -/
theorem fresh_ne {M' m' : MachineState} {a : Word} {x : List E} (h : Spec.Multilinear.FreshVecE env M' m' a x) :
    m'.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have hc := hv.cap_eq
  have hl := hv.cap_lt
  simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at hc
  intro he
  rw [he] at hc
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

/-- **A fresh vector's words** as `VecW`, `NEXT` at the entry no higher than at the call. -/
theorem vecW_of_fresh {M' m' : MachineState} {a : Word} {x : List E}
    (h : Spec.Multilinear.FreshVecE env M' m' a x) (hn : (env.next m).toNat ≤ (env.next M').toNat) :
    VecW env m m' (m'.getMem a) (m'.getMem (a + 8#64)) (m'.getMem (a + 16#64)) x := by
  obtain ⟨ptr, cap, hv, hc⟩ := h
  have e0 := hv.cap_eq
  have e8 := hv.ptr_eq
  have e16 := hv.len_eq
  have hl := hv.cap_lt
  simp only [vecCap, vecPtr, vecLen, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_zero] at e0 e8 e16
  rw [e0, e8, e16]
  refine ⟨⟨rfl, hv.elems⟩, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hc with hc | hc
  · exact .inl (by rw [hc])
  · exact .inr ⟨by have := hc.1; omega, hc.2⟩

-- Five calls stepped with the functional facts, and their closing, exceed the default.
set_option maxHeartbeats 412000 in
set_option rv_sym.heap true in
/-- **The combiner, the claim and `sumcheck` with values**: from the loop's head (instruction 81) to `sumcheck`'s
    `Ok` (instruction 123) or its `Err`'s stores (instruction 430). -/
theorem hd_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC : Nat} (hnG : 416 + needG ≤ need)
    (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need) (hnC : 416 + needC ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hsaP : Sample.spec env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptE.FnT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hE : Ent env t top regs m) (layer : Word)
    (hx : ∀ R M, XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 860, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, SInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HInvF env ret top regs m t layer R M → env.Live M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, h18, h19, h22, hl0, hB, h30, hV, hP⟩, h11, h38, vs, pt, tj, hG, ⟨hT, hpf⟩, hvs, hpt⟩ hpl
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gcF (ret := ret) hgc hgcP hE hC.tO hlim tj
  have hsa' := smpF (ret := ret) hsa hsaP hE hC.tO hlim tj
  have hpe' := Transcript.SumcheckW.peW hpe vs tj.sponge.sample.1
  have hfi' := fiF (ret := ret) hfi hE hC.tO hlim hW.top_le h16 pt { tj with sponge := tj.sponge.sample.2 } hpf
  have hsc' := scF (ret := ret) hsc hE hC.tO hlim hW.top_le h16 { tj with sponge := tj.sponge.sample.2 }
    (Model.polyEvalRust vs tj.sponge.sample.1) ((1 <<< stepOf layer.toNat) + 1) (pt.map some)
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x22 = 2#64 ∧ R .x11 = 0#64 := ⟨h2, h8, h9, h18, h19, h22, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hl1 : 0 < layer.toNat := by
    have : layer.toNat ≠ 0 := fun h' => hl0 (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
    omega
  have hG' : G t regs = finR (cntR R) (RestL layer.toNat (afterSample layer.toNat vs pt tj.sponge.sample.1)
      { tj with sponge := tj.sponge.sample.2 }) := by
    rw [hG, head_run hl1]
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro hV (And.intro hP (And.intro h38 (And.intro hG'
    (And.intro hT (And.intro hvs (And.intro hpt hpl)))))))))
  clear hB h2 h8 h9 h18 h19 h22 h30 hV hP h11 h38 hG hG' hT hvs hpt hpl
  clear hgc hgcP hsa hsaP hpe hfi hsc
  rv_introT hR
  rv_symT hp stop [246, 840, 860] with [hL, hlim] using [hgc', hsa', hpe', hfi', hsc']
  all_goals have e68 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  all_goals have e50 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  all_goals have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  all_goals have hlay := env.layout
  -- `grind_check`'s call
  · obtain ⟨hB, -, -, -, -, -, hT, -, -, -⟩ := hX.down
    have b1 := (base_slot (a := top + 18446744073709551304#64) (v := 2#64 - (layer &&& 1#64)) hC.tO hB hlim
      (by omega) (by omega)).1
    unfold GcPreF GcPre
    exact ⟨⟨rfl, rfl, b1⟩, rfl, trK hE (by omega) b1 hT hpf (above_set (by omega))⟩
  -- its `Err`, refuted
  · exfalso
    unfold GcPostF at hret1_16
    exact hc hret1_16.2.1
  -- `sample`'s call
  · unfold GcPostF TrPost at hret1_16; unfold SmpPreF GcPre; exact ⟨⟨rfl, rfl, hret1_16.1.1⟩, hret1_16.2.2.1⟩
  -- `poly_eval`'s slice owned
  · obtain ⟨-, -, ⟨c, hb, hl, -⟩, -⟩ := hX.down
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have n2 := Tactic.next_setMem (env := env) (N := m2) (a := top + 18446744073709551280#64) (v := r2 .x10)
      (Tactic.next_ne_of_stack (by rw [e50]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have gx := hret2_14.2.1
    rw [n1] at g1
    refine Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono ?_) hl ?_ <;> rw [n2] <;> omega
  -- `poly_eval`'s values and point
  · obtain ⟨hB, -, hV, -, -, -, -, hvs, -, -⟩ := hX.down
    unfold GcPostF TrPost at hret1_16
    unfold SmpPostF TrPost at hret2_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have gx := hret2_14.2.1
    rw [n1] at g1
    have hk : HK env M (MachineState.setMem m2 (top + 18446744073709551280#64) (r2 .x10)) :=
      ((((hk_set (by rw [e68]; omega)).trans hret1_16.2.2.2 (by rw [n1])).trans hret2_16.2.2.2.2
        (by omega)).trans (hk_set (by rw [e50]; omega)) (by omega))
    rw [Transcript.SumcheckW.peS]
    exact ⟨⟨hvs.1, EListAt.keepL hvs.2 (slice_live hV hvs) hk⟩, hret2_16.2.1, hret2_16.2.2.1⟩
  -- `from_iter`'s call
  · obtain ⟨-, -, -, ⟨c, hP⟩, -, -, -, -, hpt, hpl⟩ := hX.down
    unfold GcPostF TrPost at hret1_16
    unfold SmpPostF TrPost at hret2_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have n2 := Tactic.next_setMem (env := env) (N := m2) (a := top + 18446744073709551280#64) (v := r2 .x10)
      (Tactic.next_ne_of_stack (by rw [e50]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have g3 := hret3_14.1
    have gx := hret2_14.2.1
    rw [n1] at g1
    rw [n2] at g3
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551280#64) (v := r2 .x10) hC.tO hret2_16.1.1 hlim
      (by omega) (by omega)
    obtain ⟨b3, -⟩ := base_none b2 hlim hret3_14 hret3_17 hret3_15 keep3_1
    have hk : HK env M m3 :=
      (((((hk_set (by rw [e68]; omega)).trans hret1_16.2.2.2 (by rw [n1])).trans hret2_16.2.2.2.2
        (by omega)).trans (hk_set (by rw [e50]; omega)) (by omega)).trans
        (hk_call b2 hret3_14 (fun _ h => h.elim) hlim) (by rw [n2]; omega))
    have hlt := hpt.2.1
    simp only [List.length_map, Layouts.E.byteSize] at hlt
    have e20 : (R .x20).toNat = pt.length := by rw [hpt.1, BitVec.toNat_ofNat, List.length_map]; omega
    unfold FiPreF FiPre
    refine ⟨⟨rfl, rfl, srcT_of ⟨c, hP.mono (by omega)⟩ hret3_14.2.1, b3⟩,
      EListAt.keepL hpt.2 (slice_live ⟨c, hP⟩ hpt) hk,
      ?_, ⟨.inl ?_, ?_⟩, trK hE (by omega) b3 hret2_16.2.2.2.1 hpf fun b hb => ?_⟩
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      have hsh : (R .x20 <<< 4).toNat = 16 * (R .x20).toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
      rw [BitVec.toNat_add, hsh, e20]; simp only [Layouts.E.byteSize]; omega
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      unfold Env.Live at hpl; simp only [Layouts.E.byteSize]; omega
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      simp only [Layouts.E.byteSize]; omega
    · rw [keep3_1 b (Tactic.le_of_toNat (by rw [hsp]; omega))]
      exact above_set (by rw [e50]; omega) b hb
  -- `sumcheck`'s call
  · unfold GcPostF TrPost at hret1_16
    unfold SmpPostF TrPost at hret2_16
    unfold FiPostF FiPost at hret4_16
    have rd1 : MachineState.getMem m1 (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) := by
      rw [hret1_16.1.2.hi (by rw [e68]; omega) (Nat.zero_le _) (by rw [e68]; omega), MachineState.getMem_setMem_eq]
    obtain ⟨q, hv, hfr⟩ := hret4_16.2.1
    have ep := hv.ptr_eq
    have el := hv.len_eq
    have hel := hv.elems
    simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc, BitVec.reduceAdd] at ep el
    have hq0 := hret4_16.2.2.2
    rw [ep] at hq0
    have hnx4 := hret4_14.2.1
    unfold ScPreF ScPre
    refine ⟨⟨rfl, rfl, rfl, hret4_16.1.2.2, hret4_16.1.1⟩, hret4_16.2.2.1, ?_, ?_, ?_, ?_, .inl ?_⟩
    · exact (Transcript.SumcheckW.peQ.1 hret3_16).1
    · exact (Transcript.SumcheckW.peQ.1 hret3_16).2
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [rd1]
      exact cnt_eq layer
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [ep, el]
      refine ⟨rfl, ?_, hel⟩
      rcases hfr with h0 | hfr
      · simp only [List.length_map] at h0 ⊢; rw [h0]; simp only [Nat.mul_zero, Nat.add_zero]; exact q.isLt
      · have := hfr.2; simp only [Layouts.OptionE.byteSize, List.length_map] at this ⊢; omega
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [ep]
      unfold Env.Live
      rcases hfr with h0 | hfr
      · simp only [List.length_map] at h0 ⊢
        rw [h0, Nat.mul_zero, Nat.add_zero]
        exact hq0 (List.eq_nil_of_length_eq_zero h0)
      · have := hfr.2; simp only [Layouts.OptionE.byteSize, List.length_map] at this ⊢; omega
  -- `sumcheck`'s `Err`
  · obtain ⟨-, -, -, -, -, hG, -, -, -, -⟩ := hX.down
    unfold ScPostF ScPost at hret5_16
    refine hx _ _ ⟨⟨rfl, rfl, hret5_16.1.1⟩, ?_⟩
    rw [hG, afterSample_run]
    have hq := hret5_16.2
    unfold ScQ at hq
    rcases hrun : (Model.TM.sumcheck (Model.polyEvalRust vs tj.sponge.sample.1) ((1 <<< stepOf layer.toNat) + 1)
      (pt.map some)).run { tj with sponge := tj.sponge.sample.2 } with _ | ⟨⟨x, cl⟩, t2⟩
    · rfl
    · rw [hrun] at hq
      exact absurd hc (fresh_ne hq.1)
  -- `sumcheck`'s `Ok`
  · obtain ⟨-, h30, -, -, h38, hG, -, -, -, -⟩ := hX.down
    unfold ScPostF ScPost at hret5_16; unfold FiPostF FiPost at hret4_16
    unfold SmpPostF TrPost at hret2_16; unfold GcPostF TrPost at hret1_16
    have rd : ∀ a : Word, top.toNat - 416 ≤ a.toNat → a.toNat + 8 ≤ top.toNat - 304 →
        a.toNat ≠ top.toNat - 336 → MachineState.getMem m5 a = (M.setMem (top + 18446744073709551304#64)
          (2#64 - (layer &&& 1#64))).getMem a := fun a h1 h2 h3 => by
      have i1 : a.toNat + 8 ≤ top.toNat - 280 :=
        Nat.le_trans h2 (Nat.sub_le_sub_left (show 280 ≤ 304 by decide) _)
      have i4 : a.toNat < top.toNat := by have := Nat.sub_le top.toNat 304; omega
      have i5 : (top + 18446744073709551200#64).toNat ≤ a.toNat := by rw [hsp]; exact h1
      rw [hret5_16.1.2.1.lo h1 i1 (Nat.sub_le _ _), hret4_16.1.2.1.lo h1 h2 (Nat.sub_le _ _),
        keep3_1 a (Tactic.le_of_toNat i5),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e50]; clear * - h3; omega)),
        hret2_16.1.2.hi h1 (Nat.zero_le _) i4, hret1_16.1.2.hi h1 (Nat.zero_le _) i4]
    have hq := hret5_16.2
    unfold ScQ at hq
    rcases hrun : (Model.TM.sumcheck (Model.polyEvalRust vs tj.sponge.sample.1) ((1 <<< stepOf layer.toNat) + 1)
      (pt.map some)).run { tj with sponge := tj.sponge.sample.2 } with _ | ⟨⟨x, cl⟩, t2⟩
    · rw [hrun] at hq; exact absurd hq hc
    rw [hrun] at hq
    obtain ⟨hF, hE1, hE2, hT2⟩ := hq
    have hcb : MachineState.getMem m5 (top + 18446744073709551280#64) = (Model.limbs tj.sponge.sample.1).1 := by
      rw [hret5_16.1.2.1.lo (by rw [e50]; omega) (by rw [e50]; omega) (Nat.sub_le _ _),
        hret4_16.1.2.1.lo (by rw [e50]; omega) (by rw [e50]; omega) (Nat.sub_le _ _),
        keep3_1 _ (Tactic.le_of_toNat (by rw [hsp, e50]; omega)), MachineState.getMem_setMem_eq]
      exact hret2_16.2.1
    have hn4 : (env.next m).toNat ≤ (env.next m4).toNat := hret4_16.1.1.1.1.1
    have hGX : ∀ X : Reg → Word, X .x27 = R .x27 → X .x26 = R .x26 → G t regs =
        finR (cntR X) (RestL layer.toNat (afterSumcheck layer.toNat tj.sponge.sample.1 cl x) t2) :=
      fun X e27 e26 => by rw [hG, afterSample_run, hrun]; unfold cntR; rw [e27, e26]
    refine hk _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, hret5_16.1.1, ?_, ?_, hret5_16.1.2.2 hc⟩, ?_,
      tj.sponge.sample.1, cl, x, t2, hGX _ rfl rfl, ⟨hT2, (sumcheck_proof hrun).trans hpf⟩, hcb,
      hret2_16.2.2.1, hE1, hE2, ?_⟩
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact h30
    · rw [rd _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact h38
    · have := vecW_of_fresh (m := m) hF hn4
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
      exact this

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.hd_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.hd_okF
