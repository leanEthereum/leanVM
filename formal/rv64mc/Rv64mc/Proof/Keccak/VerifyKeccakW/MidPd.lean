/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidPd

  `verify_keccak`'s functional proof, labels 191 to 214 (`VerifyKeccakT.pd_ok` with values): the segment's kernel's
  element `segments - 1` (bounds-checked; in range, `seg_lt`), the lanes' prefix of `25` (checked), `dot` with
  `output` through `DotOwnT.specT` with its value (`dtM`), `E::mul`; that is `afterLanes`' `last`, its `dot` `some`
  (`afterLanes_run`), to `I214W`.

  ## Main results

  * `seg_lt`, `afterLanes_run`, `pdW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidBase

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Keccak.VerifyKeccakW (weightsOf segmentsT segBitsT segments_table segBits_table afterLanes
  afterLast)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **The index `segments - 1` is in the segment's kernel**, of `2 ^ segment_bits` elements, at a depth of at most
    `12`. -/
theorem seg_lt {l d : Nat} (hd : d ≤ 12) :
    Model.KeccakShape.segments ⟨l, d⟩ - 1 < 2 ^ VerifyKeccakW.segBits ⟨l, d⟩ ∧
      VerifyKeccakW.segBits ⟨l, d⟩ < 64 := by
  rw [segments_table l d (by omega), segBits_table l d (by omega)]
  have h : ∀ d < 13, segmentsT.getD d 0 - 1 < 2 ^ segBitsT.getD d 0 ∧ segBitsT.getD d 0 < 64 := by decide
  exact h d (by omega)

/-- **`last`'s `dot` is `some`**: what is left after the lanes' kernel is `afterLast` of `last`. -/
theorem afterLanes_run {sh : Model.KeccakShape} {inst output segment lanes : List E} {v : E}
    (h : Model.dotRust (lanes.take 25) output = some v) (tk : Model.TState) :
    (afterLanes sh inst output segment lanes).run tk =
      (afterLast sh inst (inst.drop 4 ++ segment) (weightsOf lanes)
        ((Model.eqKernelRust segment).getD (sh.segments - 1) 0 * v)).run tk := by
  unfold afterLanes
  rw [h]
  rfl

/-- `E::mul`'s limbs of two elements' limbs. -/
theorem emul_limbs (a b : E) :
    Model.eMul ((Model.limbs a).1, (Model.limbs a).2) ((Model.limbs b).1, (Model.limbs b).2) =
      Model.limbs (a * b) :=
  Model.eMul_eq a b

set_option rv_sym.heap true in
/-- **`last` with values** (labels 191 to 214): the kernel's element `segments - 1` (to `panic_bounds_check` past
    its length), the lanes' prefix of `25` (to `slice_index_fail` if shorter), `dot` with `output`, `E::mul`; to
    `I214W`. -/
theorem pdW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM needP needF : Nat} (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnP : 2544 + needP ≤ need) (hnF : 2544 + needF ≤ need)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hPre : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2r : regs .x2 = top)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (h214 : ∀ R M, I214W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, D191W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 382, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, h10, h12, hP, h22, h23, hV, hK⟩, h10v, h26, h21, M0, segment, lanePt, tk,
    ⟨hVL, hB0, hA⟩, hWt, hWl, hKm⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hdt' := dtM (ret := ret) (regs := regs) (m := m) hdt hlim ((Model.eqKernelRust lanePt).take 25) output
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x12 = regs .x16 := ⟨h2, h19, h20, h27, h12⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hhe := hW.heapEnd_le
  have hd12 : (regs .x13).toNat ≤ 12 := hPre.2.2.2.2.2.2.2
  obtain ⟨hb, hlc, -⟩ := vecOk_of hK
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb hlc
  have hker : (M.getMem (top + 18446744073709550464#64)).toNat = 0 ∨
      (0x10000000 ≤ (M.getMem (top + 18446744073709550456#64)).toNat ∧
        (M.getMem (top + 18446744073709550456#64)).toNat + 16 * (M.getMem (top + 18446744073709550464#64)).toNat ≤
          env.heapEnd.toNat ∧ (M.getMem (top + 18446744073709550456#64)).toNat % 8 = 0) := by
    rcases hb with hb | ⟨b1, b2, b3⟩
    · left; omega
    · right; unfold Env.Live at b2; exact ⟨b1, by omega, b3⟩
  have hsh : (R .x10 <<< 4).toNat = 16 * (R .x10).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  -- the values in `M`: the lanes' kernel, `output`, the segment's kernel's element `segments - 1`
  have hVM := vl_keep hVL hB0 hlim hT hA
  have hlen : (Model.eqKernelRust lanePt).length = 32 := by
    rw [VerifyLayerW.eqk_length _ (by rw [hVL.2.2.1]; decide), hVL.2.2.1]; rfl
  have hEL : EListAt M (R .x22) ((Model.eqKernelRust lanePt).map Model.limbs) := by
    obtain ⟨lp, lc, hva, -⟩ := hVM.2.2.2.2.2
    have := hva.elems
    rw [← hva.ptr_eq, Runtime.VecHdrT.vecPtr_eq] at this
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
    rw [h22]; exact this
  have hOut : EListAt M (regs .x16) (output.map Model.limbs) := out_keep hPre hP.1 (by omega) h2r
  have hol : output.length = 25 := hPre.2.2.2.2.2.1
  obtain ⟨hsl, hsg⟩ := seg_lt (l := (regs .x12).toNat) hd12
  have hkl : (Model.eqKernelRust segment).length = 2 ^ VerifyKeccakW.segBits (shOf regs) := by
    rw [VerifyLayerW.eqk_length _ (by rw [hVL.2.1]; exact hsg), hVL.2.1]
  obtain ⟨kp, kc, hkv, -⟩ := hKm
  have hidx : (shOf regs).segments - 1 < (Model.eqKernelRust segment).length := by rw [hkl]; exact hsl
  have gk : M.getMem (M.getMem (top + 18446744073709550456#64) + R .x10 <<< 4) =
        (Model.limbs ((Model.eqKernelRust segment).getD ((shOf regs).segments - 1) 0)).1 ∧
      M.getMem (M.getMem (top + 18446744073709550456#64) + R .x10 <<< 4 + 8#64) =
        (Model.limbs ((Model.eqKernelRust segment).getD ((shOf regs).segments - 1) 0)).2 := by
    have hpt := hkv.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq] at hpt
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
    have hb2 := hkv.elems.1
    simp only [List.length_map, Layouts.E.byteSize] at hb2
    have e : R .x10 <<< 4 = BitVec.ofNat 64 (16 * ((shOf regs).segments - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [hsh, h10v, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : (shOf regs).segments - 1 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this]; omega
    have hk : (shOf regs).segments - 1 < ((Model.eqKernelRust segment).map Model.limbs).length := by
      rw [List.length_map]; exact hidx
    rw [hpt, e, List.getD_eq_getElem _ _ hidx]
    have r := elist_rd hkv.elems hk
    rw [List.getElem_map] at r
    exact r
  obtain ⟨dv, hdot⟩ : ∃ v, Model.dotRust ((Model.eqKernelRust lanePt).take 25) output = some v :=
    ⟨_, Model.dotRust_eq (by rw [List.length_take, hlen, hol]; rfl)⟩
  have hDs : ∀ r : Reg → Word, r .x10 = R .x22 → r .x11 = 25#64 → r .x12 = regs .x16 → r .x13 = 25#64 →
      DtS ((Model.eqKernelRust lanePt).take 25) output r M := fun r r10 r11 r12 r13 => by
    unfold DtS
    refine ⟨⟨by rw [r11, List.length_map, List.length_take, hlen]; rfl, ?_⟩,
      ⟨by rw [r13, List.length_map, hol], by rw [r12]; exact hOut⟩⟩
    rw [r10, List.map_take]; exact Whir.EListAt.take hEL 25
  have hX := PLift.up (And.intro hP (And.intro h22 (And.intro h23 (And.intro hV (And.intro hVL (And.intro hB0
    (And.intro hA (And.intro hWt (And.intro hWl (And.intro gk (And.intro hdot hDs)))))))))))
  clear hP h2 h19 h20 h27 h12 h22 h23 hV hK hb hlc hVL hB0 hA hWt hWl gk hdot hDs hVM hEL hOut hkv
  rv_introT hR
  rv_symT hp stop [428] with [hL, hlim] using [hdt', hem, hpb, hsf]
  all_goals try (
    have hlt := BitVec.lt_def.1 hc_1
    rcases hker with h0 | ⟨b1, b2, b3⟩
    · omega
    have ea : (M.getMem (top + 18446744073709550456#64) + R .x10 <<< 4).toNat =
        (M.getMem (top + 18446744073709550456#64)).toNat + 16 * (R .x10).toNat := by
      rw [BitVec.toNat_add, hsh]; omega
    have ea8 : (M.getMem (top + 18446744073709550456#64) + R .x10 <<< 4 + 8#64).toNat =
        (M.getMem (top + 18446744073709550456#64)).toNat + 16 * (R .x10).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), ea]
    first
      | (refine hW.heapObj ?_ ?_ <;> omega)
      | omega)
  · unfold DtPre
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    obtain ⟨hP, h22, h23, -⟩ := hX.down
    obtain ⟨lb, ll, -⟩ := vecOk_of hP.2.2.2.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at lb ll
    rw [h23] at hc
    rw [h22]
    have hlt := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hlt
    rcases lb with l0 | ⟨l1, l2, l3⟩
    · omega
    unfold Env.Live at l2
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ho := ownSlice_mono (M := M) (top' := top + 18446744073709549072#64) hC.sO hn0 (by omega)
    rcases ho with ho | ⟨ho1, ho2, ho3⟩
    · omega
    refine ⟨trivial, Multilinear.DotOwnT.owned_of_live (by unfold Env.Live; omega), ho1,
      .inr ⟨.inl ⟨l1, by omega⟩, l3⟩, .inr ⟨ho2, ho3⟩, hP.1⟩
  · exact hX.down.2.2.2.2.2.2.2.2.2.2.2 _ (by rg) (by rg) (by rg) (by rg)
  · obtain ⟨hP, h22, h23, hV, hVL, hB0, hA, hWt, hWl, gk, hdot, -⟩ := hX.down
    unfold TrPost at hret3_16
    obtain ⟨b3, f3⟩ := hret3_16
    obtain ⟨b4, k4⟩ := base_none b3 hlim hret4_14 hret4_18 hret4_15 keep4_1
    have rk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → MachineState.getMem m4 (top + c) = M.getMem (top + c) :=
      fun c hc' => by
        have := c.isLt
        have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
        rw [k4 _ (.inr (by omega)), f3 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := le_trans hret3_14.1 hret4_14.1
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have kk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ b.toNat →
        MachineState.getMem m4 b = M.getMem b := fun b hb => by
      rw [keep4_2 b (by have := hret3_14.1; rw [hsp]; omega), keep3_2 b (by rw [hsp]; omega)]
    have hA4 : Agree env top M0 m4 := hA.trans hn4 fun b hb => kk b (by have := hA.1; omega)
    obtain ⟨⟨hrun, htr⟩, hsg', -, -, hpt, -⟩ := vl_keep hVL hB0 hlim hT hA4
    rw [dtQ] at hret3_17
    obtain ⟨d1, d2⟩ := hret3_17 dv hdot
    have hW4 : EListAt m4 (M.getMem (top + 18446744073709549096#64))
        ((weightsOf (Model.eqKernelRust lanePt)).map Model.limbs) := hWt.keep fun b hb => kk b (.inl (by
      unfold InRange at hb; unfold Env.Live at hWl
      simp only [List.length_map, weightsOf_length, Layouts.E.byteSize] at hb; omega))
    obtain ⟨-, ⟨f1, f2, f3', f4⟩, -, -, -, -, v68, -⟩ := hP
    refine h214 _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ⟨by rw [rk _ (by decide)]; exact f1,
      by rw [rk _ (by decide)]; exact f2, by rw [rk _ (by decide)]; exact f3', by rw [rk _ (by decide)]; exact f4⟩,
      VerifyLayerT.vec_keep3 v68 hn4 (rk _ (by decide)) (by rw [BitVec.add_assoc]; exact rk _ (by decide))
        (by rw [BitVec.add_assoc]; exact rk _ (by decide)), by rw [rk _ (by decide)]; exact hV.mono hn4, b4⟩,
      by simp only [Tactic.rf], segment, lanePt,
      (Model.eqKernelRust segment).getD ((shOf regs).segments - 1) 0 * dv, tk,
      ⟨hrun.trans (afterLanes_run hdot tk), htr⟩,
      ⟨hpt, by simp only [Tactic.rf]; exact h26, by simp only [Tactic.rf]; exact h21,
        by rw [rk _ (by decide)]; exact hW4, by rw [rk _ (by decide)]; unfold Env.Live at hWl ⊢; omega, hsg'⟩, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [gk.1, gk.2, d1, d2, emul_limbs]
    · simp only [Tactic.rf]; rw [gk.1, gk.2, d1, d2, emul_limbs]

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.seg_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.seg_lt

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.afterLanes_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.afterLanes_run

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.emul_limbs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.emul_limbs

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.pdW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.pdW
