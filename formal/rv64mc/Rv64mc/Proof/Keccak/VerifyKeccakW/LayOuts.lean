/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.LayOuts

  `verify_keccak`'s committed outputs with values, from their check to the inputs' `sumcheck` (template labels 415
  to 441): `VerifyKeccakT/Outputs.lean`'s `o415` and `o428` re-run with the run's rest. The check (`o415W`): unchecked
  (`wc_false`) to label 428, else `row[0] * word` through `E::mul` (`EMulT.specT`, `eMul_eq`) against the value,
  `Err` where they differ (`wc_fail`), else label 428 (`wc_ok`, `limbs_injW`). The outputs' point (`o428W`):
  `[instance, slot].concat()` through `ConcatSliceEW.FnT` (`ccW_sealed`) into `sp + 0x148`, to label 441 with
  `I441W`: what is left `inputsOf` with the outputs `some (instance ++ slot, word)`.

  ## Main definitions

  * `K428W`

  ## Main results

  * `limbs_injW`, `claimAt_f0`, `inst_len`, `o415W`, `o428W`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.LayOpen

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

theorem limbs_injW {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  rw [← Model.ofLimbsW_limbs x, ← Model.ofLimbsW_limbs y, h]

/-- **The last claim at `sp + 0xf0` kept** by a memory agreeing below `NEXT` and on the frame. -/
theorem claimAt_f0 {X : MachineState} {c : KeccakClaim} (h : ClaimAt env M (top + 18446744073709549312#64) c)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ x.toNat → X.getMem x = M.getMem x) :
    ClaimAt env X (top + 18446744073709549312#64) c := by
  have e : (top + 18446744073709549312#64).toNat = top.toNat - 2304 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact claimAt_keepW h (by rw [e]; omega) hn fun x hx => hk x (by rw [e] at hx; omega)

/-- **At the outputs' point with values** (label 428): `K415`, the last claim `c` at `sp + 0xf0`, the slot's
    challenges at `s2` (`s0` of them, allocated), the word in `s9`, `a3`, and what is left from `tk`: the inputs, with
    the outputs `(instance ++ slot, word)`. -/
def K428W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  K415 env ret top regs m R M ∧ ∃ (c : KeccakClaim) (slot : List E) (word : E) (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (inputsOf (shOf regs) c (some (inst ++ slot, word))).run tk ∧
    TranscriptAt env M (regs .x11) tk ∧ ClaimAt env M (top + 18446744073709549312#64) c ∧
    EListAt M (R .x18) (slot.map Model.limbs) ∧ R .x8 = BitVec.ofNat 64 slot.length ∧
    env.Live M (R .x18) (16 * slot.length) ∧ R .x25 = (Model.limbs word).1 ∧ R .x13 = (Model.limbs word).2

set_option rv_sym.heap true in
/-- **The outputs' check with values** (label 415): unchecked to label 428, else `row[0] * word` through `E::mul`
    against the value, `Err` (label 404) where they differ, else label 428. -/
theorem o415W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 2544 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K428W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K415W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩, c, slot, row, value, word, tk, hrun, hTt, hca,
    hsE, hs8, hsL, h26, h24, h21, h9, h25, h13⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧
    R .x26 = (Model.limbs (row.getD 0 0)).1 ∧ R .x24 = (Model.limbs (row.getD 0 0)).2 ∧
    R .x21 = (Model.limbs value).1 ∧ R .x9 = (Model.limbs value).2 ∧ R .x25 = (Model.limbs word).1 ∧
    R .x13 = (Model.limbs word).2 := ⟨h2, h27, h26, h24, h21, h9, h25, h13⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT := hB.2.1.2.1
  have hck := hTt.checked
  have e352 : regs .x11 + BitVec.ofNat 64 Layouts.Transcript.checked = regs .x11 + 352#64 := rfl
  rw [e352] at hck
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 hS)))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hca (And.intro hsE (And.intro hs8 hsL))))
  clear hB h2 h27 hC2 hF h23 h22 hS hrun hTt hca hsE hs8 hsL h26 h24 h21 h9 h25 h13
  rv_introT hR
  rv_symT hp stop [856, 808] with [hL, hlim, h16] using [hmul]
  · have hf : tk.checked = false := by rw [← VerifyLayerW.checked_byte, ← hck]; exact hc
    obtain ⟨b, hF, hC2, h23, h22, hS⟩ := hX.down
    obtain ⟨hrun, hTt, hca, hsE, hs8, hsL⟩ := hV trivial
    exact hk _ _ ⟨⟨rfl, h19, h20, rfl, h4, hF, hC2, h23, h22, hS, b⟩, c, slot, word, tk, hrun.trans (wc_false hf),
      hTt, hca, hsE, hs8, hsL, rfl, rfl⟩
  all_goals
    have ht : tk.checked = true := by
      cases h : tk.checked
      · exact absurd (by rw [hck, h]; rfl) hc_1
      · rfl
    have hE : Model.eMul ((Model.limbs (row.getD 0 0)).1, (Model.limbs (row.getD 0 0)).2)
        ((Model.limbs word).1, (Model.limbs word).2) = Model.limbs (row.getD 0 0 * word) := Model.eMul_eq _ _
    obtain ⟨b, hF, hC2, h23, h22, ⟨cc, hS⟩⟩ := hX.down
    obtain ⟨b1, kk⟩ := base_none b hlim hret1_14 hret1_18 hret1_15 keep1_1
    have hn1 := hret1_14.1
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk (s := 18446744073709550448#64)
      (fk_none fun a h => kk a (.inr h)) hn1 hlim (by decide) (by decide) ⟨hF, hC2, h23, h22⟩
    obtain ⟨hrun, hTt, hca, hsE, hs8, hsL⟩ := hV trivial
  · refine e404W env p i L hp hlim h16 hW hC hfin _ _ ⟨⟨rfl, .inl rfl, hF'.1, b1⟩, hrun.trans (wc_fail ht ?_)⟩
    rw [hE] at hc
    exact fun h => hc (by rw [h])
  · refine e404W env p i L hp hlim h16 hW hC hfin _ _ ⟨⟨rfl, .inl rfl, hF'.1, b1⟩, hrun.trans (wc_fail ht ?_)⟩
    rw [hE] at hc
    exact fun h => hc (by rw [h])
  · rw [hE] at hc hc_2
    have heq : row.getD 0 0 * word = value := limbs_injW (Prod.ext hc_2 hc)
    have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := b.1.1.2.1
    have hkk : ∀ x : Word, x.toNat < (env.next M).toNat ∨ top.toNat ≤ x.toNat →
        MachineState.getMem m1 x = M.getMem x := fun x hx => kk x (by have := env.layout; omega)
    refine hk _ _ ⟨⟨rfl, h19, h20, rfl, h4, hF', hC2', h23', h22', ⟨cc, hS.mono hn1⟩, b1⟩, c, slot, word, tk,
      hrun.trans (wc_ok ht heq), VerifyLayerW.tr_keep hTt hC.tO.1.2 hT
        (VerifyLayerW.proofSafe_of_owned b.2.2.1) hn1 hkk,
      claimAt_f0 hca hlim hn1 kk,
      hsE.keep fun x hx => kk x (.inl (by
        unfold InRange at hx; unfold Env.Live at hsL
        simp only [List.length_map, Layouts.E.byteSize] at hx; omega)),
      hs8, Nat.le_trans hsL hn1, rfl, rfl⟩

/-- `instance`'s length in `a5`. -/
theorem inst_len {t : Model.TState} {inst output : List E}
    (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) : (regs .x15).toNat = inst.length := by
  obtain ⟨-, -, ⟨h15, hE⟩, -⟩ := hP
  have := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at this h15
  rw [h15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option rv_sym.heap true in
/-- **The outputs' point with values** (label 428): `[instance, &slot].concat()` through `ConcatSliceEW.FnT` into
    `sp + 0x148`, to the inputs' `sumcheck` (label 441) with `I441W`. -/
theorem o428W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2r : regs .x2 = top)
    (hk : ∀ R M, I441W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K428W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩, c, slot, word, tk, hrun, hTt, hca, hsE, hs8, hsL,
    h25, h13⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hil := inst_len hP
  have hcc' := ccW_sealed (ret := ret) (s := 18446744073709549400#64) (a := 18446744073709550448#64) hcc hC.tO hlim
    hW.top_le h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [inst, slot]
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x25 = (Model.limbs word).1 ∧ R .x13 = (Model.limbs word).2 := ⟨h2, h27, h19, h25, h13⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hc := k415_set (v := R .x8) (d := 18446744073709550472#64) hlim (by decide) (by decide)
    (k415_set (v := R .x18) (d := 18446744073709550464#64) hlim (by decide) (by decide)
    (k415_set (v := regs .x15) (d := 18446744073709550456#64) hlim (by decide) (by decide)
    (k415_set (v := M.getMem (top + 18446744073709549104#64)) (d := 18446744073709550448#64) hlim (by decide)
      (by decide)
    (k415_set (v := (Model.limbs word).2) (d := 18446744073709549144#64) hlim (by decide) (by decide)
      ⟨hF, hC2, h23, h22⟩))))
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 (And.intro hS
    hc))))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hca (And.intro hsE (And.intro hs8 hsL))))
  clear hB h2 h27 h19 hC2 hF h23 h22 hS hc hrun hTt hca hsE hs8 hsL h25 h13
  rv_introT hR
  rv_symT hp stop [882] with [hL, hlim, h16] using [hcc']
  all_goals obtain ⟨b, hF, hC2, h23, h22, ⟨cS, hb, hl, -⟩, hc⟩ := hX.down
  all_goals obtain ⟨hrun, hTt, hca, hsE, hs8, hsL⟩ := hV trivial
  all_goals
    have bc := bs_slot hC.tO hlim (c := 18446744073709550472#64) (v := R .x8) (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709550464#64) (v := R .x18) (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709550456#64) (v := regs .x15) (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709550448#64) (v := M.getMem (top + 18446744073709549104#64))
        (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709549144#64) (v := (Model.limbs word).2) (by decide) (by decide) b))))
    have hn : (env.next M).toNat ≤ (env.next ((((((M.setMem (top + 18446744073709549144#64)
        (Model.limbs word).2).setMem (top + 18446744073709550448#64)
        (M.getMem (top + 18446744073709549104#64))).setMem (top + 18446744073709550456#64) (regs .x15)).setMem
        (top + 18446744073709550464#64) (R .x18)).setMem (top + 18446744073709550472#64) (R .x8)))).toNat := by
      nxf; exact Nat.le_refl _
    have hfo : FO top M ((((((M.setMem (top + 18446744073709549144#64)
        (Model.limbs word).2).setMem (top + 18446744073709550448#64)
        (M.getMem (top + 18446744073709549104#64))).setMem (top + 18446744073709550456#64) (regs .x15)).setMem
        (top + 18446744073709550464#64) (R .x18)).setMem (top + 18446744073709550472#64) (R .x8))) := by
      repeat (refine fo_set ?_ hlim (by decide))
      exact fo_refl
    have hsp : (top + 18446744073709549072#64).toNat ≤ top.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := top.isLt; omega
    have hlay := env.layout
    have hsEl := hsE.1
    simp only [List.length_map, Layouts.E.byteSize] at hsEl
    have hsl : (R .x8).toNat = slot.length := by rw [hs8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold CcPreW
    refine ⟨?_, ?_⟩
    · unfold CcPre
      refine ⟨rfl, rfl, rfl, by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide,
        by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide, fun k hk => ?_, bc⟩
      obtain _ | _ | k := k
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        rw [hF.2.2.1] at hn ⊢
        exact Multilinear.StackPointT.sliceT_of_own hC.sI hW.nextAddr_ge hW.heapEnd_le (by omega) hsp
          (by omega) (Nat.le_trans hn0 hn)
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        exact Multilinear.StackPointT.sliceT_of_own (m := M) (top := top)
          (Multilinear.OwnSliceT.OwnSlice.of_bufT hb hl hnM) hW.nextAddr_ge hW.heapEnd_le hnM hsp (by omega) hn
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hk
        omega
    · refine ⟨by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl, fun k hk => ?_⟩
      obtain _ | _ | k := k
      · simp only [List.getElem_cons_zero]
        unfold ConcatSlice.Slice SliceArgs
        simp only [Nat.mul_zero, Nat.zero_add, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rdf
        obtain ⟨hOw, -, hal8⟩ := (ownSlice_mono hC.sI (Nat.le_trans hn0 hn) hsp).resolve_left (by omega)
        have hiE := inst_keep hP bc (by omega) h2r
        rw [hil, ← hF.2.2.1] at hOw
        rw [← hF.2.2.1] at hal8 hiE
        exact ⟨⟨hP.2.2.1.1, hiE⟩, .inr ⟨hal8, hOw⟩⟩
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        unfold ConcatSlice.Slice SliceArgs
        simp only [Nat.mul_one, Nat.reduceAdd, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rdf
        refine ⟨⟨by rw [List.length_map]; exact hs8, hsE.keep fun x hx => hfo x (.inl (by
          unfold InRange at hx; unfold Env.Live at hsL
          simp only [List.length_map, Layouts.E.byteSize] at hx; omega))⟩, ?_⟩
        rcases hb with h0 | ⟨-, -, h8⟩
        · exact .inl (List.eq_nil_of_length_eq_zero (by omega))
        · refine .inr ⟨h8, .inl ?_, ?_⟩
          · unfold Env.Live at hsL; omega
          · unfold Env.Live at hsL; omega
      · simp at hk
  · unfold CcQW at hret1_16
    obtain ⟨hvp, hh1, hab, hfr⟩ := hret1_16
    unfold VPost at hvp
    obtain ⟨b1, k1, hv⟩ := hvp
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk k1 hret1_14.1 hlim (by decide) (by decide) hc
    have hv' := vecOk_of hv
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    have hTc := tr_fo hTt b hlim hT hfo
    refine hk _ _ ⟨⟨rfl, rfl, h20, hF.2.1, h4, hF', hC2', h23', h22', .inr hv', b1⟩, c, some (inst ++ slot, word),
      tk, ⟨hrun, VerifyLayerW.tr_keep hTc hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned bc.2.2.1) hh1.1
        fun x hx => hx.elim (hh1.2 x) (hab x)⟩, ?_, ?_⟩
    · refine claim_fkW ?_ k1 hh1 hlim (by decide) (by decide) (by decide) (by decide)
      iterate 5
        refine claimAt_slot ?_ (by (try nxf); exact hnM) hlim (by decide) (by decide) (by decide) (by decide)
      exact hca
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hfr
      obtain ⟨ptr, cap, hva, hfr'⟩ := hfr
      have hle := hva.len_le
      simp only [List.length_map, List.length_append] at hle
      refine ⟨⟨ptr, cap, hva, ?_⟩, rfl, rfl, ?_⟩
      · rcases hfr' with h0 | ⟨-, h2'⟩
        · omega
        · unfold Env.Live; simp only [List.length_map, List.length_append, Layouts.E.byteSize] at h2' ⊢
          omega
      · rw [fk_rd (c := 18446744073709549144#64) k1 hlim (by decide) (by decide) (by decide)]
        rdf

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.o415W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.o415W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.o428W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.o428W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.limbs_injW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.limbs_injW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_f0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_f0

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.inst_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.inst_len
