/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.LayOpen

  `VerifyKeccakW.o371W`, `o386W` and `o415W` (labels 371 to 428: the committed outputs' `open`, the word's
  `next_scalar`, the check) where the mirror's run returns openings (`RunSome`): every `Err` refuted by its failing
  run instead of handed to the epilogue (`o371S`, `o386S`, `o415S`).

  ## Main results

  * `o371S`, `o386S`, `o415S`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakW.LayOuts

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- **The outputs' `open` with values** (label 371 to 386) through `OpenW.FnT`: `Err` refuted (`hsome`, labels
    410 to 414), else its slot's challenges, row and value to label 386. -/
theorem o371S (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO : Nat} (hnO : 2544 + needO ≤ need) (hop : OpenW.FnT env p L.«open».idx needO)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hls : regs .x15 = regs .x12)
    (hd : (regs .x13).toNat ≤ 12)
    (hsome : RunSome regs t inst output)
    (hk : ∀ R M, K386W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I371W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h19, h20, h27, h4, hF, hC1, hC2, h23, h22, hB⟩, first, committed, c, tk, hrun, hTt, h25, h24,
    hfa, hca⟩, h16'⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hsg := segments_le (sh := shOf regs) hd
  have hop' := opW_sealed (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549224#64) hop hC.tO hlim
    hW.top_le h16 hT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (shOf regs) 1
    ((shOf regs).segments - 1) first committed tk
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 ∧
    R .x16 = BitVec.ofNat 64 ((shOf regs).segments - 1) := ⟨h2, h19, h20, h27, h25, h24, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hC1 (And.intro hC2 (And.intro hF (And.intro h23 h22)))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hfa hca))
  clear hB h2 h19 h20 h27 h25 h24 h16' hC1 hC2 hF h23 h22 hrun hTt hfa hca
  rv_introT hR
  rv_symT hp stop [772, 130] with [hL, hlim, h16] using [hop']
  · obtain ⟨hB, hC1, -, -, -, -⟩ := hX.down
    obtain ⟨-, hTt, hfa, -⟩ := hV trivial
    unfold OpPreW
    refine ⟨by unfold OpPre; exact ⟨rfl, rfl, rfl, rfl, hC1, hB⟩, by rg; rw [hls], by rg; rfl, ?_,
      by rg; omega, by omega, by rg, by rg, hTt, hfa⟩
    rg
    rw [BitVec.toNat_ofNat]
    omega
  all_goals
    unfold OpQW at hret1_16
    obtain ⟨hop1, hh1, hm⟩ := hret1_16
    unfold OpPost at hop1
    have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 :=
      (f2_fk hX.down.2.2.2.1 hop1.2.1 hlim (by decide)).1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  all_goals
    obtain ⟨hrun, -, -, hca⟩ := hV trivial
    rcases hr : (Model.openRust (shOf regs) first 1 ((shOf regs).segments - 1) committed).run tk with
      _ | ⟨⟨slot, row, v'⟩, t1⟩ <;> rw [hr] at hm
  · exact absurd (hrun.trans (afterLayers_open_none hsg.1 hr)) hsome
  · exact absurd hc (muW_tag hm.1)
  · exact absurd hm hc
  · obtain ⟨-, hC1, hC2, hF, h23, h22⟩ := hX.down
    obtain ⟨hsl, hrow, hval, hT1⟩ := hm
    have hn1 := hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrow hval
    refine hk _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, f2_fk hF hop1.2.1 hlim (by decide),
      claim_fk hC2 hop1.2.1 hn1 hlim (by decide) (by decide) (by decide) (by decide), ?_, ?_, hop1.2.2 hc, rfl,
      rfl, hop1.1⟩, c, slot, row, v', t1, hrun.trans (afterLayers_open_some hsg.1 hr), hT1,
      claim_fkW hca hop1.2.1 hh1 hlim (by decide) (by decide) (by decide) (by decide), hsl, hrow, openRust_row hr,
      hval⟩
    · rw [fk_rd (c := 18446744073709549320#64) hop1.2.1 hlim (by decide) (by decide) (by decide)]
      exact h23
    · rw [fk_rd (c := 18446744073709549328#64) hop1.2.1 hlim (by decide) (by decide) (by decide)]
      exact h22

set_option rv_sym.heap true in
/-- **The word's `next_scalar` with values** (label 386 to 415) through `NextScalar.spec`: `Err` refuted (`hsome`,
    label 404), else the word in `s9`, `a3` and the rest from the check on. -/
theorem o386S (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 2544 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hsome : RunSome regs t inst output)
    (hk : ∀ R M, K415W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K386W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hV0, h18, h8, hB⟩, c, slot, row, value, t1, hrun, hT1,
    hca, hsl, hrow, hlen, hval⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hns' := nsW_sealed (ret := ret) (s := 18446744073709550448#64) hns hnsP hC.tO hlim hW.top_le h16 hT
    (by decide) (by decide) (by decide) t1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧
    R .x18 = M.getMem (top + 18446744073709550456#64) ∧ R .x8 = M.getMem (top + 18446744073709550464#64) :=
    ⟨h2, h27, h18, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨q, hq8, hq16, hqE, hqL⟩ := VerifyLayerW.muW_words hsl
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq8 hq16
  have hr0 := row0 hrow hlen
  have hv0 := eat_words hval
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr0 hv0
  have hX := PLift.up (And.intro hB (And.intro hC2 (And.intro hF (And.intro h23 (And.intro h22 hV0)))))
  have hVv := fun (_ : True) => And.intro hrun (And.intro hT1 (And.intro hca (And.intro hq8 (And.intro hq16
    (And.intro hqE (And.intro hqL (And.intro hr0 hv0)))))))
  clear hB hC2 hF h23 h22 hV0 h2 h27 h18 h8 hrun hT1 hca hsl hrow hval hq8 hq16 hqE hqL hr0 hv0
  rv_introT hR
  rv_symT hp stop [830, 808] with [hL, hlim, h16] using [hns']
  · unfold NsPreW
    exact ⟨by unfold TrPre; exact ⟨rfl, rfl, rfl, hX.down.1⟩, (hVv trivial).2.1⟩
  all_goals
    unfold NsQW at hret1_16
    obtain ⟨hnp, hh2, hm⟩ := hret1_16
    unfold NsPost at hnp
    have hA2 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 :=
      (f2_fk hX.down.2.2.1 hnp.2 hlim (by decide)).1
    have hn1 := hret1_14.1
    rcases hr : Model.TM.nextScalar.run t1 with _ | ⟨word, t2⟩ <;> rw [hr] at hm
  all_goals first
    | (rw [hA2]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2)
    | exact absurd hm.1 hc
    | exact absurd (hc.symm.trans hm) (by decide)
    | (obtain ⟨hrun, -⟩ := hVv trivial
       exact absurd (hrun.trans (run_bind_none hr)) hsome)
    | (obtain ⟨hrun, -, hca, hq8, hq16, hqE, hqL, hr0, hv0⟩ := hVv trivial
       obtain ⟨-, hC2, hF, h23, h22, hV0⟩ := hX.down
       have hv := vecOk_of hV0
       simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
       obtain ⟨-, hw, hT2⟩ := hm
       have hw' := eat_words hw
       simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw'
       refine hk _ _ ⟨⟨rfl, h19, h20, rfl, h4, f2_fk hF hnp.2 hlim (by decide),
         claim_fk hC2 hnp.2 hn1 hlim (by decide) (by decide) (by decide) (by decide), ?_, ?_, ⟨_, hv.mono hn1⟩,
         hnp.1⟩, c, slot, row, value, word, t2, hrun.trans (run_bind_some hr), hT2,
         claim_fkW hca hnp.2 hh2 hlim (by decide) (by decide) (by decide) (by decide), ?_, hq16, ?_, hr0.1, hr0.2,
         hv0.1, hv0.2, hw'.1, hw'.2⟩
       · rw [fk_rd (c := 18446744073709549320#64) hnp.2 hlim (by decide) (by decide) (by decide)]
         exact h23
       · rw [fk_rd (c := 18446744073709549328#64) hnp.2 hlim (by decide) (by decide) (by decide)]
         exact h22
       · rw [hq8]
         exact hqE.keep (hh2.keeps (by simpa only [List.length_map, Layouts.E.byteSize] using hqL))
       · rw [hq8]
         exact hh2.live hqL)

set_option rv_sym.heap true in
/-- **The outputs' check with values** (label 415): unchecked to label 428, else `row[0] * word` through `E::mul`
    against the value, `Err` (label 404) refuted (`hsome`), else label 428. -/
theorem o415S (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 2544 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hsome : RunSome regs t inst output)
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
  · refine absurd (hrun.trans (wc_fail ht ?_)) hsome
    rw [hE] at hc
    exact fun h => hc (by rw [h])
  · refine absurd (hrun.trans (wc_fail ht ?_)) hsome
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

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.o371S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.o371S

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.o386S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.o386S

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.o415S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.o415S
