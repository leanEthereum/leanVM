/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpTD

  `verify_keccak`'s inputs' check with values (label 573), `VerifyKeccakT.pD` and `VerifyKeccakT.e532` re-run:
  `dot(row, slices)` through `DotOwnT.specT` on the two lists (`dtK`; both have `64` elements, so `dot` returns
  the mirror's), `E::mul` of `multilinear_eval`'s value and the dot, and the comparison with `open`'s value a limb
  at a time: where a limb differs the run fails and `Err` goes into the result (label 532, `e532W`), where both agree
  the run returns the openings (label 543, `TOkW`).

  ## Main results

  * `e532W`, `pDW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpTA

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- **The inputs' mismatch with values** (label 532): `Err` into the result, where the run fails. -/
theorem e532W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M) ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1064, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ (finErrLast (res_k (k := 8) hB hC hlim (by omega) _) hC hlim rfl hnone)

set_option rv_sym.heap true in
/-- **The inputs' check with values** (label 573): `dot` of the row and the slices, `E::mul`, the comparison with
    `open`'s value: equal (543, the openings returned) or the mismatch (532, where the run fails). -/
theorem pDW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (herr : ∀ R M, ((R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M) ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1064, ret, top⟩ :: rest, R, M⟩)
    (h543 : ∀ R M, TOkW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TBW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hTB, claim, outs, low, slot, row, v, slices, t3, a, hrun, ht, hVT, hrow, hl64, h8v, h28v, hm, h22a,
    h9a, hl64s⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hdt' := dtK (ret := ret) hdt hC hlim hT row slices t3
  obtain ⟨d, hd⟩ : ∃ d, Model.dotRust row slices = some d := ⟨_, Model.dotRust_eq (by rw [hl64, hl64s])⟩
  have hrun' := hrun.trans (tail_cmp ht hm hd)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = (Model.limbs v).1 ∧ R .x22 = (Model.limbs a).1 ∧
    R .x9 = (Model.limbs a).2 := ⟨hTB.1, h8v, h22a, h9a⟩
  have hB := hTB.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hTB (And.intro hVT (And.intro hrow (And.intro h28v hrun'))))
  clear hTB hB hVT hrow h28v hrun' hrun
  rv_introT hR
  rv_symT hp stop [1064, 1086] with [hL, hlim] using [hdt', hmul]
  · unfold DtK DtPre
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    obtain ⟨⟨-, -, -, -, -, -, -, ⟨hb, hl, -⟩, hB⟩, hVT, hrow, -⟩ := hX.down
    obtain ⟨cap, -, -, -, hsE, hsl, -⟩ := hVT.2.2.2.2.2.1
    have h0 : (M.getMem (top + 18446744073709549120#64)).toNat = 64 := by
      rw [hsl, hl64s]; rfl
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e : (top + 18446744073709549424#64).toNat = top.toNat - 2192 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h64 : (64#64 : Word).toNat = 64 := rfl
    rcases hb with hb | ⟨hge, hlv, hal⟩
    · omega
    unfold Env.Live at hlv
    have hlay := env.layout
    refine ⟨⟨trivial, ⟨.inr (by omega), by omega⟩, ⟨.inl (by omega), by omega⟩,
      .inr ⟨.inr ⟨by omega, ?_⟩, by omega⟩, .inr ⟨.inl ⟨hge, by omega⟩, hal⟩, hB⟩,
      ⟨by simp [hl64], hrow⟩, ⟨by simpa using hsl, hsE⟩, hVT.1⟩
    have := hW.top_le
    omega
  all_goals
    obtain ⟨⟨h2', h40, h10, hcl, hout, hlo, hsl, hv, hB⟩, hVT, -, h28v, hrun'⟩ := hX.down
    unfold DtKQ at hret1_16
    obtain ⟨hpost, hh1, htr1, hdv⟩ := hret1_16
    unfold TrPost at hpost
    obtain ⟨b1, f1⟩ := hpost
    obtain ⟨b2, k2⟩ := base_none b1 hlim hret2_14 hret2_18 hret2_15 keep2_1
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := hret1_14.1.trans hret2_14.1
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → m2.getMem (top + e) = M.getMem (top + e) :=
      fun e h => by
        have := e.isLt
        have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by
          rw [BitVec.toNat_add]; omega
        rw [k2 _ (.inr (by omega)), f1 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
    have hdv' := hdv d hd
    have hprod : Model.eMul ((Model.limbs a).1, (Model.limbs a).2) (r1 .x10, r1 .x11) = Model.limbs (a * d) := by
      rw [hdv'.1, hdv'.2]; exact Model.eMul_eq a d
  · rw [hprod] at hc
    refine herr _ _ ⟨⟨⟨rfl, h40, rfl⟩, b2⟩, hrun'.trans ?_⟩
    have hne : ¬ a * d = v := fun he => hc (by rw [he])
    simp only [hne, ↓reduceIte]
  · rw [hprod] at hc hc_1
    have hea : a * d = v := VerifyLayerW.eq_of_limbs hc_1 (by rw [hc]; exact h28v)
    have hh2 : HeapKept env m1 m2 := ⟨hret2_14.1, fun b hb => k2 b (.inl hb)⟩
    have hhA := hkT hh1 hh2
    have hlo2 : Lo top M m2 := fun b h1 h2 => by
      rw [k2 _ (.inr (by omega)), f1 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
    have htr2 := trK b1 hC hT htr1 hh2 fun b h1 _ => k2 _ (.inr (by omega))
    exact h543 _ _ ⟨⟨tb_keep ⟨h2', h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ b2 hn (fun e h1 _ => rd e h1) h2'.symm
      rfl rfl rfl rfl rfl rfl, h40⟩, claim, outs, low, slot, slices, t3,
      hrun'.trans (by simp only [hea, ↓reduceIte]),
      hVT.keep hlim hhA hlo2 htr2 rfl rfl rfl rfl rfl rfl rfl⟩
  · rw [hprod] at hc hc_1
    refine herr _ _ ⟨⟨⟨rfl, h40, rfl⟩, b2⟩, hrun'.trans ?_⟩
    have hne : ¬ a * d = v := fun he => hc (by rw [he]; exact h28v.symm)
    simp only [hne, ↓reduceIte]

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.e532W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.e532W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pDW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pDW
