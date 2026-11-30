/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpTA

  `verify_keccak` from the slices' `next_scalars` (label 512) with values, `VerifyKeccakT.pA` and
  `VerifyKeccakT.e529` re-run: `next_scalars`' `Err` and `multilinear_eval`'s into the result where the run fails
  (label 529, `e529W`), the unchecked transcript (label 543: the run returns the openings, `TOkW`), and
  `multilinear_eval(claim.mu, low)` through `MultilinearEvalEW.FnT` (`mlK`) on the checked one (label 573, `TBW`).

  ## Main definitions

  * `VT`, `TOkW`, `TBW`

  ## Main results

  * `VT.keep`, `e529W`, `pAW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpTCalls

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **The values the last parts carry** (labels 543 and 573): the transcript at `t3`, the claim, the committed
    outputs, `low` (`s10`, `s5`), the slot's challenges (`s2`, `s8`), the slices (`s3`, `s4`, `sp + 0x30`). -/
def VT (env : Env) (top : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) (claim : KeccakClaim)
    (outs : Option (List E × E)) (low slot slices : List E) (t3 : Model.TState) : Prop :=
  TranscriptAt env M (regs .x11) t3 ∧ ClaimAt env M (top + 18446744073709549312#64) claim ∧
    OutsAt2 env top outs R M ∧ SlW env M (R .x26) (R .x21) low ∧ SlW env M (R .x18) (R .x24) slot ∧
    SlcW env M (R .x19) (R .x20) (M.getMem (top + 18446744073709549120#64)) slices ∧ low ≠ []

/-- **`VT` kept** by the heap, `Lo` and the transcript, the registers it names kept. -/
theorem VT.keep {env : Env} {top : Word} {regs R R' : Reg → Word} {M X : MachineState} {claim : KeccakClaim}
    {outs : Option (List E × E)} {low slot slices : List E} {t3 : Model.TState}
    (h : VT env top regs R M claim outs low slot slices t3) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hh : HeapKept env M X) (hlo : Lo top M X) (htr : TranscriptAt env X (regs .x11) t3)
    (e26 : R' .x26 = R .x26) (e21 : R' .x21 = R .x21) (e18 : R' .x18 = R .x18) (e24 : R' .x24 = R .x24)
    (e19 : R' .x19 = R .x19) (e20 : R' .x20 = R .x20) (e25 : R' .x25 = R .x25) :
    VT env top regs R' X claim outs low slot slices t3 := by
  obtain ⟨-, hc, ho, hl, hs, hsl, hne⟩ := h
  have e30 : (top + 18446744073709549120#64).toNat = top.toNat - 2544 + 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨htr, claimLo hc hlim hh hlo, outs2K ho hlim hh (fun b h1 h2 => hlo b (by omega) h2) e25,
    by rw [e26, e21]; exact hl.keep hh, by rw [e18, e24]; exact hs.keep hh, ?_, hne⟩
  rw [e19, e20, hlo _ (by omega) (by omega)]
  exact hsl.keep hh

/-- **The openings returned** (label 543): `TB`, the result in `s0`, and the run returns the openings of the claim,
    the committed outputs, `low`, the slot's challenges and the slices at `t3`, `VT`. -/
def TOkW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  (TB env ret top regs m R M ∧ R .x8 = regs .x10) ∧ ∃ (claim : KeccakClaim) (outs : Option (List E × E))
    (low slot slices : List E) (t3 : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      some (opsOf (shOf regs) claim outs low slot slices, t3) ∧
    VT env top regs R M claim outs low slot slices t3

/-- **The inputs' check** (label 573): `TB`, the rest `tailOf` at the checked `t3`, `VT`, the row at `sp + 0x160`,
    `open`'s value in `s0` and at `sp + 0x28`, `multilinear_eval`'s value in `s6`, `s1`, `64` slices. -/
def TBW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  TB env ret top regs m R M ∧ ∃ (claim : KeccakClaim) (outs : Option (List E × E)) (low slot row : List E) (v : E)
    (slices : List E) (t3 : Model.TState) (a : E),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (tailOf (shOf regs) claim outs low slot row v slices).run t3 ∧ t3.checked = true ∧
    VT env top regs R M claim outs low slot slices t3 ∧
    EListAt M (top + 18446744073709549424#64) (row.map Model.limbs) ∧ row.length = 64 ∧
    R .x8 = (Model.limbs v).1 ∧ M.getMem (top + 18446744073709549112#64) = (Model.limbs v).2 ∧
    Model.multilinearEvalRust claim.mu low = some a ∧ R .x22 = (Model.limbs a).1 ∧ R .x9 = (Model.limbs a).2 ∧
    slices.length = 64

set_option rv_sym.heap true in
/-- **`Err` of `next_scalars` or `multilinear_eval` with values** (label 529), where the run fails. -/
theorem e529W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709549072#64 ∧ M.getMem (top + 18446744073709549136#64) = regs .x10) ∧
      BaseM env ret top regs m M) ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1058, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  rv_symT hp stop [130] with [hlim]
  rw [hR_2]
  exact hfin _ _ (finErrLast (res_k (k := 16) (res_k (k := 8) hB hC hlim (by omega) _) hC hlim (by omega) _) hC
    hlim rfl hnone)

set_option rv_sym.heap true in
/-- **From the slices' `next_scalars` with values** (label 512): its `Err` (529) where the run fails, the unchecked
    transcript (543, the openings returned) or `multilinear_eval` through `MultilinearEvalEW.FnT`, its `Err` (529)
    where the run fails or its value (573). -/
theorem pAW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 2544 + needL ≤ need)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (herr : ∀ R M, ((R .x2 = top + 18446744073709549072#64 ∧
      M.getMem (top + 18446744073709549136#64) = regs .x10) ∧ BaseM env ret top regs m M) ∧
      (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1058, ret, top⟩ :: rest, R, M⟩)
    (h543 : ∀ R M, TOkW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩)
    (h573 : ∀ R M, TBW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I512W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h27, h40, h10, hcl, h23, h22, hout, hlo, hsl, h9, h19, h20, h12, hv, hB⟩, claim, outs, low,
    slot, row, v, tk, hrun, hCA, hO2, hlow, hslot, hrow, hl64, h8v, h28v, hns, hlne⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwT := hB.2.1.2.1
  have hlT := hwT.lt
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x9 = 18446744073709551615#64 :=
    ⟨h2', h27, h9⟩
  rcases hr : (Model.TM.nextScalars 64).run tk with _ | ⟨slices, t3⟩ <;> rw [hr] at hns <;> unfold NsRes at hns
  · have hnone := hrun.trans (afterOp_none hr)
    have hml' := mlK (ret := ret) hml hC hlim hW.top_le h16 hT claim.mu low tk
    have hns' : R .x19 = 18446744073709551615#64 := h19.trans hns
    have hX := PLift.up (And.intro hB h40)
    clear hB hcl hout hlo hsl h20 h12 hv h40 h10 h23 h22 h2' h27 h9 h19 hCA hO2 hlow hslot hrow hrun
    rv_introT hR
    rv_symT hp stop [1058, 1086, 1146] with [hL, hlim] using [hml']
    · exact herr _ _ ⟨⟨⟨rfl, hX.down.2⟩, hX.down.1⟩, hnone⟩
    all_goals exact absurd hns' hc_1
  · obtain ⟨hmu, hT3⟩ := hns
    have hl64s := ns_len hr
    have hrun' := hrun.trans (afterOp_some hr)
    have hml' := mlK (ret := ret) hml hC hlim hW.top_le h16 hT claim.mu low t3
    obtain ⟨hhS, hkS⟩ := storeK (c := 18446744073709549120#64) (v := R .x12) hlim (by decide) hnM
    have e30 : (top + 18446744073709549120#64).toNat = top.toNat - 2544 + 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have eC : (top + 18446744073709549312#64).toNat = top.toNat - 2544 + 240 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hT3' := trK hB hC hT hT3 hhS fun b h1 _ => hkS b h1
    have hck := hT3.checked
    have e352 : regs .x11 + BitVec.ofNat 64 Layouts.Transcript.checked = regs .x11 + 352#64 := rfl
    rw [e352] at hck
    have hslc := slc_of_muW hmu
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hslc
    rw [← h19, ← h20, ← h12] at hslc
    have hmuS := slW_of_muW hCA.1
    simp only [Layouts.KeccakClaim.mu, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hmuS
    rw [← h23, ← h22] at hmuS
    have hVT : VT env top regs R (M.setMem (top + 18446744073709549120#64) (R .x12)) claim outs low slot slices t3 :=
      ⟨hT3', claimAtK hCA (by omega) hhS fun b h1 h2 => rd_set (by omega),
        outs2K hO2 hlim hhS (fun b h1 h2 => rd_set (by omega)) rfl, hlow.keep hhS, hslot.keep hhS,
        by rw [MachineState.getMem_setMem_eq]; exact hslc.keep hhS, hlne⟩
    have hne := muW_ne hmu
    have hX := PLift.up (And.intro hB (And.intro hcl (And.intro hout (And.intro hlo (And.intro hsl
      (And.intro h20 (And.intro h12 (And.intro hv (And.intro h40 (And.intro h10 (And.intro h23 (And.intro h22
      (And.intro hVT (And.intro (hmuS.keep hhS) (And.intro hrow (And.intro h28v hrun'))))))))))))))))
    clear hB hcl hout hlo hsl h20 h12 hv h40 h10 h23 h22 hVT hmuS hrow h28v hrun' h2' h27 h9 hCA hO2 hlow hslot
      hrun hT3' hslc hmu hT3
    rv_introT hR
    rv_symT hp stop [1058, 1086, 1146] with [hL, hlim] using [hml']
    all_goals obtain ⟨hB, hcl, hout, hlo, hsl, h20, h12, hv, h40, h10, h23, h22, hVT, hmuS, hrow, h28v, hrun'⟩ :=
      hX.down
    · exact absurd (h19.symm.trans hc) hne
    · have hf : t3.checked = false := by rw [← VerifyLayerW.checked_byte, ← hck]; exact hc
      have b1 := bs_slot (v := R .x12) hC.tO hlim (c := 18446744073709549120#64) (by decide) (by decide) hB
      refine h543 _ _ ⟨⟨tb_mk b1 (by rw [next_slot hlim (c := 18446744073709549120#64) (by decide)])
        (fun e h1 h2 h3 => Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
        (by rw [MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hne rfl rfl rfl rfl rfl h19
        h20, h40⟩, claim, outs, low, slot, slices, t3, hrun'.trans (tail_unchecked hf),
        hVT.keep hlim ⟨le_refl _, fun _ _ => rfl⟩ Lo.refl hVT.1 rfl rfl rfl rfl rfl rfl rfl⟩
    · unfold MlK MlPre
      have hmu := vecOk_of hcl.2.2.1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmu
      obtain ⟨c, hc'⟩ := hlo
      refine ⟨⟨rfl, rfl, ?_, sliceE_of hc' (Nat.le_refl _) hnM, bs_slot hC.tO hlim (by decide) (by decide) hB⟩,
        hmuS, hVT.2.2.2.1, hVT.1⟩
      show Multilinear.MultilinearEvalET.SliceE env (R .x23) (R .x22)
      rw [h23, h22]
      exact sliceE_of hmu (Nat.le_refl _) hnM
    all_goals
      have ht : t3.checked = true := by
        cases h : t3.checked
        · exact absurd (by rw [hck, h]; rfl) hc_2
        · rfl
      unfold MlKQ at hret1_16
      obtain ⟨hsp, hh1, hres, htr1⟩ := hret1_16
      unfold SPost at hsp
      obtain ⟨b2, f2⟩ := hsp
      have hs : (18446744073709550448#64 : Word).toNat = 18446744073709550448 := rfl
      have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
          m1.getMem (top + e) = (M.setMem (top + 18446744073709549120#64) (R .x12)).getMem (top + e) :=
        fun e h1 h2 => fk_rd f2 hlim (by decide) h1 (.inl (by omega))
    · have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
        have := hret1_14.1; rwa [next_slot hlim (c := 18446744073709549120#64) (by decide)] at this
      rcases hm : Model.multilinearEvalRust claim.mu low with _ | a <;> rw [hm] at hres <;> unfold ResultEAt at hres
      · simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at hres
        exact absurd (hres.1.symm.trans hc) (by decide)
      · obtain ⟨-, hea⟩ := hres
        have hw := eAt_words hea
        simp only [Layouts.ResultE.Ok.f0, BitVec.add_assoc, BitVec.reduceAdd] at hw
        have e160 : (top + 18446744073709549424#64).toNat = top.toNat - 2544 + 352 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have e30 : (top + 18446744073709549120#64).toNat = top.toNat - 2544 + 48 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine h573 _ _ ⟨tb_mk b2 hn1 (fun e h1 h2 h3 => by
          rw [rd e h1 h2]; exact Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
          (by rw [rd _ (by decide) (by decide), MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hne
          rfl rfl rfl rfl rfl h19 h20, claim, outs, low, slot, row, v, slices, t3, a, hrun', ht,
          hVT.keep hlim hh1 (lo_fk f2 hlim (by decide)) htr1 rfl rfl rfl rfl rfl rfl rfl,
          elistK hrow fun b h1 h2 => ?_, hl64, h8v, ?_, hm, hw.1, hw.2, hl64s⟩
        · simp only [List.length_map, hl64] at h2
          rw [fkW (d := 1168) f2 (by decide) (by omega) (by omega), rd_set (by omega)]
        · rw [rd _ (by decide) (by decide), Transcript.getMem_setMem_off (by decide)]; exact h28v
    · have hm : Model.multilinearEvalRust claim.mu low = none := by
        rcases hm : Model.multilinearEvalRust claim.mu low with _ | a
        · rfl
        · rw [hm] at hres
          unfold ResultEAt at hres
          simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, BitVec.add_zero] at hres
          exact absurd hres.1 hc
      refine herr _ _ ⟨⟨⟨rfl, ?_⟩, b2⟩, hrun'.trans (tail_ml_none ht hm)⟩
      rw [rd _ (by decide) (by decide), Transcript.getMem_setMem_off (by decide)]
      exact h40

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.VT.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.VT.keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.e529W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.e529W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pAW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pAW
