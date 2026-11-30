/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTA

  `verify_keccak` from the slices' `next_scalars` (label 512) where the mirror's run returns openings (`pAF`):
  `VerifyKeccakW.Inp.pAW` re-run with `RunSome` in place of the `Err` exits (each refuted: its run fails) and the
  freshness `I512F` carries. The unchecked transcript goes to label 543 (`TOkF`), `multilinear_eval` to label 573
  (`TBF`); on both the slices' capacity in `s3` is not the niche, so `XS` is `FrV` of `s3`, `s4`, and `XO2` is kept
  with the words at `sp + 0x38` and `sp + 0x150`.

  ## Main results

  * `xo2_keepF`, `xs_frF`, `pAF`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyKeccakW.Inp
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **`XO2` kept** by a memory with the words at `sp + 0x38` and `sp + 0x150`, `NEXT` not lower. -/
theorem xo2_keepF {env : Env} {top : Word} {m M X : MachineState} (h : XO2 env top m M)
    (h1 : X.getMem (top + 18446744073709549128#64) = M.getMem (top + 18446744073709549128#64))
    (h2 : X.getMem (top + 18446744073709549408#64) = M.getMem (top + 18446744073709549408#64))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : XO2 env top m X := by
  unfold XO2 XO at *
  rw [h1, h2]
  exact h.imp id fun h => h.mono hn

/-- **`XS` with the capacity not the niche** is `FrV` of `s3`, `s4`, at any memory with `NEXT` not lower. -/
theorem xs_frF {env : Env} {m M X : MachineState} {R : Reg → Word} (h : XS env m M R)
    (hne : R .x19 ≠ 18446744073709551615#64) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    FrV env m X (R .x19) (R .x20) :=
  (h.resolve_left hne).mono hn

set_option rv_sym.heap true in
/-- **From the slices' `next_scalars`, the run returning openings** (label 512): the unchecked transcript (543,
    `TOkF`) or `multilinear_eval` through `MultilinearEvalEW.FnT` and its value (573, `TBF`); every `Err` refuted. -/
theorem pAF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 2544 + needL ≤ need)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hsome : RunSome regs t inst output)
    (h543 : ∀ R M, TOkF env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩)
    (h573 : ∀ R M, TBF env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I512F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2', h27, h40, h10, hcl, h23, h22, hout, hlo, hsl, h9, h19, h20, h12, hv, hB⟩, claim, outs, low,
    slot, row, v, tk, hrun, hCA, hO2, hlow, hslot, hrow, hl64, h8v, h28v, hns, hlne⟩, hXO, hXS⟩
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
  · exact absurd (hrun.trans (afterOp_none hr)) hsome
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
    have hF := fun (_ : True) => And.intro hXO (And.intro hXS (h19.trans_ne hne))
    have hX := PLift.up (And.intro hB (And.intro hcl (And.intro hout (And.intro hlo (And.intro hsl
      (And.intro h20 (And.intro h12 (And.intro hv (And.intro h40 (And.intro h10 (And.intro h23 (And.intro h22
      (And.intro hVT (And.intro (hmuS.keep hhS) (And.intro hrow (And.intro h28v hrun'))))))))))))))))
    clear hB hcl hout hlo hsl h20 h12 hv h40 h10 h23 h22 hVT hmuS hrow h28v hrun' h2' h27 h9 hCA hO2 hlow hslot
      hrun hT3' hslc hmu hT3 hXO hXS
    rv_introT hR
    rv_symT hp stop [1058, 1086, 1146] with [hL, hlim] using [hml']
    all_goals obtain ⟨hB, hcl, hout, hlo, hsl, h20, h12, hv, h40, h10, h23, h22, hVT, hmuS, hrow, h28v, hrun'⟩ :=
      hX.down
    all_goals obtain ⟨hXO, hXS, hne19⟩ := hF trivial
    · exact absurd (h19.symm.trans hc) hne
    · have hf : t3.checked = false := by rw [← VerifyLayerW.checked_byte, ← hck]; exact hc
      have b1 := bs_slot (v := R .x12) hC.tO hlim (c := 18446744073709549120#64) (by decide) (by decide) hB
      have hnS : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709549120#64) (R .x12))).toNat := by
        rw [next_slot hlim (c := 18446744073709549120#64) (by decide)]
      refine h543 _ _ ⟨⟨⟨tb_mk b1 (by rw [next_slot hlim (c := 18446744073709549120#64) (by decide)])
        (fun e h1 h2 h3 => Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
        (by rw [MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hne rfl rfl rfl rfl rfl h19
        h20, h40⟩, claim, outs, low, slot, slices, t3, hrun'.trans (tail_unchecked hf),
        hVT.keep hlim ⟨le_refl _, fun _ _ => rfl⟩ Lo.refl hVT.1 rfl rfl rfl rfl rfl rfl rfl⟩,
        xo2_keepF hXO (Transcript.getMem_setMem_off (by decide)) (Transcript.getMem_setMem_off (by decide)) hnS,
        xs_frF hXS hne19 hnS⟩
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
        refine h573 _ _ ⟨⟨tb_mk b2 hn1 (fun e h1 h2 h3 => by
          rw [rd e h1 h2]; exact Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
          (by rw [rd _ (by decide) (by decide), MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hne
          rfl rfl rfl rfl rfl h19 h20, claim, outs, low, slot, row, v, slices, t3, a, hrun', ht,
          hVT.keep hlim hh1 (lo_fk f2 hlim (by decide)) htr1 rfl rfl rfl rfl rfl rfl rfl,
          elistK hrow fun b h1 h2 => ?_, hl64, h8v, ?_, hm, hw.1, hw.2, hl64s⟩,
          xo2_keepF hXO (by rw [rd _ (by decide) (by decide), Transcript.getMem_setMem_off (by decide)])
            (by rw [rd _ (by decide) (by decide), Transcript.getMem_setMem_off (by decide)]) hn1,
          xs_frF hXS hne19 hn1⟩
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
      exact absurd (hrun'.trans (tail_ml_none ht hm)) hsome

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.xo2_keepF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.xo2_keepF

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.xs_frF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.xs_frF

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.pAF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.pAF
