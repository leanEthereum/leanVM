/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.InpNs

  `verify_keccak` from the inputs' `open` to the slices (label 488 to 512) where the mirror's run returns openings:
  `Inp.i488W` re-run with `XO` (the committed outputs' point fresh) kept into `XO2` (its capacity saved at
  `sp + 0x38`), and `XS`, the slices fresh: `nssKF` is `Inp.nssK` with `next_scalars`' `FreshVecE` kept as `FrV`
  of the result slot's capacity and pointer words, relative to the call's entry (`NssKQF`). `open`'s `Err` is refuted
  by `RunSome`.

  ## Main definitions

  * `NssKQF`

  ## Main results

  * `frV_lowerNsF`, `xo_keepNsF`, `nssKF`, `i488F`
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
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A word's address as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `FrV` from an earlier `NEXT`. -/
theorem frV_lowerNsF {m0 X : MachineState} {c q : Word} (h : FrV env M X c q)
    (hn : (env.next m0).toNat ≤ (env.next M).toNat) : FrV env m0 X c q :=
  h.imp_right fun ⟨h1, h2⟩ => ⟨by omega, h2⟩

/-- **`XO` kept** by the pointer at `sp + 0x150` kept and `NEXT` not lower. -/
theorem xo_keepNsF {m0 X : MachineState} {x : Word} (h : XO env top m0 M x)
    (hw : X.getMem (top + 18446744073709549408#64) = M.getMem (top + 18446744073709549408#64))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : XO env top m0 X x := by
  unfold XO at h ⊢
  rw [hw]
  exact h.imp_right fun h => h.mono hn

/-- After the slices' `next_scalars`, sealed: `NssKQ`, and where the mirror's run returns scalars, the result slot's
    capacity and pointer words `FrV` since the call's entry `M'`. -/
@[irreducible] def NssKQF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NssKQ env ret top regs m tk r M' r' m' ∧ ∀ xs t', (Model.TM.nextScalars 64).run tk = some (xs, t') →
    FrV env M' m' (m'.getMem (top + 18446744073709550448#64)) (m'.getMem (top + 18446744073709550456#64))

/-- **The slices' `next_scalars` with values and its result fresh**, from `NssK` to `NssKQF`, through its total and
    first contracts. -/
theorem nssKF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarsT.specT env p j needS)
    (hnsP : NextScalars.spec env p j needS)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat)
    (tk : Model.TState) :
    HoldsT env p j needS (NssK env ret top regs m tk) (NssKQF env ret top regs m tk)
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  have hs1 : 18446744073709549072 ≤ (18446744073709550448#64 : Word).toNat := by decide
  have hsl := slot_eq hlim hs1
  rw [show (18446744073709550448#64 : Word).toNat = 18446744073709550448 from rfl] at hsl
  have hTn := hO.1.2
  simp only [Layouts.Transcript.byteSize] at hTn
  refine Isa.TContract.mono (hns.of_holds_out (hnsP tk))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold NssK at hcp
    obtain ⟨hsp, hTk, -⟩ := hcp
    unfold TrPre at hsp
    obtain ⟨e2, e10, e11, hB⟩ := hsp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 24)
      (by omega) (by omega)
    refine ⟨?_, e11 ▸ hTk, slotK r hO hB hlim htop hT hs1 (by decide) e2 e10 e11⟩
    unfold Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NssK at hcp
    obtain ⟨hsp, -, e12⟩ := hcp
    unfold TrPre at hsp
    obtain ⟨e2, e10, e11, hB⟩ := hsp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NssKQF NssKQ NssPost
    obtain ⟨hPT, hPS⟩ := hP
    unfold Transcript.NextScalarsT.PostT Transcript.NextScalarsT.OkVec at hPT
    rw [e10, e11] at hPT
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by decide) hf hc hst e10 e11 hPT.1.1
    unfold NextScalars.Post at hPS
    rw [e12, e10, e11, show (64#64 : Word).toNat = 64 from rfl] at hPS
    refine ⟨⟨⟨b, f, hPT.2.2.2⟩, heapK hB hlim hf fun a h => out_hi hT hTn (fun b hb => by
      rw [e10] at hb; unfold InRange at hb; rw [hsl] at hb; omega) e11 h, ?_⟩, fun xs t' hr => ?_⟩
    swap
    · rw [hr] at hPS
      obtain ⟨ptr, cap, hva, hfr⟩ := hPS.1
      have e0 := hva.cap_eq
      have e8 := hva.ptr_eq
      simp only [vecCap, vecPtr, Layouts.Vec.cap, Layouts.Vec.ptr, BitVec.add_zero, BitVec.add_assoc,
        BitVec.reduceAdd] at e0 e8
      rw [e8]
      exact frV_of_fresh e0 hva.cap_lt hfr (Nat.le_refl _)
    unfold NsRes
    rcases hr : (Model.TM.nextScalars 64).run tk with _ | ⟨xs, t'⟩ <;> rw [hr] at hPS
    · simpa only [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, BitVec.add_zero] using hPS
    · refine ⟨fresh_muW hPS.1 ?_, hPS.2⟩
      exact List.ne_nil_of_length_pos (by rw [ns_len hr]; decide)

set_option rv_sym.heap true in
/-- **The row's copy and the slices' `next_scalars` with values** (label 488 to 512), or `open`'s `Err`. -/
theorem i488F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needY needS : Nat} (hnY : 2544 + needY ≤ need) (hnS : 2544 + needS ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hsome : RunSome regs t inst output)
    (hk : ∀ R M, I512F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J488F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2', h27, hK, hS, hV, hB⟩, claim, outs, low, v, tk, hrun, hCA, hOut, hlow, hres, hlne⟩, hXo⟩
  have hXo' := fun (_ : True) => hXo
  clear hXo
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2', h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hA : M.getMem (top + 18446744073709549136#64) = regs .x10 := hK.1.1.1
  rcases hr : (Model.openRust (shOf regs) claim 0 (shOf regs).segments v).run tk with
    _ | ⟨⟨slot, row, v'⟩, t2⟩ <;>
    rw [hr] at hres <;> unfold OpRes at hres
  · have hnone : (Model.verifyKeccakRust (shOf regs) inst output).run t = none :=
      hrun.trans (afterSc_none hr)
    exact absurd hnone hsome
  · obtain ⟨hslot, hrow, hv', hT2⟩ := hres
    have hl64 : row.length = 64 := open_row_len hr
    have hrun' : (Model.verifyKeccakRust (shOf regs) inst output).run t =
        (afterOp (shOf regs) claim outs low slot row v').run t2 :=
      hrun.trans (afterSc_some hr)
    have hmc' := mcK (ret := ret) hmc hC hlim hW.top_le h16 hT t2 row
    have hns' := nssKF (ret := ret) hns hnsP hC.tO hlim hW.top_le h16 hT t2
    have hsl := slW_of_muW hslot
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsl
    have hvw := eAt_words hv'
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvw
    have hne := muW_ne hslot
    obtain ⟨hh0, hk0⟩ := storeK (c := 18446744073709549128#64) (v := R .x8) hlim (by decide) hnM
    have e38 : (top + 18446744073709549128#64).toNat = top.toNat - 2544 + 56 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e578 : (top + 18446744073709550472#64).toNat = top.toNat - 2544 + 1400 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrow0 : EListAt (M.setMem (top + 18446744073709549128#64) (R .x8)) (top + 18446744073709550472#64)
        (row.map Model.limbs) := elistK hrow fun b h1 _ => rd_set (by omega)
    have hT0 := trK hB hC hT hT2 hh0 fun b h1 _ => hk0 b h1
    have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro hV (And.intro hCA (And.intro hOut
      (And.intro hlow (And.intro hrow0 (And.intro hT0 (And.intro hsl (And.intro hvw (And.intro hrun' hh0))))))))))))
    clear hB h2' h27 hK hS hV hCA hOut hlow hrun hrow hT2 hsl hvw hrun' hh0 hrow0 hT0 hslot hv'
    rv_introT hR
    rv_symT hp stop [1024, 1074] with [hL, hlim, h16] using [hmc', hns']
    · exact absurd hc hne
    · unfold McK McPre
      exact ⟨⟨rfl, rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩, hX.down.2.2.2.2.2.2.2.1,
        hl64, hX.down.2.2.2.2.2.2.2.2.1⟩
    · unfold McKQ at hret1_16
      obtain ⟨hmp, -, -, hT1⟩ := hret1_16
      unfold McPost at hmp
      obtain ⟨hhs, hks⟩ := storeK (c := 18446744073709549112#64) (v := M.getMem (top + 18446744073709551504#64))
        hlim (by decide) hmp.1.1.1.2.1
      unfold NssK TrPre
      exact ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hmp.1⟩,
        trK hmp.1 hC hT hT1 hhs fun b h1 _ => hks b h1, rfl⟩
    · unfold McKQ at hret1_16
      unfold NssKQF NssKQ at hret2_16
      obtain ⟨hmp2, hh1, hrow1, -⟩ := hret1_16
      obtain ⟨⟨hnp3, hh3, hns⟩, hfrS⟩ := hret2_16
      unfold McPost at hmp2
      unfold NssPost at hnp3
      obtain ⟨b2, k2⟩ := hmp2
      obtain ⟨b3, k3, hv3⟩ := hnp3
      obtain ⟨b, ⟨⟨hF, hC2, h23, h22⟩, h8⟩, hS, hV, hCA, hOut, hlow, -, -, hsl, hvw, hrun', hh0⟩ := hX.down
      have n1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709549128#64) (R .x8))).toNat := by
        rw [next_slot hlim (by decide)]
      have n2 := hret1_14.1
      have n3 : (env.next m1).toNat ≤ (env.next (m1.setMem (top + 18446744073709549112#64)
          (M.getMem (top + 18446744073709551504#64)))).toNat := by rw [next_slot hlim (by decide)]
      have n4 := hret2_14.1
      have hn : (env.next M).toNat ≤ (env.next m2).toNat := by omega
      have rd : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709549424 →
          c.toNat ≠ 18446744073709549112 → c.toNat ≠ 18446744073709549128 →
          m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 h4 => by
        rw [fk_rd k3 hlim (by decide) h1 (by simp only [BitVec.toNat_ofNat]; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
            rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := c.isLt; omega)),
          fk_rd k2 hlim (by decide) h1 (by simp only [BitVec.toNat_ofNat]; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
            rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := c.isLt; omega))]
      have hc4 := claim_fk (claim_fk (claim_fk (claim_fk hC2 (fk_set (d := 18446744073709549128#64) (v := R .x8)
        hlim (by decide)) n1 hlim (by decide) (by decide) (by decide) (by decide)) k2 n2 hlim (by decide)
        (by decide) (by decide) (by decide)) (fk_set (d := 18446744073709549112#64)
        (v := M.getMem (top + 18446744073709551504#64)) hlim (by decide)) n3 hlim (by decide) (by decide)
        (by decide) (by decide)) k3 n4 hlim (by decide) (by decide) (by decide) (by decide)
      have h38 : m2.getMem (top + 18446744073709549128#64) = R .x8 := by
        rw [fk_rd k3 hlim (by decide) (by decide) (by decide), Transcript.getMem_setMem_off (by decide),
          fk_rd k2 hlim (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
      have h28 : m2.getMem (top + 18446744073709549112#64) = (Model.limbs v').2 := by
        rw [fk_rd k3 hlim (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]; exact hvw.2
      have hhs := (storeK (c := 18446744073709549112#64) (v := M.getMem (top + 18446744073709551504#64)) hlim
        (by decide) b2.1.1.2.1).1
      have hhA : HeapKept env M m2 := hkT (hkT (hkT hh0 hh1) hhs) hh3
      have e28 : (top + 18446744073709549112#64).toNat = top.toNat - 2544 + 40 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e38 : (top + 18446744073709549128#64).toNat = top.toNat - 2544 + 56 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have rdw : ∀ b : Word, top.toNat ≤ b.toNat + 2480 → b.toNat + 2200 ≤ top.toNat →
          m2.getMem b = M.getMem b := fun b h1 h2 => by
        rw [fkW (d := 1168) k3 (by decide) (by omega) (by omega), rd_set (by omega),
          fkW (d := 2192) k2 (by decide) (by omega) (by omega), rd_set (by omega)]
      have eC : (top + 18446744073709549312#64).toNat = top.toNat - 2544 + 240 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e160 : (top + 18446744073709549424#64).toNat = top.toNat - 2544 + 352 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨c, hb, hl, hc'⟩ := hS
      have hvs := vecOk_of (hV hc)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvs
      refine hk _ _ ⟨⟨⟨rfl, rfl, by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.1,
        by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.2.2.2, hc4,
        by rw [rd 18446744073709549320#64 (by decide) (by decide) (by decide) (by decide)]; exact h23,
        by rw [rd 18446744073709549328#64 (by decide) (by decide) (by decide) (by decide)]; exact h22, ?_,
        ⟨c, ⟨hb.mono hn, hl, hc'⟩⟩, ⟨_, hvs.mono hn⟩, rfl, rfl, rfl, rfl, hv3, b3⟩,
        claim, outs, low, slot, row, v', t2, hrun',
        claimAtK hCA (by omega) hhA fun b h1 h2 => rdw b (by omega) (by omega),
        outs2_of hOut hlim hhA rdw h38 rfl, hlow.keep hhA, hsl.keep hhA,
        elistK hrow1 fun b h1 h2 => ?_, hl64, hvw.1, h28, hns, hlne⟩, ?_, ?_⟩
      · rw [h38, rd _ (by decide) (by decide) (by decide) (by decide), rd _ (by decide) (by decide) (by decide)
          (by decide)]
        exact h8.imp id fun h => h.mono hn
      · simp only [List.length_map, hl64] at h2
        rw [fkW (d := 1168) k3 (by decide) (by omega) (by omega), rd_set (by omega)]
      · unfold XO2
        rw [h38]
        exact xo_keepNsF (hXo' trivial) (rd _ (by decide) (by decide) (by decide) (by decide)) hn
      · unfold XS
        rcases hr2 : (Model.TM.nextScalars 64).run t2 with _ | ⟨xs, t'⟩
        · rw [hr2] at hns
          exact .inl hns
        · exact .inr (frV_lowerNsF (hfrS xs t' hr2) (by omega))

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.frV_lowerNsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.frV_lowerNsF

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.xo_keepNsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.xo_keepNsF

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.nssKF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.nssKF

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.i488F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.i488F
