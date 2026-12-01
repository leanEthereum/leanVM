/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Tail2

  `verify_keccak`'s `Ok` with no abort (`VerifyKeccakT.Tail3`'s with `XK` and the lengths `PostX` reads): the claim's
  point of `n = log_steps - 3` elements is at least `log_steps - 4` long, so the slice check passes and
  `slice_index_fail` is not reached (`pCB`), the inputs' point `[low, &claim.point[..log_steps - 4], slot].concat()`
  of `log_steps + 6` elements into the result, then the slices and the outputs stored (`p558B`, `PostX`); and `tailB`,
  every part from label 441 to the epilogue composed.

  ## Main definitions

  * `T558B`

  ## Main results

  * `pCB`, `p558B`, `tailB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Tail

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerB (ClaimOk vlB)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- After `concat` into the result with no abort (label 558): `T558`, the tag `0`, the inputs' point of `n + 9`
    elements, the slices' `64` (at `sp + 0x30`), the outputs' length. -/
def T558B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  T558 env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64 ∧
    (M.getMem (regs .x10 + 16#64)).toNat = nK regs + 9 ∧ (M.getMem (top + 18446744073709549120#64)).toNat = 64 ∧
    OutLen regs top (M.getMem (top + 18446744073709549128#64)) M

set_option rv_sym.heap true in
/-- **The `Ok` (label 543)**: the claim's point (`n` elements) at least `log_steps - 4` long, so no
    `slice_index_fail`, the inputs' point `concat`ed into the result. -/
theorem pCB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needF : Nat} (hnC : 2544 + needC ≤ need) (hnF : 2544 + needF ≤ need)
    (hcc : CcW env p L.concat.idx needC) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (h558 : ∀ R M, T558B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TBB env ret top regs m R M ∧ R .x8 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hT, hx, hok, hol, h21, h24, h64⟩, h8⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hcr := crB_sealed (ret := ret) hcc hC hlim hW.top_le h16 (a := 18446744073709550448#64) (by decide)
    (by decide) (by decide) (fitK hCB (Nat.le_refl _))
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨hT.1, h8⟩
  have hB := hT.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have h10' : (M.getMem (top + 18446744073709549088#64)).toNat = (regs .x15).toNat - 4 := by
    rw [hT.2.2.1, ← sub4, sub4_toNat h4]
  have hpl : (M.getMem (top + 18446744073709549352#64)).toNat = nK regs := by
    have := hok.2.1; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this
  have hX := PLift.up hT
  have hY := PLift.up (And.intro hx (And.intro hok (And.intro hol (And.intro h21 (And.intro h24 h64)))))
  clear hT hB h8 hx hok hol h21 h24 h64
  rv_introT hR
  rv_symT hp stop [1116] with [hL, hlim] using [hcr, hsf]
  · exfalso
    have := BitVec.lt_def.1 hc
    unfold nK at hpl
    omega
  all_goals obtain ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ := hX.down
  all_goals obtain ⟨hx, hok, hol, h21, h24, h64⟩ := hY.down
  · have hn6 : env.next ((((((M.setMem (top + 18446744073709550448#64) (R .x26)).setMem
        (top + 18446744073709550456#64) (R .x21)).setMem (top + 18446744073709550464#64)
        (M.getMem (top + 18446744073709549344#64))).setMem (top + 18446744073709550472#64)
        (M.getMem (top + 18446744073709549088#64))).setMem (top + 18446744073709550480#64) (R .x18)).setMem
        (top + 18446744073709550488#64) (R .x24)) = env.next M := by nxf
    have hpt := vecOk_of hcl.2.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
    obtain ⟨c1, hc1⟩ := hlo
    obtain ⟨c2, hc2⟩ := hsl
    have ha := arr6 M top (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
      (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)
    simp only [Arr6] at ha
    unfold CrPreB CrPre
    refine ⟨⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩, ?_, ?_⟩
    · interval_cases k
      · rw [ha.1.1, ha.1.2]
        exact sliceT_of (hc1.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.1.1, ha.2.1.2]
        exact sliceT_of (hpt.mono (by rw [hn6])) (BitVec.le_def.1 hc) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.2.1, ha.2.2.2]
        exact sliceT_of (hc2.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
    · iterate 6 refine bs_slot hC.tO hlim (by decide) (by decide) ?_
      exact hB
    · simp only [Runtime.ConcatSliceET.lenSum, ha.1.2, ha.2.1.2, ha.2.2.2]
      unfold nK; omega
    · iterate 6 refine xk_store hC hB hlim (by decide) ?_
      exact hx
  · unfold CrPostB CrPost at hret2_16
    obtain ⟨⟨b2, f2, hv2⟩, hx2, hl2⟩ := hret2_16
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1; simp (disch := decide) only [next_slot hlim] at this; exact this
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m2.getMem (top + e) = M.getMem (top + e) := fun e h1 h2 => by
      have := e.isLt
      have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
      rw [f2 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
      iterate 6 rw [Transcript.getMem_setMem_off (fun he => by subst he; exact absurd h2 (by decide))]
    refine h558 _ _ ⟨⟨rfl, rfl, b2, hv2, ?_, ?_⟩, hx2.2, hl2, by rw [rd _ (by decide) (by decide)]; exact h64, ?_⟩
    · rw [rd _ (by decide) (by decide)]; exact hv.mono hn
    · rw [rd _ (by decide) (by decide), rd _ (by decide) (by decide), rd _ (by decide) (by decide)]
      exact hout.imp id fun h => h.mono hn
    · unfold OutLen
      rw [rd _ (by decide) (by decide), rd _ (by decide) (by decide)]; exact hol

set_option rv_sym.heap true in
/-- **The rest of the `Ok` (label 558)**: the slices, the outputs and their word stored into the result, to the
    epilogue with `PostX`. -/
theorem p558B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T558B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, hpt, hsc, hout⟩, ht, hpl, h64, hol⟩
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up (And.intro hB (And.intro hpt (And.intro hsc hout)))
  have hY := PLift.up (And.intro ht (And.intro hpl (And.intro h64 hol)))
  clear hB hpt hsc hout h2 h8 ht hpl h64 hol
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  obtain ⟨hB, hpt, hsc, hout⟩ := hX.down
  obtain ⟨ht, hpl, h64, hol⟩ := hY.down
  have hrd := fun (k : Nat) (hk : k + 8 ≤ 88) (c : Word) (hc : 18446744073709549072 ≤ c.toNat) =>
    rd_res (k := k) hC hlim (le_trans (hB.1.1.1) (hB.1.1.2.1)) hk hc
  simp (disch := decide) only [hrd]
  refine hfin _ _ ⟨⟨rfl, ok_fin hB hC hlim hpt hsc hout⟩, postX_st8 hC ht (by unfold nK at hpl; omega) h64
    fun hd => ?_⟩
  unfold OutLen nK at hol
  rcases hol with h | h
  · exact absurd h hd
  · omega

/-- **From the inputs' `sumcheck` (label 441) to the epilogue with no abort**: `i441B`, `i480B`, `i488B`, `pAB`,
    `pDB`, `pCB`, `p558B` and the error exits composed. `_hstop` is the contract's (no stop). -/
theorem tailB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needSc needO needY needSs needL needD needM needC needF : Nat}
    (hnSc : 2544 + needSc ≤ need) (hnO : 2544 + needO ≤ need) (hnY : 2544 + needY ≤ need)
    (hnSs : 2544 + needSs ≤ need) (hnL : 2544 + needL ≤ need) (hnD : 2544 + needD ≤ need)
    (hnM : 2544 + needM ≤ need) (hnC : 2544 + needC ≤ need) (hnF : 2544 + needF ≤ need)
    (hsc : OpenB.ScW env p L.sumcheck.idx needSc) (hop : OpW env p L.«open».idx needO)
    (hmc : McW env p L.memcpy.idx needY) (hnss : VerifyLayerB.NsW env p L.nextScalars.idx needSs)
    (hml : MlW env p L.multilinearEvalE.idx needL) (hdt : DtW env p L.dot.idx needD)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM) (hcc : CcW env p L.concat.idx needC)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (_hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have h4 : 4 ≤ (regs .x15).toNat := hI.1.2.2.2.2.1
  have h543 := pCB env p i L hp hL hnC hnF hcc hsf hstk h16 hW hC hCB h4 (p558B env p i L hp hlim h16 hW hC h4 hfin)
  have h512 := pAB env p i L hp hL hnL hml hstk h16 hW hC hCB (e529B env p i L hp hlim h16 hW hC hfin) h543
    (pDB env p i L hp hL hnD hnM hdt hmul hstk h16 hW hC (e532B env p i L hp hlim hW hC hfin) h543)
  exact i441B env p i L hp hL hnSc hsc heq hstk h16 hW hC hCB hfin
    (i480B env p i L hp hL hnO hop hstk h16 hW hC hCB h4
      (i488B env p i L hp hL hnY hnSs hmc hnss hstk h16 hW hC hCB hfin h512)) R M hI

end Rv64mc.Proof.Keccak.VerifyKeccakB

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakB.tailB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakB.tailB
