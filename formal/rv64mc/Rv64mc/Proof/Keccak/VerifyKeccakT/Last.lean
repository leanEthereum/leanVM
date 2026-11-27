/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Last

  `last` in `verify_keccak` (labels 162 to 214): the segment's `eq_kernel` into `sp + 0x560` (`ek_sealed`), the
  depth's dispatch to `segments - 1` (labels 168 to 191 and 352 to 364, the bound `depth < 25` checked), then the
  kernel's element `segments - 1` (bounds-checked), the lanes' prefix of `25` (checked), `dot` with `output`
  (`dt_sealed`) and `E::mul`.

  ## Main definitions

  * `D191`

  ## Main results

  * `pk_ok`, `pd_ok`, `p114`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Weights
import Rv64mc.Proof.Field.EMulT

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- At label 191, after the dispatch: `W162`'s registers and `WMem`, the transcript in `s11`, the index
    `segments - 1` (at most `23`) in `a0`, `output` in `a2`, the weights (capacity `s10`) `VecOk`, the segment's
    kernel at `sp + 0x560` `VecT`. -/
def D191 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ (R .x10).toNat ≤ 23 ∧ R .x12 = regs .x16 ∧ WMem env ret top regs m M ∧
    R .x22 = M.getMem (top + 18446744073709549208#64) ∧ R .x23 = M.getMem (top + 18446744073709549216#64) ∧
    VecOk env M (R .x26) (M.getMem (top + 18446744073709549096#64)) (R .x21) ∧
    VecT env M (top + 18446744073709550448#64) 16

set_option rv_sym.heap true in
/-- **The segment's `eq_kernel` and the dispatch** (labels 162 to 191): to `panic_bounds_check` (`depth ≥ 25`) or
    `D191`. -/
theorem pk_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needP : Nat} (hnK : 2544 + needK ≤ need) (hnP : 2544 + needP ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (h191 : ∀ R M, D191 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 382, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, W162 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h4, hP, h22, h23, hV⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hek' := ek_sealed (ret := ret) hek hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 := ⟨h2, h19, h20⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hX := PLift.up (And.intro hP (And.intro h22 (And.intro h23 hV)))
  clear hP h2 h19 h20 h22 h23 hV
  rv_introT hR
  rv_symT hp stop [382] with [hL, hlim] using [hek', hpb]
  · unfold EkPre
    obtain ⟨hP, -, -, -⟩ := hX.down
    refine ⟨rfl, rfl, ?_, hP.1⟩
    have hs := VerifyLayerT.vec_slice hP.2.2.2.1 hnM
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    show Multilinear.EqKernelT.SliceT env (M.getMem (top + 18446744073709549120#64))
      (M.getMem (top + 18446744073709549112#64)).toNat
    rw [hP.2.2.2.2.1, hP.2.2.2.2.2.1]
    rcases hs with h0 | ⟨-, hw, ha⟩
    · exact .inl h0
    · exact .inr ⟨hw, ha⟩
  all_goals
    obtain ⟨hP, h22, h23, hV⟩ := hX.down
    unfold VPost at hret1_16
    obtain ⟨b1, f1, v1⟩ := hret1_16
    have hn1 := hret1_14.1
    have rk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        MachineState.getMem m1 (top + c) = M.getMem (top + c) := fun c h1 h2 =>
      fk_rd f1 hlim (by decide) h1 (.inl (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    refine h191 _ _ ⟨rfl, rfl, rfl, hP.2.1.2.1, h4, by simp [Tactic.rf], hP.2.2.1, wmem_keep hP b1 hn1 rk,
      by rw [rk _ (by decide) (by decide)]; exact h22, by rw [rk _ (by decide) (by decide)]; exact h23, ?_, v1⟩
    rw [rk _ (by decide) (by decide)]
    exact hV.mono hn1

set_option rv_sym.heap true in
/-- **`last`** (labels 191 to 214): the kernel's element `segments - 1` (to `panic_bounds_check` past its length),
    the lanes' prefix of `25` (to `slice_index_fail` if shorter), `dot` with `output`, `E::mul`; to `I214`. -/
theorem pd_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM needP needF : Nat} (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnP : 2544 + needP ≤ need) (hnF : 2544 + needF ≤ need)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (h214 : ∀ R M, I214 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, D191 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 382, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, h10, h12, hP, h22, h23, hV, hK⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hdt' := dt_sealed (ret := ret) (regs := regs) (m := m) hdt hlim
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x12 = regs .x16 := ⟨h2, h19, h20, h27, h12⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hhe := hW.heapEnd_le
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
  have hX := PLift.up (And.intro hP (And.intro h22 (And.intro h23 hV)))
  clear hP h2 h19 h20 h27 h12 h22 h23 hV hK hb hlc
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
  · obtain ⟨hP, h22, h23, hV⟩ := hX.down
    unfold TrPost at hret3_16
    obtain ⟨b3, f3⟩ := hret3_16
    obtain ⟨b4, k4⟩ := base_none b3 hlim hret4_14 hret4_18 hret4_15 keep4_1
    have rk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → MachineState.getMem m4 (top + c) = M.getMem (top + c) :=
      fun c hc' => by
        have := c.isLt
        have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
        rw [k4 _ (.inr (by omega)), f3 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := le_trans hret3_14.1 hret4_14.1
    obtain ⟨-, ⟨f1, f2, f3', f4⟩, -, -, -, -, v68, -⟩ := hP
    refine h214 _ _ ⟨rfl, rfl, rfl, rfl, h4, ⟨by rw [rk _ (by decide)]; exact f1, by rw [rk _ (by decide)]; exact f2,
      by rw [rk _ (by decide)]; exact f3', by rw [rk _ (by decide)]; exact f4⟩, ?_, ?_, b4⟩
    · refine VerifyLayerT.vec_keep3 v68 hn4 (rk _ (by decide)) ?_ ?_
      · rw [BitVec.add_assoc]; exact rk _ (by decide)
      · rw [BitVec.add_assoc]; exact rk _ (by decide)
    · rw [rk _ (by decide)]; exact hV.mono hn4

/-- **From the lanes' kernel to `last`** (labels 114 to 214): the weights (`pa_ok`, `wl_loop`), the segment's
    kernel and the dispatch (`pk_ok`), `last` (`pd_ok`); to `I214`. -/
theorem p114 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needB needP needK needD needM needF : Nat} (hnA : 2544 + needA ≤ need)
    (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need) (hnB : 2544 + needB ≤ need)
    (hnP : 2544 + needP ≤ need) (hnK : 2544 + needK ≤ need) (hnD : 2544 + needD ≤ need)
    (hnM : 2544 + needM ≤ need) (hnF : 2544 + needF ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (h214 : ∀ R M, I214 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I114 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ :=
  pa_ok env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC fun q R M h =>
    wl_loop env p i L hp hL hnB hnP hbm hpb hstop hstk h16 hW hC q
      (pk_ok env p i L hp hL hnK hnP hek hpb hstop hstk h16 hW hC
        (pd_ok env p i L hp hL hnD hnM hnP hnF hdt hem hpb hsf hstop hstk h16 hW hC h214)) 1600 R M ⟨0, rfl, h⟩

end Rv64mc.Proof.Keccak.VerifyKeccakT
