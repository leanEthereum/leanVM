/-
  Rv64mc.Proof.Layout.FlushesDerefB

  `flushes_deref` (190) never aborts where the heap at entry holds `DT (dJ cD sD)`: its functional contract
  (`FlushesDerefF.SpecF`) with no stopping set, under `Fits`. The budget is a constant: the first sum's five builders
  (a `col` and four `prod`s, `342`), the sum over the chain (`cD`, `listBudget` of its five `Form`s), the second sum's
  three builders (`202`) and its sum (`sD`, `sum3Budget`), `state_step`'s (`946`, `self` empty), `alloc`'s (`127`),
  the five operands' `col`s (`310`), and the second half's (`FlushesDerefTailB.DT`). `memcpy` keeps `NEXT`.

  The proof is `FlushesDerefF`'s parts (`p41B`, `p65B`, `p86B`, `p90B`, `totalB`) over the callees' no-abort
  contracts: `col` and `prod` without their `self` value (`BytecodeB.ColAB`, `FlushesSetB.ProdAB`), `memcpy` with its
  heap use (`SumFlatB.MemcpyN`), both sums with their heap use (`SCPreB`, `SCPostB`, `S3PreB`, `S3PostB`), `state_step`
  with its value and footprint (`FlushesSetB.SSPreB`, `SSPostB`), `alloc` by `AllocW`; the second half is
  `FlushesDerefTailB`'s. The parts are stated over `c` and `s`, the two sums' budgets, so that no proof compares
  closed sums.

  ## Main definitions

  * `cD`, `sD`, `dJ`, `PreB`, `SpecB`, `S3PreB`, `S3PostB`, `SCPreB`, `SCPostB`, `PreBS`

  ## Main results

  * `fitJ`, `bndJ`, `hE_of`, `k0a` to `k2a`, `le342`, `ssFit`, `alFit`, `at103`, `ssPreB_ofD`, `p90B`, `p86B`,
    `scPostB_next`, `chain_eqB`, `p65B`, `st2_next`, `p41B`, `preBS_eq`, `totalB`, `memPreT_raise`, `memB_lower`,
    `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.FlushesDerefF
import Rv64mc.Proof.Layout.FlushesDerefTailB
import Rv64mc.Proof.Layout.FlushesSetB
import Rv64mc.Proof.Layout.SumChainB
import Rv64mc.Proof.Layout.SumArr3B

namespace Rv64mc.Proof.Layout.FlushesDerefB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call)
open Rv64mc.Proof.Layout.FlushesSetF (SSPreF)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT PostT OutT cs Hi Sums self_nat fstep alloc_step)
open Rv64mc.Proof.Layout.FlushesDerefTailT (At)
open Rv64mc.Proof.Layout.FlushesDerefT (ds ds_ok fr_step col_form sum_out sums_of st1 st2 cp_mem st2_rd pro pro_ok)
open Rv64mc.Proof.Layout.FlushesDerefVals (SV tout fv_call sv_fl sv_alloc)
open Rv64mc.Proof.Layout.FlushesDerefTailF (fs1 fs2 s0 s1 fl0 fl1 fl2 fl3 ops)
open Rv64mc.Proof.Layout.FlushesDerefF (PostF ssPreF_ds s3_preF tag1 tag2 chain_eq mvA mvB sc_preF)
open Rv64mc.Proof.Layout.FlushesDerefTailB (DT)
open Rv64mc.Proof.Layout.FlushesJumpTailB (jtj)
open Rv64mc.Proof.Layout.FlushesSetB (pb pair_le ProdAB SSPreB SSPostB ss_post)
open Rv64mc.Proof.Layout.BytecodeB (ColAB)
open Rv64mc.Proof.Layout.SumFlatB (listBudget MemcpyN)
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl d_c8_aae89fc0_words d_c16_5ec0616d_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The budget -/

/-- The sum over the chain's budget: `listBudget` of its five `Form`s. -/
def cD : Nat := listBudget (fs1 ++ fs2)

/-- The second sum's budget. -/
def sD : Nat := SumArr3B.sum3Budget (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0)

/-- **The heap used by label 128**, `c` and `s` the two sums': the first sum's builders (`342`), the second's
    (`202`), `state_step`'s (`946`), `alloc`'s (`127`) and the five operands' `col`s (`310`). -/
def dJ (c s : Nat) : Nat := 1927 + (c + s)

/-- **The precondition with no abort**: `PreT`, and the heap at entry holding `DT (dJ cD sD)`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => DT (dJ cD sD)) regs m

/-- **`flushes_deref` with no abort**, returning `Model.flushesDerefRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) OutT

/-- **A call's `Fits`** from a bound on the heap used before it. -/
theorem fitJ {n0 n x k J E : Nat} (hn : n ≤ n0 + x) (hk : x + k ≤ J) (hE : n0 + J ≤ E) : n + k ≤ E := by omega

/-- **The heap used after a call.** -/
theorem bndJ {n0 n n' x a : Nat} (hn : n ≤ n0 + x) (h : n' ≤ n + a) : n' ≤ n0 + (x + a) := by omega

theorem hE_of {n0 E j : Nat} (h : n0 + DT j ≤ E) : n0 + j ≤ E := Nat.le_trans (Nat.add_le_add_left jtj _) h

section Bounds

variable {c s : Nat}

theorem k0a : 0 + 62 ≤ dJ c s := by unfold dJ; omega
theorem k0b : 0 + 62 + 70 ≤ dJ c s := by unfold dJ; omega
theorem k0c : 0 + 62 + 70 + 70 ≤ dJ c s := by unfold dJ; omega
theorem k0d : 0 + 62 + 70 + 70 + 70 ≤ dJ c s := by unfold dJ; omega
theorem k0e : 0 + 62 + 70 + 70 + 70 + 70 ≤ dJ c s := by unfold dJ; omega
theorem k1a : 342 + c ≤ dJ c s := by unfold dJ; omega
theorem k1b : 342 + c + 62 ≤ dJ c s := by unfold dJ; omega
theorem k1c : 342 + c + 62 + 70 ≤ dJ c s := by unfold dJ; omega
theorem k1d : 342 + c + 62 + 70 + 70 ≤ dJ c s := by unfold dJ; omega
theorem k2a : 342 + c + 62 + 70 + 70 + s ≤ dJ c s := by unfold dJ; omega

theorem le342 {n0 n : Nat} (h : n ≤ n0 + (0 + 62 + 70 + 70 + 70 + 70)) : n ≤ n0 + 342 := by omega

/-- **`state_step`'s `Fits`**: `self` empty, so `pair`'s budget at most `446`. -/
theorem ssFit {n0 n p E : Nat} (hn : n ≤ n0 + (342 + c + 62 + 70 + 70 + s)) (hp : p + 6 * n ≤ 6 * n + 446)
    (hE : n0 + dJ c s ≤ E) : n + (124 + (376 + p)) ≤ E := by
  unfold dJ at hE; omega

/-- **`alloc`'s `Fits`** after `state_step`. -/
theorem alFit {n0 n n1 E : Nat} (hn : n ≤ n0 + (342 + c + 62 + 70 + 70 + s)) (h1 : n1 ≤ n + 946)
    (hE : n0 + dJ c s ≤ E) : n1 + 127 ≤ E := by
  unfold dJ at hE; omega

/-- **The heap used by label 103**, the five `col`s' `310` left. -/
theorem at103 {n0 n n1 n2 : Nat} (hn : n ≤ n0 + (342 + c + 62 + 70 + 70 + s)) (h1 : n1 ≤ n + 946)
    (h2 : n2 ≤ n1 + 127) : n2 + 310 ≤ n0 + dJ c s := by
  unfold dJ; omega

end Bounds

/-! ## `Flushes::default()`, `state_step`, `alloc` -/

/-- `state_step`'s no-abort precondition after `Flushes::default()`: its functional one, and `Fits` with `self`
    empty. -/
theorem ssPreB_ofD {R : Reg → Word} {M : MachineState} {a : Word} (h : SSPreF env R M)
    (hF : FInv env M a (env.next M).toNat M) (r10 : R .x10 = a)
    (hfit : ∀ p, p + 6 * (env.next M).toNat ≤ 6 * (env.next M).toNat + 446 →
      (env.next M).toNat + (124 + (376 + p)) ≤ env.heapEnd.toNat) : SSPreB env R M := by
  unfold SSPreF StateStepF.PreF at h
  unfold SSPreB StateStepB.PreB Fits StateStepB.ssBudget StateDerivedB.sdBudget
  exact ⟨⟨h.2, hfit _ (pair_le hF r10)⟩, h.1.2⟩

set_option rv_sym.heap true in
/-- **From label 90** (pc 181): `FlushesDerefF.p90F` with no abort. -/
theorem p90B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {c s : Nat} {need needS needA : Nat} (hnS : 480 + needS ≤ need) (hnA : 480 + needA ≤ need)
    (hss : HoldsT env p L.stateStep.idx needS (SSPreB env) (SSPostB env) PairT.OutT)
    (hal : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + DT (dJ c s) ≤ env.heapEnd.toNat)
    (h103 : ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551184#64) fl0 → SV top (env.next m0) M s0 s1 →
      (env.next M).toNat + 310 ≤ (env.next m).toNat + dJ c s →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 207, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      Sums env top (env.next M).toNat M → SV top (env.next M) M s0 s1 →
      (env.next M).toNat ≤ (env.next m).toNat + (342 + c + 62 + 70 + 70 + s) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 181, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 hM hS hV hN
  have hE := hE_of hfit
  clear hfit
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have hxM := hM.1.2.1
  obtain ⟨M0, F0, S0, hn0, SS⟩ := ds_ok (v := R .x9) hW h16 hlim hM hS
  have hm0 : (env.next m).toNat ≤ (env.next (ds M top (R .x9))).toNat := by rw [hn0]; exact hM.1.1
  have hV0 : SV top (env.next (ds M top (R .x9))) (ds M top (R .x9)) s0 s1 := by
    have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
    have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
    have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
    have q400 := top_sub (top := top) (c := 18446744073709551216#64) (k := 400) rfl (by omega)
    have q392 := top_sub (top := top) (c := 18446744073709551224#64) (k := 392) rfl (by omega)
    rw [hn0]
    exact hV.keep (by omega) fun x hx => by
      have : x.toNat < top.toNat - 432 := by rcases hx with h | h <;> omega
      unfold ds; repeat rw [get_ne (by omega)]
  have hn0' : (env.next (ds M top (R .x9))).toNat = (env.next M).toNat := by rw [hn0]
  have SSB := fun R' r2' r10' => ssPreB_ofD (ssPreF_ds (v := R .x9) (by omega) SS R' r2' r10') F0 r10'
    fun p hp => by rw [hn0'] at hp ⊢; exact ssFit hN hp hE
  replace M0 := fun (_ : True) => M0
  replace F0 := fun (_ : True) => F0
  replace S0 := fun (_ : True) => S0
  replace SSB := fun (_ : True) => SSB
  replace hm0 := fun (_ : True) => hm0
  replace hV0 := fun (_ : True) => hV0
  replace hN := fun (_ : True) => hN
  replace hE := fun (_ : True) => hE
  replace hn0' := fun (_ : True) => hn0'
  clear hS hV SS hn0
  rv_introT r2
  rv_symT hp stop [207] with [hL, hnS, hnA] using [hss, hal, hpanic]
  · exact (M0 trivial).2.2.1
  · exact SSB trivial _ rfl rfl
  · have N1 := ss_post hret1_16 (F0 trivial) rfl rfl
    rw [hn0' trivial] at N1
    have := alFit (hN trivial) N1 (hE trivial)
    rw [BytecodeB.fitsS_eq]
    simp only [Fits, Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    omega
  · exfalso
    have h1 := hret2_16
    rw [hc] at h1
    have := hWM.next_ge
    have : (env.next (ds M top (R .x9))).toNat ≤ (env.next m1).toNat := hret1_14.1
    have := hn0' trivial
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega
  have N1 := ss_post hret1_16 (F0 trivial) rfl rfl
  rw [hn0' trivial] at N1
  unfold SSPostB at hret1_16
  obtain ⟨⟨⟨hS1, -⟩, -⟩, hv, hg⟩ := hret1_16
  have hV1 := sv_fl hlim (M0 trivial).1.2.1 hret1_14 rfl (F0 trivial) (hV0 trivial)
  obtain ⟨M1, F1, S1⟩ := fstep hW hlim (hm0 trivial) (M0 trivial) (F0 trivial) (S0 trivial) hret1_14 rfl hret1_17
    hret1_15 hS1 hg
  have fl1' := FlushesInBuild.FlIn.of (env := env) (a := top + 18446744073709551184#64) hv F1.1.1 F1.1.2.1
  obtain ⟨M2, F2, S2⟩ := alloc_step hW h16 hlim M1 F1 S1 hret2_14 hret2_20 hret2_15
  have fl2' : FlIn env (env.next m1).toNat m2 (top + 18446744073709551184#64) fl0 :=
    fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have hV2 := sv_alloc hlim (by have := F1.2.2; omega) hret2_14 hV1
  have N2 := hret2_19
  simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
    BitVec.toNat_ofNat] at N2
  refine h103 _ _ _ _ ⟨hm0 trivial, rfl, r8, hH, M2, F2, S2⟩ r18 hret2_16 hret2_17 ?_ fl2' hV2
    (at103 (hN trivial) N1 N2)
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-! ## The second sum -/

/-- The second sum's no-abort precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def S3PreB (env : Env) (f0 f1 f2 : Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  SumArr3B.PreB env f0 f1 f2 lo2 hi2 regs m

/-- The second sum's functional postcondition and heap use, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def S3PostB (env : Env) (f0 f1 f2 : Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  SumArr3F.PostF env f0 f1 f2 regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + SumArr3B.sum3Budget f0 f1 f2

set_option rv_sym.heap true in
/-- **From label 86** (pc 173): `FlushesDerefF.p86F` with no abort. -/
theorem p86B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {c s : Nat} (hsD : sD = s) {need needT : Nat} (hnT : 480 + needT ≤ need)
    (hs3 : ∀ f0 f1 f2 lo2 hi2, HoldsT env p L.sumArrFormN3.idx needT (SumArr3B.PreB env f0 f1 f2 lo2 hi2)
      (fun regs m r' m' => SumArr3F.PostF env f0 f1 f2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumArr3B.sum3Budget f0 f1 f2) SumArr3T.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + DT (dJ c s) ≤ env.heapEnd.toNat)
    (h90 : ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      Sums env top (env.next M).toNat M → SV top (env.next M) M s0 s1 →
      (env.next M).toNat ≤ (env.next m).toNat + (342 + c + 62 + 70 + 70 + s) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 181, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551136#64) → FormIn 0#64 (env.next M) M (top + 18446744073709551136#64) s0 →
      FormT env M (top + 18446744073709551184#64) → FormT env M (top + 18446744073709551208#64) →
      FormT env M (top + 18446744073709551232#64) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551184#64) (Model.colRust 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551208#64) (Model.prodRust 5 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551232#64) (Model.prodRust 6 9 0) →
      (env.next M).toNat ≤ (env.next m).toNat + (342 + c + 62 + 70 + 70) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 173, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 hM S0 v0 C0 C1 C2 V0 V1 V2 hN
  have hE := hE_of hfit
  clear hfit
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hs3' : HoldsT env p L.sumArrFormN3.idx needT
      (S3PreB env (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0) 0#64 (env.next M))
      (S3PostB env (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0)) SumArr3T.OutT := by
    unfold S3PreB S3PostB; exact hs3 _ _ _ _ _
  have P3 := fun (R' : Reg → Word) => s3_preF (R' := R') hWM hlim h16 C0 C1 C2 V0 V1 V2
  have P3B : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551160#64 →
      R' .x11 = top + 18446744073709551184#64 →
      S3PreB env (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0) 0#64 (env.next M) R' M := by
    intro R' a b c'
    have h0 := P3 R' a b c'
    unfold SumArr3F.PreFS at h0
    unfold S3PreB SumArr3B.PreB Fits
    refine ⟨h0, ?_⟩
    beta_reduce
    rw [show SumArr3B.sum3Budget (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0) = s from hsD]
    exact fitJ hN k2a hE
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace S0 := fun (_ : True) => S0
  replace v0 := fun (_ : True) => v0
  replace P3B := fun (_ : True) => P3B
  replace hN := fun (_ : True) => hN
  clear C0 C1 C2 V0 V1 V2 P3 hE
  rv_introT r2
  rv_symT hp stop [181] with [hL, hnT] using [hs3']
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact P3B trivial _ rfl rfl rfl
  · have t480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
    have t456 := top_sub (top := top) (c := 18446744073709551160#64) (k := 456) rfl (by omega)
    unfold S3PostB SumArr3F.PostF at hret1_16
    obtain ⟨⟨hP, hSV⟩, hb⟩ := hret1_16
    rw [show SumArr3B.sum3Budget (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0) = s from hsD]
      at hb
    obtain ⟨M5, K5⟩ := fr_step (d := top + 18446744073709551160#64) hW hlim (hM trivial) hret1_14
      ⟨by omega, by omega⟩ (sum_out rfl) hret1_17 hret1_15
    have w1 : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551160#64) s1 := formIn_lo hSV.1 (by simp)
    have w0 := fv_call (d := top + 18446744073709551160#64) hlim htl hret1_14 (sum_out rfl) (by omega)
      (.inl ⟨by omega, by omega, by omega⟩) (v0 trivial)
    exact h90 _ _ rfl r8 hH r18 M5 (sums_of (K5 _ (S0 trivial) (by omega) (.inl (by omega))) hP.1) ⟨w0, w1⟩
      (bndJ (hN trivial) hb)

/-! ## The sum over the chain -/

/-- The sum over the chain's no-abort precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SCPreB (env : Env) (fs1 fs2 : List Form) (lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SumChainB.PreB env fs1 fs2 lo2 hi2 regs m

/-- The sum over the chain's functional postcondition and heap use, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def SCPostB (env : Env) (fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SumChainF.PostF env fs1 fs2 regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + SumChainB.chainBudget fs1 fs2 regs m

theorem scPostB_next {fs1 fs2 : List Form} {R r' : Reg → Word} {M M' : MachineState}
    (h : SCPostB env fs1 fs2 R M r' M') :
    (env.next M').toNat ≤ (env.next M).toNat + SumChainB.chainBudget fs1 fs2 R M := by
  unfold SCPostB at h; exact h.2

/-- **The sum over the chain's budget at the call**: both arrays whole. -/
theorem chain_eqB {M : MachineState} {a : Word} {R : Reg → Word}
    (hcv : SumChainF.chainV fs1 fs2 M a = fs1 ++ fs2) (r11 : R .x11 = a) :
    SumChainB.chainBudget fs1 fs2 R M = cD := by
  unfold SumChainB.chainBudget cD; rw [r11, hcv]

set_option rv_sym.heap true in
/-- **From label 65** (pc 131): `FlushesDerefF.p65F` with no abort. -/
theorem p65B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {c s : Nat} (hcD : cD = c) {need needS needC needP : Nat} (hnS : 480 + needS ≤ need)
    (hnC : 480 + needC ≤ need) (hnP : 480 + needP ≤ need)
    (hsc : ∀ fs1 fs2 lo2 hi2, HoldsT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS
      (SumChainB.PreB env fs1 fs2 lo2 hi2)
      (fun regs m r' m' => SumChainF.PostF env fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumChainB.chainBudget fs1 fs2 regs m) SumArr3T.OutT)
    (hcol : ColAB env p L.col.idx needC) (hprod : ProdAB env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + DT (dJ c s) ≤ env.heapEnd.toNat)
    (h86 : ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551136#64) → FormIn 0#64 (env.next M) M (top + 18446744073709551136#64) s0 →
      FormT env M (top + 18446744073709551184#64) → FormT env M (top + 18446744073709551208#64) →
      FormT env M (top + 18446744073709551232#64) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551184#64) (Model.colRust 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551208#64) (Model.prodRust 5 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551232#64) (Model.prodRust 6 9 0) →
      (env.next M).toNat ≤ (env.next m).toNat + (342 + c + 62 + 70 + 70) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 173, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M hi2, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      (∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
        R' .x11 = top + 18446744073709551184#64 → SumChainF.PreFS env fs1 fs2 0#64 hi2 R' M) →
      SumChainF.chainV fs1 fs2 M (top + 18446744073709551184#64) = fs1 ++ fs2 →
      (env.next M).toNat ≤ (env.next m).toNat + 342 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 131, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hi2 r2 r8 hH r18 hM hSC hcv hN
  have hE := hE_of hfit
  clear hfit
  unfold dJ at hE
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hsc' : HoldsT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS (SCPreB env fs1 fs2 0#64 hi2)
      (SCPostB env fs1 fs2) SumArr3T.OutT := by
    unfold SCPreB SCPostB; exact hsc _ _ _ _
  have hSB : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
      R' .x11 = top + 18446744073709551184#64 → SCPreB env fs1 fs2 0#64 hi2 R' M := by
    intro R' a b c'
    have h0 := hSC R' a b c'
    unfold SumChainF.PreFS at h0
    unfold SCPreB SumChainB.PreB Fits
    refine ⟨h0, ?_⟩
    rw [chain_eqB hcv c', hcD]
    omega
  have hcb : ∀ R' : Reg → Word, R' .x11 = top + 18446744073709551184#64 →
      SumChainB.chainBudget fs1 fs2 R' M = c := fun R' r11 => (chain_eqB hcv r11).trans hcD
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hSB := fun (_ : True) => hSB
  replace hcv := fun (_ : True) => hcv
  replace hcb := fun (_ : True) => hcb
  replace hN := fun (_ : True) => hN
  replace hE := fun (_ : True) => hE
  clear hSC
  rv_introT r2
  rv_symT hp stop [173] with [hL, hnS, hnC, hnP] using [hsc', hcol, hprod]
  all_goals try exact (hM trivial).2.2.1
  all_goals try exact (hM trivial).1.2.1
  · exact hSB trivial _ rfl rfl rfl
  all_goals
    have hb1 := scPostB_next hret1_16
    rw [hcb trivial _ rfl] at hb1
    have := hN trivial
    have := hE trivial
  all_goals try (simp only [ColB.colBudget, ProdB.prodBudget]; omega)
  have t480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
  have t432 := top_sub (top := top) (c := 18446744073709551184#64) (k := 432) rfl (by omega)
  have t408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  unfold SCPostB SumChainF.PostF at hret1_16
  obtain ⟨⟨hP, hSV⟩, -⟩ := hret1_16
  have v0 : FormIn (env.next M) (env.next m1) m1 (top + 18446744073709551136#64)
      ⟨(Model.formSumRust (SumChainF.chainV fs1 fs2 M (top + 18446744073709551184#64))).terms⟩ := hSV.1
  rw [hcv trivial] at v0
  have v0 : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551136#64) s0 := formIn_lo v0 (by simp)
  have S0 : FormT env m1 (top + 18446744073709551136#64) := hP.1
  obtain ⟨M1, -⟩ := fr_step (d := top + 18446744073709551136#64) hW hlim (hM trivial) hret1_14 ⟨by omega, by omega⟩
    (sum_out rfl) hret1_17 hret1_15
  have W1 : Windows env top m1 := hW.after M1.2.1 M1.1.1
  obtain ⟨C0, o2⟩ := col_form (d := top + 18446744073709551184#64) W1.next_ge W1 hlim h16 ⟨by omega, by omega⟩
    (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩
  obtain ⟨M2, K2⟩ := fr_step (d := top + 18446744073709551184#64) hW hlim M1 hret2_14 ⟨by omega, by omega⟩ o2
    hret2_20 hret2_15
  have S0 := K2 _ S0 (by omega) (.inl (by omega))
  have W2 : Windows env top m2 := hW.after M2.2.1 M2.1.1
  obtain ⟨C1, o3⟩ := col_form (d := top + 18446744073709551208#64) W2.next_ge W2 hlim h16 ⟨by omega, by omega⟩
    (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
  obtain ⟨M3, K3⟩ := fr_step (d := top + 18446744073709551208#64) hW hlim M2 hret3_14 ⟨by omega, by omega⟩ o3
    hret3_20 hret3_15
  have S0 := K3 _ S0 (by omega) (.inl (by omega))
  have C0 := K3 _ C0 (by omega) (.inl (by omega))
  have W3 : Windows env top m3 := hW.after M3.2.1 M3.1.1
  obtain ⟨C2, o4⟩ := col_form (d := top + 18446744073709551232#64) W3.next_ge W3 hlim h16 ⟨by omega, by omega⟩
    (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩
  obtain ⟨M4, K4⟩ := fr_step (d := top + 18446744073709551232#64) hW hlim M3 hret4_14 ⟨by omega, by omega⟩ o4
    hret4_20 hret4_15
  have V0 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551184#64) (Model.colRust 9 0) :=
    formIn_lo hret2_16 (by simp)
  have V1 : FormIn 0#64 (env.next m3) m3 (top + 18446744073709551208#64) (Model.prodRust 5 9 0) :=
    formIn_lo hret3_16 (by simp)
  have V2 : FormIn 0#64 (env.next m4) m4 (top + 18446744073709551232#64) (Model.prodRust 6 9 0) :=
    formIn_lo hret4_16 (by simp)
  have v0 := fv_call (d := top + 18446744073709551184#64) hlim htl hret2_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) v0
  have v0 := fv_call (d := top + 18446744073709551208#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) v0
  have v0 := fv_call (d := top + 18446744073709551232#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) v0
  have V0 := fv_call (d := top + 18446744073709551208#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551232#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V1 := fv_call (d := top + 18446744073709551232#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  exact h86 _ _ rfl r8 hH r18 M4 (K4 _ S0 (by omega) (.inl (by omega))) v0 (K4 _ C0 (by omega) (.inl (by omega)))
    (K4 _ C1 (by omega) (.inl (by omega))) C2 V0 V1 V2 (by omega)

/-! ## The copy into the chain -/

/-- The second iterator's header and stores write only the stack: `NEXT` kept. -/
theorem st2_next {m1 M : MachineState} {top v w : Word} (hW : Windows env top M)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) : env.next (st2 m1 M top v w) = env.next m1 := by
  have hlay := env.layout
  have htl := hW.top_le
  have := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  show (st2 m1 M top v w).getMem env.nextAddr = m1.getMem env.nextAddr
  unfold st2; repeat rw [get_ne (by omega)]

set_option rv_sym.heap true in
/-- **From label 41** (pc 83): `FlushesDerefF.p41F` with no abort, `memcpy` keeping `NEXT`. -/
theorem p41B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 480 + needM ≤ need) (hcp : MemcpyN env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h65 : ∀ R M hi2, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      (∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
        R' .x11 = top + 18446744073709551184#64 → SumChainF.PreFS env fs1 fs2 0#64 hi2 R' M) →
      SumChainF.chainV fs1 fs2 M (top + 18446744073709551184#64) = fs1 ++ fs2 →
      (env.next M).toNat ≤ (env.next m).toNat + 342 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 131, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      R .x19 = 2#64 → R .x20 = 1#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551448#64) → FormT env M (top + 18446744073709551472#64) →
      FormT env M (top + 18446744073709551496#64) → FormT env M (top + 18446744073709551520#64) →
      FormT env M (top + 18446744073709551544#64) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551448#64) (Model.colRust 8 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551472#64) (Model.prodRust 5 8 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551496#64) (Model.prodRust 6 8 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551520#64) (Model.prodRust 5 0 2) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551544#64) (Model.prodRust 6 1 0) →
      (env.next M).toNat ≤ (env.next m).toNat + 342 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 83, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 r19 r20 hM f0 f1 f2 f3 f4 v0 v1 v2 v3 v4 hN
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace f0 := fun (_ : True) => f0
  replace f1 := fun (_ : True) => f1
  replace f2 := fun (_ : True) => f2
  replace f3 := fun (_ : True) => f3
  replace f4 := fun (_ : True) => f4
  replace v0 := fun (_ : True) => v0
  replace v1 := fun (_ : True) => v1
  replace v2 := fun (_ : True) => v2
  replace v3 := fun (_ : True) => v3
  replace v4 := fun (_ : True) => v4
  replace hN := fun (_ : True) => hN
  rv_introT r2
  rv_symT hp stop [131] with [hL, hnM] using [hcp]
  · have q432 := top_sub (top := top) (c := 18446744073709551184#64) (k := 432) rfl (by omega)
    have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
    have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
    repeat (first | exact (hM trivial).2.2.1 | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hM trivial).1.2.1
  · have hna := hW.nextAddr_ge
    have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
    have q168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
    have q480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
    have n72 : (72#64 : Word).toNat = 72 := rfl
    rw [n72]
    refine .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega), by rw [inWindow_iff]; omega, .inr (by omega)⟩
  · obtain ⟨M1, hn1, kH, rA, s0', s1'⟩ := cp_mem (w := R .x19) hW h16 hlim (hM trivial) hret1_14 rfl rfl hret1_17
      hret1_15 hret1_20
    have hb : (env.next (st2 m1 M top (R .x20) (R .x19))).toNat ≤ (env.next m).toNat + 342 := by
      have e2 := st2_next (m1 := m1) (M := M) (v := R .x20) (w := R .x19) hWM hlim
      have h19 : (env.next m1).toNat ≤ (env.next M).toNat + 0 := hret1_19
      rw [e2]; have := hN trivial; omega
    obtain ⟨u0, u1, b0, b1, b2, b3, b4, b5⟩ := st2_rd (m1 := m1) (M := M) (v := R .x20) (w := R .x19) (top := top)
      (by omega)
    have t1 := tag1 (w := R .x19) hlim hret1_14 rfl rfl
    have t2 := tag2 (m1 := m1) (M := M) (v := R .x20) (w := R .x19) (top := top) (by omega)
    have w0 := mvA (by omega) h16 kH rA 18446744073709551208#64 408 rfl (by omega) le_rfl rfl (v0 trivial)
    have w1 := mvA (by omega) h16 kH rA 18446744073709551232#64 384 rfl (by omega) (by omega) rfl (v1 trivial)
    have w2 := mvA (by omega) h16 kH rA 18446744073709551256#64 360 rfl le_rfl (by omega) rfl (v2 trivial)
    have w3 := mvB (d := top + 18446744073709551304#64) kH (v3 trivial) b0
      (by rw [StateDerivedT.add_add (d := 18446744073709551312#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551528#64) rfl]; exact b1)
      (by rw [StateDerivedT.add_add (d := 18446744073709551320#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551536#64) rfl]; exact b2)
    have w4 := mvB (d := top + 18446744073709551328#64) kH (v4 trivial) b3
      (by rw [StateDerivedT.add_add (d := 18446744073709551336#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551552#64) rfl]; exact b4)
      (by rw [StateDerivedT.add_add (d := 18446744073709551344#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551560#64) rfl]; exact b5)
    refine h65 _ _ (env.next M) rfl r8 hH r18 M1 (fun R' r2' r10' r11' => sc_preF (FlushesDerefT.cp_sc hWM h16 hlim
      hn1 kH rA (f0 trivial) (f1 trivial) (f2 trivial) (f3 trivial) (f4 trivial) s0' s1' u0 (u1.trans r19) b0 b1 b2
      b3 b4 b5 r2' r10' r11') r11' hn1 w0 w1 w2 w3 w4)
      (chain_eq (t1.trans r20) s0' s1' (t2.trans r20) u0 (u1.trans r19)) hb

/-! ## The entry and the first sum's `Form`s -/

/-- The no-abort precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
/-- **`flushes_deref` never aborts** where the heap holds `DT (dJ cD sD)`, and returns `Model.flushesDerefRust`,
    with 480 bytes of stack beyond its callees'. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)])
    (hck8 : env.heapEnd.toNat ≤ (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat + 8 ≤ env.nextAddr.toNat)
    (hck16 : env.heapEnd.toNat ≤ (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat ∧
      (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needC needP needM needS needT needSS needA needB needMC needMM : Nat} (hnC : 480 + needC ≤ need)
    (hnP : 480 + needP ≤ need) (hnM : 480 + needM ≤ need) (hnS : 480 + needS ≤ need) (hnT : 480 + needT ≤ need)
    (hnSS : 480 + needSS ≤ need) (hnA : 480 + needA ≤ need) (hnB : 480 + needB ≤ need)
    (hnMC : 480 + needMC ≤ need) (hnMM : 480 + needMM ≤ need)
    (hcol : ColAB env p L.col.idx needC) (hprod : ProdAB env p L.prod.idx needP)
    (hcp : MemcpyN env p L.memcpy.idx needM)
    (hsc : ∀ fs1 fs2 lo2 hi2, HoldsT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS
      (SumChainB.PreB env fs1 fs2 lo2 hi2)
      (fun regs m r' m' => SumChainF.PostF env fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumChainB.chainBudget fs1 fs2 regs m) SumArr3T.OutT)
    (hs3 : ∀ f0 f1 f2 lo2 hi2, HoldsT env p L.sumArrFormN3.idx needT (SumArr3B.PreB env f0 f1 f2 lo2 hi2)
      (fun regs m r' m' => SumArr3F.PostF env f0 f1 f2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumArr3B.sum3Budget f0 f1 f2) SumArr3T.OutT)
    (hss : HoldsT env p L.stateStep.idx needSS (SSPreB env) (SSPostB env) PairT.OutT)
    (hal : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hbc : ∀ fl ops, HoldsT env p L.bytecode.idx needB (BytecodeB.PreB env fl ops)
      (fun regs m r' m' => BytecodeF.PostF env fl ops regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BytecodeB.bcBudget ops regs m) PairT.OutT)
    (hmc : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needMC (MemoryColsB.PreB env fl addr c cols)
      (fun regs m r' m' => (MemoryColsF.PostF env fl addr cols regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryColsB.mcBudget addr c cols regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) PairT.OutT)
    (hmem : ∀ fl addr c vals, HoldsT env p L.memory.idx needMM (MemoryB.PreB env fl addr c vals)
      (fun regs m r' m' => (MemoryF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget addr c vals regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) PairT.OutT)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecB env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    rw [BytecodeB.fitsS_eq]; exact hal
  have hbc' : HoldsT env p L.bytecode.idx needB (FlushesSetB.BCPreB env fl0 ops)
      (FlushesSetB.BCPostB env fl0 ops) PairT.OutT := by
    unfold FlushesSetB.BCPreB FlushesSetB.BCPostB; exact hbc _ _
  have hmcF : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needMC (FlushesSetB.MCPreB env fl addr c cols)
      (FlushesSetB.MCPostB env fl addr c cols) PairT.OutT := by
    unfold FlushesSetB.MCPreB FlushesSetB.MCPostB; exact hmc
  have hmemF : ∀ fl addr c vals, HoldsT env p L.memory.idx needMM (FlushesDerefTailB.MPreB env fl addr c vals)
      (FlushesDerefTailB.MPostB env fl addr c vals) PairT.OutT := by
    unfold FlushesDerefTailB.MPreB FlushesDerefTailB.MPostB; exact hmem
  have hm8 : (L.d_c8_aae89fc0, d_c8_aae89fc0_words) ∈
      [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)] := List.mem_cons_self ..
  have hm16 : (L.d_c16_5ec0616d, d_c16_5ec0616d_words) ∈
      [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)] :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hdw8 := hd.words hm8
  have hdw16 := hd.words hm16
  suffices h : HoldsT env p i need (PreBS env) (PostF env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [83] with [hL, hnC, hnP] using [hcol, hprod]
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hEb : True → (env.next m).toNat + dJ cD sD ≤ env.heapEnd.toNat := fun _ => hE_of hPB.2
    have hfitT : True → (env.next m).toNat + DT (dJ cD sD) ≤ env.heapEnd.toNat := fun _ => hPB.2
    have hP : PreT env regs m := hPB.1
    clear hPB
    have hX0 : (env.next m).toNat ≤ (env.next m).toNat + 0 := Nat.le_refl _
  · exact fitJ hX0 k0a (hEb trivial)
  · exact fitJ (bndJ hX0 hret1_19) k0b (hEb trivial)
  · exact fitJ (bndJ (bndJ hX0 hret1_19) hret2_19) k0c (hEb trivial)
  · exact fitJ (bndJ (bndJ (bndJ hX0 hret1_19) hret2_19) hret3_19) k0d (hEb trivial)
  · exact fitJ (bndJ (bndJ (bndJ (bndJ hX0 hret1_19) hret2_19) hret3_19) hret4_19) k0e (hEb trivial)
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have htl := hpre_8.top_le
  have t168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have M0 := pro_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_4 hpre_5
  obtain ⟨F0, o1⟩ := col_form (d := top + 18446744073709551448#64) hpre_8.next_ge (hpre_8.after M0.2.1 M0.1.1) hlim
    hpre_7 ⟨by omega, by omega⟩ (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩
  obtain ⟨M1, -⟩ := fr_step (d := top + 18446744073709551448#64) hpre_8 hlim M0 hret1_14 ⟨by omega, by omega⟩ o1
    hret1_20 hret1_15
  obtain ⟨F1, o2⟩ := col_form (d := top + 18446744073709551472#64) (hpre_8.after M1.2.1 M1.1.1).next_ge
    (hpre_8.after M1.2.1 M1.1.1) hlim hpre_7
    ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩
  obtain ⟨M2, K2⟩ := fr_step (d := top + 18446744073709551472#64) hpre_8 hlim M1 hret2_14 ⟨by omega, by omega⟩ o2
    hret2_20 hret2_15
  have F0 := K2 _ F0 (by omega) (.inl (by omega))
  obtain ⟨F2, o3⟩ := col_form (d := top + 18446744073709551496#64) (hpre_8.after M2.2.1 M2.1.1).next_ge
    (hpre_8.after M2.2.1 M2.1.1) hlim hpre_7
    ⟨by omega, by omega⟩ (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
  obtain ⟨M3, K3⟩ := fr_step (d := top + 18446744073709551496#64) hpre_8 hlim M2 hret3_14 ⟨by omega, by omega⟩ o3
    hret3_20 hret3_15
  have F0 := K3 _ F0 (by omega) (.inl (by omega))
  have F1 := K3 _ F1 (by omega) (.inl (by omega))
  obtain ⟨F3, o4⟩ := col_form (d := top + 18446744073709551520#64) (hpre_8.after M3.2.1 M3.1.1).next_ge
    (hpre_8.after M3.2.1 M3.1.1) hlim hpre_7
    ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩
  obtain ⟨M4, K4⟩ := fr_step (d := top + 18446744073709551520#64) hpre_8 hlim M3 hret4_14 ⟨by omega, by omega⟩ o4
    hret4_20 hret4_15
  have F0 := K4 _ F0 (by omega) (.inl (by omega))
  have F1 := K4 _ F1 (by omega) (.inl (by omega))
  have F2 := K4 _ F2 (by omega) (.inl (by omega))
  obtain ⟨F4, o5⟩ := col_form (d := top + 18446744073709551544#64) (hpre_8.after M4.2.1 M4.1.1).next_ge
    (hpre_8.after M4.2.1 M4.1.1) hlim hpre_7
    ⟨by omega, by omega⟩ (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩
  obtain ⟨M5, K5⟩ := fr_step (d := top + 18446744073709551544#64) hpre_8 hlim M4 hret5_14 ⟨by omega, by omega⟩ o5
    hret5_20 hret5_15
  have F0 := K5 _ F0 (by omega) (.inl (by omega))
  have F1 := K5 _ F1 (by omega) (.inl (by omega))
  have F2 := K5 _ F2 (by omega) (.inl (by omega))
  have F3 := K5 _ F3 (by omega) (.inl (by omega))
  have V0 : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551448#64) (Model.colRust 8 0) :=
    formIn_lo hret1_16 (by simp)
  have V1 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551472#64) (Model.prodRust 5 8 0) :=
    formIn_lo hret2_16 (by simp)
  have V2 : FormIn 0#64 (env.next m3) m3 (top + 18446744073709551496#64) (Model.prodRust 6 8 0) :=
    formIn_lo hret3_16 (by simp)
  have V3 : FormIn 0#64 (env.next m4) m4 (top + 18446744073709551520#64) (Model.prodRust 5 0 2) :=
    formIn_lo hret4_16 (by simp)
  have V4 : FormIn 0#64 (env.next m5) m5 (top + 18446744073709551544#64) (Model.prodRust 6 1 0) :=
    formIn_lo hret5_16 (by simp)
  have V0 := fv_call (d := top + 18446744073709551472#64) hlim htl hret2_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551496#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551520#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V1 := fv_call (d := top + 18446744073709551496#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551520#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551520#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  have hcw8 : inWindow (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) 8 = true ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat % 8 = 0 := by
    have d0 := hpre_8.data_ok _ (hd _ hm8 0 (by simp [d_c8_aae89fc0_words]))
    simp only [Nat.mul_zero, BitVec.add_zero] at d0
    exact d0
  have hcw16 : inWindow (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo) 16 = true ∧
      (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat % 8 = 0 := by
    have d0 := hpre_8.data_ok _ (hd _ hm16 0 (by simp [d_c16_5ec0616d_words]))
    have d1 := hpre_8.data_ok _ (hd _ hm16 1 (by simp [d_c16_5ec0616d_words]))
    simp only [Nat.mul_zero, BitVec.add_zero] at d0
    have hlt := inWindow_iff.1 d1.1
    have hl0 := inWindow_iff.1 d0.1
    have e8 : (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo + BitVec.ofNat 64 (8 * 1)).toNat =
        (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat + 8 := toNat_add_ofNat (by omega)
    rw [e8] at hlt
    exact ⟨inWindow_iff.2 (by omega), d0.2⟩
  have h193 := FlushesDerefTailB.p193B hp hL hnMC (hmcF _ _ _ _) hcw16.1 hcw16.2 hdw16 hck16 hk hpre_3 hpre_8
    hpre_7 (hfitT trivial) hP hpre_2
  have h181 := FlushesDerefTailB.p181B hp hL hnMM hnP (hmemF _ _ _ _) hprod hpre_3 hpre_8 hpre_7 (hfitT trivial)
    h193
  have h167 := FlushesDerefTailB.p167B hp hL hnMC hnP (hmcF _ _ _ _) hprod hcw8.1 hcw8.2 hdw8 hck8 hpre_3 hpre_8
    hpre_7 (hfitT trivial) h181
  have h128 := FlushesDerefTailB.p128B hp hL hnB hnP hbc' hprod hpre_3 hpre_8 hpre_7 (hfitT trivial) h167
  have h103 := FlushesDerefTailB.p103B hp hL hnC hcol hpre_3 hpre_8 hpre_7 (hfitT trivial) h128
  have h90 := p90B hp hL hnSS hnA hss hal' hpanic hpre_3 hpre_8 hpre_7 (hfitT trivial) h103
  have h86 := p86B hp hL rfl hnT hs3 hpre_3 hpre_8 hpre_7 (hfitT trivial) h90
  have h65 := p65B hp hL rfl hnS hnC hnP hsc hcol hprod hpre_3 hpre_8 hpre_7 (hfitT trivial) h86
  exact p41B hp hL hnM hcp hpre_3 hpre_8 hpre_7 h65 _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl M5
    F0 F1 F2 F3 F4 V0 V1 V2 V3 V4
    (le342 (bndJ (bndJ (bndJ (bndJ (bndJ hX0 hret1_19) hret2_19) hret3_19) hret4_19) hret5_19))

/-! ## `memory` at a lower heap end, and the heap use -/

section Raise

variable {H : Word}

theorem memPreT_raise {regs : Reg → Word} {m : MachineState} (h : MemoryT.PreT (env.lowerHeap H) regs m) :
    MemoryT.PreT env regs m :=
  ⟨⟨AddScaledLowerB.vecT_raise h.1.1, AddScaledLowerB.vecT_raise h.1.2.1, h.1.2.2⟩, h.2.1,
    CountedB.flushesFormT_raise h.2.2.1, h.2.2.2.1, AddScaledLowerB.formT_raise h.2.2.2.2.1,
    BytecodeB.sliceFT_raise h.2.2.2.2.2⟩

end Raise

/-- **`memory` with no abort, its heap use and its footprint at a lower heap end**, as `FlushesSetB.mcB_lower`. -/
theorem memB_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : ∀ fl addr c vals, HoldsT (e₀.lowerHeap h) p i need (MemoryB.PreB (e₀.lowerHeap h) fl addr c vals)
      (fun regs m r' m' => MemoryF.PostF (e₀.lowerHeap h) fl addr vals regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + MemoryB.memBudget addr c vals regs m)
      PairT.OutT)
    (hf : MemoryFootT.SpecF e₀ p i need) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) :
    HoldsT (e₀.lowerHeap h) p i need (MemoryB.PreB (e₀.lowerHeap h) fl addr c vals)
      (fun regs m r' m' => (MemoryF.PostF (e₀.lowerHeap h) fl addr vals regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + MemoryB.memBudget addr c vals regs m) ∧
        PairFootT.Grows (e₀.lowerHeap h) m m' (regs .x10)) PairT.OutT :=
  (HoldsT.of_holds_lower (hw fl addr c vals) hf.holds_abort
      fun _ _ hP hW => ⟨memPreT_raise hP.1.1, hW.raise he⟩).mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, hq, hq'⟩, hc⟩ => ⟨⟨ha, hf', hs, hq, hq'.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`PreB` at the heap end `NEXT + DT (dJ cD sD)`**: `PreT` reads no heap. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + DT (dJ cD sD) = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hP, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + DT (dJ cD sD) ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := hle ▸ hf'
  refine ⟨hP, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`flushes_deref`'s heap use**: `NEXT` at most `DT (dJ cD sD)` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostF env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + DT (dJ cD sD))
      OutT :=
  HoldsT.within (Pre := fun e => PreB e) (B := fun _ _ => DT (dJ cD sD)) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FlushesDerefB

/-- info: 'Rv64mc.Proof.Layout.FlushesDerefB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesDerefB.totalB

/-- info: 'Rv64mc.Proof.Layout.FlushesDerefB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesDerefB.within

