/-
  Rv64mc.Proof.Whir.VerifyWhirB.FinDefs

  The final level's join invariants in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof, from
  template step 649 (pc 1298) to the exit (`VerifyWhirT.FinA` to `FinQ`): each the total one with, until
  `evaluate_basis`, `RB` at `F` alphas (the rounds done) and the budget left at its step, the ground tag where it is
  known, and the values the later steps need.

  **The final level** is `lv + 1 = levels` (`fin_last`, from the final-level test), so its fold is `4` and it leaves
  `mu ≥ 2` variables (`fin_F`, `fin_mu`); the folded scalars number `c = 2^mu + F` (`cN`), at most `2^(mu + 1)`
  (`novel_eval`'s bound, `cN_le`).

  **The values** (`FVB`, at the current memory): `mu`'s word (`sp + 0x120`), the subspace's `mu + 1` roots and
  inverses (`Subspace::at`'s budget and its point's length), the rounds' `F` (`fold_row`'s `2^F` lanes). Beside it,
  `x25 = 2^mu` (set at step 652, read at steps 850 and 853), the folded scalars' count word (`sp + 0x118`) `c` and
  their buffer live (`FdB`, `novel_eval`'s and `multilinear_eval`'s `Placed`), the challenges' length word
  (`sp + 0x58`) `mu` and their buffer live (`ChB`).

  **The budget** after `Subspace::new` (`finK`) is spent in order (`finK_eq`): `next_scalars(c)` (`nsN c`, leaving
  `fA`), `sample_queries` (`fS`), `merkle` (`fM`), the query loop's `n` queries left (`fQ n`, each `lanes_of`,
  `Subspace::at` and `novel_eval`: `fQ_succ`, `fL`, `fV`), then `finT`: `vec![None; mu]` (leaving `fK1`), `sumcheck`
  (`fK2`), the two `concat`s (`fC1`, `fC2`), `evaluate_basis` (leaving `mleN mu`), and `multilinear_eval`. The glued
  claims' evaluations are paid by `XB`'s `gSum`: in the glued loop `XB` gives way to `GBud`, `d` claims evaluated.

  ## Main definitions

  * `LoW`, `FeW`, `ScW`, `CcW`, `EbW`, `GwW`, `MeW`
  * `cN`, `qcN`, `finT`, `fQ`, `fM`, `fS`, `fA`, `fL`, `fV`, `fK1`, `fK2`, `fC1`, `fC2`
  * `FVB`, `FdB`, `ChB`, `RowsF`, `X25`, `GBud`
  * `Fi1B`, `Fi2B`, `Fi3B`, `Fi4B`, `FQB`, `FCB`, `FL1B`, `FL2B`, `FL3B`, `FK1B`, `FK2B`, `Fc1B`, `Fc2B`, `GLB`,
    `Fc3B`

  ## Main results

  * `fin_last`, `fin_F`, `fin_mu`, `cN_le`, `finK_eq`, `fQ_succ`, `sc_base`, `rowsF_keep`, `rowsF_tail`, `gSum_mono`,
    `gbud_of_xb`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLoopDefs
import Rv64mc.Proof.Whir.VerifyWhirT.FinQ
import Rv64mc.Proof.Transcript.SumcheckB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk WeightOk)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BInv BaseM F1Inv F2Inv F3Inv F4Inv FQInv CInv L1Inv L2Inv L3Inv K1Inv K2Inv
  Fc1Inv Fc2Inv GLInv Fc3Inv)

/-! ## The callees' no-abort contracts -/

/-- `lanes_of` (closure 86) with no abort and its heap use (`BoolB2a4.lanesOfW`'s form). -/
def LoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (LanesOfB.PreB env)
    (fun regs m r' m' => LanesOfT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + LanesOfB.loBudget regs m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- `from_elem::<Option<E>>` with no abort and its heap use (`BoolB1a3.fromElemOptionEW`'s form). -/
def FeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.FromElemOptB.FromElemOptPreB env)
    (fun regs m r' m' => Runtime.CloneT.ClonePostT env 24 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemOptB.feoBudget regs m)
    Spec.Runtime.SretVecOut

/-- `sumcheck` with no abort and its heap use (`BoolB1c4.sumcheckW`'s form). -/
def ScW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SumcheckB.PreB env)
    (fun r m r' m' => Transcript.SumcheckB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget r m)
    Transcript.SumcheckT.Out

/-- `<[&[E]] as Concat<E>>::concat` with no abort and its heap use (`BoolB1b3.concatSliceEW`'s form). -/
def CcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.ConcatSliceEB.PreB env)
    (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatSliceEB.csBudget regs m)
    Spec.Runtime.SretVecOut

/-- `evaluate_basis` (closure 88) with no abort and its heap use (`BoolB2a4.evaluateBasisW`'s form). -/
def EbW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (EvaluateBasisB.PreB env)
    (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + EvaluateBasisB.ebBudget regs m)

/-- `GluedWeight::evaluate` with no abort and its heap use (`BoolB2a3.gluedWeightEvaluateW`'s form). -/
def GwW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GluedWeightEvaluateB.PreB env)
    (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + GluedWeightEvaluateB.gwBudget regs m)
    (Spec.Whir.SretOut Layouts.ResultE.byteSize)

/-- `multilinear_eval::<E>` with no abort and its heap use (`BoolB1b2.multilinearEvalEW`'s form). -/
def MeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.MultilinearEvalEB.PreBP env)
    (fun regs m _ m' => True ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalEB.mleBudget regs m)
    (Spec.Whir.SretOut 24)

/-! ## The final level -/

/-- **The final-level branch is the final level**: the level word equals the last level's index. -/
theorem fin_last {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {fp : Word} {N0 lv k : Nat}
    {R : Reg → Word} {X : MachineState} (h : BInvB env ret top regs m fp N0 lv k R X)
    (he : X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64)) :
    lv + 1 = (foldsOf (LOf regs)).length := by
  obtain ⟨hBI, hXL, -⟩ := h
  have hLv := hBI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hl, -, -, -, h128⟩ := xl_get hXL
  have h152 := hLv.w.1
  have hlen := DeriveConfigW.length_foldsOf (LOf regs)
  have hL30 : LOf regs ≤ 30 := (DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1).2.1
  rw [h152, h128] at he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The final level's fold is `4`. -/
theorem fin_F {L lv : Nat} (h : lv + 1 = (foldsOf L).length) : FOf L lv = 4 := by
  rw [DeriveConfigW.length_foldsOf] at h
  unfold FOf foldsOf
  rcases lv with _ | lv
  · omega
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    split
    · rfl
    · omega

/-- The final level leaves at least `2` variables. -/
theorem fin_mu {regs : Reg → Word} {lv : Nat} (hl : lv < (foldsOf (LOf regs)).length) (h16 : 16 ≤ LOf regs) :
    2 ≤ muOf regs lv := by
  have := fold_sum hl h16
  unfold muOf; omega

/-- **The folded scalars' count**, `2^mu + F`. -/
abbrev cN (regs : Reg → Word) (lv : Nat) : Nat := 2 ^ muOf regs lv + FOf (LOf regs) lv

/-- `novel_eval`'s bound: `c ≤ 2^(mu + 1)` at the final level. -/
theorem cN_le {regs : Reg → Word} {lv : Nat} (h : lv + 1 = (foldsOf (LOf regs)).length) (h16 : 16 ≤ LOf regs) :
    cN regs lv ≤ 2 ^ (muOf regs lv + 1) := by
  have hF := fin_F h
  have hm := fin_mu (show lv < (foldsOf (LOf regs)).length by omega) h16
  have h4 : 4 ≤ 2 ^ muOf regs lv := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ muOf regs lv := Nat.pow_le_pow_right (by decide) hm
  unfold cN
  rw [hF, Nat.pow_succ]
  omega

/-! ## The budget -/

/-- One query's: `lanes_of`, `Subspace::at`, `novel_eval` of `c` coefficients at `mu + 1` values. -/
abbrev qcN (regs : Reg → Word) (lv : Nat) : Nat := queryN (muOf regs lv) (cN regs lv) (leafN lv (FOf (LOf regs) lv))

/-- **After the query loop**: `vec![None; mu]`, `sumcheck`, the two `concat`s, `evaluate_basis`,
    `multilinear_eval`. -/
abbrev finT (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  feoN (muOf regs lv) + (scN (muOf regs lv) + (catN (LOf regs) + (catN (LOf regs) +
    (ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv)))))

/-- **The query loop with `n` queries left.** -/
abbrev fQ (regs : Reg → Word) (m : MachineState) (lv n : Nat) : Nat := n * qcN regs lv + finT regs m lv

/-- After `merkle`. -/
abbrev fM (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat := fQ regs m lv (qOf regs lv)

/-- After `sample_queries`. -/
abbrev fS (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) + fM regs m lv

/-- After `next_scalars(c)`. -/
abbrev fA (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat := sqN (qOf regs lv) + fS regs m lv

/-- After `lanes_of`, `n` queries left after this one. -/
abbrev fL (regs : Reg → Word) (m : MachineState) (lv n : Nat) : Nat :=
  saN (muOf regs lv) + (neN (cN regs lv) (muOf regs lv + 1) + fQ regs m lv n)

/-- After `Subspace::at`, `n` queries left after this one. -/
abbrev fV (regs : Reg → Word) (m : MachineState) (lv n : Nat) : Nat :=
  neN (cN regs lv) (muOf regs lv + 1) + fQ regs m lv n

/-- After `vec![None; mu]`. -/
abbrev fK1 (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  scN (muOf regs lv) + (catN (LOf regs) + (catN (LOf regs) + (ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv))))

/-- After `sumcheck`. -/
abbrev fK2 (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  catN (LOf regs) + (catN (LOf regs) + (ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv)))

/-- After the first `concat`. -/
abbrev fC1 (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  catN (LOf regs) + (ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv))

/-- After the second `concat`. -/
abbrev fC2 (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  ebN (nOf regs m) (LOf regs) + mleN (muOf regs lv)

/-- **The final level's budget after `Subspace::new`** is `next_scalars(c)`'s and `fA`. -/
theorem finK_eq (regs : Reg → Word) (m : MachineState) (lv : Nat) :
    finK regs m lv = nsN (cN regs lv) + fA regs m lv := by
  unfold finK finS fA fS fM fQ finT qcN cN
  generalize qOf regs lv * queryN (muOf regs lv) (2 ^ muOf regs lv + FOf (LOf regs) lv)
    (leafN lv (FOf (LOf regs) lv)) = P
  omega

/-- A query's budget: `lanes_of`'s, then `fL`. -/
theorem fQ_succ (regs : Reg → Word) (m : MachineState) (lv n : Nat) :
    fQ regs m lv (n + 1) = loN (leafN lv (FOf (LOf regs) lv)) + fL regs m lv n := by
  simp only [fQ, fL, qcN, queryN]
  rw [Nat.succ_mul]
  omega

/-! ## The values -/

/-- **The final level's values at `X`**: `mu`'s word, the subspace's `mu + 1` roots and inverses, the rounds' `F`. -/
def FVB (top : Word) (regs : Reg → Word) (lv : Nat) (X : MachineState) : Prop :=
  (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
    (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1 ∧
    (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv

/-- **The folded scalars at `p`**: their count word (`sp + 0x118`) `c`, their buffer live. -/
def FdB (env : Env) (top : Word) (regs : Reg → Word) (lv : Nat) (X : MachineState) (p : Word) : Prop :=
  (X.getMem (top + 18446744073709551192#64)).toNat = cN regs lv ∧ p.toNat + 16 * cN regs lv ≤ (env.next X).toNat

/-- **The challenges at `p`**: their length word (`sp + 0x58`) `mu`, their buffer live. -/
def ChB (env : Env) (top : Word) (regs : Reg → Word) (lv : Nat) (X : MachineState) (p : Word) : Prop :=
  (X.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv ∧
    p.toNat + 16 * muOf regs lv ≤ (env.next X).toNat

/-- **The rows**: the `k` row slices at `s`, each of `W` words. -/
def RowsF (X : MachineState) (s : Word) (k W : Nat) : Prop :=
  ∀ j < k, (X.getMem (s + BitVec.ofNat 64 (16 * j) + 8#64)).toNat = W

/-- `x25 = 2^mu`. -/
abbrev X25 (regs : Reg → Word) (lv : Nat) (R : Reg → Word) : Prop := R .x25 = BitVec.ofNat 64 (2 ^ muOf regs lv)

/-- The rows kept by a memory agreeing on their length words. -/
theorem rowsF_keep {M X : MachineState} {s : Word} {k W : Nat} (h : RowsF M s k W)
    (hk : ∀ j < k, X.getMem (s + BitVec.ofNat 64 (16 * j) + 8#64) = M.getMem (s + BitVec.ofNat 64 (16 * j) + 8#64)) :
    RowsF X s k W := fun j hj => by rw [hk j hj]; exact h j hj

/-- The rows past the first. -/
theorem rowsF_tail {X : MachineState} {s : Word} {k W : Nat} (h : RowsF X s (k + 1) W) :
    RowsF X (s + 16#64) k W := fun j hj => by
  have := h (j + 1) (by omega)
  rwa [show s + BitVec.ofNat 64 (16 * (j + 1)) = s + 16#64 + BitVec.ofNat 64 (16 * j) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

/-- **The glued loop's budget**, `d` claims evaluated: `NEXT` with `multilinear_eval`'s and the claims' evaluation
    budgets left, those of the first `d` already spent. -/
def GBud (env : Env) (top : Word) (mu d : Nat) (X : MachineState) : Prop :=
  (env.next X).toNat + mleN mu + gSum X (vecPtr X (top + 18446744073709551320#64))
      (vecLen X (top + 18446744073709551320#64)).toNat ≤
    env.heapEnd.toNat + gSum X (vecPtr X (top + 18446744073709551320#64)) d

/-- `gSum` grows with the claims counted. -/
theorem gSum_mono {X : MachineState} {p : Word} {d e : Nat} (h : d ≤ e) : gSum X p d ≤ gSum X p e := by
  induction e with
  | zero => rw [Nat.le_zero.1 h]
  | succ e ih =>
    rcases Nat.lt_or_ge d (e + 1) with h' | h'
    · exact (ih (by omega)).trans (by simp only [gSum]; omega)
    · rw [show d = e + 1 by omega]

/-- **The glued loop's budget at its entry**, from `XB` with `multilinear_eval`'s left. -/
theorem gbud_of_xb {env : Env} {top fp : Word} {L N0 A mu : Nat} {X : MachineState}
    (h : XB env top L fp N0 A (mleN mu) X) : GBud env top mu 0 X := by
  have := xb_fitG h
  unfold GBud; simp only [gSum]; omega

/-! ## The captures' claims -/

/-- **The captures' stacked claims at any later memory**: their pointer and count words and each claim's weight
    words are the entry's. -/
theorem sc_base {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {n : Nat}
    (hB : BaseM env ret top regs m M) (hpre : VerifyWhirT.PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hsc : StackClaimsOk n (m.getMem (regs .x16)) (nOf regs m) m) :
    M.getMem (regs .x16) = m.getMem (regs .x16) ∧ M.getMem (regs .x16 + 8#64) = m.getMem (regs .x16 + 8#64) ∧
      StackClaimsOk n (M.getMem (regs .x16)) (nOf regs m) M := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hC, hx, hy⟩ := hpre
  rw [hre] at hC
  have hF := hB.1.1
  obtain ⟨hw, -, ho, hW, -⟩ := hC
  have miss : ∀ a n, Apart a n (regs .x10) Layouts.Transcript.byteSize → Apart a n (regs .x15) 32 →
      ∀ b, InRange a n b → ¬ VerifyWhirT.Out regs m b := fun a n h1 h2 b hb hb' =>
    hb'.elim (VerifyWhirT.not_in_of_apart h1 hb) (VerifyWhirT.not_in_of_apart h2 hb)
  have hl := ho.2
  have kE : ∀ c : Nat, c ≤ 16 →
      M.getMem (regs .x16 + BitVec.ofNat 64 c) = m.getMem (regs .x16 + BitVec.ofNat 64 c) :=
    fun c hc => Runtime.ReserveT.getMem_owned hF ho hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
      (miss _ _ hx.1 hy.1 _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
  have hz : regs .x16 + BitVec.ofNat 64 0 = regs .x16 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have k0 : M.getMem (regs .x16) = m.getMem (regs .x16) := by have := kE 0 (by omega); rwa [hz] at this
  have k8 : M.getMem (regs .x16 + 8#64) = m.getMem (regs .x16 + 8#64) := kE 8 (by omega)
  refine ⟨k0, k8, fun j hj => ?_⟩
  have hwj := hW j hj
  have hxj := hx.2.2 j hj
  have hyj := hy.2.2 j hj
  have hok := hsc j hj
  simp only [Layouts.StackClaim.byteSize] at hok ⊢
  rw [k0]
  generalize m.getMem (regs .x16) + BitVec.ofNat 64 (80 * j) = w at hwj hxj hyj hok ⊢
  obtain ⟨-, -, hwo, -⟩ := hwj
  have hwl := hwo.2
  have kw : ∀ c : Nat, c ≤ 56 → M.getMem (w + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c) := fun c hc =>
    Runtime.ReserveT.getMem_owned hF hwo hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
      (miss _ _ hxj hyj _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
  have hwz : w + BitVec.ofNat 64 0 = w := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have w0 := kw 0 (by omega)
  rw [hwz] at w0
  have w16 := kw 16 (by omega)
  have w24 := kw 24 (by omega)
  have w48 := kw 48 (by omega)
  unfold WeightOk at hok ⊢
  rw [w0, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
    show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, w16, w24, w48]
  exact hok

/-! ## The join invariants, to the query loop -/

/-- **After `next_scalars(c)` with no abort** (pc 1318): `F1Inv`; `RB` with `fA` left; no ground challenge waiting;
    the values; `x25`; the leaf words `x9`; unless `Err` the slot's `c` elements. -/
def Fi1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  F1Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fA regs m lv) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧
    (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      (X.getMem (top + 18446744073709551416#64)).toNat = cN regs lv)

/-- **After `grind_check(17)` with no abort** (pc 1338): `F2Inv`; `RB` with `fA` left; the values; `x25`; `x9`; the
    folded scalars at `x23`. -/
def Fi2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  F2Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fA regs m lv) X ∧
    FVB top regs lv X ∧ X25 regs lv R ∧ (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
    FdB env top regs lv X (R .x23)

/-- **After `sample_queries` with no abort** (pc 1388): `F3Inv`; `RB` with `fS` left; the values; `x25`; `x9`; the
    folded scalars at `x23`; unless `Err` the tag and the queries' `q`. -/
def Fi3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  F3Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fS regs m lv) X ∧
    FVB top regs lv X ∧ X25 regs lv R ∧ R .x18 = BitVec.ofNat 64 lv ∧
    (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
    FdB env top regs lv X (R .x23) ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      Ground X (regs .x10) false ∧ (X.getMem (top + 18446744073709551416#64)).toNat = qOf regs lv)

/-- **After `merkle` with no abort** (pc 1422): `F4Inv`; `RB` with `fM` left; the tag; the values; `x25`; the folded
    scalars at `x23`; the queries' `q` (`x24`); unless `Err` the rows: `q` of them, each of `leafN lv F` words. -/
def Fi4B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  F4Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fM regs m lv) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧ R .x18 = BitVec.ofNat 64 lv ∧
    FdB env top regs lv X (R .x23) ∧
    (R .x24).toNat = qOf regs lv ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      (X.getMem (top + 18446744073709551416#64)).toNat = qOf regs lv ∧
        RowsF X (X.getMem (top + 18446744073709551408#64)) (qOf regs lv) (leafN lv (FOf (LOf regs) lv)))

/-! ## The query loop -/

/-- **The checked query loop's head with no abort** (pc 1444), `n` queries and `k` rows left: `FQInv`; `RB` with the
    `n` queries' and `finT` left; the tag; the values; `x25`; the folded scalars (`sp + 0x110`); the rows at `x9`. -/
def FQB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  FQInv env ret top regs m lv n k R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fQ regs m lv n) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧ R .x18 = BitVec.ofNat 64 lv ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    RowsF X (R .x9) k (leafN lv (FOf (LOf regs) lv))

/-- **After `lanes_of`** (pc 1462), `n` queries left after this one: `L1Inv`; `RB` with `fL n` left; the lanes (the
    slot `sp + 0x1e8`) `2^F` elements. -/
def FL1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k N : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  L1Inv env ret top regs m lv (n + 1) k N R X ∧ N0 ≤ N ∧
    RB env top regs fp N0 lv (FOf (LOf regs) lv) (fL regs m lv n) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧ R .x18 = BitVec.ofNat 64 lv ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    RowsF X (R .x9) k (leafN lv (FOf (LOf regs) lv)) ∧
    (vecLen X (top + 18446744073709551400#64)).toNat = 2 ^ FOf (LOf regs) lv

/-- **After `fold_row`** (pc 1474): `L2Inv`; `RB` with `fL n` left. -/
def FL2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  L2Inv env ret top regs m lv (n + 1) k R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fL regs m lv n) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧ R .x18 = BitVec.ofNat 64 lv ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    RowsF X (R .x9) k (leafN lv (FOf (LOf regs) lv))

/-- **After `Subspace::at`** (pc 1488): `L3Inv`; `RB` with `fV n` left; its point (the slot) `mu + 1` words, live. -/
def FL3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  L3Inv env ret top regs m lv (n + 1) k R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fV regs m lv n) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧ R .x18 = BitVec.ofNat 64 lv ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    RowsF X (R .x9) k (leafN lv (FOf (LOf regs) lv)) ∧
    (vecLen X (top + 18446744073709551400#64)).toNat = muOf regs lv + 1

/-- **Past the query loop with no abort** (pc 1514): `CInv`; `RB` with `finT` left; the tag; the values; `x25`; the
    folded scalars. -/
def FCB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  CInv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (finT regs m lv) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64))

/-! ## Past the query loop -/

/-- **After `vec![None; mu]`** (pc 1526): `K1Inv`; `RB` with `fK1` left; the tag; the values; `x25`; the folded
    scalars; the vector (`sp + 0x228`) `mu` elements. -/
def FK1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  K1Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fK1 regs m lv) X ∧
    Ground X (regs .x10) false ∧ FVB top regs lv X ∧ X25 regs lv R ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    (vecLen X (top + 18446744073709551464#64)).toNat = muOf regs lv

/-- **After `sumcheck`** (pc 1546): `K2Inv`; `RB` with `fK2` left; the values; `x25`; the folded scalars; unless
    `Err` the challenges' `mu`. -/
def FK2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  K2Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fK2 regs m lv) X ∧
    FVB top regs lv X ∧ X25 regs lv R ∧ FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      (X.getMem (top + 18446744073709551416#64)).toNat = muOf regs lv)

/-- **After the first `concat`** (pc 1588): `Fc1Inv`; `RB` with `fC1` left; `x25`; the folded scalars; the
    challenges at `x23`; the point (`sp + 0x228`) `log_n` elements. -/
def Fc1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  Fc1Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fC1 regs m lv) X ∧
    FVB top regs lv X ∧ X25 regs lv R ∧ FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    ChB env top regs lv X (R .x23) ∧ (vecLen X (top + 18446744073709551464#64)).toNat = LOf regs

/-- **After the second `concat`** (pc 1622): `Fc2Inv`; `RB` with `fC2` left; `x25`; the folded scalars; the
    challenges at `x23`; the point's length `x19` `log_n`; the reordered point (`sp + 0x1c8`) `log_n` elements. -/
def Fc2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  Fc2Inv env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (fC2 regs m lv) X ∧
    FVB top regs lv X ∧ X25 regs lv R ∧ FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
    ChB env top regs lv X (R .x23) ∧ (R .x19).toNat = LOf regs ∧
    (vecLen X (top + 18446744073709551368#64)).toNat = LOf regs

/-- **The glued loop's head with no abort** (pc 1648, `d` the claims evaluated: `glued.len() - n`; pc 1670 after a
    claim's evaluation, `d = glued.len() - n + 1`), `n` claims left: `GLInv`; `x25`; the folded scalars; the
    challenges at `x23`; the point's length `x19` `log_n`; every glued claim `GOk` at `log_n` and the alphas drawn;
    `GBud` at `d`. -/
def GLB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n d : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  GLInv env ret top regs m lv n R X ∧ FVB top regs lv X ∧ X25 regs lv R ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧ ChB env top regs lv X (R .x23) ∧
    (R .x19).toNat = LOf regs ∧
    (∀ j, j < (vecLen X (top + 18446744073709551320#64)).toNat →
      GOk env X (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv)
        (vecPtr X (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j))) ∧
    GBud env top (muOf regs lv) d X

/-- **Past the glued loop with no abort** (pc 1698): `Fc3Inv`; `x25`; the folded scalars; the challenges at `x23`;
    `multilinear_eval`'s budget left. -/
def Fc3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  Fc3Inv env ret top regs m lv R X ∧ FVB top regs lv X ∧ X25 regs lv R ∧
    FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧ ChB env top regs lv X (R .x23) ∧
    (env.next X).toNat + mleN (muOf regs lv) ≤ env.heapEnd.toNat

end Rv64mc.Proof.Whir.VerifyWhirB
