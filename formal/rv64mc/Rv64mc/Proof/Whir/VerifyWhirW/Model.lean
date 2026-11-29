/-
  Rv64mc.Proof.Whir.VerifyWhirW.Model

  Model-side lemmas for a functional proof of `verify_whir`'s main closure (74), the loops as the code runs them:
  the round loop pushing each round as it goes (`foldRoundsAcc`, equal to `Model.foldRoundsRust` with the rounds so
  far prepended, `foldRoundsAcc_eq`), and the query and glued-claim loops one element at a time from the left
  (`foldlM_take_succ`, `forM_take_succ`, instantiated as `batched_take_succ`, `finalChecks_take_succ`,
  `terminal_take_succ`). `Model.verifyWhirRust` as the configuration then `Model.whirLevelsRust`, and the latter one
  level unrolled, are their definitions' equations.

  ## Main definitions

  * `foldRoundsAcc`, `finalCheck`, `terminalFold`

  ## Main results

  * `foldRoundsAcc_eq`, `foldRoundsRust_eq_acc`, `foldlM_take_succ`, `forM_append'`, `forM_take_succ`,
    `batched_take_succ`, `batchedRust_eq_take`, `finalChecks_take_succ`, `finalChecksRust_eq_take`,
    `terminal_take_succ`, `terminalWeightRust_eq_take`
-/

import Rv64mc.Model.Whir

namespace Rv64mc.Proof.Whir.VerifyWhirW

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model

/-- **The round loop as the code runs it**: each round's `alpha` and the round pushed onto the lists so far. -/
def foldRoundsAcc : ℕ → E → List E → List FoldRound → TM (E × List E × List FoldRound)
  | 0, claim, alphas, rs => Pure.pure (claim, alphas, rs)
  | n + 1, claim, alphas, rs => do
    let r ← foldRoundRust claim
    foldRoundsAcc n r.1 (alphas ++ [r.2.alpha]) (rs ++ [r.2])

theorem foldRoundsAcc_eq (n : ℕ) (claim : E) (alphas : List E) (rs : List FoldRound) :
    foldRoundsAcc n claim alphas rs =
      (fun x : E × List E × List FoldRound => (x.1, x.2.1, rs ++ x.2.2)) <$> foldRoundsRust n claim alphas := by
  induction n generalizing claim alphas rs with
  | zero => simp [foldRoundsAcc, foldRoundsRust]
  | succ n ih =>
    simp only [foldRoundsAcc, foldRoundsRust, ih, map_bind, bind_pure_comp, Functor.map_map]
    congr 1
    funext r
    congr 1
    funext x
    simp

/-- **`foldRoundsRust` is the code's loop** from no rounds. -/
theorem foldRoundsRust_eq_acc (n : ℕ) (claim : E) (alphas : List E) :
    foldRoundsRust n claim alphas = foldRoundsAcc n claim alphas [] := by
  rw [foldRoundsAcc_eq]; simp

/-- A left fold over the first `j + 1` elements: the fold over the first `j`, then element `j`. -/
theorem foldlM_take_succ {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : β → α → m β) (b : β)
    (l : List α) {j : ℕ} (hj : j < l.length) :
    (l.take (j + 1)).foldlM f b = (l.take j).foldlM f b >>= fun b' => f b' l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldlM_append]
  simp

theorem forM_append' {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (f : α → m PUnit) (l₁ l₂ : List α) :
    (l₁ ++ l₂).forM f = l₁.forM f >>= fun _ => l₂.forM f := by
  induction l₁ with
  | nil => simp [List.forM]
  | cons a l _ => simp

/-- `forM` over the first `j + 1` elements: over the first `j`, then element `j`. -/
theorem forM_take_succ {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (f : α → m PUnit)
    (l : List α) {j : ℕ} (hj : j < l.length) :
    (l.take (j + 1)).forM f = (l.take j).forM f >>= fun _ => f l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, forM_append']
  simp [List.forM]

/-- **The batched queries one at a time**: query `j`'s step after the first `j`. -/
theorem batched_take_succ (subspace : SubspaceRust) (mu : ℕ) (lanesOf : List (BitVec 64) → List E)
    (rounds : List FoldRound) (high : List E) (qrw : List ((BitVec 64 × List (BitVec 64)) × E)) {j : ℕ}
    (hj : j < qrw.length) :
    (qrw.take (j + 1)).foldlM (batchedStep subspace mu lanesOf rounds high) 0 =
      ((qrw.take j).foldlM (batchedStep subspace mu lanesOf rounds high) 0).bind fun b =>
        batchedStep subspace mu lanesOf rounds high b qrw[j] :=
  foldlM_take_succ _ _ _ hj

/-- `batchedRust` is the fold over every query. -/
theorem batchedRust_eq_take (subspace : SubspaceRust) (mu : ℕ) (lanesOf : List (BitVec 64) → List E)
    (rounds : List FoldRound) (high : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64)))
    (queryWeights : List E) :
    batchedRust subspace mu lanesOf rounds high queries words queryWeights =
      (((queries.zip words).zip queryWeights).take ((queries.zip words).zip queryWeights).length).foldlM
        (batchedStep subspace mu lanesOf rounds high) 0 := by
  rw [List.take_length]; rfl

/-- The final level's check of one query. -/
def finalCheck (subspace : SubspaceRust) (lanesOf : List (BitVec 64) → List E) (rounds : List FoldRound)
    (folded : List E) (qr : BitVec 64 × List (BitVec 64)) : Option PUnit := do
  let x := BF64.ofBitVec qr.1
  let value ← foldRowRust (lanesOf qr.2) x rounds
  let expected ← novelEvalRust folded (subspace.at x)
  if value = expected then pure () else none

/-- **The final checks one query at a time.** -/
theorem finalChecks_take_succ (subspace : SubspaceRust) (lanesOf : List (BitVec 64) → List E)
    (rounds : List FoldRound) (folded : List E) (qr : List (BitVec 64 × List (BitVec 64))) {j : ℕ}
    (hj : j < qr.length) :
    (qr.take (j + 1)).forM (finalCheck subspace lanesOf rounds folded) =
      ((qr.take j).forM (finalCheck subspace lanesOf rounds folded)).bind fun _ =>
        finalCheck subspace lanesOf rounds folded qr[j] :=
  forM_take_succ _ _ hj

/-- `finalChecksRust` is the checks over every query. -/
theorem finalChecksRust_eq_take (subspace : SubspaceRust) (lanesOf : List (BitVec 64) → List E)
    (rounds : List FoldRound) (folded : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64))) :
    finalChecksRust subspace lanesOf rounds folded queries words =
      ((queries.zip words).take (queries.zip words).length).forM (finalCheck subspace lanesOf rounds folded) := by
  rw [List.take_length]; rfl

/-- The terminal weight's step for one glued claim. -/
def terminalFold (point : List E) (weight : E) (g : GluedClaimRust) : Option E := do
  let value ← g.weight.evaluate (point.drop g.foldStart)
  pure (weight + g.scalar * value)

/-- **The glued claims one at a time.** -/
theorem terminal_take_succ (point : List E) (w0 : E) (glued : List GluedClaimRust) {j : ℕ}
    (hj : j < glued.length) :
    (glued.take (j + 1)).foldlM (terminalFold point) w0 =
      ((glued.take j).foldlM (terminalFold point) w0).bind fun w => terminalFold point w glued[j] :=
  foldlM_take_succ _ _ _ hj

/-- `terminalWeightRust` is the basis, then the fold over every glued claim. -/
theorem terminalWeightRust_eq_take (basis : List E → Option E) (laneFolds : ℕ) (glued : List GluedClaimRust)
    (point : List E) :
    terminalWeightRust basis laneFolds glued point =
      (basis (point.drop laneFolds ++ point.take laneFolds)).bind fun w =>
        (glued.take glued.length).foldlM (terminalFold point) w := by
  rw [List.take_length]; rfl

end Rv64mc.Proof.Whir.VerifyWhirW
