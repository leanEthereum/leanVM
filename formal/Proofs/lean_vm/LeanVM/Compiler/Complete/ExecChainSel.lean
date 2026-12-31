/-
  LeanVM.Compiler.Complete.ExecChainSel

  The selectors of a chain's (and a fused dispatch's) jump-table reads: a selector on the path is a
  value the path reads, so its cell holds its word `g^j`, `j` the arm the walk picks, and the read
  slot is in the table when the table's arms fit in it; the check's ties of a chain's exits.
-/

module

public import LeanVM.Compiler.Complete.ExecBlock

/-!
# The selectors of the jump-table reads

`Ok.selIn`: a selector the path reads, held in cell `x`, on which `walkArms` picks an arm of a
table at `first` whose slots are written, gives `SelIn x first`. `chainTied_cons`, `exitTied_sel`,
`exitLast_sel`: what the check's ties of a chain's stages give of each arm's exit (`SelExit`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## The path's selectors -/

/-- Each stage's table: its first slot, its arms. -/
theorem tablesStages_get : ∀ (fs : List ℕ) (sts : List (List (List PStmt))) (i : ℕ) (hi : i < sts.length),
    (fs.getD i 0, List.replicate sts[i].length none) ∈ tablesStages fs sts
  | fs, _ :: _, 0, _ => by cases fs <;> simp [tablesStages]
  | fs, _ :: sts, i + 1, hi => by
      have := tablesStages_get fs.tail sts i (by simp at hi; omega)
      simp only [tablesStages, List.getElem_cons_succ, List.mem_cons, List.mem_append]
      right; right
      cases fs <;> simpa using this

/-- The arm `walkArms` picks: the first `j` from `j0` with `σ xv = g^j`, among the arms. -/
theorem walkArms_sel {σ : Val} {xv : V} : ∀ (arms : List (List Stmt)) (j0 : ℕ), NS (walkArms σ xv j0 arms) →
    ∃ j, j0 ≤ j ∧ j < j0 + arms.length ∧ σ xv = ofK (addressOfIndex j)
  | [], _, h => by simp [walkArms, NS] at h
  | a :: as, j0, h => by
      by_cases hx : σ xv = ofK (addressOfIndex j0)
      · exact ⟨j0, le_rfl, by simp, hx⟩
      · have h' : NS (walkArms σ xv (j0 + 1) as) := by simpa [walkArms, hx] using h
        obtain ⟨j, h1, h2, h3⟩ := walkArms_sel as (j0 + 1) h'
        exact ⟨j, by omega, by simp; omega, h3⟩

/-- The stages' arm counts are the `match`es'. -/
theorem chkStages_len {cx : MCx} {pas : List (List PStmt)} {sts : List (List (List PStmt))} {pos : ℕ}
    {cms : List Stmt} {st st' : MSt} {cs' : List Stmt} (h : chkStages cx (pas :: sts) pos cms st = some (st', cs')) :
    ∃ xv arms rest, cms = .match_ xv arms :: rest ∧ pas.length = arms.length := by
  match cms, h with
  | .match_ xv arms :: rest, h =>
    simp only [chkStages] at h
    split at h
    · cases h
    · next hl => exact ⟨xv, arms, rest, rfl, by simpa using hl⟩
  | [], h => simp [chkStages] at h
  | .atom _ :: _, h => simp [chkStages] at h
  | .ite .. :: _, h => simp [chkStages] at h
  | .call .. :: _, h => simp [chkStages] at h
  | .callIf .. :: _, h => simp [chkStages] at h
  | .dispatch .. :: _, h => simp [chkStages] at h
  | .ret _ :: _, h => simp [chkStages] at h

/-! ## The ties of a chain's exits -/

/-- What the ties give of a stage and the stages after it. -/
theorem chainTied_cons {cx : MCx} {fs : List ℕ} {pas : List (List PStmt)} {sts : List (List (List PStmt))}
    {m : Stmt} {cms0 : List Stmt} (h : chainTied cx fs (pas :: sts) (m :: cms0) = true) :
    (sts = [] → pas.all exitLast = true) ∧
      (sts ≠ [] → ∃ f1 fs' xv1 arms1 rest1, fs.tail = f1 :: fs' ∧ cms0 = .match_ xv1 arms1 :: rest1 ∧
        pas.all (exitTied cx xv1 f1) = true ∧ chainTied cx (f1 :: fs') sts cms0 = true) := by
  rcases fs with _ | ⟨f0, _ | ⟨f1, fs'⟩⟩
  · simp [chainTied] at h
  · cases sts with
    | nil => exact ⟨fun _ => by simpa [chainTied] using h, fun h' => absurd rfl h'⟩
    | cons _ _ => simp [chainTied] at h
  · cases sts with
    | nil => simp [chainTied] at h
    | cons s1 sts' =>
      refine ⟨fun h' => (List.cons_ne_nil _ _ h').elim, fun _ => ?_⟩
      cases cms0 with
      | nil => simp [chainTied] at h
      | cons c rest =>
        cases c with
        | match_ xv1 arms1 =>
          simp only [chainTied, Bool.and_eq_true] at h
          exact ⟨f1, fs', xv1, arms1, rest, rfl, rfl, h.1, h.2⟩
        | _ => simp [chainTied] at h

/-- No chain has no stage. -/
theorem chainTied_ne {cx : MCx} {fs : List ℕ} {cms : List Stmt} (h : chainTied cx fs [] cms = true) : False := by
  rcases fs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [chainTied] at h

namespace IW

variable {X : IW}

/-- **A selector the path reads** held in cell `x`, on which the walk picks an arm of a table at
`first` whose slots are written, is in the table. -/
theorem Ok.selIn (hX : X.Ok) {xv : V} {x first : ℕ} {arms : List (List Stmt)} (hr : xv ∈ X.reads)
    (hc : isCell X.cx xv x = true) (hns : NS (walkArms X.σ xv 0 arms))
    (hb : X.TabIn first arms.length) : X.SelIn x first := by
  obtain ⟨j, -, hj, hx⟩ := walkArms_sel arms 0 hns
  have hcell : cellP X.pf.locs xv = some x := by
    have : vcell X.cx.locs xv = some x := by simpa [isCell] using hc
    exact this
  obtain ⟨hb, ht⟩ := hb
  refine ⟨j, ?_, by omega, ht j (by omega)⟩
  rw [(hX.cell xv hr x hcell).2, hx]

/-- A block from statement `k` on, reversed. -/
theorem reverse_of_drop {pa ps' : List PStmt} {k : ℕ} {s : PStmt} (hk : pa.drop k = s :: ps') :
    pa.reverse = ps'.reverse ++ s :: (pa.take k).reverse := by
  have e : pa = pa.take k ++ s :: ps' := by rw [← hk, List.take_append_drop]
  conv_lhs => rw [e]
  simp

/-- An arm tied to the next stage's table: its exit reads it. -/
theorem exitTied_sel {cx : MCx} {xv : V} {f : ℕ} {pa : List PStmt} (h : exitTied cx xv f pa = true)
    (hs : ∀ x, isCell cx xv x = true → X.SelIn x f) : X.SelExit pa 2 := by
  intro hh x first dst ps' k hk hl
  obtain ⟨hj, a1, a2, a3, h2, x', d', rest, hr, hcx⟩ : ∃ hj a1 a2 a3 h2 x' d' rest,
      pa.reverse = .op hj (.jump a1 a2 a3) :: .op h2 (.slot x' f d') :: rest ∧ isCell cx xv x' = true := by
    unfold exitTied at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, rfl⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, by assumption, h1⟩
    · cases h
  have er := reverse_of_drop hk
  rw [hr] at er
  match ps', hl, er with
  | [], _, er => simp at er
  | [z], _, er =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq,
      PStmt.op.injEq, LOp.slot.injEq] at er
    obtain ⟨-, ⟨-, rfl, rfl, -⟩, -⟩ := er
    exact hs _ hcx
  | _ :: _ :: _, hl, _ => exact absurd hl (by simp)

/-- An arm of the last stage: no exit reads a table. -/
theorem exitLast_sel {pa : List PStmt} (h : exitLast pa = true) : X.SelExit pa 1 := by
  intro hh x first dst ps' k hk hl
  obtain rfl : ps' = [] := List.eq_nil_of_length_eq_zero (by omega)
  have er := reverse_of_drop hk
  unfold exitLast at h
  rw [er] at h
  simp at h

end IW

end
end LeanVM.Compiler.Complete
