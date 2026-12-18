module

public import LeanVM.Pcs.Complete.WithHash
public import LeanVM.Pcs.Ladder
public import LeanVM.Protocol.Rpm.Cost
public import LeanVM.Protocol.Rpm.Duplex

/-!
# The cost of the leanPCS verifier's program

A cost calculus on `PcsProgram`, the one of the stock verifier language
(`VerifierProgram.Costs`, in quarters of a query) with the leaf widths and the completions of the
openings. `verifyWhir` costs at most `pcsBound` quarters on every valid shape.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv

namespace PcsProgram

variable {α β : Type}

/-- **The cost of a program**, in quarters of a query, as `VerifierProgram.Costs`: every commitment
has height at most `height`, a leaf width and a row of at most `192` words, every completion adds
at most three words, every run costs at most `n`, and every value satisfies `Q`. -/
def Costs (height : ℕ) : PcsProgram α → ℕ → (α → Prop) → Prop
  | .ret a, _, Q => Q a
  | .fail, _, _ => True
  | .read k, n, Q => 1 ≤ n ∧ ∀ x, Costs height (k x) (n - 1) Q
  | .sample k, n, Q => 4 ≤ n ∧ ∀ c, Costs height (k c) (n - 4) Q
  | .grind _ k, n, Q => 5 ≤ n ∧ Costs height k (n - 5) Q
  | .commit h w r k, n, Q => h ≤ height ∧ w ≤ 192 ∧ r ≤ 192 ∧ 2 ≤ n ∧ Costs height k (n - 2) Q
  | .query _ ps c k, n, Q => VerifierProgram.openCost height ps.length ≤ n ∧
      (∀ x l, (c x l).length ≤ l.length + 3) ∧
      ∀ rows, Costs height (k rows) (n - VerifierProgram.openCost height ps.length) Q

variable {height : ℕ}

theorem Costs.mono {p : PcsProgram α} {n m : ℕ} {Q R : α → Prop} (h : Costs height p n Q)
    (hnm : n ≤ m) (hQR : ∀ a, Q a → R a) : Costs height p m R := by
  induction p generalizing n m with
  | ret a => exact hQR a h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht w r k ih =>
    exact ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, ih h.2.2.2.2 (by omega)⟩
  | query i ps c k ih =>
    exact ⟨by have := h.1; omega, h.2.1, fun r ↦ ih r (h.2.2 r) (by omega)⟩

/-- **Sequencing**: the costs add, the continuation charged only at the values the first part
returns. -/
theorem Costs.bind {p : PcsProgram α} {f : α → PcsProgram β} {n m : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : Costs height p n Q) (hf : ∀ a, Q a → Costs height (f a) m R) :
    Costs height (p.bind f) (n + m) R := by
  induction p generalizing n with
  | ret a => exact (hf a hp).mono (by omega) fun _ h ↦ h
  | fail => trivial
  | read k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | sample k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 4 + m = n + m - 4 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - 5 + m = n + m - 5 by have := hp.1; omega] at this
  | commit ht w r k ih =>
    refine ⟨hp.1, hp.2.1, hp.2.2.1, by have := hp.2.2.2.1; omega, ?_⟩
    have := ih hp.2.2.2.2
    rwa [show n - 2 + m = n + m - 2 by have := hp.2.2.2.1; omega] at this
  | query i ps c k ih =>
    refine ⟨by have := hp.1; omega, hp.2.1, fun r ↦ ?_⟩
    have := ih r (hp.2.2 r)
    rwa [show n - VerifierProgram.openCost height ps.length + m =
      n + m - VerifierProgram.openCost height ps.length by have := hp.1; omega] at this

/-- Sequencing against a fixed budget. -/
theorem Costs.seq {p : PcsProgram α} {f : α → PcsProgram β} {a n : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : Costs height p a Q) (hf : ∀ x, Q x → Costs height (f x) (n - a) R)
    (ha : a ≤ n) : Costs height (p >>= f) n R :=
  (Costs.bind hp hf).mono (by omega) fun _ h ↦ h

theorem Costs.pure0 (a : α) : Costs height (pure a : PcsProgram α) 0 fun _ ↦ True := trivial

/-- A stock program of the same cost, every commitment of at most `192` words, is a program of this
calculus. -/
theorem Costs.lift {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}
    (h : VerifierProgram.Costs height p n Q) (hw : WidthsLE 192 p) :
    Costs height (PcsProgram.lift p) n Q := by
  induction p generalizing n with
  | ret a => exact h
  | fail => trivial
  | read k ih => exact ⟨h.1, fun x ↦ ih x (h.2 x) (hw x)⟩
  | sample k ih => exact ⟨h.1, fun x ↦ ih x (h.2 x) (hw x)⟩
  | grind b k ih => exact ⟨h.1, ih h.2 hw⟩
  | commit ht w r k ih =>
    exact ⟨h.1, hw.1, by have := h.2.1; omega, h.2.2.1, ih h.2.2.2 hw.2⟩
  | query i ps k ih => exact ⟨h.1, fun _ _ ↦ Nat.le_add_right _ _, fun rows ↦ ih rows (h.2 rows) (hw rows)⟩

end PcsProgram

/-! ## The steps of a level -/

section Steps

variable {α : Type} {height : ℕ}

open LeanVM.Protocol.Compile.VerifierProgram (openCost)

/-- The stock programs the verifier's steps use have no commitment. -/
theorem widthsLE_readScalar : WidthsLE 192 VerifierProgram.readScalar := fun _ ↦ trivial

theorem widthsLE_sampleChallenge : WidthsLE 192 VerifierProgram.sampleChallenge := fun _ ↦ trivial

theorem widthsLE_readScalars : ∀ n, WidthsLE 192 (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => WidthsLE.seq widthsLE_readScalar fun _ ↦
      WidthsLE.seq (widthsLE_readScalars n) fun _ ↦ trivial

theorem widthsLE_sampleChallenges : ∀ n, WidthsLE 192 (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => WidthsLE.seq widthsLE_sampleChallenge fun _ ↦
      WidthsLE.seq (widthsLE_sampleChallenges n) fun _ ↦ trivial

theorem widthsLE_sumcheckRoundPoly (count : ℕ) (claim : E) (eq : Option E) :
    WidthsLE 192 (sumcheckRoundPoly count claim eq) := by
  cases eq with
  | none =>
    exact WidthsLE.seq widthsLE_readScalar fun _ ↦
      WidthsLE.seq (widthsLE_readScalars _) fun _ ↦ trivial
  | some r => exact WidthsLE.seq (widthsLE_readScalars _) fun _ ↦ trivial

theorem widthsLE_sumcheck (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    WidthsLE 192 (sumcheck claim count eqs)
  | _, [] => trivial
  | claim, e :: es =>
    WidthsLE.seq (widthsLE_sumcheckRoundPoly count claim e) fun _ ↦
      WidthsLE.seq widthsLE_sampleChallenge fun _ ↦
        WidthsLE.seq (widthsLE_sumcheck count _ es) fun _ ↦ trivial

theorem widthsLE_sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ),
    WidthsLE 192 (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact WidthsLE.seq widthsLE_sampleChallenge fun _ ↦
        WidthsLE.seq (widthsLE_sampleQueriesAux depth fuel _) fun _ ↦ trivial

theorem widthsLE_grindProofOfWork (bits : ℕ) : WidthsLE 192 (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact trivial

theorem widthsLE_require (c : Prop) [Decidable c] : WidthsLE 192 (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> exact trivial

theorem widthsLE_queryOpenings (i : ℕ) (ps : List ℕ) :
    WidthsLE 192 (VerifierProgram.queryOpenings i ps) := fun _ ↦ trivial

theorem costs_liftP {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}
    (h : VerifierProgram.Costs height p n Q) (hw : WidthsLE 192 p) :
    PcsProgram.Costs height (liftM p : PcsProgram α) n Q := PcsProgram.Costs.lift h hw

/-- One level's rounds cost `5 + 6 ℓ_i`. -/
theorem costs_sumcheckRounds (level : Level) (stateOf : E → WhirState) :
    PcsProgram.Costs height (sumcheckRounds level stateOf) (5 + 6 * level.fold) fun _ ↦ True := by
  unfold sumcheckRounds
  refine PcsProgram.Costs.seq (a := 1) (costs_liftP VerifierProgram.Costs.readE
    widthsLE_readScalar) (fun maskSum _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4) (costs_liftP VerifierProgram.Costs.sampleE
    widthsLE_sampleChallenge) (fun eps _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 6 * level.fold) (costs_liftP
    ((costs_sumcheck 3 _ (List.replicate level.fold none)).mono (by simp [roundCost]; omega) fun _ h ↦ trivial)
    (widthsLE_sumcheck _ _ _)) (fun r _ ↦ ?_) (by omega)
  obtain ⟨alphas, claim⟩ := r
  exact trivial

/-- The cost of the code switch out of `level`: the commitment, the out-of-domain point, the pad's
weights `β`, the value, the grind, the query positions, `λ` and the openings. -/
def switchCost (height : ℕ) (level : Level) : ℕ :=
  2 + 4 * level.logLaneLen + 4 * level.padLen + 1 + 5 + 4 * queryRounds level.logDomain level.queries +
    4 + openCost height level.queries

/-- The cost of the base case at the last `level`. -/
def baseCost (height : ℕ) (level : Level) : ℕ :=
  1 + 4 + level.laneLen + 5 + 4 * queryRounds level.logDomain level.queries + 6 * level.mainVars +
    openCost height level.queries

/-- The cost of `whirLevels` on `levels`. -/
def pcsCost (height : ℕ) : List Level → ℕ
  | [] => 0
  | [l] => (5 + 6 * l.fold) + baseCost height l
  | l :: n :: r => (5 + 6 * l.fold) + switchCost height l + pcsCost height (n :: r)

/-- What the cost of `whirLevels` asks of the levels: a query depth of `1` to `64` bits and the
next commitment of at most `height` and a lane of at most `64`. -/
def PcsOK (height : ℕ) : List Level → Prop
  | [] => True
  | [l] => 1 ≤ l.logDomain ∧ l.logDomain ≤ 64
  | l :: n :: r =>
    1 ≤ l.logDomain ∧ l.logDomain ≤ 64 ∧ n.logDomain ≤ height ∧ n.fold ≤ 6 ∧ PcsOK height (n :: r)

theorem costs_codeSwitch (index : ℕ) (level next : Level) (eqs : List E) (s : WhirState)
    (hd : next.logDomain ≤ height) (hf : next.fold ≤ 6) (h1 : 1 ≤ level.logDomain)
    (h64 : level.logDomain ≤ 64) :
    PcsProgram.Costs height (codeSwitch index level next eqs s) (switchCost height level)
      fun _ ↦ True := by
  have hw : 3 * 2 ^ next.fold ≤ 192 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hf
    omega
  unfold codeSwitch switchCost
  refine PcsProgram.Costs.seq (a := 2) (show PcsProgram.Costs height
    (liftM (VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold) (3 * 2 ^ next.fold))
      : PcsProgram Unit) 2 fun _ ↦ True from ⟨hd, hw, hw, le_rfl, trivial⟩) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4 * level.logLaneLen)
    (costs_liftP (VerifierProgram.Costs.sampleN _) (widthsLE_sampleChallenges _))
    (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4 * level.padLen)
    (costs_liftP (VerifierProgram.Costs.sampleN _) (widthsLE_sampleChallenges _))
    (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 1) (costs_liftP VerifierProgram.Costs.readE
    widthsLE_readScalar) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 5) (costs_liftP (VerifierProgram.Costs.grindP _)
    (widthsLE_grindProofOfWork _)) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4 * queryRounds level.logDomain level.queries)
    (costs_liftP (costs_sampleQueries _ _ ⟨h1, h64⟩)
      (widthsLE_sampleQueriesAux _ _ _)) (fun queries hq ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4) (costs_liftP VerifierProgram.Costs.sampleE
    widthsLE_sampleChallenge) (fun _ _ ↦ ?_) (by omega)
  have hqm := openCost_mono (height := height) hq
  refine PcsProgram.Costs.seq (a := openCost height queries.length)
    (costs_liftP (VerifierProgram.Costs.queryP index queries) (widthsLE_queryOpenings _ _))
    (fun _ _ ↦ (PcsProgram.Costs.pure0 _).mono (Nat.zero_le _) fun _ _ ↦ trivial) (by omega)

theorem costs_baseCase (index : ℕ) (level : Level) (eqs : List E) (s : WhirState)
    (h1 : 1 ≤ level.logDomain) (h64 : level.logDomain ≤ 64) :
    PcsProgram.Costs height (baseCase index level eqs s) (baseCost height level) fun _ ↦ True := by
  unfold baseCase baseCost
  refine PcsProgram.Costs.seq (a := 1) (costs_liftP VerifierProgram.Costs.readE
    widthsLE_readScalar) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4) (costs_liftP VerifierProgram.Costs.sampleE
    widthsLE_sampleChallenge) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := level.laneLen)
    (costs_liftP ((VerifierProgram.Costs.readN _).mono le_rfl fun _ _ ↦ trivial)
      (widthsLE_readScalars _)) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 5) (costs_liftP (VerifierProgram.Costs.grindP _)
    (widthsLE_grindProofOfWork _)) (fun _ _ ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 4 * queryRounds level.logDomain level.queries)
    (costs_liftP (costs_sampleQueries _ _ ⟨h1, h64⟩)
      (widthsLE_sampleQueriesAux _ _ _)) (fun queries hq ↦ ?_) (by omega)
  refine PcsProgram.Costs.seq (a := 6 * level.mainVars)
    (costs_liftP ((costs_sumcheck 3 _ (List.replicate level.mainVars none)).mono
      (by simp [roundCost]; omega) fun _ _ ↦ trivial) (widthsLE_sumcheck _ _ _))
    (fun r _ ↦ ?_) (by omega)
  obtain ⟨tail, claim⟩ := r
  refine PcsProgram.Costs.seq (a := 0) (costs_liftP (VerifierProgram.Costs.require _ (n := 0))
    (widthsLE_require _)) (fun _ _ ↦ ?_) (by omega)
  have hqm := openCost_mono (height := height) hq
  exact ⟨by omega, fun _ _ ↦ by simp, fun _ ↦ trivial⟩

theorem costs_whirLevels (index : ℕ) (stateOf : E → WhirState) :
    ∀ (levels : List Level), PcsOK height levels →
      PcsProgram.Costs height (whirLevels index levels stateOf) (pcsCost height levels)
        fun _ ↦ True := by
  intro levels
  induction levels generalizing index stateOf with
  | nil => intro _; exact trivial
  | cons level rest ih =>
    intro hok
    rcases rest with _ | ⟨next, rest'⟩
    · obtain ⟨h1, h64⟩ := hok
      simp only [whirLevels, pcsCost]
      refine PcsProgram.Costs.seq (a := 5 + 6 * level.fold) (costs_sumcheckRounds level stateOf)
        (fun r _ ↦ ?_) (by omega)
      obtain ⟨eqs, s⟩ := r
      refine PcsProgram.Costs.seq (a := baseCost height level) (costs_baseCase index level eqs s h1 h64)
        (fun _ _ ↦ ?_) (by omega)
      exact trivial
    · obtain ⟨h1, h64, hd, hf, hok'⟩ := hok
      simp only [whirLevels, pcsCost]
      refine PcsProgram.Costs.seq (a := 5 + 6 * level.fold) (costs_sumcheckRounds level stateOf)
        (fun r _ ↦ ?_) (by omega)
      obtain ⟨eqs, s⟩ := r
      refine PcsProgram.Costs.seq (a := switchCost height level)
        (costs_codeSwitch index level next eqs s hd hf h1 h64) (fun r _ ↦ ?_) (by omega)
      obtain ⟨s', betas⟩ := r
      refine PcsProgram.Costs.seq (a := pcsCost height (next :: rest')) (ih (index + 1) _ hok')
        (fun _ _ ↦ ?_) (by omega)
      exact trivial

instance instPcsOK (height : ℕ) : ∀ levels : List Level, Decidable (PcsOK height levels)
  | [] => isTrue trivial
  | [l] => by unfold PcsOK; infer_instance
  | l :: n :: r => by
    unfold PcsOK
    haveI := instPcsOK height (n :: r)
    infer_instance

end Steps

/-! ## The levels of a valid shape -/

/-- Whether the ladder of `(n, logInvRate)` has levels that `PcsOK 31` and a `pcsCost 31` of at most
`2^18`. -/
def checkCost (n logInvRate : ℕ) : Bool :=
  match ladder n logInvRate with
  | some levels => decide (PcsOK 31 levels ∧ pcsCost 31 levels ≤ 2 ^ 18)
  | none => false

theorem checkCost_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkCost n)) = true := by
  decide +kernel

/-- **The cost of `verifyWhir` on a valid shape**: the levels are admitted by `PcsOK 31` and cost at
most `2^18` quarters. -/
theorem pcsCost_le {shape : Shape} (hs : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) :
    PcsOK 31 levels ∧ pcsCost 31 levels ≤ 2 ^ 18 := by
  obtain ⟨n, r⟩ := shape
  obtain ⟨h1, h2, h3, h4⟩ := hs
  dsimp only at h1 h2 h3 h4 hl
  unfold minVariables at h1
  unfold maxVariables at h2
  have hc := List.all_eq_true.1 checkCost_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
  unfold checkCost at hc
  rw [hl] at hc
  exact of_decide_eq_true hc

end LeanPcs.Complete

end
