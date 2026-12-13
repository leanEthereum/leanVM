/-
  Guest.Batch.Sound

  The batching's soundness: an accepted batching whose deferred claim holds makes every child's
  claims true, unless one of its challenges is bad.
-/

module

public import Guest.Batch.Run
import Iop.Verifier.Tables
import Mathlib.Tactic.LinearCombination

/-!
# The batching is sound, challenge by challenge

`Node.batch` absorbs the children's claims, checks a proof of work, squeezes one challenge `λ`, whose powers are the
lambdas (`λ^(2i)`, `λ^(2i+1)` for child `i`), and runs one sumcheck on the bytecode, deferring one
claim. `batch_sound`: if the batching accepts and its deferred claim holds, then every child's
claims hold (its proof's and its statement's, `BytecodeClaim.Holds`), or a challenge is bad (`BatchBad`):

* **the challenge `λ`**: the children's claims leave nonzero gaps (claimed less true values), and
  the lambdas' combination of them vanishes: `λ` is a root of the nonzero polynomial whose
  coefficients are the gaps, of degree below `2n` (`Guest.Batch.RomSpec` counts them);
* **a sumcheck round**: a round's challenge is a root of its gap, a nonzero polynomial of degree
  at most two that the round's claim, message and earlier challenges fix (`BadRound`,
  `round_bad`).

Every bad value is fixed before the challenge is squeezed from the sponge, which absorbed what
fixes it. `λ` and the rounds' challenges are Keccak-f[1600] outputs computed by the guest: that a
bad one is improbable is the in-guest hash heuristic, not a theorem here; `Guest.Batch.Rom`
bounds it with Keccak-256 and Keccak-f[1600] random oracles.
-/

/-!
## The batching sumcheck, round by round

`batchRounds` runs a sumcheck's rounds on the duplex sponge (`rsRun`, `rsSt`): round `j`
absorbs `g(1)` and `g(∞)`, squeezes the challenge `r_j`, and folds the claim to `g(r_j)`, the
round polynomial (`roundPoly`) with `g(0) = claim + g(1)`, so `g(0) + g(1)` is the claim.

`rounds_sound`: if the first claim is not the cube sum of `f`, and the final claim is `f` at the
challenges, then some round `j` is bad (`BadRound`): the round's polynomial is not the cube sum of
`f` along the round's coordinate after the earlier challenges, and `r_j` is a root of their
difference. That difference is fixed before `r_j` is squeezed (it depends on the claim before the
round, the round's message and the earlier challenges), and for `f` quadratic along each
coordinate it is a nonzero quadratic, with at most two roots (`round_bad`, `RomSpec.lean`).
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters Common.Parameters LeanVM.Protocol Iop LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Common.Transcript

@[expose] public section

/-- The rounds' challenges from `claim` at the sponge `sp`. -/
def roundChallenges (rounds : List (E × E)) (claim : E) (sp : Sponge) : List E :=
  (rsRun rounds claim sp).1.1

/-- The gap of round `j` at `x`: the round's polynomial less the cube sum of `f` along the
round's coordinate after the earlier challenges. -/
def roundGap (n : ℕ) (f : List E → E) (rounds : List (E × E)) (claim : E) (sp : Sponge) (j : ℕ)
    (x : E) : E :=
  sumcheckRoundPolynomial (rsSt rounds claim sp j).1 (rounds.getD j (0, 0)) x -
    cubeSum n f ((roundChallenges rounds claim sp).take j ++ [x])

/-- **Round `j` is bad** for `f`: its gap is not zero, and the round's challenge is a root of it. -/
def BadRound (n : ℕ) (f : List E → E) (rounds : List (E × E)) (claim : E) (sp : Sponge) (j : ℕ) :
    Prop :=
  (∃ x, roundGap n f rounds claim sp j x ≠ 0) ∧
    roundGap n f rounds claim sp j ((roundChallenges rounds claim sp).getD j 0) = 0

/-- **The sumcheck's soundness, round by round**: a first claim that is not the cube sum, and a
final claim that is `f` at the challenges, leave a bad round. -/
theorem rounds_sound {n : ℕ} {f : List E → E} {rounds : List (E × E)} {claim : E} {sp : Sponge}
    (hn : rounds.length = n)
    (hfinal : (rsRun rounds claim sp).1.2 = f (roundChallenges rounds claim sp))
    (hclaim : claim ≠ cubeSum n f []) :
    ∃ j < n, BadRound n f rounds claim sp j := by
  set rs := roundChallenges rounds claim sp with hrs
  have hrsl : rs.length = n := by simp [hrs, roundChallenges, rsRun_eq, hn]
  have hrj : ∀ j < n, rs.getD j 0 = challengeOf (rsSt rounds claim sp (j + 1)).2.state := by
    intro j hj
    simp [hrs, roundChallenges, rsRun_eq, hn, hj]
  by_contra hno'
  have hno : ∀ j < n, ¬BadRound n f rounds claim sp j := fun j hj hb ↦ hno' ⟨j, hj, hb⟩
  have key : ∀ j ≤ n, (rsSt rounds claim sp j).1 ≠ cubeSum n f (rs.take j) := by
    intro j
    induction j with
    | zero => intro _; simpa [rsSt] using hclaim
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have hne : ∃ x, roundGap n f rounds claim sp j x ≠ 0 := by
        by_contra hz'
        have hz : ∀ x, roundGap n f rounds claim sp j x = 0 := fun x ↦ by
          by_contra hx
          exact hz' ⟨x, hx⟩
        apply ih hj'.le
        have h0 := hz 0
        have h1 := hz 1
        simp only [roundGap, sumcheckRoundPolynomial, sub_eq_zero] at h0 h1
        rw [cubeSum_split (by simp; omega), ← h0, ← h1]
        linear_combination (-((rsSt rounds claim sp j).1 + (rounds.getD j (0, 0)).2 +
          2 * (rounds.getD j (0, 0)).1)) * Iop.two_eq_zero_E
      have hg : roundGap n f rounds claim sp j (rs.getD j 0) ≠ 0 := fun h ↦ hno j hj' ⟨hne, h⟩
      rw [roundGap, sub_ne_zero, hrj j hj'] at hg
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        ← List.getD_eq_getElem (d := 0)]
      rw [hrj j hj']
      exact hg
  apply key n le_rfl
  rw [List.take_of_length_le hrsl.le, cubeSum_full hrsl, ← hfinal, rsRun_eq, hn]

end
end LeanVM.Guest.Batch

namespace LeanVM.Guest.Batch

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Protocol Iop LeanVM.Protocol.Compile
  Common.Parameters Common.Transcript
open LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## The transcript -/

/-- The lambdas, a pair per child: the powers of the one challenge. -/
def lambdasB (cs : List ChildClaims) (h : BatchingHints) : List (E × E) := (sqL cs.length (powB cs h).2).1

/-- The batched claim. -/
def claimB (cs : List ChildClaims) (h : BatchingHints) : E := batchedClaim cs (lambdasB cs h)

/-- The sponge at the sumcheck. -/
def spB (cs : List ChildClaims) (h : BatchingHints) : Sponge := (sqL cs.length (powB cs h).2).2

/-- **`Node.batch` in the transcript's names**: the deferred claim at the sumcheck's
challenges, if the proof of work and the final check pass. -/
theorem batch_eq' (cs : List ChildClaims) (h : BatchingHints) :
    batchCore cs h =
      if powOk batchLambdaGrindBits (powB cs h).1 then
        if (rsRun h.sumcheckMessages (claimB cs h) (spB cs h)).1.2 = h.finalBytecodeValue *
              batchedBytecodeWeight cs (lambdasB cs h)
                (rsRun h.sumcheckMessages (claimB cs h) (spB cs h)).1.1 then
          some ⟨(rsRun h.sumcheckMessages (claimB cs h) (spB cs h)).1.1, h.finalBytecodeValue⟩
        else none
      else none :=
  batch_eq cs h

/-! ## The bad challenges -/

/-- The gaps the children's claims on the bytecode leave, claimed less true, in the order of
their lambdas. -/
def gapsB (bytecode : List K) (cs : List ChildClaims) : List E :=
  cs.flatMap fun c ↦
    [c.freshClaim.bytecodeValue - multilinearEval (bytecode.map ofK) c.freshClaim.bytecodePoint,
      c.carriedClaim.bytecodeValue - multilinearEval (bytecode.map ofK) c.carriedClaim.bytecodePoint]

/-- **The lambdas are bad** for the gaps: some gap is nonzero, and the lambdas' combination of
the gaps vanishes. -/
def LambdaBad (gaps lambdas : List E) : Prop :=
  (∃ g ∈ gaps, g ≠ 0) ∧ dot lambdas gaps = 0

/-- The flattened pairs of lambdas. -/
abbrev flat2 (l : List (E × E)) : List E := l.flatMap fun p ↦ [p.1, p.2]

/-- **A challenge of the batching is bad**: its lambdas, or a round of its sumcheck. -/
def BatchBad (bytecode : List K) (cs : List ChildClaims) (h : BatchingHints) : Prop :=
  LambdaBad (gapsB bytecode cs) (flat2 (lambdasB cs h)) ∨
    ∃ j < h.sumcheckMessages.length, BadRound h.sumcheckMessages.length
      (bytecodePoly bytecode cs (lambdasB cs h)) h.sumcheckMessages (claimB cs h) (spB cs h) j

/-! ## Soundness -/

/-- Claimed less true values, combined by pairs of lambdas, is the lambdas' combination of the
gaps. -/
theorem sub_pairs {α : Type} (cs : List α) (l : List (E × E)) (hl : l.length = cs.length)
    (a b a' b' : α → E) :
    sumE (List.zipWith (fun c l ↦ l.1 * a c + l.2 * b c) cs l) -
        sumE (List.zipWith (fun c l ↦ l.1 * a' c + l.2 * b' c) cs l) =
      dot (flat2 l) (cs.flatMap fun c ↦ [a c - a' c, b c - b' c]) := by
  induction cs generalizing l with
  | nil => simp
  | cons c cs ih =>
    obtain _ | ⟨x, l⟩ := l
    · simp at hl
    · simp only [List.zipWith_cons_cons, Iop.sumE_eq, List.sum_cons,
        List.flatMap_cons, List.cons_append, List.nil_append, Iop.dot_cons] at ih ⊢
      rw [← ih l (by simpa using hl)]
      ring

/-- Either every gap is zero, or the lambdas are bad, or the claimed combination is not the true
one. -/
theorem gaps_cases {gaps lambdas : List E} {claimed true_ : E}
    (h : claimed - true_ = dot lambdas gaps) :
    (∀ g ∈ gaps, g = 0) ∨ LambdaBad gaps lambdas ∨ claimed ≠ true_ := by
  by_cases hz : ∀ g ∈ gaps, g = 0
  · exact Or.inl hz
  · by_cases hd : dot lambdas gaps = 0
    · push Not at hz
      exact Or.inr (Or.inl ⟨hz, hd⟩)
    · exact Or.inr (Or.inr fun he ↦ hd (by rw [← h, he, sub_self]))

/-- The lambdas' combination of the claimed values, less that of the true ones, is their
combination of the gaps. -/
theorem claimB_sub (bytecode : List K) (cs : List ChildClaims) (l : List (E × E))
    (hl : l.length = cs.length) :
    batchedClaim cs l - bytecodeTrue bytecode cs l = dot (flat2 l) (gapsB bytecode cs) :=
  sub_pairs cs l hl (fun c ↦ c.freshClaim.bytecodeValue) (fun c ↦ c.carriedClaim.bytecodeValue)
    (fun c ↦ multilinearEval (bytecode.map ofK) c.freshClaim.bytecodePoint)
    (fun c ↦ multilinearEval (bytecode.map ofK) c.carriedClaim.bytecodePoint)

/-- Zero gaps are true claims, for points of the bytecode's shape. -/
theorem holds_of_gaps {bytecode : List K} {cs : List ChildClaims}
    (hz : ∀ g ∈ gapsB bytecode cs, g = 0) (hpow : 2 ^ Nat.log2 bytecode.length = bytecode.length)
    (hs : ∀ c ∈ cs, ChildHasBytecodeShape bytecode c) :
    ∀ c ∈ cs, c.freshClaim.Holds bytecode ∧ c.carriedClaim.Holds bytecode := by
  intro c hc'
  have g := fun g hg ↦ hz g (List.mem_flatMap.mpr ⟨c, hc', hg⟩)
  have e1 := sub_eq_zero.mp (g _ (List.mem_cons_self ..))
  have e2 := sub_eq_zero.mp (g _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine ⟨⟨?_, e1.symm⟩, ?_, e2.symm⟩
  · rw [(hs c hc').1, hpow]
  · rw [(hs c hc').2, hpow]

/-- **The batching is sound, challenge by challenge**: an accepted batching whose deferred claim
holds, of children whose claims have the bytecode's shape, makes every child's claims true, or
one of its challenges is bad. -/
theorem batch_sound {bytecode : List K} {cs : List ChildClaims} {h : BatchingHints}
    {d : BytecodeClaim} (hb : batchCore cs h = some d) (hd : d.Holds bytecode)
    (hs : ∀ c ∈ cs, ChildHasBytecodeShape bytecode c) :
    (∀ c ∈ cs, c.freshClaim.Holds bytecode ∧ c.carriedClaim.Holds bytecode) ∨ BatchBad bytecode cs h := by
  rw [batch_eq'] at hb
  split_ifs at hb with hpow hfin
  injection hb with hd'
  subst hd'
  obtain ⟨hpow, hval⟩ := hd
  rw [length_rsRun] at hpow
  set n := h.sumcheckMessages.length
  have hlog' : Nat.log2 bytecode.length = n := by rw [← hpow, Nat.log2_two_pow]
  have hpB : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n :=
    fun c hc' ↦ ⟨(hs c hc').1.trans hlog', (hs c hc').2.trans hlog'⟩
  rcases gaps_cases (claimB_sub bytecode cs (lambdasB cs h) (length_sqL _ _)) with hz | hbad | hne
  · exact Or.inl (holds_of_gaps hz (by rw [hlog', hpow]) hs)
  · exact Or.inr (Or.inl hbad)
  · refine Or.inr (Or.inr (rounds_sound rfl ?_ ?_))
    · rw [roundChallenges, hfin, bytecodePoly, hval]
    · rw [bytecode_cubeSum hpow.symm hpB]; exact hne

end
end LeanVM.Guest.Batch
