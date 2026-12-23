/-
  LeanVM.Protocol.Keccak.Phase

  The Keccak phase of the verifier (`keccakPhaseClaims`) as a specification, over any reading of
  the claims: the batch of the table's claims (`keccakClaims`), then the Keccak reduction.
-/

module

public import LeanVM.Protocol.Keccak.Gkr
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.Verifier.KeccakPack
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import LeanVM.Guest.Value.FieldBits

/-!
# The Keccak phase

`keccakPhaseClaims` takes the `63` claims on the `KECCAK` table's virtual columns (`vcol j`: the
output words for `j < 36`, the input words from `36`) out of the claim list, checks there is one
per column, in order, at one point `τ`, batches them into a claim on the output's bits and one on
the input words (`keccakClaims`, by the powers of one challenge `rWord`), and hands the two to the
Keccak reduction (`gkrSpec`) at `τ`.

A candidate `q` is read through `Wire q c`, how a claim holds of it, and its `q_keccak` column
`qk q`: its output word `w` at row `x` is `keccakO qk q x w`, word `w` of twelve rounds from its
committed middle state, and its input word `v` is `inWord`. The reading must make a virtual claim
hold when its value is the extension the candidate gives it (`VirtualReading`).

The committed middle state is not tested by challenges of the phase: the table sumcheck drew `τ`
after the commitment, and carried the test "every output word of the middle state's mismatch has
a zero extension" along its rounds, so the phase starts from that test at `τ` (`midAgree`).

* **The batch** (`keccakClaimsSpec`): one polynomial identity test in `rWord`. A candidate's
  mismatches with the claims (`claimDelta`, the output words then the input words) are the
  coefficients of a polynomial of degree `62`, and its middle state's (`midT`, the output words)
  of one of degree `35`; unless every coefficient is zero, both vanish at `rWord` with probability
  `62/|E|` at most (`powSum_escape`), lead `L₀·62/|E|`. Bound to `rWord`, the tests are the
  reduction's precondition: the output's claim, the middle state's agreement and the input words'
  claim under the weights the verifier computes (`OutTrue`, `MidTrue`, `InTrue`).

**`keccakPhaseSpec`**: from doom of the claims and `midAgree` at a point of `P + 4` coordinates
holding the `63` virtual claims (`PhasePre`), to doom of the claims left and the slices ring
switching takes (`PhaseOut`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind RetOK.bind_true RetOK.readN)
open scoped ENNReal

@[expose] public section

/-! ## The returns of the Keccak reduction -/

/-- A sumcheck returns one challenge per round. -/
theorem retOK_sumcheck (count : ℕ) : ∀ (eqs : List (Option E)) (claim : E),
    RetOK (fun r : List E × E ↦ r.1.length = eqs.length) (Verifier.sumcheck claim count eqs)
  | [], _ => RetOK.ret rfl
  | _ :: eqs, _ => RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_sumcheck count eqs _).bind fun r hr ↦ RetOK.ret (by simp [hr])

/-- `sampleN n` returns `n` challenges. -/
theorem retOK_sampleN : ∀ n : ℕ, RetOK (fun xs : List E ↦ xs.length = n)
    (VerifierProgram.sampleChallenges n)
  | 0 => RetOK.ret rfl
  | n + 1 => RetOK.bind_true fun _ ↦ (retOK_sampleN n).bind fun xs hxs ↦
      RetOK.ret (by simp [hxs])

/-- The pack rounds return one challenge per coordinate of the point. -/
theorem retOK_keccakPackRounds : ∀ (rs : List E) (value : E),
    RetOK (fun r : E × List E ↦ r.2.length = rs.length) (keccakPackRounds rs value)
  | [], _ => RetOK.ret rfl
  | _ :: rs, _ => RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_keccakPackRounds rs _).bind fun r hr ↦ RetOK.ret (by simp [hr])

/-- A layer keeps the length of the claim's point. -/
theorem retOK_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    RetOK (fun c : KeccakClaim ↦ c.point.length = claim.point.length)
      (verifyKeccakLayer logSteps step claim) := by
  rw [verifyKeccakLayer_packed]
  unfold verifyKeccakLayerPacked
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ ?_
  refine (retOK_keccakPackRounds _ _).bind fun r hr ↦ ?_
  obtain ⟨value, point⟩ := r
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨localPoint, value'⟩ := r
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret hr

/-- The layers keep the length of the claim's point. -/
theorem retOK_keccakLayers (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    RetOK (fun c : KeccakClaim ↦ c.point.length = claim.point.length)
      (keccakLayers logSteps steps claim)
  | [], _ => RetOK.ret rfl
  | _ :: steps, _ => (retOK_verifyKeccakLayer _ _ _).bind fun c hc ↦
      (retOK_keccakLayers logSteps steps c).mono fun _ h ↦ h.trans hc

/-- A specification from a precondition that never holds. -/
def specOfFalse' {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (h : ∀ h, Pre h → False) :
    Spec p Pre Post εmax L T :=
  (Spec.dead (p := p) (Post := Post) (εmax := εmax) (L := L) (T := T)).mono (fun h' hp ↦ h h' hp)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The reading -/

/-- Global column of virtual column `j < 63` of the `KECCAK` table. -/
def vcol (j : ℕ) : ℕ := globalColumnBases.getD opKeccak 0 + keccakOut + j

theorem keccakVirtualColumns_eq : keccakVirtualColumns = (List.range 63).map vcol := by
  native_decide

theorem vcol_lt (j : ℕ) : vcol j = 116 + j := by
  unfold vcol
  rw [show globalColumnBases.getD opKeccak 0 + keccakOut = 116 by native_decide]

variable (h : ℕ)

/-- A candidate's output word `w` at row `x`: twelve rounds from its committed middle state. -/
def keccakO {β : Type} (qk : β → ℕ → K) (q : β) (x w : ℕ) : K :=
  outWord (roundsFrom 12 12 (inState h (qk q) 1 x)) w

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A reading of the virtual claims**: a virtual claim at a point of `h` coordinates holds of a
candidate when its value is what the candidate's table gives there: the extension of output word
`j`, or of input word `j - 36`. -/
structure VirtualReading (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) : Prop where
  out : ∀ q pt v (j : ℕ), pt.length = h → j < keccakOutputWords →
    stepMle h pt (fun x ↦ keccakO h qk q x j) = v → Wire q ⟨vcol j, pt, v⟩
  inw : ∀ q pt v' (v : ℕ), pt.length = h → v < keccakInputWords →
    stepMle h pt (fun x ↦ inWord h (qk q) x v) = v' → Wire q ⟨vcol (36 + v), pt, v'⟩

/-! ## The batch of the table's claims -/

theorem claims_consts : keccakOutputWords = 36 ∧ keccakInputWords = 27 := by native_decide

/-- The output words' weights: the first `keccakOutputWords` powers of `rWord`. -/
abbrev outWeights (rWord : E) : List E :=
  (powers rWord (keccakOutputWords + keccakInputWords)).take keccakOutputWords

/-- The input words' weights: the powers of `rWord` from `rWord^keccakOutputWords`. -/
abbrev inWeights (rWord : E) : List E :=
  (powers rWord (keccakOutputWords + keccakInputWords)).drop keccakOutputWords

theorem outWeights_getD (rWord : E) {w : ℕ} (hw : w < keccakOutputWords) :
    (outWeights rWord).getD w 0 = rWord ^ w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hw, ← List.getD_eq_getElem?_getD,
    powers_getD rWord (by omega)]

theorem inWeights_getD (rWord : E) {v : ℕ} (hv : v < keccakInputWords) :
    (inWeights rWord).getD v 0 = rWord ^ (keccakOutputWords + v) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    powers_getD rWord (by omega)]

/-- The output words' weighted sum at `rWord`. -/
theorem sum_outWeights (rWord : E) (f : ℕ → E) :
    ∑ w ∈ range keccakOutputWords, (outWeights rWord).getD w 0 * f w =
      ∑ w ∈ range keccakOutputWords, rWord ^ w * f w :=
  Finset.sum_congr rfl fun w hw ↦ by rw [outWeights_getD rWord (Finset.mem_range.1 hw)]

/-- The verifier's sum of the output words' claims. -/
theorem dot_outWeights (rWord : E) {out : List E} (hout : out.length = keccakOutputWords) :
    dot (outWeights rWord) out = ∑ w ∈ range keccakOutputWords, rWord ^ w * out.getD w 0 := by
  have hl : (outWeights rWord).length = keccakOutputWords := by simp [powers_length]
  rw [dot_eq _ _ (hl.trans hout.symm), hl]
  exact sum_outWeights rWord _

/-- The verifier's sum of the input words' claims. -/
theorem dot_inWeights (rWord : E) {input : List E} (hin : input.length = keccakInputWords) :
    dot (inWeights rWord) input =
      ∑ v ∈ range keccakInputWords, rWord ^ (keccakOutputWords + v) * input.getD v 0 := by
  have hl : (inWeights rWord).length = keccakInputWords := by simp [powers_length]
  rw [dot_eq _ _ (hl.trans hin.symm), hl]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [inWeights_getD rWord (Finset.mem_range.1 hv)]

/-- `keccakClaims` after its challenge `rWord`. -/
theorem keccakClaims_eq (out input : List E) :
    keccakClaims out input = VerifierProgram.sampleChallenge >>= fun rWord ↦
      pure ((keccakOutputWeights (outWeights rWord), dot (outWeights rWord) out),
        (inWeights rWord, dot (inWeights rWord) input)) := by
  unfold keccakClaims
  rfl

/-- `Σ_{u < n} δ u · c^u`: the polynomial with coefficients `δ 0, …, δ (n - 1)` at `c`. -/
def powSum (δ : ℕ → E) (n : ℕ) (c : E) : E := ∑ u ∈ range n, δ u * c ^ u

open Polynomial in
/-- **The polynomial identity test**: unless `δ` is zero below `n`, `Σ_{u < n} δ u · c^u` is zero
at a fraction `(n - 1)/|E|` of the points `c` at most. -/
theorem powSum_escape {δ : ℕ → E} {n d : ℕ} (hd : n ≤ d + 1) (hne : ¬ ∀ u < n, δ u = 0) :
    avgE (fun c ↦ indE (powSum δ n c = 0)) ≤ errE d := by
  let p : E[X] := ∑ u ∈ range n, C (δ u) * X ^ u
  have hp : p ≠ 0 := fun h0 ↦ hne fun u hu ↦ by
    simpa [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hu] using congrArg (·.coeff u) h0
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans (sz_escape hp (q := 0) ?_ (by simp))
  · simpa [p, powSum, eval_finsetSum] using hc
  · exact natDegree_sum_le_of_forall_le _ _ fun u hu ↦
      (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hu; omega)

/-- The claims' mismatches by word, the output words then the input words: each claim's value
less the candidate's. -/
noncomputable def claimDelta (col : ℕ → K) (tau out input : List E) (u : ℕ) : E :=
  if u < keccakOutputWords then
    out.getD u 0 + stepMle h tau (fun x ↦ outWord (roundsFrom 12 12 (inState h col 1 x)) u)
  else
    input.getD (u - keccakOutputWords) 0 +
      stepMle h tau (fun x ↦ inWord h col x (u - keccakOutputWords))

/-- The middle state's mismatches by output word: twelve rounds of the input less the committed
middle state. -/
noncomputable def midT (col : ℕ → K) (tau : List E) (w : ℕ) : E :=
  stepMle h tau (fun x ↦ outWord (roundsFrom 0 12 (inState h col 0 x)) w) +
    stepMle h tau (fun x ↦ outWord (inState h col 1 x) w)

/-- No mismatch: the claims hold. -/
theorem claims_of_claimDelta (col : ℕ → K) {tau out input : List E}
    (hz : ∀ u < keccakOutputWords + keccakInputWords, claimDelta h col tau out input u = 0) :
    outClaimsTrueMid h col tau out ∧ inClaimsTrue h col tau input := by
  refine ⟨fun w hw ↦ ?_, fun v hv ↦ ?_⟩
  · have := hz w (by omega)
    rw [claimDelta, ite_eq_left hw] at this
    exact (Guest.Value.e_add_eq_zero_iff.1 this).symm
  · have := hz (keccakOutputWords + v) (by omega)
    rw [claimDelta, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this
    exact (Guest.Value.e_add_eq_zero_iff.1 this).symm

/-- No mismatch: the middle state agrees. -/
theorem midAgree_of_midT (col : ℕ → K) {tau : List E}
    (hz : ∀ w < keccakOutputWords, midT h col tau w = 0) : midAgree h col tau :=
  fun w hw ↦ Guest.Value.e_add_eq_zero_iff.1 (hz w hw)

/-- The output's bit weights read the output words. -/
theorem wSum_outputWeights (pt words : List E) (st : ℕ → KeccakState) :
    wSum h pt (keccakOutputWeights words) st =
      ∑ w ∈ range keccakOutputWords, words.getD w 0 * stepMle h pt (fun x ↦ outWord (st x) w) := by
  simp only [wSum, stepMle]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [show (1600 : ℕ) = keccakBits from rfl,
    sum_outputWeights]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Bound to the challenge, the claims' test is the reduction's output and input claims**: a
candidate whose output and input words give the batched claims passes it. -/
theorem claimDelta_of_true (col : ℕ → K) {tau out input : List E} {rWord : E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (ho : OutTrue h col tau (keccakOutputWeights (outWeights rWord), dot (outWeights rWord) out))
    (hi : InTrue h col tau (inWeights rWord, dot (inWeights rWord) input)) :
    powSum (claimDelta h col tau out input) (keccakOutputWords + keccakInputWords) rWord = 0 := by
  rw [OutTrue, wSum_outputWeights, sum_outWeights, dot_outWeights rWord hout] at ho
  simp only [segState, Nat.mul_one] at ho
  rw [InTrue, InComb, dot_inWeights rWord hin,
    Finset.sum_congr rfl fun v hv ↦ by rw [inWeights_getD rWord (Finset.mem_range.1 hv)]] at hi
  have e1 : ∀ w ∈ range keccakOutputWords, claimDelta h col tau out input w * rWord ^ w =
      rWord ^ w * out.getD w 0 +
        rWord ^ w * stepMle h tau (fun x ↦ outWord (roundsFrom 12 12 (inState h col 1 x)) w) :=
    fun w hw ↦ by rw [claimDelta, ite_eq_left (Finset.mem_range.1 hw)]; ring
  have e2 : ∀ v ∈ range keccakInputWords,
      claimDelta h col tau out input (keccakOutputWords + v) * rWord ^ (keccakOutputWords + v) =
        rWord ^ (keccakOutputWords + v) * input.getD v 0 +
          rWord ^ (keccakOutputWords + v) * stepMle h tau (fun x ↦ inWord h col x v) := fun v _ ↦ by
    rw [claimDelta, ite_eq_right (by omega), Nat.add_sub_cancel_left]; ring
  rw [powSum, Finset.sum_range_add, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ho, hi]
  linear_combination (CharTwo.two_eq_zero (R := E)) *
    (∑ w ∈ range keccakOutputWords, rWord ^ w * out.getD w 0 +
      ∑ v ∈ range keccakInputWords, rWord ^ (keccakOutputWords + v) * input.getD v 0)

/-- **Bound to the challenge, the middle state's test is the reduction's agreement.** -/
theorem midT_of_true (col : ℕ → K) {tau : List E} {rWord : E}
    (hm : MidTrue h col tau (keccakOutputWeights (outWeights rWord))) :
    powSum (midT h col tau) keccakOutputWords rWord = 0 := by
  rw [MidTrue, wSum_outputWeights, wSum_outputWeights, sum_outWeights, sum_outWeights] at hm
  simp only [segState, Nat.mul_zero] at hm
  rw [powSum, ← Guest.Value.e_add_eq_zero_iff.2 hm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [midT]; ring

/-- The escape of the batching challenge: the claims' test and the middle state's, polynomials of
degree `62` and `35` in `rWord`, `62/|E|`. -/
theorem batch_escape {δ μ : ℕ → E} {P : Prop}
    (hq : ¬ ((∀ u < keccakOutputWords + keccakInputWords, δ u = 0) ∧
      (∀ w < keccakOutputWords, μ w = 0) ∧ P)) :
    avgE (fun rWord ↦ indE (powSum δ (keccakOutputWords + keccakInputWords) rWord = 0 ∧
      powSum μ keccakOutputWords rWord = 0 ∧ P)) ≤ errE 62 := by
  by_cases hP : P
  · by_cases hz : ∀ u < keccakOutputWords + keccakInputWords, δ u = 0
    · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.2.1).trans
        (powSum_escape (by native_decide) fun hm ↦ hq ⟨hz, hm, hP⟩)
    · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.1).trans (powSum_escape (by native_decide) hz)
  · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hP h.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)

/-- The batch's precondition: the table's claims at `tau`, and the middle state's agreement. -/
def ClaimsPre (C : List Ev → Set β) (qk : β → ℕ → K) (R : β → Prop) (tau out input : List E)
    (hist : List Ev) : Prop :=
  Doomed C (fun q ↦ (outClaimsTrueMid h (qk q) tau out ∧ inClaimsTrue h (qk q) tau input) ∧
    midAgree h (qk q) tau ∧ R q) hist

/-- The batch's postcondition: the reduction's precondition at `tau`. -/
def ClaimsPost (C : List Ev → Set β) (qk : β → ℕ → K) (R : β → Prop) (tau : List E)
    (r : (List E × E) × (List E × E)) (hist : List Ev) : Prop :=
  r.1.1.length = 1600 ∧ Doomed C (fun q ↦ OutTrue h (qk q) tau r.1 ∧ MidTrue h (qk q) tau r.1.1 ∧
    InTrue h (qk q) tau r.2 ∧ R q) hist

omit [Finite β] in
/-- Bound to the challenge `rWord`, the two tests give the reduction's precondition. -/
theorem claimsPost_of {qk : β → ℕ → K} {R : β → Prop} {tau out input : List E} {rWord : E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords) {hist : List Ev}
    (hd : Doomed C (fun q ↦
      powSum (claimDelta h (qk q) tau out input) (keccakOutputWords + keccakInputWords) rWord = 0 ∧
        powSum (midT h (qk q) tau) keccakOutputWords rWord = 0 ∧ R q) hist) :
    ClaimsPost h C qk R tau ((keccakOutputWeights (outWeights rWord), dot (outWeights rWord) out),
      (inWeights rWord, dot (inWeights rWord) input)) hist := by
  dsimp only [ClaimsPost]
  refine ⟨keccakOutputWeights_length (outWeights rWord), Doomed.mono hd fun q hq ↦ ?_⟩
  obtain ⟨ho, hm, hi, hR⟩ := hq
  exact ⟨claimDelta_of_true h (qk q) hout hin ho hi, midT_of_true h (qk q) hm, hR⟩

/-- **The batch of the table's claims** (`keccakClaims`): from doom of "the output and input
words' claims hold at `tau` and the middle state agrees there" to doom of the reduction's
precondition at `tau`. Lead `L₀·62/|E|`, then the follower's `T`. -/
noncomputable def keccakClaimsSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (qk : β → ℕ → K) (R : β → Prop) {tau out input : List E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords) :
    Spec (keccakClaims out input) (ClaimsPre h C qk R tau out input) (ClaimsPost h C qk R tau)
      εmax ((L₀ : ℝ≥0∞) * errE 62 + T) T :=
  let δ := fun q ↦ claimDelta h (qk q) tau out input
  let μ := fun q ↦ midT h (qk q) tau
  Spec.congr (keccakClaims_eq out input).symm <|
  ((doomSample (εmax := εmax) (T := T) hst hcard
    (fun q ↦ (∀ u < keccakOutputWords + keccakInputWords, δ q u = 0) ∧
      (∀ w < keccakOutputWords, μ q w = 0) ∧ R q)
    (fun rWord q ↦ powSum (δ q) (keccakOutputWords + keccakInputWords) rWord = 0 ∧
      powSum (μ q) keccakOutputWords rWord = 0 ∧ R q)
    (errE 62) fun _ hq ↦ batch_escape hq).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hm, hR⟩ ↦
      ⟨claims_of_claimDelta h (qk q) hz, midAgree_of_midT h (qk q) hm, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun rWord ↦
  (Spec.ret (Post := ClaimsPost h C qk R tau)
      ((keccakOutputWeights (outWeights rWord), dot (outWeights rWord) out),
        (inWeights rWord, dot (inWeights rWord) input))).mono
    (fun _ hp ↦ claimsPost_of h hout hin hp)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## The phase -/

/-- The virtual claims of a claim list. -/
abbrev virtOf (claims : List ColumnClaim) : List ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakVirtualColumns

/-- The program's check on the virtual claims. -/
abbrev VirtOk (claims : List ColumnClaim) : Prop :=
  (virtOf claims).map (·.column) = keccakVirtualColumns ∧
    ∀ c ∈ virtOf claims, c.point = ((virtOf claims).headD default).point

/-- **The phase's precondition**: at a point `pt` of `h` coordinates the claims hold a claim on
every virtual column, and no candidate satisfies every claim with its middle state agreeing at
`pt`. -/
def PhasePre (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) (claims : List ColumnClaim)
    (hist : List Ev) : Prop :=
  ∃ pt : List E, pt.length = h ∧ (∀ j < 63, ∃ v, (⟨vcol j, pt, v⟩ : ColumnClaim) ∈ claims) ∧
    Doomed C (fun q ↦ (∀ c ∈ claims, Wire q c) ∧ midAgree h (qk q) pt) hist

/-- **The phase's postcondition**: `64` slices at a point of `h + 6` coordinates, and no candidate
satisfies the claims returned and the slices of its `q_keccak`. -/
def PhaseOut (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K)
    (r : List ColumnClaim × List E × List E) (hist : List Ev) : Prop :=
  (r.2.1.length = h + 6 ∧ r.2.2.length = 64) ∧
    Doomed C (fun q ↦ (∀ c ∈ r.1, Wire q c) ∧ slicesTrue h (qk q) r.2.1 r.2.2) hist

theorem keccakInw_sub : keccakInw - keccakOut = 36 := by native_decide

/-- The batch's claims of a claim list, at its virtual claims. -/
abbrev outOf (claims : List ColumnClaim) : List E :=
  (List.range keccakOutputWords).map fun w ↦ ((virtOf claims).map (·.value)).getD w 0

abbrev inOf (claims : List ColumnClaim) : List E :=
  (List.range keccakInputWords).map fun v ↦
    ((virtOf claims).map (·.value)).getD (keccakInw - keccakOut + v) 0

/-- The program, step by step. -/
theorem keccakPhaseClaims_split (layout : Layout) (claims : List ColumnClaim) :
    keccakPhaseClaims layout claims =
      (VerifierProgram.require (VirtOk claims)).bind fun _ ↦
      (keccakClaims (outOf claims) (inOf claims)).bind fun s ↦
      (verifyKeccak (layout.tableLogHeights.getD opKeccak 0) ((virtOf claims).headD default).point
        s.1 s.2).bind fun r ↦
      VerifierProgram.ret (claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns), r.1, r.2) :=
  rfl

/-- The virtual claims are `63`, claim `j` on `vcol j`. -/
theorem virtOf_get {claims : List ColumnClaim} (hok : VirtOk claims) :
    (virtOf claims).length = 63 ∧ ∀ j (hj : j < (virtOf claims).length),
      ((virtOf claims)[j]).column = vcol j := by
  have hl := congrArg List.length hok.1
  rw [List.length_map, keccakVirtualColumns_eq, List.length_map, List.length_range] at hl
  refine ⟨hl, fun j hj ↦ ?_⟩
  have e := congrArg (·[j]?) hok.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, keccakVirtualColumns_eq,
    Option.map_some] at e
  rw [List.getElem?_range (by omega)] at e
  simpa using e

/-- Once the check passes, the virtual claims' point is `pt`. -/
theorem virt_point {claims : List ColumnClaim} {pt : List E} (hok : VirtOk claims)
    (hv : ∀ j < 63, ∃ v, (⟨vcol j, pt, v⟩ : ColumnClaim) ∈ claims) :
    ((virtOf claims).headD default).point = pt := by
  obtain ⟨v, hmem⟩ := hv 0 (by norm_num)
  have hin : (⟨vcol 0, pt, v⟩ : ColumnClaim) ∈ virtOf claims := by
    rw [List.mem_filter]
    refine ⟨hmem, ?_⟩
    simp only [keccakVirtualColumns_eq, decide_eq_true_eq, List.mem_map, List.mem_range]
    exact ⟨0, by norm_num, rfl⟩
  exact (hok.2 _ hin).symm

/-- A claim of the list on a virtual column is the `j`-th virtual claim. -/
theorem virt_mem {claims : List ColumnClaim} (hok : VirtOk claims) {c : ColumnClaim}
    (hc : c ∈ claims) (hm : c.column ∈ keccakVirtualColumns) :
    ∃ j < 63, c.column = vcol j ∧ c.point = ((virtOf claims).headD default).point ∧
      c.value = ((virtOf claims).map (·.value)).getD j 0 := by
  have hcv : c ∈ virtOf claims := List.mem_filter.mpr ⟨hc, by simpa using hm⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcv
  obtain ⟨hl, hcol⟩ := virtOf_get hok
  refine ⟨j, by omega, hcol j hj, hok.2 _ hcv, by simp [hj]⟩

omit [Finite β] in
/-- **Before the batch, the doom carried in is the batch's precondition**: once the check passes,
a candidate whose table gives the words the claims list, whose middle state agrees, and which
satisfies the claims off the virtual columns, satisfies every claim. -/
theorem claimsPre_of_phasePre {Wire : β → ColumnClaim → Prop} {qk : β → ℕ → K}
    (hW : VirtualReading h Wire qk) {claims : List ColumnClaim} {hist : List Ev}
    (hpre : PhasePre h (C := C) Wire qk claims hist) (hok : VirtOk claims) :
    ClaimsPre h C qk (fun q ↦ ∀ c ∈ claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns),
      Wire q c) ((virtOf claims).headD default).point (outOf claims) (inOf claims) hist := by
  obtain ⟨pt, hpt, hv, hdoom⟩ := hpre
  have hp := virt_point hok hv
  intro q hq ⟨⟨hout, hin⟩, hz, hR⟩
  rw [hp] at hz
  refine hdoom q hq ⟨fun c hc ↦ ?_, hz⟩
  by_cases hm : c.column ∈ keccakVirtualColumns
  · obtain ⟨j, hj, hcol, hcp, hcv⟩ := virt_mem hok hc hm
    obtain ⟨col, cpt, v⟩ := c
    simp only at hcol hcp hcv
    subst hcol hcp hcv
    rw [hp] at hout hin ⊢
    by_cases h35 : j < 36
    · refine hW.out q pt _ j hpt h35 ((hout j h35).trans ?_)
      simp [List.getD_eq_getElem?_getD, h35, show keccakOutputWords = 36 from rfl]
    · have e := hW.inw q pt (((virtOf claims).map (·.value)).getD j 0) (j - 36) hpt
        (by have := claims_consts.2; omega) ?_
      · rwa [show 36 + (j - 36) = j by omega] at e
      rw [hin (j - 36) (by have := claims_consts.2; omega)]
      simp [List.getD_eq_getElem?_getD, show j - 36 < keccakInputWords by
        have := claims_consts.2; omega, keccakInw_sub,
        show 36 + (j - 36) = j by omega]
  · exact hR c (List.mem_filter.mpr ⟨hc, by simpa using hm⟩)

theorem errE_add (a b : ℕ) : errE a + errE b = errE (a + b) := by
  simp only [errE, Nat.cast_add, add_mul]

open Classical in
/-- **The Keccak phase's specification**, for `h = P + 4` steps' variables: from `PhasePre` to
`PhaseOut`, by the batch (`keccakClaimsSpec`, lead `L₀·62/|E|`) and the Keccak reduction
(`gkrSpec`, lead `L₀/|E|`, the evaluation points `L₀·92/|E|`, every pack and
position round `L₀·3/|E|`, `β`, `gamma` and the opening's rounds `L₀·2/|E|`). -/
noncomputable def keccakPhaseSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ L₀)
    (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) (P : ℕ) (hW : VirtualReading (P + 4) Wire qk)
    (layout : Layout) (hτ : layout.tableLogHeights.getD opKeccak 0 = P + 4) (hT : T ≤ εmax)
    (h92 : (L₀ : ℝ≥0∞) * errE 92 ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + (L₀ : ℝ≥0∞) * errE 2 ≤ εmax)
    (claims : List ColumnClaim) :
    Spec (keccakPhaseClaims layout claims) (PhasePre (P + 4) (C := C) Wire qk claims)
      (PhaseOut (P + 4) (C := C) Wire qk) εmax ((L₀ : ℝ≥0∞) * errE 63) T :=
  let point := ((virtOf claims).headD default).point
  let claims' := claims.filter fun c ↦ c.column ∉ keccakVirtualColumns
  let R := fun q ↦ ∀ c ∈ claims', Wire q c
  have hlead : (L₀ : ℝ≥0∞) * errE 62 + (L₀ : ℝ≥0∞) * errE 1 =
      (L₀ : ℝ≥0∞) * errE 63 := by
    rw [← mul_add, errE_add]
  Spec.congr (keccakPhaseClaims_split layout claims).symm <|
  (Spec.require (εmax := εmax) (T := (L₀ : ℝ≥0∞) * errE 63)
      (Post := fun _ hh ↦ point.length = P + 4 ∧
        ClaimsPre (P + 4) C qk R point (outOf claims) (inOf claims) hh)
      (fun _ hp hc ↦ ⟨by
        obtain ⟨pt, hpt, hv, -⟩ := hp
        show ((virtOf claims).headD default).point.length = P + 4
        rw [virt_point hc hv]; exact hpt,
        claimsPre_of_phasePre (P + 4) hW hp hc⟩)).bind' fun _ ↦
  if hn : point.length = P + 4 then
    ((keccakClaimsSpec (P + 4) (T := (L₀ : ℝ≥0∞) * errE 1) hst hcard qk R (by simp)
      (by simp)).mono (fun _ hp ↦ hp.2) (fun _ _ h' ↦ h') le_rfl (le_of_eq hlead) le_rfl).bind'
      fun s ↦
    if hs : s.1.1.length = 1600 then
      Spec.congr (by rw [hτ]; rfl) <|
      ((gkrSpec (output := s.1) (inputs := s.2) hst hcard R qk P hn hs hT h92 h3 h2).mono
          (fun _ (hp : ClaimsPost (P + 4) C qk R point s _) ↦ hp.2)
          (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl).bind' fun r ↦
        (Spec.ret (Post := PhaseOut (P + 4) (C := C) Wire qk) (claims', r.1, r.2)).mono
          (fun _ ⟨hl1, hl2, hpost⟩ ↦
            ⟨⟨hl1, hl2⟩, fun q hq ⟨hcl, hsl⟩ ↦ hpost q hq ⟨hsl, hcl⟩⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else specOfFalse' fun _ (hp : ClaimsPost (P + 4) C qk R point s _) ↦ hs hp.1
  else specOfFalse' fun _ hp ↦ hn hp.1

end

end LeanVM.Protocol.KeccakGkr
