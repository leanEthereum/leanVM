/-
  Zkvm.Piop.Keccak.Phase

  The Keccak phase of the verifier (`keccakPhaseClaims`) as a specification, over any reading of
  the claims: the batch of the table's claims (`keccakClaims`), then the Keccak reduction.
-/

module

public import Zkvm.Piop.Keccak.Gkr
public import Zkvm.Verifier.Claims
public import Zkvm.EndToEnd.Sound.Returns
public import Zkvm.Verifier.KeccakPack
import Iop.Verifier.Tables
import Iop.Verifier.EqKernel
import Iop.ToMathlib.Finset
import Iop.ToMathlib.List

/-!
# The Keccak phase

`keccakPhaseClaims` takes the `56` claims on the `KECCAK` table's virtual columns (`vcol j`: the
output words for `j < 35`, the input words from `35`) out of the claim list, checks there is one
per column, in order, at one point `τ`, batches them into a claim on the output's bits and one on
the input words (`keccakClaims`, `keccakWordBits` challenges), and hands the two to the Keccak reduction
(`gkrSpec`) at `τ`.

A candidate `q` is read through `Wire q c`, how a claim holds of it, and its `q_keccak` column
`qk q`: its output word `w` at row `x` is `keccakO qk q x w`, word `w` of twelve rounds from its
committed middle state, and its input word `v` is `inWord`. The reading must make a virtual claim
hold when its value is the extension the candidate gives it (`VirtualReading`).

The committed middle state is not tested by challenges of the phase: the table sumcheck drew `τ`
after the commitment, and carried the test "every output word of the middle state's mismatch has
a zero extension" along its rounds, so the phase starts from that test at `τ` (`midAgree`).

* **The batch** (`keccakClaimsSpec`): two zero tests on the `2^keccakWordBits` word indices, the claims'
  mismatches (`claimDelta`, the output words at `0`, the input words from `keccakInputBase`) and
  the middle state's (`midT`, the output words). Each of the `keccakWordBits` challenges escapes at `1/|E|`
  (a candidate alive after it passed both tests before it, or the challenge is the root of the
  test it failed), lead `L₀·keccakWordBits/|E|`. Bound to the challenges, the tests are the reduction's
  precondition: the output's claim, the middle state's agreement and the input words' claim
  under the weights the verifier computes (`OutTrue`, `MidTrue`, `InTrue`).

**`keccakPhaseSpec`**: from doom of the claims and `midAgree` at a point of `P + 4` coordinates
holding the `56` virtual claims (`PhasePre`), to doom of the claims left and the slices ring
switching takes (`PhaseOut`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop Common Common.Parameters Common.Grinding Snark.Gadgets Finset
open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind RetOK.bind_true RetOK.readN)
open scoped ENNReal

@[expose] public section

/-! ## The returns of the Keccak reduction -/

/-- A sumcheck returns one challenge per round. -/
theorem retOK_sumcheck (count : ℕ) : ∀ (eqs : List (Option E)) (claim : E),
    RetOK (fun r : List E × E ↦ r.1.length = eqs.length) (Iop.sumcheck claim count eqs)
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
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ ?_
  refine (retOK_keccakPackRounds _ _).bind fun r hr ↦ ?_
  obtain ⟨value, point⟩ := r
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨localPoint, value'⟩ := r
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.ret hr

/-- The layers keep the length of the claim's point. -/
theorem retOK_keccakLayers (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    RetOK (fun c : KeccakClaim ↦ c.point.length = claim.point.length)
      (keccakLayers logSteps steps claim)
  | [], _ => RetOK.ret rfl
  | _ :: steps, _ => (retOK_verifyKeccakLayer _ _ _).bind fun c hc ↦
      (retOK_keccakLayers logSteps steps c).mono fun _ h ↦ h.trans hc

/-- The reduction returns a point of `h + 6` coordinates and `64` slices. -/
theorem retOK_verifyKeccak (h : ℕ) (inst : List E) (output inputs : List E × E) :
    RetOK (fun r : List E × List E ↦ r.1.length = h + 6 ∧ r.2.length = 64)
      (verifyKeccak h inst output inputs) := by
  rw [verifyKeccak_split]
  simp only [VerifierProgram.bind_eq]
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ ?_
  unfold openTail
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact (retOK_sumcheck 3 _ _).bind fun r hr ↦ (RetOK.readN kBits).bind fun sl hsl ↦
    RetOK.bind_true fun _ ↦ RetOK.ret ⟨by
      rw [hr, List.length_replicate, show qkeccakSlotBits = 6 by decide], hsl⟩

/-- A specification from a precondition that never holds. -/
def specOfFalse' {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (h : ∀ h, Pre h → False) :
    Spec p Pre Post εmax L T :=
  (Spec.dead (p := p) (Post := Post) (εmax := εmax) (L := L) (T := T)).mono (fun h' hp ↦ h h' hp)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The reading -/

/-- Global column of virtual column `j < 56` of the `KECCAK` table. -/
def vcol (j : ℕ) : ℕ := globalColumnBases.getD opKeccak 0 + keccakOut + j

theorem keccakVirtualColumns_eq : keccakVirtualColumns = (List.range 56).map vcol := by
  decide +kernel

theorem vcol_lt (j : ℕ) : vcol j = 107 + j := by
  unfold vcol
  rw [show globalColumnBases.getD opKeccak 0 + keccakOut = 107 by decide +kernel]

variable (h : ℕ)

/-- A candidate's output word `w` at row `x`: twelve rounds from its committed middle state. -/
def keccakO {β : Type} (qk : β → ℕ → K) (q : β) (x w : ℕ) : K :=
  outWord (roundsFrom 12 12 (inState h (qk q) 1 x)) w

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A reading of the virtual claims**: a virtual claim at a point of `h` coordinates holds of a
candidate when its value is what the candidate's table gives there: the extension of output word
`j`, or of input word `j - 35`. -/
structure VirtualReading (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) : Prop where
  out : ∀ q pt v (j : ℕ), pt.length = h → j < keccakOutputWords →
    stepMle h pt (fun x ↦ keccakO h qk q x j) = v → Wire q ⟨vcol j, pt, v⟩
  inw : ∀ q pt v' (v : ℕ), pt.length = h → v < keccakInputWords →
    stepMle h pt (fun x ↦ inWord h (qk q) x v) = v' → Wire q ⟨vcol (35 + v), pt, v'⟩

/-! ## The batch of the table's claims -/

theorem claims_consts : keccakOutputWords = 35 ∧ keccakInputWords = 21 ∧
    keccakOutputWords ≤ keccakInputBase ∧ keccakInputBase + keccakInputWords ≤ 2 ^ keccakWordBits :=
  by decide

/-- A window of the word indices: `f (u - b)` on `b ≤ u < b + L`, `0` elsewhere. -/
def win (b L : ℕ) (f : ℕ → E) (u : ℕ) : E := if b ≤ u ∧ u < b + L then f (u - b) else 0

theorem sum_win (g : ℕ → E) {b L N : ℕ} (hbL : b + L ≤ N) (f : ℕ → E) :
    ∑ u ∈ range N, g u * win b L f u = ∑ v ∈ range L, g (b + v) * f v := by
  have e : range N = range (b + (L + (N - b - L))) := by congr 1; omega
  rw [e, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero (s := range b) fun u hu ↦ by
      rw [win, ite_eq_right (by have := Finset.mem_range.1 hu; omega), mul_zero],
    Finset.sum_eq_zero (s := range (N - b - L)) fun u _ ↦ by
      rw [win, ite_eq_right (by omega), mul_zero], zero_add, add_zero]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [win, ite_eq_left (by have := Finset.mem_range.1 hv; omega), Nat.add_sub_cancel_left]

/-- The verifier's weights on a window of the word indices. -/
theorem getD_window {a : List E} (ha : a.length = keccakWordBits) {b L v : ℕ}
    (hbL : b + L ≤ 2 ^ keccakWordBits)
    (hv : v < L) : (((eqKernel a).drop b).take L).getD v 0 = eqAt a (b + v) := by
  have e : (((eqKernel a).drop b).take L).getD v 0 = (eqKernel a).getD (b + v) 0 := by
    simp [List.getD_eq_getElem?_getD, hv]
  rw [e, eqKernel_getD, ha, ite_eq_left (by omega)]

/-- The verifier's weighted sum of a window. -/
theorem dot_window {a : List E} (ha : a.length = keccakWordBits) {b L : ℕ}
    (hbL : b + L ≤ 2 ^ keccakWordBits) {l : List E} (hl : l.length = L) :
    dot (((eqKernel a).drop b).take L) l = ∑ v ∈ range L, eqAt a (b + v) * l.getD v 0 := by
  have hk : (eqKernel a).length = 2 ^ keccakWordBits := by rw [eqKernel_length, ha]
  rw [dot_eq _ _ (by simp [hk, hl]; omega), show (((eqKernel a).drop b).take L).length = L by
    simp [hk]; omega]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [getD_window ha hbL (Finset.mem_range.1 hv)]

/-- The output words' weights: the first `keccakOutputWords` of the batch's. -/
abbrev outWeights (a : List E) : List E := ((eqKernel a).drop 0).take keccakOutputWords

/-- The input words' weights: the batch's from `keccakInputBase`. -/
abbrev inWeights (a : List E) : List E := ((eqKernel a).drop keccakInputBase).take keccakInputWords

/-- `keccakClaims` after its challenges `a`. -/
theorem keccakClaims_eq (out input : List E) :
    keccakClaims out input = VerifierProgram.sampleChallenges keccakWordBits >>= fun a ↦
      pure ((keccakOutputWeights (outWeights a), dot (outWeights a) out),
        (inWeights a, dot (inWeights a) input)) := by
  unfold keccakClaims
  rfl

/-- The claims' mismatches on the word indices: each claim's value less the candidate's. -/
noncomputable def claimDelta (col : ℕ → K) (tau out input : List E) (u : ℕ) : E :=
  win 0 keccakOutputWords (fun w ↦ out.getD w 0 +
      stepMle h tau (fun x ↦ outWord (roundsFrom 12 12 (inState h col 1 x)) w)) u +
    win keccakInputBase keccakInputWords
      (fun v ↦ input.getD v 0 + stepMle h tau (fun x ↦ inWord h col x v)) u

/-- The middle state's mismatches on the word indices: twelve rounds of the input less the
committed middle state, word by word. -/
noncomputable def midT (col : ℕ → K) (tau : List E) (u : ℕ) : E :=
  win 0 keccakOutputWords (fun w ↦
    stepMle h tau (fun x ↦ outWord (roundsFrom 0 12 (inState h col 0 x)) w) +
      stepMle h tau (fun x ↦ outWord (inState h col 1 x) w)) u

/-- No mismatch: the claims hold. -/
theorem claims_of_claimDelta (col : ℕ → K) {tau out input : List E}
    (hz : ZeroOn (claimDelta h col tau out input) [] keccakWordBits) :
    outClaimsTrueMid h col tau out ∧ inClaimsTrue h col tau input := by
  obtain ⟨-, -, c3, c4⟩ := claims_consts
  rw [zeroOn_nil] at hz
  refine ⟨fun w hw ↦ ?_, fun v hv ↦ ?_⟩
  · have := hz w (by omega)
    simp only [claimDelta, win] at this
    rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, Nat.sub_zero] at this
    exact (add_eq_zero_iff_E.1 this).symm
  · have := hz (keccakInputBase + v) (by omega)
    simp only [claimDelta, win] at this
    rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add,
      Nat.add_sub_cancel_left] at this
    exact (add_eq_zero_iff_E.1 this).symm

/-- No mismatch: the middle state agrees. -/
theorem midAgree_of_midT (col : ℕ → K) {tau : List E}
    (hz : ZeroOn (midT h col tau) [] keccakWordBits) :
    midAgree h col tau := by
  obtain ⟨-, -, c3, c4⟩ := claims_consts
  rw [zeroOn_nil] at hz
  intro w hw
  have := hz w (by omega)
  simp only [midT, win] at this
  rw [ite_eq_left (by omega), Nat.sub_zero] at this
  exact add_eq_zero_iff_E.1 this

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

/-- **Bound to the challenges, the claims' test is the reduction's output and input claims**: a
candidate whose output and input words give the batched claims passes it. -/
theorem claimDelta_of_true (col : ℕ → K) {tau out input a : List E} (ha : a.length = keccakWordBits)
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (ho : OutTrue h col tau (keccakOutputWeights (outWeights a), dot (outWeights a) out))
    (hi : InTrue h col tau (inWeights a, dot (inWeights a) input)) :
    ZeroOn (claimDelta h col tau out input) a keccakWordBits := by
  obtain ⟨-, -, c3, c4⟩ := claims_consts
  rw [zeroOn_full _ ha]
  rw [OutTrue, wSum_outputWeights] at ho
  rw [InTrue, InComb] at hi
  have hO : ∑ w ∈ range keccakOutputWords, (outWeights a).getD w 0 *
      stepMle h tau (fun x ↦ outWord (segState h col 1 12 x) w) =
      ∑ w ∈ range keccakOutputWords, eqAt a (0 + w) *
        stepMle h tau (fun x ↦ outWord (roundsFrom 12 12 (inState h col 1 x)) w) :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [getD_window ha (by omega) (Finset.mem_range.1 hw)]; rfl
  have hI : ∑ v ∈ range keccakInputWords, (inWeights a).getD v 0 *
      stepMle h tau (fun x ↦ inWord h col x v) =
      ∑ v ∈ range keccakInputWords, eqAt a (keccakInputBase + v) *
        stepMle h tau (fun x ↦ inWord h col x v) :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [getD_window ha (by omega) (Finset.mem_range.1 hv)]
  rw [hO, dot_window ha (by omega) hout] at ho
  rw [hI, dot_window ha (by omega) hin] at hi
  simp only [claimDelta, mul_add, Finset.sum_add_distrib]
  rw [sum_win _ (by omega), sum_win _ (by omega)]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [ho, hi]
  linear_combination (CharTwo.two_eq_zero (R := E)) *
    (∑ v ∈ range keccakOutputWords, eqAt a (0 + v) * out.getD v 0 +
      ∑ v ∈ range keccakInputWords, eqAt a (keccakInputBase + v) * input.getD v 0)

/-- **Bound to the challenges, the middle state's test is the reduction's agreement.** -/
theorem midT_of_true (col : ℕ → K) {tau a : List E} (ha : a.length = keccakWordBits)
    (hm : MidTrue h col tau (keccakOutputWeights (outWeights a))) :
    ZeroOn (midT h col tau) a keccakWordBits := by
  obtain ⟨-, -, c3, c4⟩ := claims_consts
  rw [zeroOn_full _ ha]
  rw [MidTrue, wSum_outputWeights, wSum_outputWeights] at hm
  have hw : ∀ w ∈ range keccakOutputWords, (outWeights a).getD w 0 = eqAt a (0 + w) :=
    fun w hw ↦ getD_window ha (by omega) (Finset.mem_range.1 hw)
  have e1 : ∑ w ∈ range keccakOutputWords, (outWeights a).getD w 0 *
      stepMle h tau (fun x ↦ outWord (segState h col 0 12 x) w) =
      ∑ w ∈ range keccakOutputWords, eqAt a (0 + w) *
        stepMle h tau (fun x ↦ outWord (roundsFrom 0 12 (inState h col 0 x)) w) :=
    Finset.sum_congr rfl fun w hw' ↦ by rw [hw w hw']; rfl
  have e2 : ∑ w ∈ range keccakOutputWords, (outWeights a).getD w 0 *
      stepMle h tau (fun x ↦ outWord (inState h col 1 x) w) =
      ∑ w ∈ range keccakOutputWords, eqAt a (0 + w) *
        stepMle h tau (fun x ↦ outWord (inState h col 1 x) w) :=
    Finset.sum_congr rfl fun w hw' ↦ by rw [hw w hw']
  rw [e1, e2] at hm
  simp only [midT]
  rw [sum_win _ (by omega)]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_eq_zero_iff_E.2 hm

theorem batchLead_eq (L₀ n : ℕ) :
    (∑ i ∈ range n, (L₀ : ℝ≥0∞) * ztE n (0 + i)) = (L₀ : ℝ≥0∞) * errE n := by
  have e : ∀ i ∈ range n, (L₀ : ℝ≥0∞) * ztE n (0 + i) = (L₀ : ℝ≥0∞) * errE 1 := fun i hi ↦ by
    rw [ztE, zero_add, ite_eq_left (Finset.mem_range.1 hi)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, errE, errE,
    Nat.cast_one, one_mul]
  ring

omit [Finite β] in
/-- The escape of a batching challenge: the claims' test and the middle state's, `1/|E|` each, in
separate states. -/
theorem batch_escape (δ μ : β → ℕ → E) (R : β → Prop) (acc : List E) (q : β)
    (hq : ¬ (ZeroOn (δ q) acc keccakWordBits ∧ ZeroOn (μ q) acc keccakWordBits ∧ R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (acc ++ [c]) keccakWordBits ∧
      ZeroOn (μ q) (acc ++ [c]) keccakWordBits ∧ R q)) ≤
      ztE keccakWordBits acc.length := by
  unfold ztE
  split_ifs with hn
  · by_cases hR : R q
    · by_cases hz : ZeroOn (δ q) acc keccakWordBits
      · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.2.1).trans
          (zeroOn_escape (μ q) hn fun hb ↦ hq ⟨hz, hb, hR⟩)
      · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.1).trans (zeroOn_escape (δ q) hn hz)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _

/-- The batch's precondition: the table's claims at `tau`, and the middle state's agreement. -/
def ClaimsPre (C : List Ev → Set β) (qk : β → ℕ → K) (R : β → Prop) (tau out input : List E)
    (hist : List Ev) : Prop :=
  CandidatesInvalid C (fun q ↦ (outClaimsTrueMid h (qk q) tau out ∧ inClaimsTrue h (qk q) tau input) ∧
    midAgree h (qk q) tau ∧ R q) hist

/-- The batch's postcondition: the reduction's precondition at `tau`. -/
def ClaimsPost (C : List Ev → Set β) (qk : β → ℕ → K) (R : β → Prop) (tau : List E)
    (r : (List E × E) × (List E × E)) (hist : List Ev) : Prop :=
  r.1.1.length = 1600 ∧ CandidatesInvalid C (fun q ↦ OutTrue h (qk q) tau r.1 ∧ MidTrue h (qk q) tau r.1.1 ∧
    InTrue h (qk q) tau r.2 ∧ R q) hist

omit [Finite β] in
/-- Bound to the challenges `a`, the two tests give the reduction's precondition. -/
theorem claimsPost_of {qk : β → ℕ → K} {R : β → Prop} {tau out input a : List E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (ha : a.length = keccakWordBits) {hist : List Ev}
    (hd : CandidatesInvalid C (fun q ↦ ZeroOn (claimDelta h (qk q) tau out input) a keccakWordBits ∧
      ZeroOn (midT h (qk q) tau) a keccakWordBits ∧ R q) hist) :
    ClaimsPost h C qk R tau ((keccakOutputWeights (outWeights a), dot (outWeights a) out),
      (inWeights a, dot (inWeights a) input)) hist := by
  dsimp only [ClaimsPost]
  refine ⟨keccakOutputWeights_length (outWeights a), CandidatesInvalid.mono hd fun q hq ↦ ?_⟩
  obtain ⟨ho, hm, hi, hR⟩ := hq
  exact ⟨claimDelta_of_true h (qk q) ha hout hin ho hi, midT_of_true h (qk q) ha hm, hR⟩

open Classical in
/-- **The batch of the table's claims** (`keccakClaims`): from doom of "the output and input
words' claims hold at `tau` and the middle state agrees there" to doom of the reduction's
precondition at `tau`. Lead `L₀·keccakWordBits/|E|`, then the follower's `T`. -/
noncomputable def keccakClaimsSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (qk : β → ℕ → K) (R : β → Prop) {tau out input : List E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords) :
    Spec (keccakClaims out input) (ClaimsPre h C qk R tau out input) (ClaimsPost h C qk R tau)
      εmax ((L₀ : ℝ≥0∞) * errE keccakWordBits + T) T :=
  let δ := fun q ↦ claimDelta h (qk q) tau out input
  let μ := fun q ↦ midT h (qk q) tau
  Spec.congr (keccakClaims_eq out input).symm <|
  ((invalidSampleN (εmax := εmax) (T := T) hst hcard
    (fun acc q ↦ ZeroOn (δ q) acc keccakWordBits ∧ ZeroOn (μ q) acc keccakWordBits ∧ R q)
    (ztE keccakWordBits) (fun acc q hq ↦ batch_escape δ μ R acc q hq) keccakWordBits []).mono
    (fun _ hd ↦ CandidatesInvalid.mono hd fun q ⟨hz, hm, hR⟩ ↦
      ⟨claims_of_claimDelta h (qk q) hz, midAgree_of_midT h (qk q) hm, hR⟩)
    (fun _ _ h' ↦ h') le_rfl (by simp only [List.length_nil, batchLead_eq, le_refl]) le_rfl).bind' fun a ↦
  (Spec.ret (Post := ClaimsPost h C qk R tau)
      ((keccakOutputWeights (outWeights a), dot (outWeights a) out),
        (inWeights a, dot (inWeights a) input))).mono
    (fun _ hp ↦ claimsPost_of h hout hin hp.1 hp.2)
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
  ∃ pt : List E, pt.length = h ∧ (∀ j < 56, ∃ v, (⟨vcol j, pt, v⟩ : ColumnClaim) ∈ claims) ∧
    CandidatesInvalid C (fun q ↦ (∀ c ∈ claims, Wire q c) ∧ midAgree h (qk q) pt) hist

/-- **The phase's postcondition**: `64` slices at a point of `h + 6` coordinates, and no candidate
satisfies the claims returned and the slices of its `q_keccak`. -/
def PhaseOut (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K)
    (r : List ColumnClaim × List E × List E) (hist : List Ev) : Prop :=
  (r.2.1.length = h + 6 ∧ r.2.2.length = 64) ∧
    CandidatesInvalid C (fun q ↦ (∀ c ∈ r.1, Wire q c) ∧ slicesTrue h (qk q) r.2.1 r.2.2) hist

theorem keccakInw_sub : keccakInw - keccakOut = 35 := by decide +kernel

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

/-- The virtual claims are `56`, claim `j` on `vcol j`. -/
theorem virtOf_get {claims : List ColumnClaim} (hok : VirtOk claims) :
    (virtOf claims).length = 56 ∧ ∀ j (hj : j < (virtOf claims).length),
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
    (hv : ∀ j < 56, ∃ v, (⟨vcol j, pt, v⟩ : ColumnClaim) ∈ claims) :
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
    ∃ j < 56, c.column = vcol j ∧ c.point = ((virtOf claims).headD default).point ∧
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
    by_cases h35 : j < 35
    · refine hW.out q pt _ j hpt h35 ((hout j h35).trans ?_)
      simp [List.getD_eq_getElem?_getD, h35, show keccakOutputWords = 35 from rfl]
    · have e := hW.inw q pt (((virtOf claims).map (·.value)).getD j 0) (j - 35) hpt
        (by simp [keccakInputWords, keccakFlagCount]; omega) ?_
      · rwa [show 35 + (j - 35) = j by omega] at e
      rw [hin (j - 35) (by simp [keccakInputWords, keccakFlagCount]; omega)]
      simp [List.getD_eq_getElem?_getD, show j - 35 < keccakInputWords by
        simp [keccakInputWords, keccakFlagCount]; omega, keccakInw_sub,
        show 35 + (j - 35) = j by omega]
  · exact hR c (List.mem_filter.mpr ⟨hc, by simpa using hm⟩)

/-- **The honest side**: on a column whose committed middle state is twelve rounds of the input,
the middle state agrees at every point. -/
theorem midAgree_of_valid {col : ℕ → K} (hreg : RegionValid h col) (pt : List E) :
    midAgree h col pt := fun _ _ ↦ by
  unfold stepMle
  exact Finset.sum_congr rfl fun x hx ↦ by simp only [hreg x (Finset.mem_range.1 hx)]

theorem errE_add (a b : ℕ) : errE a + errE b = errE (a + b) := by
  simp only [errE, Nat.cast_add, add_mul]

open Classical in
/-- **The Keccak phase's specification**, for `h = P + 4` steps' variables: from `PhasePre` to
`PhaseOut`, by the batch (`keccakClaimsSpec`, lead `L₀·keccakWordBits/|E|`) and the Keccak reduction
(`gkrSpec`, lead `L₀/|E|`, the evaluation points `L₀·46/|E|` after their grinds, every pack and
position round `L₀·3/|E|`, `β`, `gamma` and the opening's rounds `L₀·2/|E|`). -/
noncomputable def keccakPhaseSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ L₀)
    (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) (P : ℕ) (hW : VirtualReading (P + 4) Wire qk)
    (layout : Layout) (hτ : layout.tableLogHeights.getD opKeccak 0 = P + 4) (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + (L₀ : ℝ≥0∞) * errE 2 ≤ εmax)
    (claims : List ColumnClaim) :
    Spec (keccakPhaseClaims layout claims) (PhasePre (P + 4) (C := C) Wire qk claims)
      (PhaseOut (P + 4) (C := C) Wire qk) εmax ((L₀ : ℝ≥0∞) * errE (keccakWordBits + 1)) T :=
  let point := ((virtOf claims).headD default).point
  let claims' := claims.filter fun c ↦ c.column ∉ keccakVirtualColumns
  let R := fun q ↦ ∀ c ∈ claims', Wire q c
  have hlead : (L₀ : ℝ≥0∞) * errE keccakWordBits + (L₀ : ℝ≥0∞) * errE 1 =
      (L₀ : ℝ≥0∞) * errE (keccakWordBits + 1) := by
    rw [← mul_add, errE_add]
  Spec.congr (keccakPhaseClaims_split layout claims).symm <|
  (Spec.require (εmax := εmax) (T := (L₀ : ℝ≥0∞) * errE (keccakWordBits + 1))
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
      ((gkrSpec (output := s.1) (inputs := s.2) hst hcard R qk P hn hs hT h46 h3 h2).mono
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
