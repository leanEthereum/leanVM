/-
  LeanVM.Protocol.Keccak.Phase

  The Keccak phase of the verifier (`keccakPhaseClaims`) as a specification, over any reading of
  the claims: the shift sumcheck, then the Keccak reduction.
-/

module

public import LeanVM.Protocol.Keccak.Shift
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.Verifier.KeccakPack

/-!
# The Keccak phase

`keccakPhaseClaims` takes the `104` claims on the `KECCAK` table's virtual columns (`vcol j`: the
output words for `j < 35`, the previous row's words for `35 ≤ j < 64`, the row index at `64`, the
input words from `65`) out of the claim list, checks there is one per column, in order, at one
point, runs the shift sumcheck on the words (`shiftSpec`), and hands the claims it returns to the
Keccak reduction (`gkrSpec`). The index claim's value is the verifier's own, `indexMle` at its
point (`IdxOk`), true of every candidate.

A candidate `q` is read through `Wire q c`, how a claim holds of it, and its `q_keccak` column
`qk q`: its output word `w` at row `x` is `keccakO qk q x w`, word `w` of twelve rounds from its
committed middle state, its input word `v` is `inWord`, and the Keccak predicate is `KeccakValid`,
every step's committed middle state's words those of twelve rounds of its input (`midDelta` zero
on the whole cube). The reading must make a virtual claim hold when its value is the extension the
candidate gives it (`VirtualReading`).

**`keccakPhaseSpec`**: from doom of the claims and `KeccakValid` at a point of `P + 4`
coordinates holding the `104` virtual claims (`PhasePre`), to doom of the claims left and the
slices ring switching takes (`PhaseOut`): the shift sumcheck (`shiftSpec`), whose claims at its
point are what the Keccak reduction's precondition needs (`shift_of_keccakPre`), then the reduction
(`gkrSpec`).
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

/-- A specification from a precondition that never holds. -/
def specOfFalse' {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (h : ∀ h, Pre h → False) :
    Spec p Pre Post εmax L T :=
  (Spec.dead (p := p) (Post := Post) (εmax := εmax) (L := L) (T := T)).mono (fun h' hp ↦ h h' hp)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The reading -/

/-- Global column of virtual column `j < 104` of the `KECCAK` table. -/
def vcol (j : ℕ) : ℕ := globalColumnBases.getD opKeccak 0 + keccakOut + j

theorem keccakVirtualColumns_eq : keccakVirtualColumns = (List.range 104).map vcol := by
  decide +kernel

theorem vcol_lt (j : ℕ) : vcol j = 107 + j := by
  unfold vcol
  rw [show globalColumnBases.getD opKeccak 0 + keccakOut = 107 by decide +kernel]

variable (h : ℕ)

/-- A candidate's output word `w` at row `x`: twelve rounds from its committed middle state. -/
def keccakO {β : Type} (qk : β → ℕ → K) (q : β) (x w : ℕ) : K :=
  outWord (roundsFrom 12 12 (inState h (qk q) 1 x)) w

/-- The mismatch of output word `w` of the committed middle state at row `u`: that of twelve
rounds of the input less the committed one. -/
def midDelta (col : ℕ → K) (w u : ℕ) : E :=
  ofK (outWord (roundsFrom 0 12 (inState h col 0 u)) w) - ofK (outWord (inState h col 1 u) w)

/-- **The Keccak predicate**: every step's committed middle state has the output words of twelve
rounds of its input. -/
def KeccakValid (col : ℕ → K) : Prop := WordsZero (midDelta h col) h []

theorem keccakValid_iff (col : ℕ → K) :
    KeccakValid h col ↔ ∀ w < keccakOutputWords, ∀ u < 2 ^ h,
      outWord (roundsFrom 0 12 (inState h col 0 u)) w = outWord (inState h col 1 u) w := by
  unfold KeccakValid WordsZero
  refine forall₂_congr fun w _ ↦ ?_
  simp only [ZeroOn, List.length_nil, Nat.sub_zero, foldT_nil, midDelta, sub_eq_zero]
  exact forall₂_congr fun u _ ↦ ⟨fun e ↦ ofK_injective e, fun e ↦ by rw [e]⟩

/-- A column whose committed middle state is twelve rounds of the input satisfies the Keccak
predicate. -/
theorem keccakValid_of_regionValid {col : ℕ → K} (hr : RegionValid h col) : KeccakValid h col :=
  (keccakValid_iff h col).2 fun _ _ u hu ↦ by rw [hr u hu]

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A reading of the virtual claims**: a virtual claim at a point of `h` coordinates holds of a
candidate when its value is what the candidate's table gives there: the extension of output word
`j`, of the previous row's word `j - 35` (`prevOf`, zero at row `0`), of the index, or of input
word `j - 65`. -/
structure VirtualReading (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) : Prop where
  out : ∀ q pt v (j : ℕ), pt.length = h → j < keccakOutputWords →
    stepMle h pt (fun x ↦ keccakO h qk q x j) = v → Wire q ⟨vcol j, pt, v⟩
  prev : ∀ q pt v (p : ℕ), pt.length = h → p < keccakPrevWords.length →
    stepMle h pt (fun x ↦ prevOf (keccakO h qk q) x (keccakPrevWords.getD p 0)) = v →
      Wire q ⟨vcol (35 + p), pt, v⟩
  idx : ∀ q pt v, pt.length = h → v = indexMle pt → Wire q ⟨vcol 64, pt, v⟩
  inw : ∀ q pt v' (v : ℕ), pt.length = h → v < keccakInputWords →
    stepMle h pt (fun x ↦ inWord h (qk q) x v) = v' → Wire q ⟨vcol (65 + v), pt, v'⟩

/-! ## The phase -/

/-- The virtual claims of a claim list. -/
abbrev virtOf (claims : List ColumnClaim) : List ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakVirtualColumns

/-- The index claim's value is the index's extension at its point, as the verifier evaluates it. -/
def IdxOk (claims : List ColumnClaim) : Prop :=
  ∀ c ∈ claims, c.column = vcol 64 → c.value = indexMle c.point

/-- The program's check on the virtual claims. -/
abbrev VirtOk (claims : List ColumnClaim) : Prop :=
  (virtOf claims).map (·.column) = keccakVirtualColumns ∧
    ∀ c ∈ virtOf claims, c.point = ((virtOf claims).headD default).point

/-- **The phase's precondition**: at a point `pt` of `h` coordinates the claims hold a claim on
every virtual column, and no candidate satisfies every claim with `KeccakValid`. -/
def PhasePre (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) (claims : List ColumnClaim)
    (hist : List Ev) : Prop :=
  ∃ pt : List E, pt.length = h ∧ (∀ j < 104, ∃ v, (⟨vcol j, pt, v⟩ : ColumnClaim) ∈ claims) ∧
    Doomed C (fun q ↦ (∀ c ∈ claims, Wire q c) ∧ KeccakValid h (qk q)) hist

/-- **The phase's postcondition**: `64` slices at a point of `h + 6` coordinates, and no candidate
satisfies the claims returned and the slices of its `q_keccak`. -/
def PhaseOut (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K)
    (r : List ColumnClaim × List E × List E) (hist : List Ev) : Prop :=
  (r.2.1.length = h + 6 ∧ r.2.2.length = 64) ∧
    Doomed C (fun q ↦ (∀ c ∈ r.1, Wire q c) ∧ slicesTrue h (qk q) r.2.1 r.2.2) hist

/-- The program, step by step. -/
theorem keccakPhaseClaims_split (layout : Layout) (claims : List ColumnClaim) :
    keccakPhaseClaims layout claims =
      (VerifierProgram.require (VirtOk claims)).bind fun _ ↦
      (verifyShift ((virtOf claims).headD default).point
        ((List.range keccakOutputWords).map fun w ↦ ((virtOf claims).map (·.value)).getD w 0)
        ((List.range keccakInputWords).map fun v ↦
          ((virtOf claims).map (·.value)).getD (keccakInw - keccakOut + v) 0)
        ((List.range keccakPrevWords.length).map fun p ↦
          ((virtOf claims).map (·.value)).getD (keccakPrev - keccakOut + p) 0)).bind fun s ↦
      (verifyKeccak (layout.tableLogHeights.getD opKeccak 0) s.1 s.2.1 s.2.2).bind fun r ↦
      VerifierProgram.ret (claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns), r.1, r.2) :=
  rfl

/-- The virtual claims are `104`, claim `j` on `vcol j`. -/
theorem virtOf_get {claims : List ColumnClaim} (hok : VirtOk claims) :
    (virtOf claims).length = 104 ∧ ∀ j (hj : j < (virtOf claims).length),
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
    (hv : ∀ j < 104, ∃ v, (⟨vcol j, pt, v⟩ : ColumnClaim) ∈ claims) :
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
    ∃ j < 104, c.column = vcol j ∧ c.point = ((virtOf claims).headD default).point ∧
      c.value = ((virtOf claims).map (·.value)).getD j 0 := by
  have hcv : c ∈ virtOf claims := List.mem_filter.mpr ⟨hc, by simpa using hm⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcv
  obtain ⟨hl, hcol⟩ := virtOf_get hok
  refine ⟨j, by omega, hcol j hj, hok.2 _ hcv, by simp [hj]⟩

theorem keccakIdx_sub : keccakIdx - keccakOut = 64 := by decide +kernel

/-- Once the check passes, the index claim's value is the index's extension at the virtual
claims' point. -/
theorem idx_of_idxOk {claims : List ColumnClaim} (hok : VirtOk claims) (hidx : IdxOk claims) :
    ((virtOf claims).map (·.value)).getD (keccakIdx - keccakOut) 0 =
      indexMle ((virtOf claims).headD default).point := by
  obtain ⟨hl, hcol⟩ := virtOf_get hok
  have h64 : 64 < (virtOf claims).length := by omega
  have hmem : (virtOf claims)[64] ∈ virtOf claims := List.getElem_mem h64
  rw [keccakIdx_sub, List.getD_eq_getElem _ _ (by simpa using h64), List.getElem_map,
    ← hok.2 _ hmem]
  exact hidx _ (List.mem_filter.mp hmem).1 (hcol 64 h64)

theorem keccakPrev_sub : keccakPrev - keccakOut = 35 := by decide +kernel

theorem keccakInw_sub : keccakInw - keccakOut = 65 := by decide +kernel

/-- The shift's claims of a claim list, at its virtual claims. -/
abbrev outOf (claims : List ColumnClaim) : List E :=
  (List.range keccakOutputWords).map fun w ↦ ((virtOf claims).map (·.value)).getD w 0

abbrev inOf (claims : List ColumnClaim) : List E :=
  (List.range keccakInputWords).map fun v ↦
    ((virtOf claims).map (·.value)).getD (keccakInw - keccakOut + v) 0

abbrev prevOfClaims (claims : List ColumnClaim) : List E :=
  (List.range keccakPrevWords.length).map fun p ↦
    ((virtOf claims).map (·.value)).getD (keccakPrev - keccakOut + p) 0

omit [Finite β] in
/-- **Before the shift, the doom carried in is the shift's precondition**: once both checks pass,
a candidate whose table gives the words the claims list, `KeccakValid`, and the claims off the
virtual columns, satisfies every claim. -/
theorem shiftPre_of_phasePre {Wire : β → ColumnClaim → Prop} {qk : β → ℕ → K}
    (hW : VirtualReading h Wire qk) {claims : List ColumnClaim} {hist : List Ev}
    (hpre : PhasePre h (C := C) Wire qk claims hist) (hok : VirtOk claims)
    (hidx : ((virtOf claims).map (·.value)).getD (keccakIdx - keccakOut) 0 =
      indexMle ((virtOf claims).headD default).point) :
    Doomed C (fun q ↦ ShiftClaims h (keccakO h qk q) (fun x v ↦ inWord h (qk q) x v)
        ((virtOf claims).headD default).point (outOf claims) (inOf claims) (prevOfClaims claims) ∧
      WordsZero (midDelta h (qk q)) h [] ∧
      ∀ c ∈ claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns), Wire q c) hist := by
  obtain ⟨pt, hpt, hv, hdoom⟩ := hpre
  have hp := virt_point hok hv
  intro q hq ⟨⟨hout, hin, hprev⟩, hz, hR⟩
  refine hdoom q hq ⟨fun c hc ↦ ?_, hz⟩
  by_cases hm : c.column ∈ keccakVirtualColumns
  · obtain ⟨j, hj, hcol, hcp, hcv⟩ := virt_mem hok hc hm
    obtain ⟨col, cpt, v⟩ := c
    simp only at hcol hcp hcv
    subst hcol hcp hcv
    rw [hp] at hout hin hprev hidx ⊢
    by_cases h35 : j < 35
    · refine hW.out q pt _ j hpt h35 ?_
      rw [hout j h35]
      simp [List.getD_eq_getElem?_getD, h35, show keccakOutputWords = 35 from rfl]
    · by_cases h64 : j < 64
      · have e := hW.prev q pt (((virtOf claims).map (·.value)).getD j 0) (j - 35) hpt
          (by simp [keccakPrevWords]; omega) ?_
        · rwa [show 35 + (j - 35) = j by omega] at e
        rw [hprev (j - 35) (by simp [keccakPrevWords]; omega)]
        simp [List.getD_eq_getElem?_getD, show j - 35 < keccakPrevWords.length by
          simp [keccakPrevWords]; omega, keccakPrev_sub, show 35 + (j - 35) = j by omega]
      · by_cases h65 : j = 64
        · subst h65
          exact hW.idx q pt _ hpt (by rwa [keccakIdx_sub] at hidx)
        · have e := hW.inw q pt (((virtOf claims).map (·.value)).getD j 0) (j - 65) hpt
            (by simp [keccakInputWords, keccakFlagCount]; omega) ?_
          · rwa [show 65 + (j - 65) = j by omega] at e
          rw [hin (j - 65) (by simp [keccakInputWords, keccakFlagCount]; omega)]
          simp [List.getD_eq_getElem?_getD, show j - 65 < keccakInputWords by
            simp [keccakInputWords, keccakFlagCount]; omega, keccakInw_sub,
            show 65 + (j - 65) = j by omega]
  · exact hR c (List.mem_filter.mpr ⟨hc, by simpa using hm⟩)

omit [Finite β] in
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

omit [Finite β] in
/-- **The Keccak reduction's precondition gives the shift's claims at its point**: the output's
claim under the words' bit weights is the output words' claim, the middle state's agreement under
them is the weighted agreement of its words, and the input words' claim is the same. -/
theorem shift_of_keccakPre (qk : β → ℕ → K) (q : β) {pt words : List E}
    {output inputs : List E × E} (hw : output.1 = keccakOutputWeights words)
    (hout : OutTrue h (qk q) pt output) (hmid : MidTrue h (qk q) pt output.1)
    (hin : InTrue h (qk q) pt inputs) :
    OutComb h (keccakO h qk q) pt words output.2 ∧
      InComb h (fun x v ↦ inWord h (qk q) x v) pt inputs.1 inputs.2 ∧
      MidComb h (midDelta h (qk q)) pt words := by
  refine ⟨?_, hin, ?_⟩
  · rw [OutTrue, hw, wSum_outputWeights] at hout
    exact hout
  · rw [MidTrue, hw, wSum_outputWeights, wSum_outputWeights] at hmid
    have e : ∀ w, midMle h (midDelta h (qk q)) w pt =
        stepMle h pt (fun x ↦ outWord (segState h (qk q) 0 12 x) w) -
          stepMle h pt (fun x ↦ outWord (inState h (qk q) 1 x) w) := fun w ↦ by
      simp only [midMle, stepMle, midDelta, mul_sub, Finset.sum_sub_distrib]
      rfl
    unfold MidComb
    simp only [e, mul_sub, Finset.sum_sub_distrib]
    rw [hmid, sub_self]

omit [Finite β] in
/-- **The honest side**: on a column whose committed middle state is twelve rounds of the input,
the shift's output claim is the reduction's output claim, and the middle state agrees. -/
theorem keccakPre_of_valid (col : ℕ → K) {pt words : List E} {output : List E × E}
    (hw : output.1 = keccakOutputWeights words)
    (hout : OutComb h (fun x w ↦ outWord (roundsFrom 12 12 (inState h col 1 x)) w) pt words
      output.2)
    (hreg : RegionValid h col) :
    OutTrue h col pt output ∧ MidTrue h col pt output.1 := by
  refine ⟨?_, ?_⟩
  · rw [OutTrue, hw, wSum_outputWeights]
    exact hout
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hreg x (Finset.mem_range.1 hx)]
    rfl

open Classical in
/-- **The Keccak phase's specification**, for `h = P + 4` steps' variables: from `PhasePre` to
`PhaseOut`, by the shift sumcheck (`shiftSpec`, lead `L₀·7/|E|`, each round `L₀·2/|E|`) and the
Keccak reduction (`gkrSpec`, lead `L₀/|E|`, the evaluation points `L₀·46/|E|` after their grinds,
every pack and position round `L₀·3/|E|`, `β`, `gamma` and the opening's rounds `L₀·2/|E|`). -/
noncomputable def keccakPhaseSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ L₀)
    (Wire : β → ColumnClaim → Prop) (qk : β → ℕ → K) (P : ℕ) (hW : VirtualReading (P + 4) Wire qk)
    (layout : Layout) (hτ : layout.tableLogHeights.getD opKeccak 0 = P + 4) (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * errE 46) ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * errE 3 ≤ εmax)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + (L₀ : ℝ≥0∞) * errE 2 ≤ εmax)
    (claims : List ColumnClaim) (hidx : IdxOk claims) :
    Spec (keccakPhaseClaims layout claims) (PhasePre (P + 4) (C := C) Wire qk claims)
      (PhaseOut (P + 4) (C := C) Wire qk) εmax ((L₀ : ℝ≥0∞) * errE 7) T :=
  have h2' : (L₀ : ℝ≥0∞) * errE 2 ≤ εmax := le_trans le_add_self h2
  have h1' : (L₀ : ℝ≥0∞) * errE 1 ≤ εmax :=
    le_trans (by gcongr; exact errE_mono (by norm_num)) h2'
  let point := ((virtOf claims).headD default).point
  let claims' := claims.filter fun c ↦ c.column ∉ keccakVirtualColumns
  let R := fun q ↦ ∀ c ∈ claims', Wire q c
  let O := keccakO (P + 4) qk
  let I := fun q x v ↦ inWord (P + 4) (qk q) x v
  let D := fun q ↦ midDelta (P + 4) (qk q)
  Spec.congr (keccakPhaseClaims_split layout claims).symm <|
  (Spec.require (εmax := εmax) (T := (L₀ : ℝ≥0∞) * errE 7)
      (Post := fun _ hh ↦ point.length = P + 4 ∧ Doomed C (fun q ↦
        ShiftClaims (P + 4) (O q) (I q) point (outOf claims) (inOf claims) (prevOfClaims claims) ∧
          WordsZero (D q) (P + 4) [] ∧ R q) hh)
      (fun _ hp hc ↦ ⟨by
        obtain ⟨pt, hpt, hv, -⟩ := hp
        show ((virtOf claims).headD default).point.length = P + 4
        rw [virt_point hc hv]; exact hpt,
        shiftPre_of_phasePre (P + 4) hW hp hc (idx_of_idxOk hc hidx)⟩)).bind' fun _ ↦
  if hn : point.length = P + 4 then
    ((shiftSpec (P + 4) (T := (L₀ : ℝ≥0∞) * errE 1) hst hcard R O I D hn (by simp) (by simp)
      (by simp) h1' h2').mono (fun _ hp ↦ hp.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind'
      fun s ↦
    if hs : s.1.length = P + 4 ∧ s.2.1.1.length = 1600 then
      Spec.congr (by rw [hτ]; rfl) <|
      ((gkrSpec (output := s.2.1) (inputs := s.2.2) hst hcard R qk P hs.1 hs.2 hT h46 h3 h2).mono
          (fun _ (hp : ShiftPost (P + 4) C O I D R s _) ↦ by
            obtain ⟨-, words, hwords, hd⟩ := hp
            exact Doomed.mono hd fun q ⟨ho, hm, hi, hR⟩ ↦
              (shift_of_keccakPre (P + 4) qk q (output := s.2.1) (inputs := s.2.2) hwords ho hm
                hi).imp id fun h' ↦ h'.imp id fun h'' ↦ ⟨h'', hR⟩)
          (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl).bind' fun r ↦
        (Spec.ret (Post := PhaseOut (P + 4) (C := C) Wire qk) (claims', r.1, r.2)).mono
          (fun _ ⟨hl1, hl2, hpost⟩ ↦
            ⟨⟨hl1, hl2⟩, fun q hq ⟨hcl, hsl⟩ ↦ hpost q hq ⟨hsl, hcl⟩⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else specOfFalse' fun _ (hp : ShiftPost (P + 4) C O I D R s _) ↦ hs ⟨hp.1, by
      obtain ⟨-, words, hwords, -⟩ := hp
      rw [hwords, keccakOutputWeights_length]⟩
  else specOfFalse' fun _ hp ↦ hn hp.1

end

end LeanVM.Protocol.KeccakGkr
