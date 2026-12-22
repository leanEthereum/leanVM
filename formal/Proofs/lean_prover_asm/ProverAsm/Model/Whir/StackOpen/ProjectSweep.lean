module

public import ProverAsm.Model.Whir.StackOpen.Project
public import ProverAsm.Model.Whir.StackOpen.Build
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# What a projection's sweeps compute

`Projection::feed` over a range of `len` blocks, a run of equal blocks sharing its dots and its
folds. After the blocks below `m`, pattern `p`'s dots are its table's dot with each active block
(`PatI`), and ring `k`'s `σ` with its pending fold weighted by its mass is
`Σ_{h<m} e_hi(h)·fold(block h)` (`RingI`): a pending dot or fold is that of the block before, which
a repeated block equals. `feed_spec`: after the sweeps every block is in, and after `flush` no fold
is pending (`flush_sigmas`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Arrays -/

theorem getD_setIfInBounds' {α : Type} (a : Array α) (i p : Nat) (x d : α) :
    (a.setIfInBounds i x).getD p d = if i = p ∧ i < a.size then x else a.getD p d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = p
  · subst h
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [h]

theorem getD_modify' {α : Type} (a : Array α) (i p : Nat) (f : α → α) (d : α) :
    (a.modify i f).getD p d = if i = p ∧ i < a.size then f (a.getD p d) else a.getD p d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = p
  · subst h
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [h]

/-- An invariant of a loop over `first..last`. -/
theorem foldl_range'_inv {σ : Type} (I : Nat → σ → Prop) (f : σ → Nat → σ) (first last : Nat)
    (hfl : first ≤ last) (step : ∀ h st, first ≤ h → h < last → I h st → I (h + 1) (f st h))
    (st : σ) (h0 : I first st) : I last ((List.range' first (last - first)).foldl f st) := by
  suffices key : ∀ n st, first + n ≤ last → I first st →
      I (first + n) ((List.range' first n).foldl f st) by
    have := key (last - first) st (by omega) h0
    rwa [Nat.add_sub_cancel' hfl] at this
  intro n
  induction n with
  | zero => intro st _ h; simpa using h
  | succ n ih =>
    intro st hn h
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Nat.one_mul, ← Nat.add_assoc]
    exact step _ _ (by omega) (by omega) (ih st (by omega) h)

/-! ## The invariants -/

section Sweep

variable (T : Terms) (words : Array K)

/-- Block `h` of the range. -/
abbrev blk (h : Nat) : Array K := blockOf T.lowVars words h

/-- Pattern `p`. -/
def patAt (p : Nat) : Pattern := T.patterns.getD p default

/-- Ring `k`. -/
def ringAt' (k : Nat) : Ring := T.rings.getD k default

/-- What pattern `p` has computed after the blocks below `m`. -/
structure PatI (P : Projection) (p m : Nat) : Prop where
  q : ∀ h < P.len, P.q.getD (p * P.len + h) 0 =
    if h < m ∧ (patAt T p).active.getD (P.start + h) false = true then
      lowDot (patAt T p).low (blk T words h) else 0
  dot : P.dots.getD p none = none ∨
    (0 < m ∧ P.dots.getD p none = some (lowDot (patAt T p).low (blk T words (m - 1))))

/-- Ring `k`'s pending fold weighted by its mass, at row `r`. -/
def pend (P : Projection) (k r : Nat) : E :=
  match P.folds.getD k none with
  | some f => f.getD r 0 * P.masses.getD k 0
  | none => 0

/-- What ring `k` has computed after the blocks below `m`. -/
structure RingI (P : Projection) (k m : Nat) : Prop where
  sum : ∀ r < rows, P.sigmas.getD (k * rows + r) 0 + pend P k r =
    ∑ h ∈ Finset.range m, (ringAt' T k).eHi.getD (P.start + h) 0 *
      (rowFold (ringAt' T k).fold (blk T words h)).getD r 0
  mass : P.folds.getD k none = none → P.masses.getD k 0 = 0
  fold : P.folds.getD k none = none ∨
    (0 < m ∧ P.folds.getD k none = some (rowFold (ringAt' T k).fold (blk T words (m - 1))))

/-- The shape of a projection over `len` blocks. -/
structure Shape (P : Projection) (start len : Nat) : Prop where
  hstart : P.start = start
  hlen : P.len = len
  q : P.q.size = len * T.patterns.length
  dots : P.dots.size = T.patterns.length
  sigmas : P.sigmas.size = rows * T.rings.length
  folds : P.folds.size = T.rings.length
  masses : P.masses.size = T.rings.length

/-- A repeated block equals the block before it. -/
def RepOk (isRepeat : Nat → Bool) (len : Nat) : Prop :=
  ∀ h, 0 < h → h < len → isRepeat h = true → blk T words h = blk T words (h - 1)

/-! ## A pattern's step -/

section PatStep

variable (isRepeat : Nat → Bool) (pattern : Pattern) (p : Nat) (P : Projection) (h : Nat)

/-- The dots after a block that is no repeat drops pattern `p`'s. -/
def dots0 : Array (Option E) := if isRepeat h then P.dots else P.dots.setIfInBounds p none

/-- The dot pattern `p` takes at block `h`. -/
def dotAt : E :=
  ((dots0 isRepeat p P h).getD p none).getD (lowDot pattern.low (blk T words h))

/-- The active block flag. -/
abbrev act : Bool := pattern.active.getD (P.start + h) false

theorem patStep_eq :
    P.patStep T words isRepeat pattern p h =
      if act pattern P h then
        let d := dotAt T words isRepeat pattern p P h
        let D := (dots0 isRepeat p P h).setIfInBounds p (some d)
        { P with dots := D, q := P.q.setIfInBounds (p * P.len + h) d }
      else { P with dots := dots0 isRepeat p P h } := by
  unfold Projection.patStep; rfl

end PatStep

theorem patStep_fields (isRepeat : Nat → Bool) (pattern : Pattern) (p : Nat) (P : Projection)
    (h : Nat) :
    (P.patStep T words isRepeat pattern p h).start = P.start ∧
    (P.patStep T words isRepeat pattern p h).len = P.len ∧
    (P.patStep T words isRepeat pattern p h).sigmas = P.sigmas ∧
    (P.patStep T words isRepeat pattern p h).folds = P.folds ∧
    (P.patStep T words isRepeat pattern p h).masses = P.masses := by
  rw [patStep_eq]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem patStep_sizes (isRepeat : Nat → Bool) (pattern : Pattern) (p : Nat) (P : Projection)
    (h : Nat) :
    (P.patStep T words isRepeat pattern p h).q.size = P.q.size ∧
    (P.patStep T words isRepeat pattern p h).dots.size = P.dots.size := by
  rw [patStep_eq]; unfold dots0; split <;> split <;> simp

/-- The pending dot at block `h`, after a block that is no repeat drops it: none, or block `h`'s;
so the dot taken is block `h`'s. -/
theorem dotAt_eq (isRepeat : Nat → Bool) (len : Nat) (hrep : RepOk T words isRepeat len)
    (p : Nat) (P : Projection) (hdsz : p < P.dots.size) (h : Nat) (hh : h < len)
    (hI : PatI T words P p h) :
    ((dots0 isRepeat p P h).getD p none = none ∨
      (dots0 isRepeat p P h).getD p none = some (lowDot (patAt T p).low (blk T words h))) ∧
    dotAt T words isRepeat (patAt T p) p P h = lowDot (patAt T p).low (blk T words h) := by
  have hD : (dots0 isRepeat p P h).getD p none = none ∨
      (dots0 isRepeat p P h).getD p none = some (lowDot (patAt T p).low (blk T words h)) := by
    unfold dots0
    by_cases hr : isRepeat h = true
    · rw [ite_eq_left hr]
      rcases hI.dot with hn | ⟨hpos, hs⟩
      · exact Or.inl hn
      · right
        rw [hs, hrep h hpos hh hr]
    · rw [ite_eq_right hr, getD_setIfInBounds', ite_eq_left ⟨rfl, hdsz⟩]
      exact Or.inl rfl
  refine ⟨hD, ?_⟩
  unfold dotAt
  rcases hD with hn | hs
  · rw [hn]; rfl
  · rw [hs]; rfl

theorem mul_add_ne (p p' len h h' : Nat) (hp : p ≠ p') (hh : h < len) (hh' : h' < len) :
    p * len + h ≠ p' * len + h' := by
  intro hc
  rcases Nat.lt_or_gt_of_ne hp with hl | hl
  · have : (p + 1) * len ≤ p' * len := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega
  · have : (p' + 1) * len ≤ p * len := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega

/-- **A pattern's step** takes it past block `h`. -/
theorem patStep_self (isRepeat : Nat → Bool) (start len : Nat) (hrep : RepOk T words isRepeat len)
    (p : Nat) (hp : p < T.patterns.length) (P : Projection) (hS : Shape T P start len)
    (h : Nat) (hh : h < len) (hI : PatI T words P p h) :
    PatI T words (P.patStep T words isRepeat (patAt T p) p h) p (h + 1) := by
  have hdsz : p < P.dots.size := by rw [hS.dots]; exact hp
  obtain ⟨hD, hd⟩ := dotAt_eq T words isRepeat len hrep p P hdsz h hh hI
  have hlen : P.len = len := hS.hlen
  have hidx : p * len + h < P.q.size := by
    rw [hS.q]
    have : (p + 1) * len ≤ T.patterns.length * len := Nat.mul_le_mul_right _ hp
    rw [Nat.succ_mul] at this; rw [Nat.mul_comm len]; omega
  have hd0sz : p < (dots0 isRepeat p P h).size := by
    unfold dots0; split <;> simp [hdsz]
  rw [patStep_eq]
  by_cases hact : act (patAt T p) P h = true
  · rw [ite_eq_left hact]
    constructor
    · intro h' hh'
      simp only at hh' ⊢
      rw [getD_setIfInBounds', hlen]
      by_cases he : h' = h
      · subst he
        rw [ite_eq_left ⟨rfl, hidx⟩, ite_eq_left ⟨by omega, hact⟩, hd]
      · rw [ite_eq_right (fun hc ↦ he (by omega)), ← hlen, hI.q h' hh', hlen]
        congr 1
        apply propext
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    · right
      refine ⟨by omega, ?_⟩
      simp only
      rw [getD_setIfInBounds', ite_eq_left ⟨rfl, hd0sz⟩, hd, Nat.add_sub_cancel]
  · rw [ite_eq_right hact]
    constructor
    · intro h' hh'
      simp only at hh' ⊢
      rw [hI.q h' hh']
      by_cases he : h' = h
      · subst he
        simp only [act] at hact
        simp [hact]
      · congr 1
        apply propext
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    · simp only
      rcases hD with hn | hs
      · exact Or.inl hn
      · exact Or.inr ⟨by omega, by rw [hs, Nat.add_sub_cancel]⟩

/-- A pattern's step leaves the other patterns. -/
theorem patStep_other (isRepeat : Nat → Bool) (start len : Nat) (p : Nat) (P : Projection)
    (hS : Shape T P start len) (h : Nat) (hh : h < len) (p' m : Nat) (hp' : p' ≠ p)
    (hI : PatI T words P p' m) :
    PatI T words (P.patStep T words isRepeat (patAt T p) p h) p' m := by
  have hlen : P.len = len := hS.hlen
  have hdots : ∀ (D : Array (Option E)) x,
      (D.setIfInBounds p x).getD p' none = D.getD p' none := by
    intro D x; rw [getD_setIfInBounds', ite_eq_right (fun hc ↦ hp' hc.1.symm)]
  have hrd : (dots0 isRepeat p P h).getD p' none = P.dots.getD p' none := by
    unfold dots0; split
    · rfl
    · exact hdots _ _
  rw [patStep_eq]
  split
  · constructor
    · intro h' hh'
      simp only at hh' ⊢
      rw [getD_setIfInBounds', ite_eq_right, hI.q h' hh']
      rintro ⟨hc, -⟩
      rw [hlen] at hc hh'
      exact mul_add_ne p p' len h h' (Ne.symm hp') hh hh' hc
    · simp only
      rw [hdots, hrd]; exact hI.dot
  · constructor
    · intro h' hh'
      exact hI.q h' hh'
    · simp only
      rw [hrd]; exact hI.dot

/-! ## `flush` -/

theorem flush_fields (P : Projection) :
    P.flush.start = P.start ∧ P.flush.len = P.len ∧ P.flush.q = P.q ∧ P.flush.dots = P.dots ∧
      P.flush.sigmas.size = P.sigmas.size ∧ P.flush.folds.size = P.folds.size ∧
      P.flush.masses.size = P.masses.size ∧ (∀ k, P.flush.folds.getD k none = none) ∧
      ∀ k, P.flush.masses.getD k 0 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, by simp [Projection.flush], by simp [Projection.flush], ?_, ?_⟩
  · simp only [Projection.flush]
    suffices ∀ (L : List Nat) (sig : Array E), (L.foldl (fun sigmas k ↦
        match P.folds.getD k none with
        | some folded => (List.range rows).foldl (fun sigmas r ↦
            sigmas.modify (k * rows + r) (· + folded.getD r 0 * P.masses.getD k 0)) sigmas
        | none => sigmas) sig).size = sig.size from this _ _
    intro L
    induction L with
    | nil => intro _; rfl
    | cons k L ih =>
      intro sig
      rw [List.foldl_cons, ih]
      split
      · generalize List.range rows = R
        induction R generalizing sig with
        | nil => rfl
        | cons r R ihR => rw [List.foldl_cons, ihR, Array.size_modify]
      · rfl
  · intro k
    simp only [Projection.flush, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases P.folds[k]? <;> rfl
  · intro k
    simp only [Projection.flush, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases P.masses[k]? <;> rfl

/-- **`flush`** adds each ring's pending fold weighted by its mass into its `σ`. -/
theorem flush_sigmas (P : Projection) (nR : Nat) (hs : P.sigmas.size = rows * nR)
    (hf : P.folds.size = nR) (k r : Nat) (hk : k < nR) (hr : r < rows) :
    P.flush.sigmas.getD (k * rows + r) 0 = P.sigmas.getD (k * rows + r) 0 + pend P k r := by
  -- the inner loop of fold `k0`
  have inner : ∀ (k0 : Nat) (f : Array E) (sig : Array E), k0 < nR → sig.size = rows * nR →
      ∀ n ≤ rows, ((List.range n).foldl (fun sigmas r ↦
        sigmas.modify (k0 * rows + r) (· + f.getD r 0 * P.masses.getD k0 0)) sig).size = sig.size ∧
      ∀ k' < nR, ∀ r' < rows,
        ((List.range n).foldl (fun sigmas r ↦
          sigmas.modify (k0 * rows + r) (· + f.getD r 0 * P.masses.getD k0 0)) sig).getD
            (k' * rows + r') 0 =
          sig.getD (k' * rows + r') 0 +
            if k' = k0 ∧ r' < n then f.getD r' 0 * P.masses.getD k0 0 else 0 := by
    intro k0 f sig hk0 hsz n hn
    induction n with
    | zero => exact ⟨rfl, fun _ _ _ _ ↦ by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [Array.size_modify, ih1], fun k' hk' r' hr' ↦ ?_⟩
      rw [getD_modify', ih1, hsz, ih2 k' hk' r' hr']
      have hlt : k0 * rows + n < rows * nR := by
        have : (k0 + 1) * rows ≤ nR * rows := Nat.mul_le_mul_right _ hk0
        rw [Nat.succ_mul] at this; rw [Nat.mul_comm rows]; omega
      by_cases he : k' = k0 ∧ r' = n
      · obtain ⟨rfl, rfl⟩ := he
        rw [ite_eq_left ⟨rfl, hlt⟩, ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩, add_zero]
      · have hne : k0 * rows + n ≠ k' * rows + r' := by
          intro hc
          by_cases hkk : k' = k0
          · subst hkk; exact he ⟨rfl, by omega⟩
          · exact mul_add_ne k0 k' rows n r' (Ne.symm hkk) (by unfold rows at *; omega) hr' hc
        rw [ite_eq_right (fun hc ↦ hne hc.1)]
        congr 1
        by_cases hk2 : k' = k0
        · subst hk2
          have : r' ≠ n := fun hc ↦ he ⟨rfl, hc⟩
          simp only [true_and]
          split_ifs <;> first | rfl | omega
        · simp [hk2]
  -- the outer loop
  have outer : ∀ n ≤ nR, ((List.range n).foldl (fun sigmas k ↦
      match P.folds.getD k none with
      | some folded => (List.range rows).foldl (fun sigmas r ↦
          sigmas.modify (k * rows + r) (· + folded.getD r 0 * P.masses.getD k 0)) sigmas
      | none => sigmas) P.sigmas).size = rows * nR ∧
      ∀ k' < nR, ∀ r' < rows, ((List.range n).foldl (fun sigmas k ↦
        match P.folds.getD k none with
        | some folded => (List.range rows).foldl (fun sigmas r ↦
            sigmas.modify (k * rows + r) (· + folded.getD r 0 * P.masses.getD k 0)) sigmas
        | none => sigmas) P.sigmas).getD (k' * rows + r') 0 =
        P.sigmas.getD (k' * rows + r') 0 + if k' < n then pend P k' r' else 0 := by
    intro n hn
    induction n with
    | zero => exact ⟨hs, fun _ _ _ _ ↦ by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · rename_i folded hfold
        obtain ⟨i1, i2⟩ := inner n folded _ (by omega) ih1 rows le_rfl
        refine ⟨by rw [i1, ih1], fun k' hk' r' hr' ↦ ?_⟩
        rw [i2 k' hk' r' hr', ih2 k' hk' r' hr', add_assoc]
        refine congrArg (P.sigmas.getD (k' * rows + r') 0 + ·) ?_
        rcases Nat.lt_or_ge k' n with hkl | hkl
        · rw [ite_eq_left hkl, ite_eq_right (by omega : ¬(k' = n ∧ r' < rows)), add_zero,
            ite_eq_left (by omega)]
        · by_cases hkn : k' = n
          · subst hkn
            rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hr'⟩, zero_add, ite_eq_left (by omega),
              pend, hfold]
          · rw [ite_eq_right (by omega), ite_eq_right (fun hc ↦ hkn hc.1), add_zero,
              ite_eq_right (by omega)]
      · rename_i hfold
        refine ⟨ih1, fun k' hk' r' hr' ↦ ?_⟩
        rw [ih2 k' hk' r' hr']
        refine congrArg (P.sigmas.getD (k' * rows + r') 0 + ·) ?_
        rcases Nat.lt_or_ge k' n with hkl | hkl
        · rw [ite_eq_left hkl, ite_eq_left (by omega)]
        · by_cases hkn : k' = n
          · subst hkn
            rw [ite_eq_right (by omega), ite_eq_left (by omega), pend, hfold]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have := (outer nR le_rfl).2 k hk r hr
  rw [ite_eq_left hk] at this
  simp only [Projection.flush]
  rw [hf]
  exact this

/-! ## A ring's step -/

/-- Ring `k` before its step at block `h`: past the blocks below `h`, its pending fold, if any,
block `h`'s. -/
def RingPre (P : Projection) (k h : Nat) : Prop :=
  RingI T words P k h ∧ (P.folds.getD k none = none ∨
    P.folds.getD k none = some (rowFold (ringAt' T k).fold (blk T words h)))

theorem ringAt_zero (block : Array K) (h : Nat) (P : Projection) (cols : Option (Array K))
    (ring : Ring) (k : Nat) (h0 : ring.eHi.getD (P.start + h) 0 = 0) :
    (Projection.ringAt block h (P, cols) (ring, k)).1 = P := by
  unfold Projection.ringAt; simp [h0]

theorem ringAt_some (block : Array K) (h : Nat) (P : Projection) (cols : Option (Array K))
    (ring : Ring) (k : Nat) (h0 : ring.eHi.getD (P.start + h) 0 ≠ 0) (f : Array E)
    (hf : P.folds.getD k none = some f) :
    (Projection.ringAt block h (P, cols) (ring, k)).1 =
      { P with masses := P.masses.modify k (· + ring.eHi.getD (P.start + h) 0) } := by
  unfold Projection.ringAt
  have hf' : ({ P with masses := P.masses.modify k (· + ring.eHi.getD (P.start + h) 0) } :
      Projection).folds.getD k none = some f := hf
  simp only [h0, beq_iff_eq, ↓reduceIte]
  rw [hf']

theorem ringAt_none (block : Array K) (h : Nat) (P : Projection) (cols : Option (Array K))
    (ring : Ring) (k : Nat) (h0 : ring.eHi.getD (P.start + h) 0 ≠ 0)
    (hf : P.folds.getD k none = none) :
    (Projection.ringAt block h (P, cols) (ring, k)).1 =
      { P with masses := P.masses.modify k (· + ring.eHi.getD (P.start + h) 0),
               folds := P.folds.set! k (some (rowFold ring.fold (cols.getD block))) } := by
  unfold Projection.ringAt
  have hf' : ({ P with masses := P.masses.modify k (· + ring.eHi.getD (P.start + h) 0) } :
      Projection).folds.getD k none = none := hf
  simp only [h0, beq_iff_eq, ↓reduceIte]
  rw [hf']

/-- **A ring's step** takes it past block `h`. -/
theorem ringAt_self (h : Nat) (block : Array K) (hblock : block = blk T words h) (P : Projection)
    (cols : Option (Array K)) (hcols : cols.getD block = block) (k : Nat) (hk : k < P.folds.size)
    (hm : k < P.masses.size) (hpre : RingPre T words P k h) :
    RingI T words (Projection.ringAt block h (P, cols) (ringAt' T k, k)).1 k (h + 1) := by
  obtain ⟨hI, hfold⟩ := hpre
  set e := (ringAt' T k).eHi.getD (P.start + h) 0 with he
  by_cases h0 : e = 0
  · rw [ringAt_zero _ _ _ _ _ _ h0]
    refine ⟨fun r hr ↦ ?_, hI.mass, ?_⟩
    · rw [hI.sum r hr, Finset.sum_range_succ, ← he, h0, zero_mul, add_zero]
    · rcases hfold with hn | hs
      · exact Or.inl hn
      · exact Or.inr ⟨by omega, by rw [hs, Nat.add_sub_cancel]⟩
  cases hf : P.folds.getD k none with
  | some f =>
    have hfe : f = rowFold (ringAt' T k).fold (blk T words h) := by
      rcases hfold with hn | hs
      · rw [hf] at hn; cases hn
      · rw [hf] at hs; exact Option.some.inj hs
    rw [ringAt_some _ _ _ _ _ _ h0 f hf]
    refine ⟨fun r hr ↦ ?_, fun hn ↦ absurd (hf.symm.trans hn) (by simp), Or.inr ⟨by omega, by
      rw [Nat.add_sub_cancel, ← hfe]; exact hf⟩⟩
    have := hI.sum r hr
    rw [pend, hf] at this
    show P.sigmas.getD (k * rows + r) 0 + pend { P with masses := P.masses.modify k (· + e) } k r = _
    rw [pend, show ({ P with masses := P.masses.modify k (· + e) } : Projection).folds = P.folds from rfl,
      hf]
    simp only
    rw [getD_modify', ite_eq_left ⟨rfl, hm⟩, Finset.sum_range_succ, ← this, ← he, hfe]
    ring
  | none =>
    have hm0 := hI.mass hf
    rw [ringAt_none _ _ _ _ _ _ h0 hf, hcols, hblock]
    have hset : (P.folds.set! k (some (rowFold (ringAt' T k).fold (blk T words h)))).getD k none =
        some (rowFold (ringAt' T k).fold (blk T words h)) := by
      rw [Array.set!, getD_setIfInBounds', ite_eq_left ⟨rfl, hk⟩]
    refine ⟨fun r hr ↦ ?_, fun hn ↦ absurd (hset.symm.trans hn) (by simp), Or.inr ⟨by omega, by
      rw [Nat.add_sub_cancel]; exact hset⟩⟩
    have := hI.sum r hr
    rw [pend, hf, add_zero] at this
    rw [pend]
    simp only
    rw [hset, getD_modify', ite_eq_left ⟨rfl, hm⟩, hm0, zero_add, Finset.sum_range_succ, ← this, ← he]
    simp only [mul_comm]

/-! ## The rings at a block -/

/-- `RingI` reads a projection's start, and its `σ`s, fold and mass at ring `k`. -/
theorem RingI.congr {P Q : Projection} {k m : Nat} (hI : RingI T words P k m)
    (hs : Q.start = P.start) (hsig : Q.sigmas = P.sigmas)
    (hf : Q.folds.getD k none = P.folds.getD k none) (hm : Q.masses.getD k 0 = P.masses.getD k 0) :
    RingI T words Q k m := by
  have hp : ∀ r, pend Q k r = pend P k r := by intro r; simp only [pend, hf, hm]
  refine ⟨fun r hr ↦ ?_, fun hn ↦ ?_, ?_⟩
  · rw [hsig, hp, hs]; exact hI.sum r hr
  · rw [hm]; exact hI.mass (hf.symm.trans hn)
  · rw [hf]; exact hI.fold

theorem RingPre.congr {P Q : Projection} {k h : Nat} (hI : RingPre T words P k h)
    (hs : Q.start = P.start) (hsig : Q.sigmas = P.sigmas)
    (hf : Q.folds.getD k none = P.folds.getD k none) (hm : Q.masses.getD k 0 = P.masses.getD k 0) :
    RingPre T words Q k h :=
  ⟨hI.1.congr T words hs hsig hf hm, by rw [hf]; exact hI.2⟩

/-- `PatI` reads a projection's start, length, dots of every block and pending dots. -/
theorem PatI.congr {P Q : Projection} {p m : Nat} (hI : PatI T words P p m) (hs : Q.start = P.start)
    (hl : Q.len = P.len) (hq : Q.q = P.q) (hd : Q.dots = P.dots) : PatI T words Q p m :=
  ⟨fun h hh ↦ by rw [hs, hl, hq]; exact hI.q h (by omega), by rw [hd]; exact hI.dot⟩

theorem ringAt_cols (block : Array K) (h : Nat) (P : Projection) (cols : Option (Array K))
    (ring : Ring) (k : Nat) :
    (Projection.ringAt block h (P, cols) (ring, k)).2 = cols ∨
      (Projection.ringAt block h (P, cols) (ring, k)).2 = some (cols.getD block) := by
  unfold Projection.ringAt
  simp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A ring's step leaves the projection but ring `k`'s fold and mass. -/
theorem ringAt_fields (block : Array K) (h : Nat) (P : Projection) (cols : Option (Array K))
    (ring : Ring) (k : Nat) :
    (Projection.ringAt block h (P, cols) (ring, k)).1.start = P.start ∧
    (Projection.ringAt block h (P, cols) (ring, k)).1.len = P.len ∧
    (Projection.ringAt block h (P, cols) (ring, k)).1.q = P.q ∧
    (Projection.ringAt block h (P, cols) (ring, k)).1.dots = P.dots ∧
    (Projection.ringAt block h (P, cols) (ring, k)).1.sigmas = P.sigmas ∧
    (Projection.ringAt block h (P, cols) (ring, k)).1.folds.size = P.folds.size ∧
    (Projection.ringAt block h (P, cols) (ring, k)).1.masses.size = P.masses.size ∧
    ∀ k', k' ≠ k →
      (Projection.ringAt block h (P, cols) (ring, k)).1.folds.getD k' none = P.folds.getD k' none ∧
      (Projection.ringAt block h (P, cols) (ring, k)).1.masses.getD k' 0 = P.masses.getD k' 0 := by
  by_cases h0 : ring.eHi.getD (P.start + h) 0 = 0
  · rw [ringAt_zero _ _ _ _ _ _ h0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  cases hf : P.folds.getD k none with
  | some f =>
    rw [ringAt_some _ _ _ _ _ _ h0 f hf]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Array.size_modify .., fun k' hk' ↦ ⟨rfl, ?_⟩⟩
    simp only
    rw [getD_modify', ite_eq_right (fun hc ↦ hk' hc.1.symm)]
  | none =>
    rw [ringAt_none _ _ _ _ _ _ h0 hf]
    refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [Array.set!], Array.size_modify .., fun k' hk' ↦
      ⟨?_, ?_⟩⟩
    · simp only
      rw [Array.set!, getD_setIfInBounds', ite_eq_right (fun hc ↦ hk' hc.1.symm)]
    · simp only
      rw [getD_modify', ite_eq_right (fun hc ↦ hk' hc.1.symm)]

/-- The fold over the rings at block `h`, after the first `j`: the projection but the rings' folds
and masses unchanged, the block's words taken, rings below `j` past block `h`, the others
before it. -/
def RingsAt (h : Nat) (P : Projection) (j : Nat) (st : Projection × Option (Array K)) : Prop :=
  st.1.start = P.start ∧ st.1.len = P.len ∧ st.1.q = P.q ∧ st.1.dots = P.dots ∧
  st.1.sigmas = P.sigmas ∧ st.1.folds.size = P.folds.size ∧ st.1.masses.size = P.masses.size ∧
  st.2.getD (blk T words h) = blk T words h ∧
  (∀ k < j, RingI T words st.1 k (h + 1)) ∧
  ∀ k, j ≤ k → k < T.rings.length → RingPre T words st.1 k h

theorem ringsAt_step (h : Nat) (P : Projection) (hfs : P.folds.size = T.rings.length)
    (hms : P.masses.size = T.rings.length) (j : Nat) (hj : j < T.rings.length)
    (st : Projection × Option (Array K)) (hI : RingsAt T words h P j st) :
    RingsAt T words h P (j + 1)
      (Projection.ringAt (blk T words h) h st (T.rings[j], j)) := by
  obtain ⟨Q, cols⟩ := st
  obtain ⟨hs, hl, hq, hd, hsig, hfz, hmz, hcols, hlow, hhigh⟩ := hI
  have hr : T.rings[j] = ringAt' T j := by simp [ringAt', List.getD_eq_getElem?_getD, hj]
  rw [hr]
  obtain ⟨hs', hl', hq', hd', hsig', hfz', hmz', hoth⟩ :=
    ringAt_fields (blk T words h) h Q cols (ringAt' T j) j
  refine ⟨hs'.trans hs, hl'.trans hl, hq'.trans hq, hd'.trans hd, hsig'.trans hsig,
    hfz'.trans hfz, hmz'.trans hmz, ?_, fun k hk ↦ ?_, fun k hk hkR ↦ ?_⟩
  · rcases ringAt_cols (blk T words h) h Q cols (ringAt' T j) j with hc | hc <;> rw [hc]
    · exact hcols
    · rw [hcols]; rfl
  · by_cases hkj : k = j
    · subst hkj
      exact ringAt_self T words h _ rfl Q cols hcols k (by simp at hfz; omega)
        (by simp at hmz; omega) (hhigh k le_rfl hj)
    · exact (hlow k (by omega)).congr T words hs' hsig' (hoth k hkj).1 (hoth k hkj).2
  · exact (hhigh k (by omega) hkR).congr T words hs' hsig' (hoth k (by omega)).1 (hoth k (by omega)).2

/-- **The rings at block `h`** take every ring past it, a repeated block keeping the pending folds
of the block before, which it equals. -/
theorem ringBlock_spec (isRepeat : Nat → Bool) (start len : Nat) (hrep : RepOk T words isRepeat len)
    (P : Projection) (hS : Shape T P start len) (h : Nat) (hh : h < len)
    (hI : ∀ k < T.rings.length, RingI T words P k h) :
    Shape T (P.ringBlock T words isRepeat h) start len ∧
    (P.ringBlock T words isRepeat h).q = P.q ∧ (P.ringBlock T words isRepeat h).dots = P.dots ∧
    ∀ k < T.rings.length, RingI T words (P.ringBlock T words isRepeat h) k (h + 1) := by
  -- the projection before the rings' fold
  have hpre : ∃ P0 : Projection, (if isRepeat h then P else P.flush) = P0 ∧ P0.start = P.start ∧
      P0.len = P.len ∧ P0.q = P.q ∧ P0.dots = P.dots ∧ P0.sigmas.size = P.sigmas.size ∧
      P0.folds.size = P.folds.size ∧ P0.masses.size = P.masses.size ∧
      ∀ k < T.rings.length, RingPre T words P0 k h := by
    refine ⟨_, rfl, ?_⟩
    by_cases hr : isRepeat h = true
    · rw [ite_eq_left hr]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk ↦ ⟨hI k hk, ?_⟩⟩
      rcases (hI k hk).fold with hn | ⟨hpos, hs⟩
      · exact Or.inl hn
      · right; rw [hs, hrep h hpos hh hr]
    · rw [ite_eq_right hr]
      obtain ⟨hs, hl, hq, hd, hsz, hfz, hmz, hfn, hmn⟩ := flush_fields P
      refine ⟨hs, hl, hq, hd, hsz, hfz, hmz, fun k hk ↦ ⟨⟨fun r hr' ↦ ?_, fun _ ↦ hmn k, Or.inl (hfn k)⟩,
        Or.inl (hfn k)⟩⟩
      have hp0 : pend P.flush k r = 0 := by rw [pend, hfn]
      rw [hp0, add_zero, flush_sigmas P T.rings.length hS.sigmas hS.folds k r hk hr', hs]
      exact (hI k hk).sum r hr'
  obtain ⟨P0, hP0, hs0, hl0, hq0, hd0, hsz0, hfz0, hmz0, hpre0⟩ := hpre
  have hinv := foldl_zipIdx_inv T.rings (RingsAt T words h P0) (Projection.ringAt (blk T words h) h)
    (fun j hj st hI ↦ ringsAt_step T words h P0 (hfz0.trans hS.folds) (hmz0.trans hS.masses) j hj st hI)
    (P0, none) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero _),
      fun k _ hk ↦ hpre0 k hk⟩
  unfold Projection.ringBlock
  simp only
  rw [hP0]
  obtain ⟨hs1, hl1, hq1, hd1, hsig1, hfz1, hmz1, -, hlow, -⟩ := hinv
  refine ⟨⟨by rw [hs1, hs0, hS.hstart], by rw [hl1, hl0, hS.hlen], by rw [hq1, hq0, hS.q],
    by rw [hd1, hd0, hS.dots], by rw [hsig1, hsz0, hS.sigmas], by rw [hfz1, hfz0, hS.folds],
    by rw [hmz1, hmz0, hS.masses]⟩, hq1.trans hq0, hd1.trans hd0, hlow⟩

/-! ## A sweep -/

/-- After the blocks below `m`: the shape, every pattern and every ring. -/
def SweepI (start len : Nat) (P : Projection) (m : Nat) : Prop :=
  Shape T P start len ∧ (∀ p < T.patterns.length, PatI T words P p m) ∧
    ∀ k < T.rings.length, RingI T words P k m

theorem patStep_shape (isRepeat : Nat → Bool) (pattern : Pattern) (p : Nat) (P : Projection)
    (start len h : Nat) (hS : Shape T P start len) :
    Shape T (P.patStep T words isRepeat pattern p h) start len := by
  obtain ⟨hs, hl, hsig, hf, hm⟩ := patStep_fields T words isRepeat pattern p P h
  obtain ⟨hq, hd⟩ := patStep_sizes T words isRepeat pattern p P h
  exact ⟨hs.trans hS.hstart, hl.trans hS.hlen, hq.trans hS.q, hd.trans hS.dots,
    by rw [hsig, hS.sigmas], by rw [hf, hS.folds], by rw [hm, hS.masses]⟩

/-- Pattern `j`'s pass over `first..last`, the patterns below `j` done. -/
theorem patternPass_spec (isRepeat : Nat → Bool) (start len : Nat) (hrep : RepOk T words isRepeat len)
    (first last : Nat) (hfl : first ≤ last) (hlast : last ≤ len) (j : Nat) (hj : j < T.patterns.length)
    (P : Projection) (hS : Shape T P start len)
    (hlow : ∀ p < j, PatI T words P p last) (hhigh : ∀ p, j ≤ p → p < T.patterns.length → PatI T words P p first)
    (hR : ∀ k < T.rings.length, RingI T words P k first) :
    let Q := P.patternPass T words isRepeat first last (T.patterns[j], j)
    Shape T Q start len ∧ (∀ p < j + 1, PatI T words Q p last) ∧
      (∀ p, j + 1 ≤ p → p < T.patterns.length → PatI T words Q p first) ∧
      ∀ k < T.rings.length, RingI T words Q k first := by
  have hpat : T.patterns[j] = patAt T j := by simp [patAt, List.getD_eq_getElem?_getD, hj]
  simp only [Projection.patternPass, hpat]
  refine foldl_range'_inv (fun h Q ↦ Shape T Q start len ∧ (∀ p < j + 1, PatI T words Q p (if p = j then h else last)) ∧
      (∀ p, j + 1 ≤ p → p < T.patterns.length → PatI T words Q p first) ∧
      ∀ k < T.rings.length, RingI T words Q k first) _ first last hfl ?_ P
    ⟨hS, fun p hp ↦ ?_, fun p hp hpl ↦ hhigh p (by omega) hpl, hR⟩ |>.imp id fun ⟨hl, hh, hr⟩ ↦
      ⟨fun p hp ↦ by simpa using hl p hp, hh, hr⟩
  · rintro h Q hh1 hh2 ⟨hQS, hQl, hQh, hQR⟩
    obtain ⟨hs, -, hsig, hf, hm⟩ := patStep_fields T words isRepeat (patAt T j) j Q h
    refine ⟨patStep_shape T words isRepeat _ j Q start len h hQS, fun p hp ↦ ?_,
      fun p hp hpl ↦ patStep_other T words isRepeat start len j Q hQS h (by omega) p first (by omega)
        (hQh p hp hpl), fun k hk ↦ (hQR k hk).congr T words hs hsig (by rw [hf]) (by rw [hm])⟩
    by_cases hpj : p = j
    · subst hpj
      have := hQl p hp
      rw [ite_eq_left rfl] at this ⊢
      exact patStep_self T words isRepeat start len hrep p hj Q hQS h (by omega) this
    · have := hQl p hp
      rw [ite_eq_right hpj] at this ⊢
      exact patStep_other T words isRepeat start len j Q hQS h (by omega) p last hpj this
  · by_cases hpj : p = j
    · subst hpj; rw [ite_eq_left rfl]; exact hhigh p le_rfl hj
    · rw [ite_eq_right hpj]; exact hlow p (by omega)

/-- **A sweep** takes every pattern and every ring past its blocks. -/
theorem sweepStep_spec (isRepeat : Nat → Bool) (start len : Nat) (hrep : RepOk T words isRepeat len)
    (P : Projection) (s : Nat) (hs : s * sweep ≤ len) (hI : SweepI T words start len P (s * sweep)) :
    SweepI T words start len (P.sweepStep T words isRepeat len s) (min (s * sweep + sweep) len) := by
  obtain ⟨hS, hP, hR⟩ := hI
  set first := s * sweep
  set last := min (first + sweep) len
  have hfl : first ≤ last := by omega
  have hlast : last ≤ len := by omega
  -- the patterns' passes
  obtain ⟨hS1, hP1, -, hR1⟩ := foldl_zipIdx_inv T.patterns
    (fun j Q ↦ Shape T Q start len ∧ (∀ p < j, PatI T words Q p last) ∧
      (∀ p, j ≤ p → p < T.patterns.length → PatI T words Q p first) ∧
      ∀ k < T.rings.length, RingI T words Q k first)
    (Projection.patternPass T words isRepeat first last)
    (fun j hj Q ⟨hQS, hQl, hQh, hQR⟩ ↦
      patternPass_spec T words isRepeat start len hrep first last hfl hlast j hj Q hQS hQl hQh hQR) P
    ⟨hS, fun p hp ↦ absurd hp (Nat.not_lt_zero _), fun p _ hp ↦ hP p hp, hR⟩
  -- the rings' pass
  unfold Projection.sweepStep
  simp only
  generalize T.patterns.zipIdx.foldl (Projection.patternPass T words isRepeat first last) P = Q
    at hS1 hP1 hR1
  obtain ⟨hS2, hP2, hR2⟩ := foldl_range'_inv (fun h Q' ↦ Shape T Q' start len ∧
      (∀ p < T.patterns.length, PatI T words Q' p last) ∧ ∀ k < T.rings.length, RingI T words Q' k h)
    (Projection.ringBlock T words isRepeat) first last hfl (fun h Q' hh1 hh2 ⟨hQS, hQP, hQR⟩ ↦ by
      obtain ⟨hS', hq', hd', hR'⟩ := ringBlock_spec T words isRepeat start len hrep Q' hQS h (by omega) hQR
      exact ⟨hS', fun p hp ↦ (hQP p hp).congr T words (hS'.hstart.trans hQS.hstart.symm)
        (hS'.hlen.trans hQS.hlen.symm) hq' hd', hR'⟩) Q ⟨hS1, hP1, hR1⟩
  exact ⟨hS2, hP2, hR2⟩

/-- **The sweeps**: after `feed`, every block of the range is in. -/
theorem feed_spec (start len : Nat) (repeats : Array Bool)
    (hw : words.size = len * 2 ^ T.lowVars)
    (hrep : RepOk T words (fun h ↦ repeats.getD h false) len) :
    SweepI T words start len ((Projection.new T start len).feed T words repeats) len := by
  have hn : words.size / 2 ^ T.lowVars = len := by rw [hw, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  unfold Projection.feed
  simp only [hn]
  rw [List.range_eq_range']
  have key := foldl_range'_inv (fun s Q ↦ SweepI T words start len Q (min (s * sweep) len))
    (Projection.sweepStep T words (fun h ↦ repeats.getD h false) len) 0 ((len + sweep - 1) / sweep)
    (Nat.zero_le _) (fun s Q _ hs hI ↦ by
      have hsl : s * sweep < len := by unfold sweep at *; omega
      rw [Nat.min_eq_left hsl.le] at hI
      have := sweepStep_spec T words _ start len hrep Q s hsl.le hI
      rwa [Nat.succ_mul])
    (Projection.new T start len) ?_
  · rw [Nat.sub_zero] at key
    rwa [Nat.min_eq_right (by unfold sweep; omega)] at key
  · rw [Nat.zero_mul, Nat.min_eq_left (Nat.zero_le _)]
    refine ⟨⟨rfl, rfl, by simp [Projection.new], by simp [Projection.new], by simp [Projection.new],
      by simp [Projection.new], by simp [Projection.new]⟩, fun p _ ↦ ⟨fun h _ ↦ ?_, Or.inl ?_⟩,
      fun k _ ↦ ⟨fun r _ ↦ ?_, fun _ ↦ ?_, Or.inl ?_⟩⟩
    · simp [Projection.new, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    · simp [Projection.new, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    · have hf : (Projection.new T start len).folds.getD k none = none := by
        simp [Projection.new, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
      simp only [pend, hf, add_zero, Finset.range_zero, Finset.sum_empty]
      simp [Projection.new, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    · simp [Projection.new, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    · simp [Projection.new, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

end Sweep

/-- **What the sweeps need of the terms**, which `initial_basis` builds: every claim is in exactly
one pattern, whose table is the claim's; a block where a claim's `γ` is nonzero is active in its
pattern and inside its range; ring `i`'s terms start at `nClaims + 192·i`. -/
structure SweepOk (T : Terms) : Prop where
  perm : (T.patterns.flatMap Pattern.claims).Perm (List.range T.ranges.length)
  low : ∀ p ∈ T.patterns, ∀ c ∈ p.claims, p.low = T.lowOf c
  active : ∀ p ∈ T.patterns, ∀ c ∈ p.claims, ∀ h < T.nBlocks, T.gammaAt c h ≠ 0 →
    p.active.getD h false = true
  range : ∀ c < T.ranges.length, ∀ h < T.nBlocks, T.gammaAt c h ≠ 0 →
    (T.ranges.getD c (0, 0)).1 ≤ h ∧ h < (T.ranges.getD c (0, 0)).2
  first : ∀ i < T.rings.length, (T.rings.getD i default).first = T.ranges.length + degreeE * i

end ProverAsm.Model.Whir.StackOpen

end
