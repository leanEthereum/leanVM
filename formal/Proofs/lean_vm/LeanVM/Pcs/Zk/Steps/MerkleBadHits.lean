module

public import LeanVM.Pcs.Zk.Steps.MerkleBadLeaf
public import LeanVM.Pcs.Ladder

/-!
# The hits of a history, and their bounds

What a query of `H`, or a matrix new at a move, must meet for a bad event of the Merkle-lazy
world, on the matrices the honest prover commits against a history's answers (`wordsAlong`):

* `GuessHit`: one of a list of guesses is the bytes of a row that the history does not open, of a
  matrix that the history opens within its level;
* `NewHit`: a row of a matrix new at the move is one of the guesses, another of its rows, or a
  row of an earlier matrix.

Given an event of the coins that the messages against the history's answers fix, each has
probability at most `2^-832` a guess and a leaf (`guessHit_le`, `newHit_le`), by the union bound
over `row_unpredictable`: the levels have at most `2^31` leaves in all.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

section Hits

variable (levels : List Level) (claims : List (List E × E)) {n : Nat} (input : ProverInput n)

/-- Row `x` of matrix `i` among the matrices the honest prover commits against the answers of a
history. -/
def rowAlong (history : History) (i x : Nat) : List K :=
  ((wordsAlong levels claims history input).getD i fun _ ↦ []) x

/-- The commitments of a history. -/
def commitsOf (history : History) : Nat :=
  (history.filter fun
    | ⟨.commit _, _⟩ => true
    | _ => false).length

/-- **A history opens matrix `i` within level `level`**: at leaves of the domain, at most `ω`
of them. -/
def OpensWell (history : History) (i : Nat) (level : Level) : Prop :=
  (∀ a ∈ openedOf history i, a < 2 ^ level.logDomain) ∧
    (openedOf history i).toFinset.card ≤ level.queries

/-- **A guess hits an unopened leaf**: one of the `guesses` is the bytes of a row of a matrix of
the levels, at a leaf of its domain that the history, which opens the matrix within its level,
does not open. -/
def GuessHit (history : History) (guesses : List Bytes) : Prop :=
  ∃ g ∈ guesses, ∃ i level x, levels[i]? = some level ∧ x < 2 ^ level.logDomain ∧
    OpensWell history i level ∧ x ∉ openedOf history i ∧
    (rowAlong levels claims input history i x).flatMap K.toBytes = g

/-- The matrices that are new at a move after a history: matrix `0` at the first move, and the
next matrix at a commitment. -/
def newAt (history : History) (q : Move Unit) : List Nat :=
  (if history.isEmpty then [0] else []) ++
    match q with
    | .commit _ => [commitsOf history + 1]
    | _ => []

/-- **A new matrix hits**: a matrix new at the move, which the history does not open, has a row at
a leaf of its domain whose bytes are one of the `guesses`, or that is another of its rows, or a
row of an earlier matrix. -/
def NewHit (history : History) (q : Move Unit) (guesses : List Bytes) : Prop :=
  ∃ j ∈ newAt history q, ∃ level x, levels[j]? = some level ∧ openedOf history j = [] ∧
    x < 2 ^ level.logDomain ∧
    ((rowAlong levels claims input history j x).flatMap K.toBytes ∈ guesses ∨
      (∃ x', x' < 2 ^ level.logDomain ∧ x' ≠ x ∧
        rowAlong levels claims input history j x = rowAlong levels claims input history j x') ∨
      ∃ i level' x', i < j ∧ levels[i]? = some level' ∧ x' < 2 ^ level'.logDomain ∧
        rowAlong levels claims input history j x = rowAlong levels claims input history i x')

end Hits

/-! ## Rows and their bytes -/

/-- **Rows with the same bytes are the same row.** -/
theorem flatMap_toBytes_injective :
    ∀ a b : List K, a.flatMap K.toBytes = b.flatMap K.toBytes → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by
    have h8 : (K.toBytes y).length = 8 := LeanVM.RpmVcv.wordBytes_len _
    have := congrArg List.length h
    rw [List.flatMap_cons, List.length_append, h8] at this
    simp at this
    omega
  | x :: a, [], h => by
    have h8 : (K.toBytes x).length = 8 := LeanVM.RpmVcv.wordBytes_len _
    have := congrArg List.length h
    rw [List.flatMap_cons, List.length_append, h8] at this
    simp at this
  | x :: a, y :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have hx8 : (K.toBytes x).length = 8 := LeanVM.RpmVcv.wordBytes_len _
    have hy8 : (K.toBytes y).length = 8 := LeanVM.RpmVcv.wordBytes_len _
    obtain ⟨h1, h2⟩ := List.append_inj h (hx8.trans hy8.symm)
    have hl : x.lane = y.lane := by
      rw [← LeanVM.RpmVcv.bytesLane_wordBytes_append x.lane [],
        ← LeanVM.RpmVcv.bytesLane_wordBytes_append y.lane []]
      exact congrArg (fun l ↦ LeanVM.RpmVcv.bytesLane (l ++ [])) h1
    rw [flatMap_toBytes_injective a b h2]
    cases x
    cases y
    simp_all

/-! ## The leaves of the levels -/

/-- **The leaves of the levels**: a matrix `i`, its level, and a leaf of its domain. -/
def leafSlots (levels : List Level) : List (Nat × Level × Nat) :=
  levels.zipIdx.flatMap fun il ↦ (List.range (2 ^ il.1.logDomain)).map fun x ↦ (il.2, il.1, x)

theorem mem_leafSlots {levels : List Level} {i : Nat} {level : Level} {x : Nat} :
    (i, level, x) ∈ leafSlots levels ↔ levels[i]? = some level ∧ x < 2 ^ level.logDomain := by
  simp only [leafSlots, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨l, k, hl, y, hy, rfl, rfl, rfl⟩
    exact ⟨hl, hy⟩
  · rintro ⟨hl, hx⟩
    exact ⟨level, i, hl, x, hx, rfl, rfl, rfl⟩

private theorem length_leafSlots_aux : ∀ (levels : List Level) (k : Nat),
    ((levels.zipIdx k).flatMap fun il ↦
      (List.range (2 ^ il.1.logDomain)).map fun x ↦ (il.2, il.1, x)).length =
      (levels.map fun level ↦ 2 ^ level.logDomain).sum
  | [], _ => rfl
  | level :: levels, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, length_leafSlots_aux levels (k + 1), List.map_cons, List.sum_cons]

/-- The levels have as many leaves as the sum of their domains. -/
theorem length_leafSlots (levels : List Level) :
    (leafSlots levels).length = (levels.map fun level ↦ 2 ^ level.logDomain).sum :=
  length_leafSlots_aux levels 0

/-- The levels of a valid shape have at most `2^31` leaves. -/
theorem length_leafSlots_le {shape : Shape} (hvalid : shape.Valid) {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) :
    (leafSlots levels).length ≤ 2 ^ 31 := by
  obtain ⟨levels', hl', hf⟩ := ladder_facts hvalid
  obtain rfl := Option.some.inj (hlevels.symm.trans hl')
  rw [length_leafSlots]
  exact hf.sum_domain_le

/-! ## The union bound given an event -/

/-- **The union bound over a list, given an event**: if, given `R`, each event of the list has
probability at most `ε`, then, given `R`, one of them holds with probability at most the length of
the list times `ε`. -/
theorem prEvent_and_exists_le {γ κ : Type} (mx : ProbComp γ) (R : γ → Prop) (L : List κ)
    (p : κ → γ → Prop) (ε : ℝ≥0∞)
    (h : ∀ k ∈ L, Pr{let c ← mx}[R c ∧ p k c] ≤ ε * Pr{let c ← mx}[R c]) :
    Pr{let c ← mx}[R c ∧ ∃ k ∈ L, p k c] ≤ L.length * ε * Pr{let c ← mx}[R c] := by
  refine (prEvent_mono mx _ (fun c ↦ ∃ k ∈ L, R c ∧ p k c)
    fun c ⟨hR, k, hk, hp⟩ ↦ ⟨k, hk, hR, hp⟩).trans ?_
  rw [mul_assoc]
  exact Common.Interactive.prEvent_exists_mem_list_le mx L (fun k c ↦ R c ∧ p k c) h

/-- An event that never holds, given `R`, is within any bound. -/
theorem prEvent_and_false_le {γ : Type} (mx : ProbComp γ) (R p : γ → Prop) (ε : ℝ≥0∞)
    (h : ∀ c, ¬p c) : Pr{let c ← mx}[R c ∧ p c] ≤ ε * Pr{let c ← mx}[R c] :=
  (prEvent_eq_zero_of_forall_not mx _ fun c hc ↦ h c hc.2).le.trans zero_le

/-- **The union bound over a list, given an event, with a bound for each**: given `R`, one of the
events holds with probability at most the sum of their bounds. -/
theorem prEvent_and_exists_le_sum {γ κ : Type} (mx : ProbComp γ) (R : γ → Prop) (L : List κ)
    (p : κ → γ → Prop) (ε : κ → ℝ≥0∞)
    (h : ∀ k ∈ L, Pr{let c ← mx}[R c ∧ p k c] ≤ ε k * Pr{let c ← mx}[R c]) :
    Pr{let c ← mx}[R c ∧ ∃ k ∈ L, p k c] ≤ (L.map ε).sum * Pr{let c ← mx}[R c] := by
  induction L with
  | nil =>
    exact (prEvent_eq_zero_of_forall_not mx _ fun c hc ↦ by
      obtain ⟨_, k, hk, _⟩ := hc
      exact absurd hk List.not_mem_nil).le.trans zero_le
  | cons k L ih =>
    refine (prEvent_mono mx _ (fun c ↦ (R c ∧ p k c) ∨ (R c ∧ ∃ k' ∈ L, p k' c))
      fun c hc ↦ ?_).trans ?_
    · obtain ⟨hR, k', hk', hp⟩ := hc
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact .inl ⟨hR, hp⟩
      · exact .inr ⟨hR, k', hk', hp⟩
    · rw [List.map_cons, List.sum_cons, add_mul]
      exact (prEvent_or_le _ _ _).trans (add_le_add (h k List.mem_cons_self)
        (ih fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')))

/-- The leaves of the domain of matrix `j`, none past the levels. -/
def domainOf (levels : List Level) (j : Nat) : Nat :=
  match levels[j]? with
  | some level => 2 ^ level.logDomain
  | none => 0

/-- The leaves of the matrices that are new at a move after a history. -/
def newSize (levels : List Level) (history : History) (q : Move Unit) : Nat :=
  ((newAt history q).map (domainOf levels)).sum

section Bounds

variable {shape : Shape} (hvalid : shape.Valid) {first : Level} {rest : List Level}
  (hlevels : ladder shape.n shape.logInvRate = some (first :: rest)) (claims : List (List E × E))
  (words : Vector K (2 ^ shape.n)) (history : History)
  (R : LaneRandomness K × List SwitchRandomness → Prop)
  (hR : ∀ c c' : LaneRandomness K × List SwitchRandomness,
    (coinsInput words c).WellFormed (first :: rest) →
    (coinsInput words c').WellFormed (first :: rest) →
    iopMessages (first :: rest) claims (answersOf history) (coinsInput words c) =
      iopMessages (first :: rest) claims (answersOf history) (coinsInput words c') →
    (R c ↔ R c'))

include hvalid hlevels hR

/-- **The bytes of a row are a given guess with probability at most `leafBound`**, given `R`:
`row_unpredictable` at the row with those bytes, for a row at a leaf `x` of the domain of matrix
`i`, outside `avoid`, the leaves that the history opens in the matrix and `avoid` being in the
domain and at most `ω` together. -/
theorem rowBytes_le (i : Nat) (level : Level) (hi : (first :: rest)[i]? = some level) (x : Nat)
    (hx : x < 2 ^ level.logDomain)
    (hdom : ∀ a ∈ openedOf history i, a < 2 ^ level.logDomain)
    (hcard : (openedOf history i).toFinset.card ≤ level.queries)
    (hxo : x ∉ openedOf history i) (g : Bytes) :
    Pr{let c ← (proverCoins shape).toProbComp}[R c ∧
        (rowAlong (first :: rest) claims (coinsInput words c) history i x).flatMap K.toBytes =
          g] ≤
      leafBound * Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
  classical
  by_cases hex : ∃ row : List K, row.flatMap K.toBytes = g
  · obtain ⟨row, hrow⟩ := hex
    refine le_trans (prEvent_mono _ _ _ fun c hc ↦ ?_)
      (row_unpredictable hvalid hlevels claims words history i level hi x hx []
        (by simpa using hdom) (by simpa using hcard) (by simpa using hxo) (fun _ ↦ row)
        (fun _ _ _ _ _ ↦ rfl) R hR)
    exact ⟨hc.1, flatMap_toBytes_injective _ _ (hc.2.trans hrow.symm)⟩
  · exact prEvent_and_false_le _ _ _ _ fun c hc ↦ hex ⟨_, hc⟩

/-- **A guess hits an unopened leaf with probability at most `2^31 leafBound` a guess**, given an
event `R` of the coins that the messages against the history's answers fix. -/
theorem guessHit_le (guesses : List Bytes) :
    Pr{let c ← (proverCoins shape).toProbComp}[R c ∧
        GuessHit (first :: rest) claims (coinsInput words c) history guesses] ≤
      ((guesses.length * 2 ^ 31 : Nat) : ℝ≥0∞) * leafBound *
        Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
  classical
  refine le_trans (prEvent_mono _ _ (fun c ↦ R c ∧ ∃ k ∈ guesses ×ˢ leafSlots (first :: rest),
      OpensWell history k.2.1 k.2.2.1 ∧ k.2.2.2 ∉ openedOf history k.2.1 ∧
        (rowAlong (first :: rest) claims (coinsInput words c) history k.2.1
          k.2.2.2).flatMap K.toBytes = k.1) fun c hc ↦ ?_) ?_
  · obtain ⟨hRc, g, hg, i, level, x, hi, hx, hwell, hxo, hrow⟩ := hc
    exact ⟨hRc, (g, i, level, x), List.mem_product.mpr ⟨hg, mem_leafSlots.mpr ⟨hi, hx⟩⟩, hwell,
      hxo, hrow⟩
  · refine le_trans (prEvent_and_exists_le _ R _ _ leafBound fun k hk ↦ ?_) ?_
    · obtain ⟨g, i, level, x⟩ := k
      obtain ⟨-, hslot⟩ := List.mem_product.mp hk
      obtain ⟨hi, hx⟩ := mem_leafSlots.mp hslot
      by_cases hgood : OpensWell history i level ∧ x ∉ openedOf history i
      · refine le_trans (prEvent_mono _ _ _ fun c hc ↦ ?_)
          (rowBytes_le hvalid hlevels claims words history R hR i level hi x hx hgood.1.1
            hgood.1.2 hgood.2 g)
        exact ⟨hc.1, hc.2.2.2⟩
      · exact prEvent_and_false_le _ _ _ _ fun c hc ↦ hgood ⟨hc.1, hc.2.1⟩
    · refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
      rw [List.length_product]
      exact_mod_cast Nat.mul_le_mul_left _ (length_leafSlots_le hvalid hlevels)

/-- **A new matrix hits with probability at most `leafBound` a leaf of the matrix and a guess or
a leaf of the levels**, given an event `R` of the coins that the messages against the history's
answers fix. -/
theorem newHit_le (q : Move Unit) (guesses : List Bytes) :
    Pr{let c ← (proverCoins shape).toProbComp}[R c ∧
        NewHit (first :: rest) claims (coinsInput words c) history q guesses] ≤
      ((newSize (first :: rest) history q * (guesses.length + 2 ^ 31) : Nat) : ℝ≥0∞) *
        leafBound * Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
  classical
  obtain ⟨levels', hl', hf⟩ := ladder_facts hvalid
  obtain rfl := Option.some.inj (hlevels.symm.trans hl')
  let ε : Nat → ℝ≥0∞ := fun j ↦
    ((domainOf (first :: rest) j * (guesses.length + 2 ^ 31) : Nat) : ℝ≥0∞) * leafBound
  have hsum : ∀ L : List Nat, (L.map ε).sum =
      (((L.map (domainOf (first :: rest))).sum * (guesses.length + 2 ^ 31) : Nat) : ℝ≥0∞) *
        leafBound := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      simp only [ε]
      push_cast
      ring
  unfold NewHit
  refine le_trans (prEvent_and_exists_le_sum _ R (newAt history q) _ ε fun j _ ↦ ?_)
    (le_of_eq (by rw [hsum]; rfl))
  rcases hj : (first :: rest)[j]? with _ | level
  · exact prEvent_and_false_le _ _ _ _ fun c hc ↦ by
      obtain ⟨level, _, hlevel, _⟩ := hc
      exact absurd hlevel (by simp)
  by_cases hop : openedOf history j = []
  swap
  · exact prEvent_and_false_le _ _ _ _ fun c hc ↦ by
      obtain ⟨_, _, _, hopen, _⟩ := hc
      exact hop hopen
  have hq : 1 ≤ level.queries := (hf.level_bounds level (List.mem_of_getElem? hj)).2.2.1
  refine le_trans (prEvent_mono _ _ (fun c ↦ R c ∧
      ∃ k ∈ List.range (2 ^ level.logDomain) ×ˢ
          (guesses.map Sum.inl ++ (leafSlots (first :: rest)).map Sum.inr),
        match k.2 with
        | .inl g =>
          (rowAlong (first :: rest) claims (coinsInput words c) history j k.1).flatMap
            K.toBytes = g
        | .inr slot => (slot.1 = j ∧ slot.2.2 ≠ k.1 ∨ slot.1 < j) ∧
          rowAlong (first :: rest) claims (coinsInput words c) history j k.1 =
            rowAlong (first :: rest) claims (coinsInput words c) history slot.1 slot.2.2)
    fun c hc ↦ ?_) ?_
  · obtain ⟨hRc, level', x, hlevel', -, hx, halt⟩ := hc
    obtain rfl : level = level' := Option.some.inj hlevel'
    refine ⟨hRc, ?_⟩
    rcases halt with hg | ⟨x', hx', hne, hrow⟩ | ⟨i, level'', x', hi, hlevel'', hx', hrow⟩
    · exact ⟨(x, .inl _), List.mem_product.mpr ⟨List.mem_range.mpr hx,
        List.mem_append_left _ (List.mem_map_of_mem hg)⟩, rfl⟩
    · exact ⟨(x, .inr (j, level, x')), List.mem_product.mpr ⟨List.mem_range.mpr hx,
        List.mem_append_right _ (List.mem_map_of_mem (mem_leafSlots.mpr ⟨hj, hx'⟩))⟩,
        .inl ⟨rfl, hne⟩, hrow⟩
    · exact ⟨(x, .inr (i, level'', x')), List.mem_product.mpr ⟨List.mem_range.mpr hx,
        List.mem_append_right _ (List.mem_map_of_mem (mem_leafSlots.mpr ⟨hlevel'', hx'⟩))⟩,
        .inr hi, hrow⟩
  · refine le_trans (prEvent_and_exists_le _ R _ _ leafBound fun k hk ↦ ?_) ?_
    · obtain ⟨x, alt⟩ := k
      obtain ⟨hx, halt⟩ := List.mem_product.mp hk
      have hx : x < 2 ^ level.logDomain := List.mem_range.mp hx
      rcases alt with g | ⟨i, level', x'⟩
      · exact rowBytes_le hvalid hlevels claims words history R hR j level hj x hx
          (by simp [hop]) (by simp [hop]) (by simp [hop]) g
      · have hslot : (i, level', x') ∈ leafSlots (first :: rest) := by
          rcases List.mem_append.mp halt with h | h
          · obtain ⟨_, _, h⟩ := List.mem_map.mp h
            exact absurd h (by simp)
          · obtain ⟨slot, hslot, h⟩ := List.mem_map.mp h
            exact (Sum.inr.inj h) ▸ hslot
        obtain ⟨hi, hx'⟩ := mem_leafSlots.mp hslot
        by_cases hij : i = j
        · subst hij
          obtain rfl : level' = level := Option.some.inj (hi.symm.trans hj)
          by_cases hne : x' ≠ x
          · refine le_trans (prEvent_mono _ _ _ fun c hc ↦ ?_)
              (row_unpredictable hvalid hlevels claims words history i level' hj x hx [x']
                (by simpa [hop] using hx') (by simpa [hop] using hq)
                (by simpa [hop] using fun h : x = x' ↦ hne h.symm)
                (fun W ↦ (W.getD i fun _ ↦ []) x') (fun W W' _ _ h ↦ h x' (by simp)) R hR)
            exact ⟨hc.1, hc.2.2⟩
          · exact prEvent_and_false_le _ _ _ _ fun c hc ↦ by
              rcases hc.1 with h | h
              · exact hne h.2
              · exact absurd h (lt_irrefl _)
        · by_cases hlt : i < j
          · refine le_trans (prEvent_mono _ _ _ fun c hc ↦ ?_)
              (row_unpredictable hvalid hlevels claims words history j level hj x hx []
                (by simp [hop]) (by simp [hop]) (by simp [hop])
                (fun W ↦ (W.getD i fun _ ↦ []) x') (fun W W' _ h _ ↦ by rw [h i hij]) R hR)
            exact ⟨hc.1, hc.2.2⟩
          · exact prEvent_and_false_le _ _ _ _ fun c hc ↦ by
              rcases hc.1 with h | h
              · exact hij h.1
              · exact hlt h
    · refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
      have hdom : domainOf (first :: rest) j = 2 ^ level.logDomain := by
        simp only [domainOf, hj]
      rw [List.length_product, List.length_range, List.length_append, List.length_map,
        List.length_map, hdom]
      exact_mod_cast Nat.mul_le_mul_left _
        (Nat.add_le_add_left (length_leafSlots_le hvalid hlevels) _)

end Bounds

end LeanPcs.Zk

end
