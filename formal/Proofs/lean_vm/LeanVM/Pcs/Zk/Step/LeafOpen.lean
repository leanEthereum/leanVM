module

public import LeanVM.Pcs.Zk.Step.IdealOpening
public import LeanVM.Pcs.Zk.Step.M1Defs

/-!
# The openings that leave a leaf not hidden

`LeafOpen`: the challenges of an opening that are not `good`, or for which some leaf of the tree
of level `0`, added to the opened positions or opened alone, makes the challenges `Bad`. Only the
third clause of `Bad` reads the positions (`good_queries`), so the set is the challenges that are
not good with, for some leaf, the out-of-domain point a zero of one of two lanes (`LaneZero`).

* `idealOpening_leafOpen_le`: the ideal opening meets `LeafOpen` with probability at most
  `goodError + leafError`, a union over the leaves.
* `everBad_leafBad`: a history that turns bad (`LeafBad`) has a mismatch or an opening all of
  whose completions are in `LeafOpen`, if the strategy follows it, each `announce` in it is
  answered by a point, and it opens the matrix `0` at leaves only.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The set -/

/-- **The third clause of `Bad`** at the out-of-domain point `z` and the positions `Q`: the
extension of the lane that vanishes on the points of `Q` is zero at the first coordinates of
`z`. -/
def LaneZero (z : List E) (Q : List Nat) : Prop :=
  mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) = 0

/-- The positions of `Q` that are leaves of a tree of a height, other than `leaf`. -/
def otherRows (height leaf : Nat) (Q : List Nat) : List Nat :=
  Q.filter fun q ↦ decide (q < 2 ^ height ∧ q ≠ leaf)

/-- **Some leaf makes the out-of-domain point a zero of its lane**: the positions `Q` are more
than `2^lowBits - 3`, or for some leaf of the tree of level `0` the point `z` is a zero of the
lane of the leaf alone or of the lane of the leaf with the other leaves of `Q`. -/
def LeafLane (n logInvRate : Nat) (z : List E) (Q : List Nat) : Prop :=
  ¬(Q.length + 3 ≤ 2 ^ lowBits) ∨
    ∃ leaf < 2 ^ (n - 4 + logInvRate), LaneZero z [leaf] ∨
      LaneZero z (leaf :: otherRows (n - 4 + logInvRate) leaf Q)

/-- **The challenges that leave a leaf not hidden**: those that are not `good`, and those of
`LeafLane`. -/
def LeafOpen (n logInvRate : Nat) (p : Vector E n) (z : List E) (coins : Level0Coins) : Prop :=
  ¬good n logInvRate p z coins ∨ LeafLane n logInvRate z coins.queries

/-- **Good challenges stay good at other positions**, if there are at most `2^lowBits - 2` and
the out-of-domain point is not a zero of their lane. -/
theorem good_queries {n logInvRate : Nat} {p : Vector E n} {z : List E} {coins : Level0Coins}
    (h : good n logInvRate p z coins) (Q : List Nat) (hQ : Q.length + 2 ≤ 2 ^ lowBits)
    (hz : ¬LaneZero z Q) : good n logInvRate p z { coins with queries := Q } := by
  obtain ⟨hp, hα, hlen, hαK, hzK, -, hbad⟩ := h
  refine ⟨hp, hα, hlen, hαK, hzK, hQ, fun e he hB ↦ ?_⟩
  rcases hB with hB | hB | hB
  · exact hbad e he (.inl hB)
  · exact hbad e he (.inr (.inl hB))
  · exact hz hB

/-! ## In the ideal opening -/

/-- **The leaves' term**: for each of the at most `2^30` leaves and each of the two attempts, the
out-of-domain point a zero of one of two lanes, `9 / 2^192` each. -/
noncomputable def leafError : ℝ := 2 ^ 36 / 2 ^ 192

/-- **Some leaf makes the out-of-domain point of the ideal opening a zero of its lane** with
probability at most `leafError`, on an admitted layout, for positions of which there are at most
`2^9 - 3`. -/
theorem idealOpening_leafLane_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening (fun _ z coins ↦ LeafLane n logInvRate z coins.queries) choose
        queries}[b] ≤ ENNReal.ofReal leafError := by
  classical
  have hn : lowBits ≤ n + 2 := by
    have := hvalid.2
    simp only [Zk.minVariables] at this
    simp only [lowBits]
    omega
  have hheight : n - 4 + logInvRate ≤ 30 := by
    have h2 := hvalid.1.2.1
    have h4 : logInvRate ≤ 4 := hvalid.1.2.2.2
    simp only [maxVariables] at h2
    omega
  rw [idealOpening_eq]
  refine (prEvent_bind_mono _ _ (fun w ↦ queries >>= fun positions ↦
      pure (LeafLane n logInvRate (List.ofFn w) positions)) fun w ↦
    prEvent_bind_le _ _ fun a _ ↦ le_rfl).trans ?_
  refine (prEvent_idealPoint_le _ _ _).trans ?_
  have hswap : prEvent (($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
        queries >>= fun positions ↦
          (pure (LeafLane n logInvRate (List.ofFn w) positions) : ProbComp Prop)) =
      prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
        (pure (LeafLane n logInvRate (List.ofFn w) positions) : ProbComp Prop)) :=
    prEvent_bind_bind_swap _ _ _
  have hone : prEvent (queries >>= fun positions ↦ ($ᵗ (Fin (n + 2) → E)) >>= fun w ↦
      (pure (LeafLane n logInvRate (List.ofFn w) positions) : ProbComp Prop)) ≤
        ((2 ^ (n - 4 + logInvRate) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (18 / 2 ^ 192) := by
    refine prEvent_bind_le _ _ fun positions hpos ↦ ?_
    have hlen : positions.length + 3 ≤ 2 ^ lowBits := hqueries positions hpos
    rw [bind_pure_comp]
    have hleaf : ∀ leaf ∈ Finset.range (2 ^ (n - 4 + logInvRate)),
        Pr{let w ← $ᵗ (Fin (n + 2) → E)}[LaneZero (List.ofFn w) [leaf] ∨
          LaneZero (List.ofFn w) (leaf :: otherRows (n - 4 + logInvRate) leaf positions)] ≤
          ENNReal.ofReal (18 / 2 ^ 192) := fun leaf _ ↦ by
      refine (prEvent_or_le _ _ _).trans ((add_le_add
        (prEvent_uniform_mleK_eq_zero_le hn _
          (vanishingLane_ne_zero_of_length [leaf] (by simp [lowBits])))
        (prEvent_uniform_mleK_eq_zero_le hn _
          (vanishingLane_ne_zero_of_length _ ?_))).trans ?_)
      · have := List.length_filter_le
          (fun q ↦ decide (q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)) positions
        simp only [List.length_cons, otherRows]
        omega
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine (le_of_eq (prEvent_congr _ _ _ fun w ↦ ?_)).trans
      ((prEvent_exists_finset_le_card_mul (Finset.range (2 ^ (n - 4 + logInvRate))) _ _
        hleaf).trans (le_of_eq (by rw [Finset.card_range])))
    rw [LeafLane, or_iff_right (not_not.mpr hlen)]
    simp only [Finset.mem_range]
  rw [hswap, show zkAttempts - 1 + 1 = 2 from rfl]
  refine (mul_le_mul' le_rfl hone).trans ?_
  rw [← ENNReal.ofReal_natCast 2, ← ENNReal.ofReal_natCast (2 ^ (n - 4 + logInvRate)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h30 : ((2 ^ (n - 4 + logInvRate) : ℕ) : ℝ) ≤ 2 ^ 30 := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hheight
  unfold leafError
  calc ((2 : ℕ) : ℝ) * (((2 ^ (n - 4 + logInvRate) : ℕ) : ℝ) * (18 / 2 ^ 192))
      ≤ ((2 : ℕ) : ℝ) * (2 ^ 30 * (18 / 2 ^ 192)) := by gcongr
    _ ≤ 2 ^ 36 / 2 ^ 192 := by norm_num

/-- **The ideal opening leaves a leaf not hidden** with probability at most
`goodError + leafError`, on an admitted layout, at a point that hides the data, for positions of
which there are at most `2^9 - 3`. -/
theorem idealOpening_leafOpen_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening (LeafOpen n logInvRate) choose queries}[b] ≤
      ENNReal.ofReal (goodError + leafError) := by
  have h := prEvent_or_le (idealDraws choose queries)
    (fun y ↦ ¬good n logInvRate y.1 y.2.1 y.2.2)
    (fun y ↦ LeafLane n logInvRate y.2.1 y.2.2.queries)
  have h0 : (0 : ℝ) ≤ goodError := by unfold goodError; positivity
  have h1 : (0 : ℝ) ≤ leafError := by unfold leafError; positivity
  rw [ENNReal.ofReal_add h0 h1]
  exact h.trans (add_le_add (idealOpening_not_good_le hvalid choose hchoose queries hqueries)
    (idealOpening_leafLane_le hvalid choose queries hqueries))

/-! ## The histories -/

/-- An opening all of whose completions are in a set is one for a larger set. -/
theorem Opened.mono {n : Nat} {B B' : Vector E n → List E → Level0Coins → Prop}
    {τ : GHistory n} (h : Opened B τ) (himp : ∀ p z coins, B p z coins → B' p z coins) :
    Opened B' τ := by
  obtain ⟨o, p, v, z', hmem, h⟩ := h
  exact ⟨o, p, v, z', hmem, fun coins hw ↦ himp _ _ _ (h coins hw)⟩

/-- A move of the script in the script's moves of a history is a move of the history. -/
theorem mem_of_mem_iopPart {n : Nat} {τ : GHistory n} {x : (q : Move Word) × q.Answer}
    (h : x ∈ iopPart τ) : (⟨.iop x.1, x.2⟩ : (q : GMove n) × q.Answer) ∈ τ := by
  rw [iopPart, List.mem_filterMap] at h
  obtain ⟨⟨q, a⟩, hmem, hx⟩ := h
  cases q with
  | plant => exact nomatch hx
  | announce o => exact nomatch hx
  | iop mv =>
    obtain rfl := Option.some.inj hx
    exact hmem

/-- **A history opens the matrix `0` at leaves only**, of a tree of a height. -/
def RowsBelow {n : Nat} (height : Nat) (τ : GHistory n) : Prop :=
  ∀ ps : List Nat, (⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer) ∈ τ →
    ∀ x ∈ ps, x < 2 ^ height

/-- **Each `announce` of a history is answered by a point.** -/
def Announced {n : Nat} (τ : GHistory n) : Prop :=
  ∀ (o : E) (r : Option (Vector E n × E × List E)),
    (⟨.announce o, r⟩ : (q : GMove n) × q.Answer) ∈ τ → r ≠ none

/-- **A history of the strategy with an accepted answer to `plant` has an `announce`.** -/
theorem announce_mem_of_plant {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategy pick logInvRate masks).Follows τ a →
        ∀ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ →
          (z.2.all fun x ↦ !inK x) = true →
            ∃ (o : E) (r : Option (Vector E n × E × List E)),
              (⟨.announce o, r⟩ : (q : GMove n) × q.Answer) ∈ τ
  | [], τ, a, hf, z, hz, _ => by
    rw [gameStrategy] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    exact absurd hz List.not_mem_nil
  | m :: rest, τ, a, hf, z, hz, hacc => by
    rw [gameStrategy] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z₀, rfl, hz₀⟩ := Rpm.Free.after_query_cons_iff.mp hf
      by_cases hacc₀ : (z₀.2.all fun x ↦ !inK x) = true
      · have hz' : (attemptMoves pick logInvRate m z₀.1).Follows τ' a := by
          simp only [hacc₀, ↓reduceIte] at hz₀
          exact hz₀
        rw [attemptMoves] at hz'
        cases τ' with
        | nil => exact absurd hz' Rpm.Free.not_follows_query_nil
        | cons y' τ'' =>
          obtain ⟨r, rfl, -⟩ := Rpm.Free.after_query_cons_iff.mp hz'
          exact ⟨_, r, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have hz' : (gameStrategy pick logInvRate rest).Follows τ' a := by
          simp only [hacc₀, Bool.false_eq_true, ↓reduceIte] at hz₀
          exact hz₀
        rcases List.mem_cons.mp hz with heq | hmem
        · obtain rfl : z = z₀ := eq_of_heq (Sigma.mk.inj heq).2
          exact absurd hacc hacc₀
        · obtain ⟨o, r, h⟩ := announce_mem_of_plant pick logInvRate rest τ' a hz' z hmem hacc
          exact ⟨o, r, List.mem_cons_of_mem _ h⟩

/-- **An accepted out-of-domain point with no good challenges for some leaf alone** gives a
mismatch or an opening all of whose completions are in `LeafOpen`, in a history that the strategy
follows and in which each `announce` is answered by a point. -/
theorem opened_of_plantClause {n logInvRate : Nat} {data : Vector K (2 ^ n)} {pick : Pick n}
    {masks : List (Vector K (2 ^ (n + 2)))} {τ : GHistory n}
    (hf : (gameStrategy pick logInvRate masks).Follows τ ()) (hann : Announced τ)
    {z : List E × List E} (hz : (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ)
    (hacc : (z.2.all fun x ↦ !inK x) = true) {leaf : Nat}
    (hleaf : leaf < 2 ^ (n - 4 + logInvRate))
    (hno : ¬∃ (p : Vector E n) (coins : Level0Coins),
      good n logInvRate p z.1 coins ∧ coins.queries = [leaf]) :
    Mismatch data τ ∨ Opened (LeafOpen n logInvRate) τ := by
  obtain ⟨o, r, hmem⟩ := announce_mem_of_plant pick logInvRate masks τ () hf z hz hacc
  rcases r with _ | ⟨p, v, z'⟩
  · exact absurd rfl (hann o none hmem)
  · by_cases hzz : z.1 = z'
    · refine .inr ⟨o, p, v, z', hmem, fun coins _ ↦ ?_⟩
      by_contra hB
      rw [LeafOpen, LeafLane, not_or, not_or, not_not, not_exists] at hB
      obtain ⟨hgood, -, hlane⟩ := hB
      have hl := hlane leaf
      rw [not_and, not_or] at hl
      exact hno ⟨p, { coins with queries := [leaf] },
        hzz ▸ good_queries hgood [leaf] (by simp [lowBits]) (hl hleaf).1, rfl⟩
    · exact .inl (.inr ⟨o, p, v, z', hmem, .inr ⟨z, hz, hacc, hzz⟩⟩)

/-- **An opening with no good challenges for some leaf that a prefix of the history does not
open** has all its completions in `LeafOpen`, in a history that opens the matrix `0` at leaves
only. -/
theorem opened_of_leafClause {n logInvRate : Nat} {τ' τ : GHistory n} (hp : τ' <+: τ)
    (hrows : RowsBelow (n - 4 + logInvRate) τ) {o : E} {p : Vector E n} {v : E} {z' : List E}
    (hmem : (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ') {leaf : Nat}
    (hleaf : leaf < 2 ^ (n - 4 + logInvRate)) (hop : ¬OpenedAt (iopPart τ') leaf)
    (hno : ¬∃ coins : Level0Coins,
      good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
        Within coins (iopPart τ') ∧
          ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf) :
    Opened (LeafOpen n logInvRate) τ := by
  refine ⟨o, p, v, z', hp.subset hmem, fun coins hw ↦ ?_⟩
  by_contra hB
  rw [LeafOpen, LeafLane, not_or, not_or, not_not, not_not, not_exists] at hB
  obtain ⟨hgood, hlen, hlane⟩ := hB
  have hl := hlane leaf
  rw [not_and, not_or] at hl
  have hw' := hw.of_prefix (iopPart_prefix hp)
  refine hno ⟨{ coins with queries := otherRows (n - 4 + logInvRate) leaf coins.queries },
    good_queries hgood _ ?_ (hl hleaf).2, ⟨hw'.1, hw'.2.1, fun ps hps x hx ↦ ?_⟩, fun q hq ↦ ?_⟩
  · have := List.length_filter_le
      (fun q ↦ decide (q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)) coins.queries
    simp only [List.length_cons, otherRows]
    omega
  · rw [otherRows, List.mem_filter, decide_eq_true_eq]
    exact ⟨hw'.2.2 ps hps x hx, hrows ps (hp.subset (mem_of_mem_iopPart hps)) x hx,
      fun h ↦ hop ⟨ps, hps, h ▸ hx⟩⟩
  · have h := (List.mem_filter.mp hq).2
    rwa [decide_eq_true_eq] at h

/-- **A history that turns bad for a leaf** (`LeafBad`) has a mismatch or an opening all of
whose completions are in `LeafOpen`, if the strategy follows it, each `announce` in it is
answered by a point, and it opens the matrix `0` at leaves only. -/
theorem everBad_leafBad {n logInvRate : Nat} {data : Vector K (2 ^ n)} {pick : Pick n}
    {masks : List (Vector K (2 ^ (n + 2)))} {τ : GHistory n}
    (hf : (gameStrategy pick logInvRate masks).Follows τ ()) (hann : Announced τ)
    (hrows : RowsBelow (n - 4 + logInvRate) τ)
    (h : Rpm.Free.EverBad (LeafBad logInvRate data) τ) :
    Mismatch data τ ∨ Opened (LeafOpen n logInvRate) τ := by
  obtain ⟨τ', hp, hbad | ⟨z, hz, hacc, leaf, hleaf, hno⟩ |
    ⟨o, p, v, z', hmem, leaf, hleaf, hop, hno⟩⟩ := h
  · rcases everBad_gBad ⟨τ', hp, hbad⟩ with h | h
    · exact .inl h
    · exact .inr (h.mono fun _ _ _ h ↦ .inl h)
  · exact opened_of_plantClause hf hann (hp.subset hz) hacc hleaf hno
  · exact .inr (opened_of_leafClause hp hrows hmem hleaf hop hno)

end LeanPcs.Zk

end
