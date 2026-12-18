module

public import LeanVM.Pcs.Zk.Stop.IdealEvent
public import LeanVM.Pcs.Zk.Step.M1Defs

/-!
# The openings that leave a leaf not hidden

`LeafOpen` (`Stop/IdealEvent.lean`): the challenges of an opening that no good challenges
complete, or for which some leaf of the tree of level `0`, added to the opened positions or
opened alone, makes the challenges `Bad`.

* `everBad_leafBad`: a history that turns bad (`LeafBad`) has a mismatch or an opening whose
  challenges are in `LeafOpen`, if the strategy follows it, each `announce` in it is answered by
  a point, and it opens the matrix `0` at leaves only.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The histories -/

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
mismatch or an opening whose challenges are in `LeafOpen`, in a history that the stopped
strategy follows and in which each `announce` is answered by a point. -/
theorem opened_of_plantClause {n logInvRate : Nat} {data : Vector K (2 ^ n)} {pick : Pick n}
    {masks : List (Vector K (2 ^ (n + 2)))} {τ : GHistory n}
    (hf : (gameStrategy pick logInvRate masks).Follows τ ()) (hann : Announced τ)
    {z : List E × List E} (hz : (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ)
    (hacc : (z.2.all fun x ↦ !inK x) = true) {leaf : Nat}
    (hleaf : leaf < 2 ^ (n - 4 + logInvRate))
    (hno : ¬∃ (p : Vector E n) (coins : Level0Coins),
      good n logInvRate p z.1 coins ∧ coins.queries = [leaf]) :
    Mismatch data τ ∨ OpenedIn (LeafOpen n logInvRate) τ := by
  obtain ⟨o, r, hmem⟩ := announce_mem_of_plant pick logInvRate masks τ () hf z hz hacc
  rcases r with _ | ⟨p, v, z'⟩
  · exact absurd rfl (hann o none hmem)
  · by_cases hzz : z.1 = z'
    · refine .inr ⟨o, p, v, z', hmem, ?_⟩
      by_contra hB
      rw [LeafOpen, LeafLane, not_or, not_or, not_not, not_not, not_exists] at hB
      obtain ⟨⟨coins, -, hgood⟩, -, hlane⟩ := hB
      have hl := hlane leaf
      rw [not_and, not_or] at hl
      exact hno ⟨p, { coins with queries := [leaf] },
        hzz ▸ good_queries hgood [leaf] (by simp [lowBits]) (hl hleaf).1, rfl⟩
    · exact .inl (.inr ⟨o, p, v, z', hmem, .inr ⟨z, hz, hacc, hzz⟩⟩)

/-- **An opening with no good challenges for some leaf that a prefix of the history does not
open** has its challenges in `LeafOpen`, in a history that opens the matrix `0` at leaves
only. -/
theorem opened_of_leafClause {n logInvRate : Nat} {τ' τ : GHistory n} (hp : τ' <+: τ)
    (hrows : RowsBelow (n - 4 + logInvRate) τ) {o : E} {p : Vector E n} {v : E} {z' : List E}
    (hmem : (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ') {leaf : Nat}
    (hleaf : leaf < 2 ^ (n - 4 + logInvRate)) (hop : ¬OpenedAt (iopPart τ') leaf)
    (hno : ¬∃ coins : Level0Coins,
      good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
        Within coins (iopPart τ') ∧
          ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf) :
    OpenedIn (LeafOpen n logInvRate) τ := by
  refine ⟨o, p, v, z', hp.subset hmem, ?_⟩
  by_contra hB
  rw [LeafOpen, LeafLane, not_or, not_or, not_not, not_not, not_exists] at hB
  obtain ⟨⟨coins, hcomp, hgood⟩, hlen, hlane⟩ := hB
  have hq : coins.queries = (coinsOf (iopPart τ)).queries := hcomp.2.1
  have hl := hlane leaf
  rw [not_and, not_or] at hl
  have hw' := (within_of_completes hcomp).of_prefix (iopPart_prefix hp)
  have hlen' : coins.queries.length + 3 ≤ 2 ^ lowBits := by rw [hq]; exact hlen
  have hl' : ¬LaneZero z' (leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries) := by
    rw [hq]
    exact (hl hleaf).2
  refine hno ⟨{ coins with queries := otherRows (n - 4 + logInvRate) leaf coins.queries },
    good_queries hgood _ ?_ hl', ⟨hw'.1, hw'.2.1, fun ps hps x hx ↦ ?_⟩, fun q hq ↦ ?_⟩
  · have := List.length_filter_le
      (fun q ↦ decide (q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)) coins.queries
    simp only [List.length_cons, otherRows]
    omega
  · rw [otherRows, List.mem_filter, decide_eq_true_eq]
    exact ⟨hw'.2.2 ps hps x hx, hrows ps (hp.subset (mem_of_mem_iopPart hps)) x hx,
      fun h ↦ hop ⟨ps, hps, h ▸ hx⟩⟩
  · have h := (List.mem_filter.mp hq).2
    rwa [decide_eq_true_eq] at h

/-- **A history of the stopped game that turns bad for a leaf** (`LeafBad`) has a mismatch
or an opening whose challenges are in `LeafOpen`, if the stopped strategy follows it, each
`announce` in it is answered by a point, and it opens the matrix `0` at leaves only. -/
theorem everBad_leafBad {n logInvRate : Nat} {data : Vector K (2 ^ n)} {pick : Pick n}
    {masks : List (Vector K (2 ^ (n + 2)))} {τ : GHistory n}
    (hf : (gameStrategy pick logInvRate masks).Follows τ ()) (hann : Announced τ)
    (hrows : RowsBelow (n - 4 + logInvRate) τ)
    (h : Rpm.Free.EverBad (LeafBad logInvRate data) τ) :
    Mismatch data τ ∨ OpenedIn (LeafOpen n logInvRate) τ := by
  obtain ⟨τ', hp, hbad | ⟨z, hz, hacc, leaf, hleaf, hno⟩ |
    ⟨o, p, v, z', hmem, leaf, hleaf, hop, hno⟩⟩ := h
  · rcases everBad_gBad ⟨τ', hp, hbad⟩ with h | ⟨o, p, v, z', hmem, h⟩
    · exact .inl h
    · exact .inr ⟨o, p, v, z', hmem, .inl h⟩
  · exact opened_of_plantClause hf hann (hp.subset hz) hacc hleaf hno
  · exact .inr (opened_of_leafClause hp hrows hmem hleaf hop hno)

end LeanPcs.Zk

end
