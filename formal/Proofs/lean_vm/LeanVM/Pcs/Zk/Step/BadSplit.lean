module

public import LeanVM.Pcs.Zk.Step.FixedAnswer

/-!
# The bad histories, in two parts

A bad history of the game (`GBad`) is one with a mismatch (`Mismatch`: an answer to `plant` or to
`announce` that the environment does not give, but for a coincidence of the simulated
permutation), or one whose opening no good challenges complete (`Opened`, at the challenges that
are not `good`).

* `gBad_iff`: the two parts.
* `everBad_gBad`: a history that turns bad has a mismatch or an opening that no good challenges
  complete. Both are read on the whole history: a mismatch stays, and challenges that complete a
  history complete its prefixes (`Within.of_prefix`).
* `FoldInK`, `opened_of_foldInK`: an opening with a fold challenge of level `0` in `K` is
  completed only by challenges with a fold challenge in `K`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## The two parts -/

/-- **A mismatch in a history of the game** on `data`. An answer to `plant` gives two different
out-of-domain points, or a point that has not `n + 2` coordinates. Or an answer to `announce`
claims a value that is not the data's at the point, or gives an out-of-domain point that is not
the first of an accepted answer to `plant`. -/
def Mismatch {n : Nat} (data : Vector K (2 ^ n)) (history : GHistory n) : Prop :=
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ evalWords data p.toList ∨
        ∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
          (z.2.all fun x ↦ !inK x) = true ∧ z.1 ≠ z')

/-- **Every completion of the opening of a history is in `B`**: an answer to `announce` gives a
point `p` and an out-of-domain point `z'`, and all challenges that the script's moves of the
history are within are in `B p z'`. -/
def Opened {n : Nat} (B : Vector E n → List E → Level0Coins → Prop) (history : GHistory n) :
    Prop :=
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      ∀ coins, Within coins (iopPart history) → B p z' coins

/-- **A bad history** has a mismatch, or an opening that no good challenges complete. -/
theorem gBad_iff {n logInvRate : Nat} (data : Vector K (2 ^ n)) (history : GHistory n) :
    GBad logInvRate data history ↔
      Mismatch data history ∨
        Opened (fun p z' coins ↦ ¬good n logInvRate p z' coins) history := by
  constructor
  · rintro (h | ⟨o, p, v, z', hmem, h | h | h⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨o, p, v, z', hmem, .inl h⟩)
    · exact .inl (.inr ⟨o, p, v, z', hmem, .inr h⟩)
    · exact .inr ⟨o, p, v, z', hmem, fun coins hw hg ↦ h ⟨coins, hg, hw⟩⟩
  · rintro ((h | ⟨o, p, v, z', hmem, h | h⟩) | ⟨o, p, v, z', hmem, h⟩)
    · exact .inl h
    · exact .inr ⟨o, p, v, z', hmem, .inl h⟩
    · exact .inr ⟨o, p, v, z', hmem, .inr (.inl h)⟩
    · exact .inr ⟨o, p, v, z', hmem, .inr (.inr fun ⟨coins, hg, hw⟩ ↦ h coins hw hg)⟩

/-! ## Prefixes -/

/-- The script's moves of a prefix of a history are a prefix of its script's moves. -/
theorem iopPart_prefix {n : Nat} {τ' τ : GHistory n} (h : τ' <+: τ) :
    iopPart τ' <+: iopPart τ := by
  obtain ⟨t, rfl⟩ := h
  rw [iopPart, iopPart, List.filterMap_append]
  exact List.prefix_append _ _

/-- **Challenges that a history is within, its prefixes are within.** -/
theorem Within.of_prefix {coins : Level0Coins} {h' h : History} (hp : h' <+: h)
    (hw : Within coins h) : Within coins h' := by
  obtain ⟨t, rfl⟩ := hp
  have hc : challengesOf (h' ++ t) = challengesOf h' ++ challengesOf t := by
    rw [challengesOf, challengesOf, challengesOf, List.filterMap_append]
  have hget : ∀ (j : Nat) (c : E), (challengesOf h')[j]? = some c →
      (challengesOf (h' ++ t))[j]? = some c := fun j c hj ↦ by
    rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  exact ⟨fun c hj ↦ hw.1 c (hget 0 c hj), fun j c hlt hj ↦ hw.2.1 j c hlt (hget (j + 1) c hj),
    fun ps hmem ↦ hw.2.2 ps (List.mem_append_left _ hmem)⟩

/-- A mismatch of a prefix of a history is one of the history. -/
theorem Mismatch.of_prefix {n : Nat} {data : Vector K (2 ^ n)} {τ' τ : GHistory n}
    (hp : τ' <+: τ) (h : Mismatch data τ') : Mismatch data τ := by
  rcases h with ⟨z, hz, h⟩ | ⟨o, p, v, z', hmem, h | ⟨z, hz, h⟩⟩
  · exact .inl ⟨z, hp.subset hz, h⟩
  · exact .inr ⟨o, p, v, z', hp.subset hmem, .inl h⟩
  · exact .inr ⟨o, p, v, z', hp.subset hmem, .inr ⟨z, hp.subset hz, h⟩⟩

/-- An opening of a prefix of a history, all of whose completions are in `B`, is one of the
history. -/
theorem Opened.of_prefix {n : Nat} {B : Vector E n → List E → Level0Coins → Prop}
    {τ' τ : GHistory n} (hp : τ' <+: τ) (h : Opened B τ') : Opened B τ := by
  obtain ⟨o, p, v, z', hmem, h⟩ := h
  exact ⟨o, p, v, z', hp.subset hmem, fun coins hw ↦ h coins (hw.of_prefix (iopPart_prefix hp))⟩

/-- **A history that turns bad** has a mismatch, or an opening that no good challenges
complete. -/
theorem everBad_gBad {n logInvRate : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    (h : Rpm.Free.EverBad (GBad logInvRate data) τ) :
    Mismatch data τ ∨ Opened (fun p z' coins ↦ ¬good n logInvRate p z' coins) τ := by
  obtain ⟨τ', hp, hbad⟩ := h
  rcases (gBad_iff data τ').mp hbad with h | h
  · exact .inl (h.of_prefix hp)
  · exact .inr (h.of_prefix hp)

/-! ## A fold challenge in `K` -/

/-- **A fold challenge of level `0` of a history of the script's moves is in `K`**: one of the
six challenges after the first. -/
def FoldInK (history : History) : Prop :=
  ∃ (j : Nat) (c : E), j < Whir.initialFold ∧ (challengesOf history)[j + 1]? = some c ∧
    inK c = true

/-- **An opening with a fold challenge of level `0` in `K`** is completed only by challenges with
a fold challenge in `K`. -/
theorem opened_of_foldInK {n : Nat} {τ : GHistory n} {o : E} {p : Vector E n} {v : E}
    {z' : List E} (hmem : (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ)
    (h : FoldInK (iopPart τ)) :
    Opened (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) τ := by
  obtain ⟨j, c, hj, hc, hK⟩ := h
  exact ⟨o, p, v, z', hmem, fun coins hw ↦
    ⟨c, List.mem_of_getElem? (hw.2.1 j c hj hc), hK⟩⟩

end LeanPcs.Zk

end
