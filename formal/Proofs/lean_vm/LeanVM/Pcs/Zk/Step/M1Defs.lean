module

public import LeanVM.Pcs.Zk.Step.M1World
public import LeanVM.Pcs.Zk.Step.FixedAnswer

/-!
# The bad event `M1`: its guesses, its bad histories and its error terms

In the run of the game's strategy over `quietBase` the masks are a secret, and a query of `H` is
a guess of the bytes of a leaf. This module states what the bound on `M1` is made of.

* `SentRow`: the bytes of a row that a history sends for the tree of level `0`. Such a leaf is
  opened: `H` is programmed there, and a later query at its bytes is not `M1`.
* `LeafBad`: the histories along which some leaf that is not opened is not hidden: those of
  `GBad`, an accepted out-of-domain point with no good challenges for some leaf, and an answer to
  `announce` with no good challenges completing the history for some leaf that is not opened.
  `LeafBadLe`: the history of the run turns bad with at most a given probability.
* `HashedLe`: the logged world makes at most a given number of queries of `H`.
* `leafProb` and `m1Bound`: the terms of the bound.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The rows a history sends -/

/-- The bytes of a row, as a leaf is hashed. -/
def rowBytes (row : List K) : Bytes := row.flatMap K.toBytes

/-- **The bytes of a row that a history sends for the tree of level `0`**: a row of a `rows` move
that directly follows a `query` answered by the matrix `0`, among those paired with the positions
of the answer. -/
def SentRow {n : Nat} (τ : GHistory n) (g : Bytes) : Prop :=
  ∃ (before after : GHistory n) (ps : List Nat) (opened : List (List K)) (row : List K),
    τ = before ++ (⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer) ::
      (⟨.iop (.rows opened), ()⟩ : (q : GMove n) × q.Answer) :: after ∧
    row ∈ (ps.zip opened).map Prod.snd ∧ g = rowBytes row

/-- **The bytes of a row that a history and the move after it send for the tree of level `0`**:
a row the history sends, or a row of the move, if the move is a `rows` move and the history ends
with a `query` answered by the matrix `0`. -/
def SentRowAt {n : Nat} (τ : GHistory n) (q : GMove n) (g : Bytes) : Prop :=
  SentRow τ g ∨
    ∃ (τ₀ : GHistory n) (ps : List Nat) (opened : List (List K)) (row : List K),
      τ = τ₀ ++ [(⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer)] ∧
        q = .iop (.rows opened) ∧ row ∈ (ps.zip opened).map Prod.snd ∧ g = rowBytes row

/-- The rows a history with one more move sends are those the history and the move send. -/
theorem sentRow_concat_iff {n : Nat} (τ : GHistory n) (q : GMove n) (r : q.Answer) (g : Bytes) :
    SentRow (τ ++ [⟨q, r⟩]) g ↔ SentRowAt τ q g := by
  constructor
  · rintro ⟨before, after, ps, opened, row, hτ, hrow, rfl⟩
    rcases List.eq_nil_or_concat' after with rfl | ⟨after', y, rfl⟩
    · have h : τ ++ [⟨q, r⟩] =
          (before ++ [(⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer)]) ++
            [(⟨.iop (.rows opened), ()⟩ : (q : GMove n) × q.Answer)] := by
        rw [hτ, List.append_assoc]
        rfl
      obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
      obtain ⟨rfl, -⟩ := Sigma.mk.inj (List.singleton_inj.mp h₂)
      exact .inr ⟨before, ps, opened, row, h₁, rfl, hrow, rfl⟩
    · have h : τ ++ [⟨q, r⟩] =
          (before ++ (⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer) ::
            (⟨.iop (.rows opened), ()⟩ : (q : GMove n) × q.Answer) :: after') ++ [y] := by
        rw [hτ]
        simp
      obtain ⟨h₁, -⟩ := List.append_inj' h rfl
      exact .inl ⟨before, after', ps, opened, row, h₁, hrow, rfl⟩
  · rintro (⟨before, after, ps, opened, row, rfl, hrow, rfl⟩ |
      ⟨τ₀, ps, opened, row, rfl, rfl, hrow, rfl⟩)
    · exact ⟨before, after ++ [⟨q, r⟩], ps, opened, row, by simp, hrow, rfl⟩
    · exact ⟨τ₀, [], ps, opened, row, by rw [List.append_assoc]; rfl, hrow, rfl⟩

/-- **A position that a history of the script's moves opens in the matrix `0`.** -/
def OpenedAt (history : History) (x : Nat) : Prop :=
  ∃ ps : List Nat, (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ history ∧ x ∈ ps

/-! ## The bad histories -/

/-- **A history along which some leaf that is not opened is not hidden**, on `data` at a rate
exponent. A history of `GBad`. Or an accepted answer to `plant` whose out-of-domain point has, for
some leaf, no point and no challenges that are good with that leaf alone opened. Or an answer to
`announce` such that, for some leaf that the history does not open, no challenges that are good
with that leaf added to their opened positions, all of them leaves other than it, complete the
script's moves of the history. -/
def LeafBad {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (τ : GHistory n) : Prop :=
  GBad logInvRate data τ ∨
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
    (z.2.all fun x ↦ !inK x) = true ∧ ∃ leaf < 2 ^ (n - 4 + logInvRate),
      ¬∃ (p : Vector E n) (coins : Level0Coins),
        good n logInvRate p z.1 coins ∧ coins.queries = [leaf]) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
      ∃ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart τ) leaf ∧
        ¬∃ coins : Level0Coins,
          good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
            Within coins (iopPart τ) ∧
              ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf

/-- **Whether the history of the strategy's run over `quietBase` turns bad** (`LeafBad`), after
the distinguisher's choice and the state it leaves: on an admitted layout the masks are drawn and
the honest table's strategy runs in the environment, with its trace; never on another layout. -/
noncomputable def turnsLeafBad (c : ZeroKnowledgeChoice × (RomSim × QState)) : ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ Rpm.Free.EverBad (LeafBad c.1.logInvRate c.1.data) y.1.transcript) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv quietBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-- **The history turns bad with probability at most `ε Q`**: for a distinguisher of at most `Q`
calls of `π` and `π⁻¹`, in the run of the honest table's strategy in the environment over
`quietBase` after the distinguisher's choice, the history turns bad (`LeafBad`) with probability
at most `ε Q`. -/
def LeafBadLe (ε : Nat → ℝ≥0∞) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let b ← choiceRun quietBase distinguisher quietStart >>= turnsLeafBad}[b] ≤ ε Q

/-- **The logged world makes at most `N Q` queries of `H`**, for a distinguisher of at most `Q`
calls of `π` and `π⁻¹`. -/
def HashedLe (N : Nat → Nat) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    ∀ z ∈ support (lazyWorldLogged distinguisher), (hashedOf z.2).length ≤ N Q

/-! ## The terms of the bound -/

/-- **The probability that a guess is the bytes of a hidden leaf**: at most `zkAttempts` tables
of at most `2^30` leaves, each hit with probability at most `2^-1088`, the first hashed block of
a hidden leaf being uniform. -/
noncomputable def leafProb : ℝ≥0∞ := 2 ^ 31 / 2 ^ 1088

/-- **The bound on `M1`** for a run of at most `N` queries of `H` whose history turns bad with
probability at most `ε`. The first term pays for the histories along which a leaf is not hidden.
The second pays for the guesses: each query of `H` is counted once among those of the
distinguisher's choice, once among those of the strategy's run and once among those of the end,
and hits a hidden leaf with probability at most `leafProb`. -/
noncomputable def m1Bound (ε : ℝ≥0∞) (N : Nat) : ℝ≥0∞ := ε + 3 * N * leafProb

end LeanPcs.Zk

end
