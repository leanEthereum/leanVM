/-
  LeanVM.Guest.B1.Fs.ChainData

  A chain's permutations: the words they write apart from their tokens.
-/

module

public import LeanVM.Guest.B1.Fs.PermChainKeccak

/-!
# Data and tokens of a chain

`ChainsOut` (`PermChainKeccak.lean`) asks two things of each permutation of a node's chains: the words it writes
(its challenge cell and its second cell, those of its output) and a token naming its output. A completeness proof
chooses the words (`ChainsData`); the table's tokens name the states (`ChainsTok`). `chainsOut_of`: both give
`ChainsOut`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-- **A chain's permutations write their carried sponges' words**: from the state `S`, each writes its output's
challenge cell and second cell, and the next continues that output. -/
def ChainData (σ : Val) : KeccakState → List PermSpec → Prop
  | _, [] => True
  | S, p :: ps => σ p.c = challengeOf (p.out σ S) ∧ σ p.d = powCell (p.out σ S) ∧ ChainData σ (p.out σ S) ps

/-- **A chain's tokens name its states**: from the state `S`, each permutation's token names its output. -/
def ChainTok (rd : Reader) (σ : Val) : KeccakState → List PermSpec → Prop
  | _, [] => True
  | S, p :: ps => rd.TokenOf (σ p.t') (p.out σ S) ∧ ChainTok rd σ (p.out σ S) ps

/-- **A node's chains write their sponges' words**, chain `k` from the state `S k`. -/
def ChainsData (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) : Prop :=
  ∀ k (h : k < cs.length), ChainData σ (S k) cs[k]

/-- **A node's chains' tokens name their states** on the table of `rd`: chain `k`'s first token names `S k`, each
permutation's token its output. -/
def ChainsTok (rd : Reader) (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) : Prop :=
  ∀ k (h : k < cs.length), (∀ p ∈ cs[k].head?, rd.TokenOf (σ p.tok) (S k)) ∧ ChainTok rd σ (S k) cs[k]

variable {rd : Reader} {σ : Val}

theorem chainOut_of : ∀ {S : KeccakState} {ps : List PermSpec}, ChainData σ S ps → ChainTok rd σ S ps →
    ChainOut rd σ S ps
  | _, [], _, _ => trivial
  | _, _ :: _, ⟨h0, h1, hd⟩, ⟨h2, ht⟩ => ⟨h0, h1, h2, chainOut_of hd ht⟩

/-- **The words and the tokens give `ChainsOut`.** -/
theorem chainsOut_of {S : ℕ → KeccakState} {cs : List (List PermSpec)} (hd : ChainsData σ S cs)
    (ht : ChainsTok rd σ S cs) : ChainsOut rd σ S cs :=
  fun k h => ⟨(ht k h).1, chainOut_of (hd k h) (ht k h).2⟩

theorem chainsData_nil (S : ℕ → KeccakState) : ChainsData σ S [] := fun _ h => absurd h (Nat.not_lt_zero _)

end
end LeanVM.Guest.B1
