module

public import LeanDa.SimWorld
public import LeanDa.WithHash
import all Init.Data.String.Defs
public import Mathlib.Data.Set.Finite.List
public import LeanDa.MerkleM
import Mathlib.Data.List.GetD
import EthLib.Cryptography.Proofs.Merkle.RandomOracle.Collision

-- LeanDa/RelCheck.lean
section

@[expose] public section

/-!
# The relation's check: its calls, and its nonce search read off the root's draws

The membership game's check (`relationWith`) commits to the matrix and runs the nonce search. Its
hash and permutation calls are bounded (`relCalls`, `ksCalls` and the `isWeightBound_` lemmas), and
the nonce search over the duplexing calls is the selection of the first valid draw among all the
root's draws (`grindM_eq_grindL`, `membershipChallengeM_eq_grindL`, `run'_drawsL_select`), the
form the straight-line argument reads (`LeanDa.Straight`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.Hash.Keccak (State keccak256Cost IsDuplexCall256 lanes4BytesEquiv)
open LeanVM.Protocol.Compile (seedInput challengeOf dsPowNonce duplexInput)
open scoped ENNReal

namespace LeanDa

/-- The hash calls of the commitment over `H` as queries (at most). -/
abbrev commitCalls (_r : ℕ) : ℕ := 256 * maxRows

attribute [local irreducible] logMaxRows

/-! ## The commitment hashes only short strings -/

section Congr

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem mapM_bind_congr {γ β δ : Type} (f : γ → m β) (l : List γ) (g g' : List β → m δ)
    (h : ∀ ds : List β, ds.length = l.length → g ds = g' ds) :
    (l.mapM f >>= g) = (l.mapM f >>= g') := by
  induction l generalizing g g' with
  | nil => simpa using h [] rfl
  | cons a l ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    exact bind_congr fun x ↦ ih _ _ fun ds hds ↦ h _ (by simp [hds])

end Congr

/-! ## Permutation calls -/

/-- The verifier's queries counted in permutation calls: a hash its Keccak-256 blocks
(`keccak256Cost`), a duplexing call one, a coin none. -/
def rCalls : (DuplexRomSpec ByteArray (Vector UInt8 32) State).Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => keccak256Cost m
  | .inr (.inr _) => 1

/-- **The verifier's calls are the game's**: a verifier of `N` permutation calls, moved into the
game (`duplexRomToGame`), costs at most `N`. -/
theorem isWeightBound_hfEmbed {α : Type}
    {X : OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) α} {N : ℕ}
    (h : QueryCostAtMost X rCalls N) :
    WithinDuplexCost keccak256Cost
      (simulateQ (duplexRomToGame (Msg := ByteArray) (Dg := Vector UInt8 32) (S := State)) X) N :=
  isWeightBound_simulateQ _ rCalls (duplexQueryCost keccak256Cost) (fun t ↦ by
    rcases t with n | m | x
    · exact isWeightBound_query (duplexQueryCost keccak256Cost) (.inl (.inl (.inl n)))
    · exact isWeightBound_query (duplexQueryCost keccak256Cost) (.inl (.inr m))
    · exact isWeightBound_query (duplexQueryCost keccak256Cost) (.inr x)) h

section ChalWeight

variable {ι : Type} {spec : OracleSpec ι} (w : ι → ℕ) (H : List UInt8 → OracleComp spec (Vector UInt8 32))
  (P : State → OracleComp spec State) (hH : QueryCostAtMost (H membershipLabel) w 1)
  (hP : ∀ L, QueryCostAtMost (P L) w 1)

include hP in
theorem isWeightBound_grindM (y : State) : ∀ fuel nonce,
    QueryCostAtMost (grindWith P ⟨y, [], none⟩ nonce fuel) w fuel
  | 0, _ => isWeightBound_pure _ _ _
  | fuel + 1, nonce => by
    simp only [grindWith, LeanVM.Protocol.Compile.absorbNonce, LeanVM.Protocol.Compile.absorb,
      LeanVM.Protocol.Compile.duplex, LeanVM.Protocol.Compile.squeeze,
      LeanVM.Protocol.Compile.rateScalars, List.length_nil, List.nil_append, bind_assoc,
      pure_bind]
    refine ((hP _).bind (b := fuel) fun o ↦ ?_).mono (by omega)
    split
    · exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le _)
    · exact isWeightBound_grindM y fuel (nonce + 1)

include hH hP in
/-- **The nonce search takes at most `nLabels + 1` calls**: the label's hash, the seeded sponge
and one per nonce. -/
theorem isWeightBound_membershipChallengeM (root : Vector UInt8 32) :
    QueryCostAtMost (membershipChallengeMWithHash H P root) w (nLabels + 1) := by
  unfold membershipChallengeMWithHash
  exact (hH.bind fun _ ↦ (hP _).bind fun _ ↦
    isWeightBound_grindM w P hP _ _ _).mono (by simp only [nLabels]; omega)

end ChalWeight

/-- The label is one block of Keccak-256. -/
theorem label_calls : keccak256Cost ⟨membershipLabel.toArray⟩ = 1 := by decide +kernel

/-- The permutation calls of the relation's check: at most `2176` per padded row (`128` cells of
`16` calls and `128` pairs of one). -/
abbrev relCalls (_r : ℕ) : ℕ := 2176 * maxRows

/-- The permutation calls of the membership game: the adversary's, the challenge's and the relation's check. -/
abbrev ksCalls (r Q : ℕ) : ℕ := Q + (nLabels + 1 + relCalls r)

/-! ## The nonce search as a selection over the root's draws -/

section Chain2

/-- A computation over the hash alone, moved to the verifier's oracles, makes no duplexing call. -/
theorem duplexP_embH {α : Type} (X : OracleComp (RomSpec ByteArray (Vector UInt8 32)) α)
    (hist : List State) :
    DuplexCallsRomP IsDuplexCall256 (simulateQ (romToDuplexRom (S := State)) X) hist
      (fun _ _ ↦ True) := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    rcases t with n | m
    · exact (duplexCallsRomP_coin_bind n _ hist _).mpr fun u ↦ ih u hist
    · exact (duplexCallsRomP_hash_bind m _ hist _).mpr fun u ↦ ih u hist

/-! ### The draws and the nonce search agree over the duplexing calls

The verifier's part of Wagner's game reads all the draws of the root and selects the challenge
(`selectChal`); the statement's relation runs the nonce search, which stops at the first valid
draw. Over the random oracles the two give the same distribution: the search's calls are the
draws' first ones, and the draws past the selected one are never read again
(`run'_bind_const`). -/

/-- An unused computation before another is invisible in the random-oracle model. -/
theorem run'_bind_const {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] {β γ : Type}
    (X : OracleComp (unifSpec + hs) β) (Y : OracleComp (unifSpec + hs) γ) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (X >>= fun _ ↦ Y)).run' c =ᵈ (simulateQ hs.romImpl Y).run' c := by
  have h := EthLib.Cryptography.run_bind_bind_comm X Y (fun _ r ↦ pure r) c
  simp only [bind_pure] at h
  rw [StateT.run'_eq, StateT.run'_eq]
  refine (h.map Prod.fst).trans ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  simp only [simulateQ_pure, StateT.run_pure, map_pure, Function.comp_apply]
  exact EvalDistEq.bind_const _ _

theorem run'_bind_eq {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] {β γ : Type}
    (X : OracleComp (unifSpec + hs) β) (f : β → OracleComp (unifSpec + hs) γ) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (X >>= f)).run' c =
      (simulateQ hs.romImpl X).run c >>= fun p ↦ (simulateQ hs.romImpl (f p.1)).run' p.2 := by
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  rfl

/-- **Runs with equal continuations from every cache** agree. -/
theorem run'_bind_congr {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] {β γ : Type}
    (X : OracleComp (unifSpec + hs) β) (f g : β → OracleComp (unifSpec + hs) γ) (c : hs.QueryCache)
    (h : ∀ b c', (simulateQ hs.romImpl (f b)).run' c' =ᵈ (simulateQ hs.romImpl (g b)).run' c') :
    (simulateQ hs.romImpl (X >>= f)).run' c =ᵈ (simulateQ hs.romImpl (X >>= g)).run' c := by
  rw [run'_bind_eq, run'_bind_eq]
  exact EvalDistEq.bind_right _ fun p ↦ h p.1 p.2

/-- The draws of a list of nonces from the seeded answer `y`. -/
def drawsL {m : Type → Type} [Monad m] (P : State → m State) (y : State) (L : List ℕ) :
    m (List Draw) :=
  L.mapM fun n ↦ drawOfState <$>
    P (duplexInput ⟨y, [(LeanVM.Protocol.Verifier.eOfNat n, dsPowNonce)], none⟩)

/-- The nonce search over a list of nonces from the seeded answer `y`. -/
def grindL {m : Type → Type} [Monad m] (P : State → m State) (y : State) : List ℕ → m (Option E)
  | [] => pure none
  | n :: L => do
    let o ← P (duplexInput ⟨y, [(LeanVM.Protocol.Verifier.eOfNat n, dsPowNonce)], none⟩)
    if powValid (o.get 2) then pure (some (challengeOf o)) else grindL P y L

/-- The selection over a list of draws: the first valid one's challenge. -/
def selectList : List Draw → Option E
  | [] => none
  | d :: ds => if powValid d.2.lane then some d.1 else selectList ds

theorem grindM_eq_grindL {m : Type → Type} [Monad m] [LawfulMonad m] (P : State → m State)
    (y : State) : ∀ fuel nonce, grindWith P ⟨y, [], none⟩ nonce fuel = grindL P y (List.range' nonce fuel)
  | 0, _ => rfl
  | fuel + 1, nonce => by
    rw [List.range'_succ, grindL, ← grindM_eq_grindL P y fuel (nonce + 1)]
    simp only [grindWith, LeanVM.Protocol.Compile.absorbNonce, LeanVM.Protocol.Compile.absorb,
      LeanVM.Protocol.Compile.duplex, LeanVM.Protocol.Compile.squeeze,
      LeanVM.Protocol.Compile.rateScalars, List.length_nil, List.nil_append, bind_assoc,
      pure_bind]
    simp

theorem branchDrawsM_eq_drawsL {m : Type → Type} [Monad m] [LawfulMonad m] (P : State → m State)
    (y : State) : ∀ js : List (Fin nLabels),
      branchDrawsM P y js = drawsL P y (js.map fun j ↦ j.val - 1)
  | [] => rfl
  | j :: js => by
    rw [branchDrawsM, List.map_cons, drawsL, List.mapM_cons, ← drawsL,
      ← branchDrawsM_eq_drawsL P y js]
    simp only [bind_map_left]
    rfl

theorem branchIdx_map (n : ℕ) :
    (SeededDuplex.branchIdx (n + 1)).map (fun j : Fin (n + 1) ↦ j.val - 1) = List.range' 0 n := by
  refine List.ext_getElem (by simp [SeededDuplex.branchIdx]) fun i h1 h2 ↦ ?_
  simp [SeededDuplex.branchIdx]

theorem membershipChallengeVecM_eq_drawsL {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : List UInt8 → m (Vector UInt8 32)) (P : State → m State) (root : Vector UInt8 32) :
    membershipChallengeVecM H P root = (do
      let iv ← H membershipLabel
      let y ← P (seedInput (lanes4BytesEquiv.symm iv) (lanes4BytesEquiv.symm root))
      let zs ← drawsL P y (List.range' 0 nonceCount)
      pure (drawsVec (drawOfState y :: zs))) := by
  unfold membershipChallengeVecM
  simp only [branchDrawsM_eq_drawsL, branchIdx_map]

theorem membershipChallengeM_eq_grindL {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : List UInt8 → m (Vector UInt8 32)) (P : State → m State) (root : Vector UInt8 32) :
    membershipChallengeMWithHash H P root = (do
      let iv ← H membershipLabel
      let y ← P (seedInput (lanes4BytesEquiv.symm iv) (lanes4BytesEquiv.symm root))
      grindL P y (List.range' 0 nonceCount)) := by
  unfold membershipChallengeMWithHash
  simp only [grindM_eq_grindL]

/-- **The deployed challenge of the draws is the selection over the nonces'.** -/
theorem selectChal_drawsVec (d0 : Draw) (zs : List Draw) (hz : zs.length = nonceCount) :
    selectChal (drawsVec (d0 :: zs)) = selectList zs := by
  have key : ∀ fuel nonce, nonce + fuel = zs.length →
      selectFrom (drawsVec (d0 :: zs)) nonce fuel = selectList (zs.drop nonce) := by
    intro fuel
    induction fuel with
    | zero =>
      intro nonce h
      rw [List.drop_of_length_le (by omega)]
      rfl
    | succ fuel ih =>
      intro nonce h
      have hn : nonce < zs.length := by omega
      have hd : drawAt (drawsVec (d0 :: zs)) (nonce + 1) = zs[nonce] := by
        have hl : nonce + 1 < nLabels := by simp only [nLabels]; omega
        simp only [drawAt, hl, ↓reduceDIte, drawsVec]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      rw [selectFrom, hd, List.drop_eq_getElem_cons hn, selectList, ih (nonce + 1) (by omega)]
  exact key nonceCount 0 (by omega)

/-- **The draws then their selection, or the nonce search**, over the random oracles. -/
theorem run'_drawsL_select {β : Type} (y : State)
    (K : Option E → OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) β) :
    ∀ (L : List ℕ) (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache),
      (simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
          (drawsL (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) y L >>= fun zs ↦
            K (selectList zs))).run' c =ᵈ
        (simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
          (grindL (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) y L >>= K)).run' c
  | [], c => by simp [drawsL, grindL, selectList]
  | n :: L, c => by
    rw [drawsL, List.mapM_cons, ← drawsL]
    simp only [grindL, bind_assoc, bind_map_left, pure_bind]
    refine run'_bind_congr _ _ _ c fun o c' ↦ ?_
    have hv : (drawOfState o).2.lane = o.get 2 := rfl
    simp only [selectList, hv]
    split
    · exact run'_bind_const _ _ c'
    · exact run'_drawsL_select y K L c'

end Chain2

end LeanDa
end

end

-- LeanDa/StraightTree.lean
section

@[expose] public section

/-!
# The commitment's tree, read off the hash calls

For the straight-line proof of the membership test's soundness (`LeanDa.Straight`): the hash inputs of a commitment
(`commitIn`, the cells' bytes, the blob trees' nodes and the nodes of the tree over the blob roots)
and of an opening's check (`verifyIn`, the cell's bytes and its climb), for a hash function `f`,
and what they give when `f` is injective on a set holding them.

* **Every input but the root's hashes to a digest the commitment's inputs carry**
  (`commitIn_parent`): a node's digest is a 32-byte block (`chunks`) of its parent's input.
* **The commitment depends on `f` only on its inputs** (`commitIn_congr`).
* **One root, one matrix** (`commit_unique`), and **an opening that verifies against a root opens
  the matrix's cell** (`verifyCell_agree`), when `f` is injective on a set holding the inputs.
* **Over a partial hash** (`Option`, a cache's lookups), a commitment or a check that returns
  has its inputs in the hash's domain and its pure value (`commitCellsM_some`,
  `verifyCellM_some`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA; the
straight-line proof it serves replaces his forking step and keeps his framework and games.
-/

set_option linter.unusedSectionVars false

namespace LeanDa

/-! ## The digests an input carries -/

/-- Block `t` of a string: its bytes `32 t … 32 t + 31`, as a digest. -/
def chunkAt (b : List UInt8) (t : ℕ) : Vector UInt8 32 := Vector.ofFn fun i : Fin 32 ↦ b.getD (32 * t + i) 0

/-- **The digests a hash input carries**: its 32-byte blocks, for the inputs of `64` bytes (a
node's two children) and `2048` bytes (a row's leaf, its `64` cell digests). -/
def chunks (b : List UInt8) : Finset (Vector UInt8 32) :=
  if b.length = 64 ∨ b.length = 2048 then (Finset.range (b.length / 32)).image (chunkAt b) else ∅

theorem card_chunks_le (b : List UInt8) : (chunks b).card ≤ 64 := by
  unfold chunks
  split
  · next h =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    omega
  · simp

theorem chunkAt_append_left (a : Vector UInt8 32) (l : List UInt8) : chunkAt (a.toList ++ l) 0 = a := by
  apply Vector.ext
  intro i hi
  simp only [chunkAt, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hi),
    Vector.getElem_toList]

theorem chunkAt_append_succ (a : Vector UInt8 32) (l : List UInt8) (t : ℕ) :
    chunkAt (a.toList ++ l) (t + 1) = chunkAt l t := by
  apply Vector.ext
  intro i hi
  simp only [chunkAt, Vector.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; omega)]
  congr 2
  simp only [Vector.length_toList]
  omega

theorem chunkAt_pairBytes_zero (a b : Vector UInt8 32) : chunkAt (pairBytes a b) 0 = a :=
  chunkAt_append_left a _

theorem chunkAt_pairBytes_one (a b : Vector UInt8 32) : chunkAt (pairBytes a b) 1 = b := by
  rw [pairBytes, chunkAt_append_succ, ← List.append_nil b.toList, chunkAt_append_left]

theorem mem_chunks_pairBytes_left (a b : Vector UInt8 32) : a ∈ chunks (pairBytes a b) := by
  unfold chunks
  rw [ite_eq_left (Or.inl (length_pairBytes a b))]
  exact Finset.mem_image.mpr ⟨0, by simp [length_pairBytes], chunkAt_pairBytes_zero a b⟩

theorem mem_chunks_pairBytes_right (a b : Vector UInt8 32) : b ∈ chunks (pairBytes a b) := by
  unfold chunks
  rw [ite_eq_left (Or.inl (length_pairBytes a b))]
  exact Finset.mem_image.mpr ⟨1, by simp [length_pairBytes], chunkAt_pairBytes_one a b⟩

/-! ## The inputs of a Merkle tree -/

variable (f : List UInt8 → Vector UInt8 32)

/-- **The inputs a Merkle tree of depth `d` over the leaves `L` hashes**, level by level. -/
def merkleIn : ℕ → (ℕ → Vector UInt8 32) → Set (List UInt8)
  | 0, _ => ∅
  | d + 1, L => {a | ∃ i < 2 ^ d, a = pairBytes (L (2 * i)) (L (2 * i + 1))} ∪ merkleIn d (upWithHash f L)

theorem merkleIn_succ (d : ℕ) (L : ℕ → Vector UInt8 32) :
    merkleIn f (d + 1) L =
      {a | ∃ i < 2 ^ d, a = pairBytes (L (2 * i)) (L (2 * i + 1))} ∪ merkleIn f d (upWithHash f L) := rfl

theorem pair_mem_merkleIn (d : ℕ) (L : ℕ → Vector UInt8 32) (i : ℕ) (hi : i < 2 ^ d) :
    pairBytes (L (2 * i)) (L (2 * i + 1)) ∈ merkleIn f (d + 1) L :=
  Or.inl ⟨i, hi, rfl⟩

/-- **The tree depends on the hash only on its inputs**, and on the leaves only on its own. -/
theorem merkleIn_congr (f' : List UInt8 → Vector UInt8 32) (d : ℕ) :
    ∀ L L' : ℕ → Vector UInt8 32, (∀ i < 2 ^ d, L i = L' i) → (∀ a ∈ merkleIn f d L, f a = f' a) →
      merkleIn f' d L' = merkleIn f d L ∧ merkleRootWithHash f' d L' = merkleRootWithHash f d L := by
  induction d with
  | zero =>
    intro L L' hL _
    exact ⟨rfl, (hL 0 (by norm_num)).symm⟩
  | succ d ih =>
    intro L L' hL hf
    have hL2 : ∀ i < 2 ^ d, L (2 * i) = L' (2 * i) ∧ L (2 * i + 1) = L' (2 * i + 1) :=
      fun i hi ↦ ⟨hL _ (by rw [pow_succ]; omega), hL _ (by rw [pow_succ]; omega)⟩
    have hup : ∀ i < 2 ^ d, upWithHash f L i = upWithHash f' L' i := fun i hi ↦ by
      simp only [upWithHash]
      rw [hf _ (pair_mem_merkleIn f d L i hi), (hL2 i hi).1, (hL2 i hi).2]
    obtain ⟨h1, h2⟩ := ih (upWithHash f L) (upWithHash f' L') hup fun a ha ↦ hf a (Or.inr ha)
    refine ⟨?_, h2⟩
    rw [merkleIn_succ, merkleIn_succ, h1]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by rw [(hL2 i hi).1, (hL2 i hi).2]⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by rw [(hL2 i hi).1, (hL2 i hi).2]⟩

/-- **A leaf is the root or a digest an input carries.** -/
theorem leaf_mem (d : ℕ) (L : ℕ → Vector UInt8 32) (i : ℕ) (hi : i < 2 ^ d) :
    L i = merkleRootWithHash f d L ∨ ∃ b ∈ merkleIn f d L, L i ∈ chunks b := by
  rcases d with _ | d
  · obtain rfl : i = 0 := by simpa using hi
    exact Or.inl rfl
  · refine Or.inr ⟨_, pair_mem_merkleIn f d L (i / 2) (by rw [pow_succ] at hi; omega), ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [show 2 * (i / 2) = i by omega]; exact mem_chunks_pairBytes_left _ _
    · rw [show 2 * (i / 2) + 1 = i by omega]; exact mem_chunks_pairBytes_right _ _

/-- **An input hashes to the root or to a digest an input carries.** -/
theorem merkleIn_parent (d : ℕ) :
    ∀ (L : ℕ → Vector UInt8 32) (a : List UInt8), a ∈ merkleIn f d L →
      f a = merkleRootWithHash f d L ∨ ∃ b ∈ merkleIn f d L, f a ∈ chunks b := by
  induction d with
  | zero => intro L a ha; exact ha.elim
  | succ d ih =>
    intro L a ha
    rcases ha with ⟨i, hi, rfl⟩ | ha
    · rcases leaf_mem f d (upWithHash f L) i hi with h | ⟨b, hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, Or.inr hb, h⟩
    · rcases ih (upWithHash f L) a ha with h | ⟨b, hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, Or.inr hb, h⟩

variable {f}

/-- **Two trees of one root over an injective hash have the same leaves.** -/
theorem merkleRoot_inj {S : Set (List UInt8)} (hinj : Set.InjOn f S) (d : ℕ) :
    ∀ L L' : ℕ → Vector UInt8 32, merkleIn f d L ⊆ S → merkleIn f d L' ⊆ S →
      merkleRootWithHash f d L = merkleRootWithHash f d L' → ∀ i < 2 ^ d, L i = L' i := by
  induction d with
  | zero =>
    intro L L' _ _ he i hi
    obtain rfl : i = 0 := by simpa using hi
    exact he
  | succ d ih =>
    intro L L' h1 h2 he i hi
    have hup := ih (upWithHash f L) (upWithHash f L') (fun a ha ↦ h1 (Or.inr ha)) (fun a ha ↦ h2 (Or.inr ha)) he
      (i / 2) (by rw [pow_succ] at hi; omega)
    have hp := pairBytes_injective (hinj (h1 (pair_mem_merkleIn f d L (i / 2)
      (by rw [pow_succ] at hi; omega))) (h2 (pair_mem_merkleIn f d L' (i / 2)
      (by rw [pow_succ] at hi; omega))) hup)
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [show i = 2 * (i / 2) by omega]; exact hp.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact hp.2

variable (f)

/-- The inputs a climb hashes, as a set. -/
def walkIn : ℕ → Vector UInt8 32 → List (Vector UInt8 32) → Set (List UInt8)
  | _, _, [] => ∅
  | idx, node, s :: rest =>
    insert (if idx % 2 = 0 then pairBytes node s else pairBytes s node)
      (walkIn (idx / 2) (f (if idx % 2 = 0 then pairBytes node s else pairBytes s node)) rest)

variable {f}

/-- **A climb that reaches a tree's root over an injective hash starts at the tree's leaf.** -/
theorem walk_eq_leaf {S : Set (List UInt8)} (hinj : Set.InjOn f S) (path : List (Vector UInt8 32)) :
    ∀ (d : ℕ) (L : ℕ → Vector UInt8 32) (idx : ℕ) (leaf : Vector UInt8 32), path.length = d → idx < 2 ^ d →
      walkIn f idx leaf path ⊆ S → merkleIn f d L ⊆ S → walk f idx leaf path = merkleRootWithHash f d L →
        leaf = L idx := by
  induction path with
  | nil =>
    intro d L idx leaf hd hi _ _ he
    subst hd
    obtain rfl : idx = 0 := by simpa using hi
    exact he
  | cons s rest ih =>
    intro d L idx leaf hd hi hw hm he
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at hd; omega⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hd
    rw [walk_cons] at he
    have hlt : idx / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have h := ih d (upWithHash f L) (idx / 2) _ hd hlt (fun a ha ↦ hw (Set.mem_insert_of_mem _ ha))
      (fun a ha ↦ hm (Or.inr ha)) he
    have hp := hinj (hw (Set.mem_insert _ _)) (hm (pair_mem_merkleIn f d L (idx / 2) hlt)) h
    rcases Nat.mod_two_eq_zero_or_one idx with h2 | h2
    · simp only [h2, ↓reduceIte] at hp
      rw [(pairBytes_injective hp).1, show 2 * (idx / 2) = idx by omega]
    · have h2' : ¬ idx % 2 = 0 := by omega
      simp only [h2', ↓reduceIte] at hp
      rw [(pairBytes_injective hp).2, show 2 * (idx / 2) + 1 = idx by omega]

variable (f)

/-- A climb's inputs along two paths in turn. -/
theorem walkIn_append : ∀ (l₁ l₂ : List (Vector UInt8 32)) (idx : ℕ) (node : Vector UInt8 32),
    walkIn f idx node (l₁ ++ l₂) =
      walkIn f idx node l₁ ∪ walkIn f (idx / 2 ^ l₁.length) (walk f idx node l₁) l₂
  | [], l₂, idx, node => by simp [walkIn, walk]
  | s :: rest, l₂, idx, node => by
    rw [List.cons_append, walkIn, walkIn, walkIn_append rest l₂, walk_cons, List.length_cons,
      pow_succ', Nat.div_div_eq_div_mul, Set.insert_union]

/-- A climb's inputs read the index's low bits only, one per sibling. -/
theorem walkIn_mod : ∀ (path : List (Vector UInt8 32)) (idx : ℕ) (node : Vector UInt8 32),
    walkIn f idx node path = walkIn f (idx % 2 ^ path.length) node path
  | [], _, _ => rfl
  | s :: rest, idx, node => by
    have h2 : idx % 2 ^ (rest.length + 1) % 2 = idx % 2 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have hd : idx % 2 ^ (rest.length + 1) / 2 % 2 ^ rest.length = idx / 2 % 2 ^ rest.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [List.length_cons, walkIn, walkIn, h2, walkIn_mod rest (idx / 2),
      walkIn_mod rest (idx % _ / 2), hd]

/-! ## The inputs of a commitment -/

section Commit

variable {r : ℕ}

/-- The padded matrix's cells' bytes. -/
def cellIn (c : Fin (r * 128) → Cell) : Set (List UInt8) :=
  {a | ∃ i < maxRows, ∃ j < 128, a = cellBytes (paddedCell c i j)}

/-- The blob trees' inputs: the nodes of each padded row's tree over its cell digests. -/
def blobIn (c : Fin (r * 128) → Cell) : Set (List UInt8) :=
  {a | ∃ i < maxRows, a ∈ merkleIn f 7 (cellLeavesWithHash f c i)}

/-- **The inputs a commitment hashes**: the cells', the blob trees', the tree's over the blob
roots and the count's pair. -/
def commitIn (c : Fin (r * 128) → Cell) : Set (List UInt8) :=
  cellIn c ∪ blobIn f c ∪ merkleIn f logMaxRows (blobRootWithHash f c) ∪
    {pairBytes (merkleRootWithHash f logMaxRows (blobRootWithHash f c)) (countBytes r)}

theorem cellIn_sub (c : Fin (r * 128) → Cell) : cellIn c ⊆ commitIn f c :=
  fun _ h ↦ Or.inl (Or.inl (Or.inl h))

theorem blobTree_sub (c : Fin (r * 128) → Cell) {i : ℕ} (hi : i < maxRows) :
    merkleIn f 7 (cellLeavesWithHash f c i) ⊆ commitIn f c :=
  fun _ h ↦ Or.inl (Or.inl (Or.inr ⟨i, hi, h⟩))

theorem topTree_sub (c : Fin (r * 128) → Cell) :
    merkleIn f logMaxRows (blobRootWithHash f c) ⊆ commitIn f c :=
  fun _ h ↦ Or.inl (Or.inr h)

theorem countPair_mem (c : Fin (r * 128) → Cell) :
    pairBytes (merkleRootWithHash f logMaxRows (blobRootWithHash f c)) (countBytes r) ∈ commitIn f c :=
  Or.inr rfl

theorem cellLeaves_eq (c : Fin (r * 128) → Cell) (i j : ℕ) :
    cellLeavesWithHash f c i j = f (cellBytes (paddedCell c i j)) := rfl

/-- **The commitment depends on the hash only on its inputs.** -/
theorem commitIn_congr (f' : List UInt8 → Vector UInt8 32) (c : Fin (r * 128) → Cell)
    (h : ∀ a ∈ commitIn f c, f a = f' a) :
    commitIn f' c = commitIn f c ∧ commitCellsWithHash f' c = commitCellsWithHash f c := by
  have hblob : ∀ i < maxRows,
      merkleIn f' 7 (cellLeavesWithHash f' c i) = merkleIn f 7 (cellLeavesWithHash f c i) ∧
        blobRootWithHash f' c i = blobRootWithHash f c i := fun i hi ↦
    merkleIn_congr f f' 7 _ _
      (fun j hj ↦ h _ (cellIn_sub f c ⟨i, hi, j, by simpa using hj, rfl⟩))
      fun a ha ↦ h a (blobTree_sub f c hi ha)
  have htop := merkleIn_congr f f' logMaxRows (blobRootWithHash f c)
    (blobRootWithHash f' c) (fun i hi ↦ (hblob i hi).2.symm) fun a ha ↦ h a (topTree_sub f c ha)
  have hblobIn : blobIn f' c = blobIn f c := by
    ext a
    simp only [blobIn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, ha⟩; exact ⟨i, hi, (hblob i hi).1 ▸ ha⟩
    · rintro ⟨i, hi, ha⟩; exact ⟨i, hi, (hblob i hi).1.symm ▸ ha⟩
  refine ⟨by simp only [commitIn, hblobIn, htop.1, htop.2], ?_⟩
  simp only [commitCellsWithHash]
  rw [htop.2]
  exact (h _ (countPair_mem f c)).symm

/-- **A cell's digest is its blob root or a digest an input carries; a blob root is the
commitment or a digest an input carries.** -/
theorem blobRoot_parent (c : Fin (r * 128) → Cell) {i : ℕ} (hi : i < maxRows) :
    blobRootWithHash f c i = commitCellsWithHash f c ∨
      ∃ b ∈ commitIn f c, blobRootWithHash f c i ∈ chunks b := by
  rcases leaf_mem f _ (blobRootWithHash f c) i hi with h | ⟨b, hb, h⟩
  · exact Or.inr ⟨_, countPair_mem f c, by rw [h]; exact mem_chunks_pairBytes_left _ _⟩
  · exact Or.inr ⟨b, topTree_sub f c hb, h⟩

/-- **Every input of a commitment but the root's hashes to a digest one of its inputs carries.** -/
theorem commitIn_parent (c : Fin (r * 128) → Cell) (a : List UInt8) (ha : a ∈ commitIn f c) :
    f a = commitCellsWithHash f c ∨ ∃ b ∈ commitIn f c, f a ∈ chunks b := by
  have hblobT : ∀ i < maxRows, ∀ v, (v = merkleRootWithHash f 7 (cellLeavesWithHash f c i) ∨
      ∃ b ∈ merkleIn f 7 (cellLeavesWithHash f c i), v ∈ chunks b) →
        v = commitCellsWithHash f c ∨ ∃ b ∈ commitIn f c, v ∈ chunks b := by
    rintro i hi v (rfl | ⟨b, hb, h⟩)
    · exact blobRoot_parent f c hi
    · exact Or.inr ⟨b, blobTree_sub f c hi hb, h⟩
  rcases ha with (((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, ha⟩) | ha) | rfl)
  · exact hblobT i hi _ (leaf_mem f 7 (cellLeavesWithHash f c i) j (by simpa using hj))
  · exact hblobT i hi _ (merkleIn_parent f 7 _ a ha)
  · rcases merkleIn_parent f _ _ a ha with h | ⟨b, hb, h⟩
    · exact Or.inr ⟨_, countPair_mem f c, by rw [h]; exact mem_chunks_pairBytes_left _ _⟩
    · exact Or.inr ⟨b, topTree_sub f c hb, h⟩
  · exact Or.inl rfl

variable {f}

theorem paddedCell_pos (c : Fin (r * 128) → Cell) (p : Fin (r * 128)) :
    paddedCell c (positionRow p) (positionCell p) = c p := by
  have h1 : (positionRow p : ℕ) < r := (positionRow p).isLt
  have h2 : (positionCell p : ℕ) < 128 := (positionCell p).isLt
  simp only [paddedCell, h1, h2, and_self, ↓reduceDIte]
  congr 1
  apply Fin.ext
  simp only [cellPosition, positionRow, positionCell, cellsPerRow]
  omega

/-- **One root, one matrix**, over a hash injective on a set holding both commitments' inputs. -/
theorem commit_unique (hr : r ≤ maxRows) {S : Set (List UInt8)} (hinj : Set.InjOn f S) {c c' : Fin (r * 128) → Cell}
    (h1 : commitIn f c ⊆ S) (h2 : commitIn f c' ⊆ S) (he : commitCellsWithHash f c = commitCellsWithHash f c') :
    c = c' := by
  have htree := (pairBytes_injective (hinj (h1 (countPair_mem f c)) (h2 (countPair_mem f c')) he)).1
  have hb := merkleRoot_inj hinj logMaxRows _ _ (fun a ha ↦ h1 (topTree_sub f c ha))
    (fun a ha ↦ h2 (topTree_sub f c' ha)) htree
  funext p
  have hrow : (positionRow p : ℕ) < maxRows := lt_of_lt_of_le (positionRow p).isLt hr
  have hl := merkleRoot_inj hinj 7 _ _ (fun a ha ↦ h1 (blobTree_sub f c hrow ha))
    (fun a ha ↦ h2 (blobTree_sub f c' hrow ha)) (hb _ hrow) (positionCell p)
    (by simp)
  rw [cellLeaves_eq, cellLeaves_eq] at hl
  have hc := cellBytes_injective (hinj (h1 (cellIn_sub f c ⟨_, hrow, _, (positionCell p).isLt, rfl⟩))
    (h2 (cellIn_sub f c' ⟨_, hrow, _, (positionCell p).isLt, rfl⟩)) hl)
  rwa [paddedCell_pos, paddedCell_pos] at hc

variable (f)

/-- **The inputs an opening's check hashes**: the cell's bytes and the climb's, the count's word
its last sibling. -/
def verifyIn (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) : Set (List UInt8) :=
  insert (cellBytes x) (walkIn f p (cellDigestWithHash f x) (τ.path ++ [countBytes r]))

variable {f}

/-- **An opening that verifies against a matrix's root opens the matrix's cell**, over a hash
injective on a set holding the commitment's and the check's inputs: its climb meets the count's
pair at the root of the tree over the blob roots, that tree at the cell's blob root, and the cell's
blob tree at the cell's digest. -/
theorem verifyCell_agree (hr : r ≤ maxRows) {S : Set (List UInt8)} (hinj : Set.InjOn f S)
    {c : Fin (r * 128) → Cell} {p : Fin (r * 128)} {x : Cell} {τ : ByteOpening}
    (hc : commitIn f c ⊆ S) (hv : verifyIn f p x τ ⊆ S)
    (hver : verifyCell f r (commitCellsWithHash f c) p x τ = true) : x = c p := by
  simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq] at hver
  obtain ⟨hlen, hroot⟩ := hver
  have hrow : (positionRow p : ℕ) < maxRows := lt_of_lt_of_le (positionRow p).isLt hr
  have hp : (p : ℕ) / 2 ^ τ.path.length = 0 := by
    have h1 := p.isLt
    have h2 : r ≤ 32 := hr
    rw [hlen]
    exact Nat.div_eq_of_lt (by rw [show 2 ^ (7 + logMaxRows) = 4096 from rfl]; omega)
  have hinAll := walkIn_append f τ.path [countBytes r] p (cellDigestWithHash f x)
  rw [hp] at hinAll
  have hsub : ∀ a ∈ walkIn f p (cellDigestWithHash f x) τ.path, a ∈ verifyIn f p x τ :=
    fun a ha ↦ Set.mem_insert_of_mem _ (hinAll ▸ Or.inl ha)
  have hpair : pairBytes (walk f p (cellDigestWithHash f x) τ.path) (countBytes r) ∈ verifyIn f p x τ := by
    refine Set.mem_insert_of_mem _ ?_
    rw [hinAll]
    exact Or.inr (by simp [walkIn])
  rw [walk_append, hp] at hroot
  simp only [walk, Nat.zero_mod, ↓reduceIte] at hroot
  have htree := (pairBytes_injective (hinj (hv hpair) (hc (countPair_mem f c)) hroot)).1
  have hl1 : (τ.path.take 7).length = 7 := by rw [List.length_take]; omega
  have hl2 : (τ.path.drop 7).length = logMaxRows := by rw [List.length_drop]; omega
  have hin := walkIn_append f (τ.path.take 7) (τ.path.drop 7) p (cellDigestWithHash f x)
  rw [List.take_append_drop, hl1] at hin
  rw [← List.take_append_drop 7 τ.path, walk_append, hl1] at htree
  have hblob := walk_eq_leaf hinj (τ.path.drop 7) logMaxRows (blobRootWithHash f c)
    ((p : ℕ) / 2 ^ 7) _ hl2 hrow
    (fun a ha ↦ hv (hsub a (hin ▸ Or.inr ha)))
    (fun a ha ↦ hc (topTree_sub f c ha)) htree
  rw [walk_mod, hl1] at hblob
  have hin1 := walkIn_mod f (τ.path.take 7) p (cellDigestWithHash f x)
  rw [hl1] at hin1
  have hleaf := walk_eq_leaf hinj (τ.path.take 7) 7 (cellLeavesWithHash f c (positionRow p))
    ((p : ℕ) % 2 ^ 7) _ hl1 (Nat.mod_lt _ (by norm_num))
    (fun a ha ↦ hv (hsub a (hin ▸ Or.inl (hin1 ▸ ha))))
    (fun a ha ↦ hc (blobTree_sub f c hrow ha)) hblob
  rw [show (p : ℕ) % 2 ^ 7 = positionCell p from rfl, cellLeaves_eq] at hleaf
  have hx := cellBytes_injective (hinj (hv (Set.mem_insert _ _))
    (hc (cellIn_sub f c ⟨_, hrow, _, (positionCell p).isLt, rfl⟩)) hleaf)
  rwa [paddedCell_pos] at hx

end Commit

/-! ## Over a partial hash -/

section Partial

variable {g : List UInt8 → Option (Vector UInt8 32)} (hg : ∀ a u, g a = some u → u = f a)
include hg

theorem upM_some (Lm : ℕ → Option (Vector UInt8 32)) (L : ℕ → Vector UInt8 32) (hL : ∀ i u, Lm i = some u → u = L i)
    (i : ℕ) (v : Vector UInt8 32) (hv : upMWithHash g Lm i = some v) :
    v = upWithHash f L i ∧ Lm (2 * i) ≠ none ∧ Lm (2 * i + 1) ≠ none ∧
      g (pairBytes (L (2 * i)) (L (2 * i + 1))) ≠ none := by
  simp only [upMWithHash, Option.bind_eq_bind', Option.bind_eq_some_iff] at hv
  obtain ⟨a, ha, b, hb, hab⟩ := hv
  rw [hL _ _ ha, hL _ _ hb] at hab
  exact ⟨hg _ _ hab, by simp [ha], by simp [hb], by simp [hab]⟩

theorem merkleRootM_some (d : ℕ) :
    ∀ (Lm : ℕ → Option (Vector UInt8 32)) (L : ℕ → Vector UInt8 32), (∀ i u, Lm i = some u → u = L i) →
      ∀ v, merkleRootMWithHash g d Lm = some v →
        v = merkleRootWithHash f d L ∧ (∀ i < 2 ^ d, Lm i ≠ none) ∧ ∀ a ∈ merkleIn f d L, g a ≠ none := by
  induction d with
  | zero =>
    intro Lm L hL v hv
    refine ⟨hL 0 v hv, fun i hi ↦ ?_, fun a ha ↦ ha.elim⟩
    obtain rfl : i = 0 := by simpa using hi
    change Lm 0 = some v at hv
    rw [hv]
    simp
  | succ d ih =>
    intro Lm L hL v hv
    have hL' : ∀ i u, upMWithHash g Lm i = some u → u = upWithHash f L i :=
      fun i u hu ↦ (upM_some f hg Lm L hL i u hu).1
    obtain ⟨h1, h2, h3⟩ := ih (upMWithHash g Lm) (upWithHash f L) hL' v hv
    have hup : ∀ i < 2 ^ d, ∃ u, upMWithHash g Lm i = some u := fun i hi ↦
      Option.ne_none_iff_exists'.mp (h2 i hi)
    refine ⟨h1, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hup (i / 2) (by rw [pow_succ] at hi; omega)
      obtain ⟨-, ha, hb, -⟩ := upM_some f hg Lm L hL _ u hu
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rwa [show 2 * (i / 2) = i by omega] at ha
      · rwa [show 2 * (i / 2) + 1 = i by omega] at hb
    · rcases ha with ⟨i, hi, rfl⟩ | ha
      · obtain ⟨u, hu⟩ := hup i hi
        exact (upM_some f hg Lm L hL _ u hu).2.2.2
      · exact h3 a ha

/-- **A commitment over a partial hash that returns** returns the pure commitment, its inputs in
the hash's domain. -/
theorem commitCellsM_some {r : ℕ} (c : Fin (r * 128) → Cell) (v : Vector UInt8 32)
    (hv : commitCellsMWithHash g c = some v) :
    v = commitCellsWithHash f c ∧ ∀ a ∈ commitIn f c, g a ≠ none := by
  have hblob : ∀ i u, blobRootMWithHash g c i = some u →
      u = blobRootWithHash f c i ∧ (∀ j < 2 ^ 7, cellLeavesMWithHash g c i j ≠ none) ∧
        ∀ a ∈ merkleIn f 7 (cellLeavesWithHash f c i), g a ≠ none := fun i u hu ↦
    merkleRootM_some f hg 7 (cellLeavesMWithHash g c i) (cellLeavesWithHash f c i)
      (fun j u hu ↦ hg _ _ hu) u hu
  simp only [commitCellsMWithHash, Option.bind_eq_bind', Option.bind_eq_some_iff] at hv
  obtain ⟨t, ht, hv⟩ := hv
  obtain ⟨ht', hbl, htop⟩ := merkleRootM_some f hg logMaxRows (blobRootMWithHash g c)
    (blobRootWithHash f c) (fun i u hu ↦ (hblob i u hu).1) t ht
  subst ht'
  have hblob' : ∀ i < maxRows, (∀ j < 2 ^ 7, cellLeavesMWithHash g c i j ≠ none) ∧
      ∀ a ∈ merkleIn f 7 (cellLeavesWithHash f c i), g a ≠ none := fun i hi ↦ by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (hbl i hi)
    exact (hblob i u hu).2
  refine ⟨hg _ _ hv, fun a ha ↦ ?_⟩
  rcases ha with (((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, ha⟩) | ha) | rfl)
  · exact (hblob' i hi).1 j (by simpa using hj)
  · exact (hblob' i hi).2 a ha
  · exact htop a ha
  · simp [hv]

theorem walkM_some (path : List (Vector UInt8 32)) :
    ∀ (idx : ℕ) (node v : Vector UInt8 32), walkMWithHash g idx node path = some v →
      v = walk f idx node path ∧ ∀ a ∈ walkIn f idx node path, g a ≠ none := by
  induction path with
  | nil =>
    intro idx node v hv
    simp only [walkMWithHash, Option.pure_def, Option.some.injEq] at hv
    exact ⟨hv.symm, fun a ha ↦ ha.elim⟩
  | cons s rest ih =>
    intro idx node v hv
    simp only [walkMWithHash, Option.bind_eq_bind', Option.bind_eq_some_iff] at hv
    obtain ⟨u, hu, hv⟩ := hv
    have hu' : u = f (if idx % 2 = 0 then pairBytes node s else pairBytes s node) := hg _ _ hu
    obtain ⟨h1, h2⟩ := ih _ u v hv
    rw [hu'] at h1 h2
    refine ⟨by rw [walk_cons]; exact h1, fun a ha ↦ ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · simp [hu]
    · exact h2 a ha

/-- **An opening's check over a partial hash that returns** returns the pure check, its inputs
in the hash's domain. -/
theorem verifyCellM_some {r : ℕ} (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening)
    (b : Bool) (hb : verifyCellMWithHash g r com p x τ = some b) :
    b = verifyCell f r com p x τ ∧ ∀ a ∈ verifyIn f p x τ, g a ≠ none := by
  simp only [verifyCellMWithHash, Option.bind_eq_bind', Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hb
  obtain ⟨d, hd, w, hw, rfl⟩ := hb
  have hd' : d = cellDigestWithHash f x := hg _ _ hd
  subst hd'
  obtain ⟨hw1, hw2⟩ := walkM_some f hg (τ.path ++ [countBytes r]) _ _ w hw
  subst hw1
  refine ⟨rfl, fun a ha ↦ ?_⟩
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · simp [cellDigestWithHash] at hd; simp [hd]
  · exact hw2 a ha

end Partial

end LeanDa
end

end

-- LeanDa/StraightBad.lean
section

@[expose] public section

/-!
# The straight-line world and its bad events

The world of the straight-line proof of the membership test's soundness (`LeanDa.Straight`): the
seeded duplex's simulated world (EthLib's `SeededDuplex.ChallengeSpec`, run by VCVio's
`SecretEncoding.idealImpl`): coins, `H` and the draws two lazily sampled random oracles, `H` on
bytes and the draws on a root and a label, in a split cache (`GCache`: `H`'s part, then the
draws'). Its caches are **good** (`Good`) when `H` is injective on its cached inputs and, for
every root `d` and the draw the nonce search would select so far (`FirstValid`: the first cached
nonce's draw with a valid proof of work), every matrix whose commitment's inputs are all cached,
which commits to `d` and passes the membership test on its challenge, is a codeword.

* **A fresh answer of `H` keeps a cache good** unless it collides with a cached answer, is a
  digest a cached input or the query carries (`chunks`), or is a root a draw is cached for
  (`good_insertH`): a matrix whose tree the new entry completes would hash a node to a digest an
  older input already carries. At most `65 N` values for a cache of `N` inputs and roots.
* **A fresh draw keeps a cache good** unless the search would select it, a valid proof of work
  after no valid cached one, and its challenge accepts the one matrix committed to the root (`H`
  injective: `commit_unique`), fixed before, which is not a codeword: a valid proof of work and an
  accepting challenge are independent, at most `2^-10 · (2^13 - 1) / 2^128` (`prob_insertG_le`).
* So a run of `Q₁` queries, `Q₂` of them of draws, ends in a bad cache with probability at most
  `Q₁ · 65 N / 2^256 + Q₂ · 2^-10 · (2^13 - 1) / 2^128` (`prob_run_not_good_le`, by the bad-event
  budget with two weights, `prEvent_run_bad_le₂`).
* **The verifier's reading of a root's draws**, label by label as the nonce search tries the
  nonces, spoils a good cache with probability at most `(2^13 - 1) / 2^128` in all
  (`prob_readVec_not_good_le`): it stops selecting at its first valid draw, whose challenge is
  uniform whatever the proofs of work.
* A coin-free computation's run is read off its final cache (`replay_of_mem_support`): replayed
  against the cache as a partial function, it returns the run's result.

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA; the
straight-line proof it serves replaces his forking step and keeps his framework, his games and
his membership test's soundness.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common MeasureTheory PqDas
open EthLib.Cryptography.Sponge.SeededDuplex (ChallengeSpec challengeQuery oracleChallenges)
open scoped ENNReal

namespace LeanDa

/-! ## The world -/

/-- **The straight-line world's oracles**: coins, `H`, and the challenges as a random oracle of
the draws, one per root and label (the seeded duplex's simulated world). -/
abbrev GW := ChallengeSpec ByteArray (Vector UInt8 32) (Vector UInt8 32) Draw nLabels

/-- Its cache, split: `H`'s part, then the draws'. -/
abbrev GCache := SecretEncoding.SplitCache (ByteArray →ₒ Vector UInt8 32) (Vector UInt8 32 × Fin nLabels) Draw

/-- The world's oracles, lazily sampled in the split cache. -/
noncomputable abbrev gImpl : QueryImpl GW (StateT GCache ProbComp) :=
  SecretEncoding.idealImpl (ByteArray →ₒ Vector UInt8 32) (Vector UInt8 32 × Fin nLabels) Draw

/-- `H` among coins and `H`, moved to the world. -/
abbrev embG := (ByteArray →ₒ Vector UInt8 32).withDerivationsLift (Vector UInt8 32 × Fin nLabels) Draw

/-- The hash function of a cache: its cached answers, `default` elsewhere. -/
def fOf (c : GCache) (a : List UInt8) : Vector UInt8 32 := (c.1 ⟨a.toArray⟩).getD default

/-- The inputs of `H` a cache holds. -/
def domH (c : GCache) : Set (List UInt8) := {a | c.1 ⟨a.toArray⟩ ≠ none}

/-- The roots a cache holds a draw of. -/
def domG (c : GCache) : Set (Vector UInt8 32) := {d | ∃ j, c.2 (d, j) ≠ none}

/-- **The draw the nonce search would select so far**: label `j` of root `d`, a nonce's, is
cached with a valid proof of work, and no earlier nonce's cached draw has one. -/
def FirstValid (c : GCache) (d : Vector UInt8 32) (j : Fin nLabels) (x : Draw) : Prop :=
  j.val ≠ 0 ∧ c.2 (d, j) = some x ∧ powValid x.2.lane = true ∧
    ∀ i : Fin nLabels, i.val ≠ 0 → i.val < j.val → ∀ y, c.2 (d, i) = some y →
      powValid y.2.lane = false

/-- **A good cache**: `H` injective on its cached inputs, and for every root and the draw the
nonce search would select so far, every matrix whose commitment's inputs are cached, which
commits to the root and passes the membership test on that draw's challenge, a codeword. -/
def Good (r : ℕ) (c : GCache) : Prop :=
  Set.InjOn (fOf c) (domH c) ∧ ∀ d j x, FirstValid c d j x →
    ∀ w : Fin (r * 128) → Cell, commitIn (fOf c) w ⊆ domH c → commitCellsWithHash (fOf c) w = d →
      membershipCheck x.1 w = true → w ∈ (leanDaErasureCode r).code

theorem good_empty (r : ℕ) : Good r (∅, ∅) :=
  ⟨fun a ha ↦ (ha rfl).elim, fun _ _ _ h ↦ absurd h.2.1 (by simp)⟩

theorem fOf_of_mem {c : GCache} {a : List UInt8} {u : Vector UInt8 32}
    (h : c.1 ⟨a.toArray⟩ = some u) : fOf c a = u := by simp [fOf, h]

/-- A cache with a fresh answer `u` of `H` at `a`. -/
def insertH (c : GCache) (a : List UInt8) (u : Vector UInt8 32) : GCache :=
  (c.1.cacheQuery ⟨a.toArray⟩ u, c.2)

/-- A cache with a fresh draw `x` at the root and label `e`. -/
def insertG (c : GCache) (e : Vector UInt8 32 × Fin nLabels) (x : Draw) : GCache :=
  (c.1, c.2.cacheQuery e x)

/-- Every message is a list's bytes. -/
theorem exists_bytes_eq (m : ByteArray) : ∃ a : List UInt8, m = ⟨a.toArray⟩ :=
  ⟨m.data.toList, by cases m; simp⟩

section Insert

variable (c : GCache)

theorem gcache_inl_inl (a b : List UInt8) (u : Vector UInt8 32) :
    (insertH c a u).1 ⟨b.toArray⟩ = if b = a then some u else c.1 ⟨b.toArray⟩ := by
  by_cases h : b = a
  · subst h; simp [insertH]
  · have hne : (⟨b.toArray⟩ : ByteArray) ≠ ⟨a.toArray⟩ := by simpa using h
    rw [insertH, QueryCache.cacheQuery_of_ne _ _ hne]; simp [h]

theorem gcache_inl_inr (a : List UInt8) (u : Vector UInt8 32) :
    (insertH c a u).2 = c.2 := rfl

theorem gcache_inr_inr (e e' : Vector UInt8 32 × Fin nLabels) (x : Draw) :
    (insertG c e x).2 e' = if e' = e then some x else c.2 e' := by
  by_cases h : e' = e
  · subst h; simp [insertG]
  · rw [insertG, QueryCache.cacheQuery_of_ne _ _ h]; simp [h]

theorem fOf_insertH (a : List UInt8) (u : Vector UInt8 32) (b : List UInt8) :
    fOf (insertH c a u) b = if b = a then u else fOf c b := by
  simp only [fOf, gcache_inl_inl]
  split_ifs <;> rfl

theorem domH_insertH (a : List UInt8) (u : Vector UInt8 32) :
    domH (insertH c a u) = insert a (domH c) := by
  ext b
  simp only [domH, Set.mem_ofPred_eq, Set.mem_insert_iff, gcache_inl_inl]
  by_cases h : b = a <;> simp [h]

theorem domG_insertH (a : List UInt8) (u : Vector UInt8 32) :
    domG (insertH c a u) = domG c := rfl

theorem firstValid_insertH (a : List UInt8) (u : Vector UInt8 32) (d : Vector UInt8 32)
    (j : Fin nLabels) (x : Draw) :
    FirstValid (insertH c a u) d j x ↔ FirstValid c d j x := Iff.rfl

theorem fOf_insertG (e : Vector UInt8 32 × Fin nLabels) (x : Draw) :
    fOf (insertG c e x) = fOf c := rfl

theorem domH_insertG (e : Vector UInt8 32 × Fin nLabels) (x : Draw) :
    domH (insertG c e x) = domH c := rfl

theorem domG_insertG (e : Vector UInt8 32 × Fin nLabels) (x : Draw) :
    domG (insertG c e x) = insert e.1 (domG c) := by
  ext d
  simp only [domG, Set.mem_ofPred_eq, Set.mem_insert_iff, gcache_inr_inr]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (d, j) = e
    · exact Or.inl (by rw [← h])
    · exact Or.inr ⟨j, by simpa [h] using hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨e.2, by simp⟩
    · by_cases h : (d, j) = e
      · exact ⟨j, by simp [h]⟩
      · exact ⟨j, by simpa [h] using hj⟩

end Insert

/-- **A fresh answer of `H` keeps a cache good** unless it collides with a cached answer, is a
digest the query or a cached input carries, or is a root a draw is cached for. -/
theorem good_insertH {r : ℕ} {c : GCache} (hc : Good r c) {a : List UInt8}
    (ha : c.1 ⟨a.toArray⟩ = none) {u : Vector UInt8 32} (hran : ∀ b ∈ domH c, fOf c b ≠ u)
    (hch : ∀ b, (b = a ∨ b ∈ domH c) → u ∉ chunks b) (hG : u ∉ domG c) :
    Good r (insertH c a u) := by
  have haD : a ∉ domH c := fun h ↦ h ha
  refine ⟨?_, ?_⟩
  · rw [domH_insertH]
    intro b₁ hb₁ b₂ hb₂ he
    simp only [fOf_insertH] at he
    have m₁ := Set.mem_insert_iff.mp hb₁
    have m₂ := Set.mem_insert_iff.mp hb₂
    by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
    · rw [h1, h2]
    · rw [ite_eq_left h1, ite_eq_right h2] at he
      exact absurd he.symm (hran b₂ (m₂.resolve_left h2))
    · rw [ite_eq_right h1, ite_eq_left h2] at he
      exact absurd he (hran b₁ (m₁.resolve_left h1))
    · rw [ite_eq_right h1, ite_eq_right h2] at he
      exact hc.1 (m₁.resolve_left h1) (m₂.resolve_left h2) he
  · intro d j x hd w hw hroot hcheck
    rw [firstValid_insertH] at hd
    set f' := fOf (insertH c a u)
    have hnot : a ∉ commitIn f' w := by
      intro hmem
      have hfa : f' a = u := by simp [f', fOf_insertH]
      rcases commitIn_parent f' w a hmem with h | ⟨b, hb, h⟩
      · rw [hfa, hroot] at h
        subst h
        exact hG ⟨j, by rw [hd.2.1]; simp⟩
      · have hb' := hw hb
        rw [domH_insertH] at hb'
        exact hch b (Set.mem_insert_iff.mp hb') (by rw [← hfa]; exact h)
    have hsub : commitIn f' w ⊆ domH c := fun b hb ↦ by
      have := hw hb
      rw [domH_insertH] at this
      rcases Set.mem_insert_iff.mp this with rfl | h
      · exact absurd hb hnot
      · exact h
    have hagree : ∀ b ∈ commitIn f' w, f' b = fOf c b := fun b hb ↦ by
      have hba : b ≠ a := fun h ↦ hnot (h ▸ hb)
      simp [f', fOf_insertH, hba]
    obtain ⟨hin, hcom⟩ := commitIn_congr f' (fOf c) w hagree
    have hsub' : commitIn (fOf c) w ⊆ domH c := by rw [hin]; exact hsub
    exact hc.2 d j x hd w hsub' (hcom.trans hroot) hcheck

/-- The condition under which a fresh draw is the one the nonce search would select so far: a
nonce's, with a valid proof of work, and no earlier nonce's cached draw valid. -/
def NewFirst (c : GCache) (d : Vector UInt8 32) (j : Fin nLabels) (x : Draw) : Prop :=
  j.val ≠ 0 ∧ powValid x.2.lane = true ∧
    ∀ i : Fin nLabels, i.val ≠ 0 → i.val < j.val → ∀ y, c.2 (d, i) = some y →
      powValid y.2.lane = false

/-- **A fresh draw keeps a cache good** when, if the nonce search would select it, every matrix
whose commitment's inputs are cached and which commits to the root passes the test on its
challenge only if it is a codeword. -/
theorem good_insertG {r : ℕ} {c : GCache} (hc : Good r c) {d : Vector UInt8 32} {j : Fin nLabels}
    (hfresh : c.2 (d, j) = none) {x : Draw}
    (hv : NewFirst c d j x → ∀ w : Fin (r * 128) → Cell, commitIn (fOf c) w ⊆ domH c →
      commitCellsWithHash (fOf c) w = d → membershipCheck x.1 w = true →
        w ∈ (leanDaErasureCode r).code) :
    Good r (insertG c (d, j) x) := by
  rw [Good, fOf_insertG, domH_insertG]
  refine ⟨hc.1, fun e k y hk ↦ ?_⟩
  obtain ⟨hk0, hky, hkv, hkpre⟩ := hk
  rw [gcache_inr_inr] at hky
  by_cases hek : (e, k) = (d, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hek
    simp only [↓reduceIte, Option.some.injEq] at hky
    subst hky
    refine hv ⟨hk0, hkv, fun i hi0 hik y' hy' ↦ hkpre i hi0 hik y' ?_⟩
    have hne : (e, i) ≠ (e, k) := fun h ↦ by
      have := congrArg Prod.snd h
      simp only at this
      omega
    rw [gcache_inr_inr]
    simp only [hne, ↓reduceIte]
    exact hy'
  · simp only [hek, ↓reduceIte] at hky
    refine hc.2 e k y ⟨hk0, hky, hkv, fun i hi0 hik y' hy' ↦ hkpre i hi0 hik y' ?_⟩
    rw [gcache_inr_inr]
    split_ifs with hei
    · rw [hei] at hy'; rw [hy'] at hfresh; cases hfresh
    · exact hy'

/-! ## One step -/

/-- The caches one step of the world can reach. -/
theorem gStep (t : GW.Domain) (c : GCache) {z} (hz : z ∈ support ((gImpl t).run c)) :
    z.2 = c ∨ (∃ a u, t = .inl (.inr ⟨a.toArray⟩) ∧ c.1 ⟨a.toArray⟩ = none ∧ z.2 = insertH c a u) ∨
      (∃ e x, t = .inr e ∧ c.2 e = none ∧ z.2 = insertG c e x) := by
  rcases t with (n | m) | e
  · left
    simp only [gImpl, SecretEncoding.idealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · obtain ⟨a, rfl⟩ := exists_bytes_eq m
    rcases h : c.1 ⟨a.toArray⟩ with _ | v
    · rw [gImpl, SecretEncoding.idealImpl_run_pub_none h, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inr (Or.inl ⟨a, u, rfl, h, rfl⟩)
    · rw [gImpl, SecretEncoding.idealImpl_run_pub_some h] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
  · rcases h : c.2 e with _ | v
    · rw [gImpl, SecretEncoding.idealImpl_run_derive_none h, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inr (Or.inr ⟨e, u, rfl, h, rfl⟩)
    · rw [gImpl, SecretEncoding.idealImpl_run_derive_some h] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl

/-- Queries of the world's oracles: every query but a coin's. -/
def hgCalls : GW.Domain → Bool
  | .inl (.inl _) => false
  | _ => true

/-- Queries of the draws. -/
abbrev gwCalls (t : GW.Domain) : Bool := t.isRight

/-- **A count of queries is their cost at one each**, the others free. -/
theorem isWeightBound_of_isQueryBoundP {ι : Type} {spec : OracleSpec ι} {α : Type}
    {oa : OracleComp spec α} {p : ι → Bool} {Q : ℕ} (h : IsQueryBoundP oa (p · = true) Q) :
    QueryCostAtMost oa (fun t ↦ if p t then 1 else 0) Q :=
  (isQueryBound_congr (fun t b ↦ by cases h : p t <;> simp [h]; omega)
    (fun t b ↦ by cases h : p t <;> simp [h])).mpr h

/-- The world's side invariant: finitely many cached inputs of `H` and roots of draws. -/
def GFin (c : GCache) : Prop := (domH c).Finite ∧ (domG c).Finite

/-- The cached inputs of `H` and roots of draws. -/
noncomputable def gSize (c : GCache) : ℕ := (domH c).ncard + (domG c).ncard

theorem gFin_step (t : GW.Domain) (c : GCache) (hc : GFin c) {z}
    (hz : z ∈ support ((gImpl t).run c)) : GFin z.2 := by
  rcases gStep t c hz with h | ⟨a, u, -, -, h⟩ | ⟨e, x, -, -, h⟩
  · rw [h]; exact hc
  · rw [h]
    exact ⟨by rw [domH_insertH]; exact hc.1.insert a, by rw [domG_insertH]; exact hc.2⟩
  · rw [h]
    exact ⟨by rw [domH_insertG]; exact hc.1, by rw [domG_insertG]; exact hc.2.insert e.1⟩

theorem gSize_step (t : GW.Domain) (c : GCache) (_hc : GFin c) {z}
    (hz : z ∈ support ((gImpl t).run c)) :
    gSize z.2 ≤ gSize c + (if hgCalls t then 1 else 0) := by
  rcases gStep t c hz with h | ⟨a, u, rfl, -, h⟩ | ⟨e, x, rfl, -, h⟩
  · rw [h]; omega
  · rw [h]
    have := Set.ncard_insert_le a (domH c)
    simp only [gSize, hgCalls, domH_insertH, domG_insertH, ite_true]
    omega
  · rw [h]
    have := Set.ncard_insert_le e.1 (domG c)
    simp only [gSize, hgCalls, domH_insertG, domG_insertG, ite_true]
    omega

theorem card_digest : Fintype.card (Vector UInt8 32) = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card, EthLib.Cryptography.Merkle.RandomOracle.card_bytes32]

/-- **The probability that a fresh answer of `H` spoils a good cache** is at most `65 N / 2^256`
for a cache of fewer than `N` cached inputs and roots. -/
theorem prob_insertH_le {r : ℕ} {c : GCache} (hc : Good r c) (hfin : GFin c) {a : List UInt8}
    (ha : c.1 ⟨a.toArray⟩ = none) (N : ℕ) (hN : gSize c + 1 ≤ N) :
    Pr{let u ← ($ᵗ (Vector UInt8 32) : ProbComp (Vector UInt8 32))}[¬ Good r (insertH c a u)] ≤
      65 * N / 2 ^ 256 := by
  classical
  let V : Finset (Vector UInt8 32) := hfin.1.toFinset.image (fOf c) ∪
    (insert a hfin.1.toFinset).biUnion chunks ∪ hfin.2.toFinset
  have hmem : ∀ u : Vector UInt8 32, ¬ Good r (insertH c a u) → u ∈ V := by
    intro u hu
    by_contra hV
    refine hu (good_insertH hc ha (fun b hb he ↦ hV ?_) (fun b hb hch ↦ hV ?_) ?_)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b, hfin.1.mem_toFinset.mpr hb, he⟩))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, ?_, hch⟩))
      rcases hb with rfl | hb
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hfin.1.mem_toFinset.mpr hb)
    · intro hG
      exact hV (Finset.mem_union_right _ (hfin.2.mem_toFinset.mpr hG))
  have hV : (V.card : ℝ≥0∞) ≤ 65 * N := by
    have h1 : (hfin.1.toFinset.image (fOf c)).card ≤ (domH c).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin.1]; exact Finset.card_image_le
    have h2 : ((insert a hfin.1.toFinset).biUnion chunks).card ≤ 64 * ((domH c).ncard + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun b _ ↦ card_chunks_le b).trans ?_
      rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin.1]
      have := Finset.card_insert_le a hfin.1.toFinset
      nlinarith
    have h3 : hfin.2.toFinset.card = (domG c).ncard := (Set.ncard_eq_toFinset_card _ hfin.2).symm
    have hcard : V.card ≤ 65 * N := by
      refine (Finset.card_union_le _ _).trans ?_
      refine (add_le_add (Finset.card_union_le _ _) le_rfl).trans ?_
      unfold gSize at hN
      omega
    exact_mod_cast hcard
  calc Pr{let u ← ($ᵗ (Vector UInt8 32) : ProbComp (Vector UInt8 32))}[¬ Good r (insertH c a u)]
      ≤ Pr{let u ← ($ᵗ (Vector UInt8 32) : ProbComp (Vector UInt8 32))}[u ∈ V] :=
        prEvent_mono _ _ _ fun u hu ↦ hmem u hu
    _ = V.card / 2 ^ 256 := by
        rw [SampleableType.prEvent_uniformSample, card_digest, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        norm_num
    _ ≤ 65 * N / 2 ^ 256 := by gcongr

/-- **A fresh draw spoils a good cache** only if the nonce search would select it and its
challenge accepts the one non-codeword matrix committed to the root: a valid proof of work and an
accepting challenge, at most `2^-10 · (2^13 - 1) / 2^128` (`prob_valid_accept_le`). -/
theorem prob_insertG_le {r : ℕ} (hr : r ≤ maxRows) {c : GCache} (hc : Good r c) {d : Vector UInt8 32}
    {j : Fin nLabels} (hfresh : c.2 (d, j) = none) :
    Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[¬ Good r (insertG c (d, j) x)] ≤
      (2 ^ 13 - 1) / 2 ^ 138 := by
  classical
  by_cases hS : ∃ w : Fin (r * 128) → Cell, commitIn (fOf c) w ⊆ domH c ∧
      commitCellsWithHash (fOf c) w = d ∧ w ∉ (leanDaErasureCode r).code
  · obtain ⟨w₀, hw₀, hd₀, hn₀⟩ := hS
    obtain ⟨i, hi⟩ := not_mem_code_row hn₀
    calc Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[¬ Good r (insertG c (d, j) x)]
        ≤ Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[
            powValid x.2.lane = true ∧ x.1 ∈ acceptSet (matrixRow w₀ i)] := by
          refine prEvent_mono _ _ _ fun x hx ↦ ?_
          by_contra hck
          refine hx (good_insertG hc hfresh fun hnew w hw hd hm ↦ ?_)
          have hw0 : w = w₀ := commit_unique hr hc.1 hw hw₀ (hd.trans hd₀.symm)
          rw [hw0] at hm
          exfalso
          apply hck
          refine ⟨hnew.2.1, ?_⟩
          rw [mem_acceptSet]
          exact (membershipCheck_iff x.1 w₀).mp hm i
      _ ≤ (2 ^ 13 - 1) / 2 ^ 138 := prob_valid_accept_le (card_acceptSet_le hi)
  · push Not at hS
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦
      hx (good_insertG hc hfresh fun _ w hw hd _ ↦ hS w hw hd)) zero_le

/-- **The budget of a run of the world**: from a good cache of at most `N - Q₁` cached inputs and
roots, a run of at most `Q₁` queries, `Q₂` of them of draws, ends in a bad cache with probability
at most `Q₁ · 65 N / 2^256 + Q₂ · 2^-10 · (2^13 - 1) / 2^128`. -/
theorem prob_run_not_good_le (r : ℕ) (hr : r ≤ maxRows) {α : Type} (Y : OracleComp GW α)
    (c₀ : GCache) (hg : Good r c₀) (hf : GFin c₀) (N Q₁ Q₂ : ℕ)
    (h1 : IsQueryBoundP Y (hgCalls · = true) Q₁) (h2 : IsQueryBoundP Y (gwCalls · = true) Q₂)
    (hN : gSize c₀ + Q₁ ≤ N) :
    Pr{let z ← (simulateQ gImpl Y).run c₀}[¬ Good r z.2] ≤
      Q₁ * (65 * N / 2 ^ 256) + Q₂ * ((2 ^ 13 - 1) / 2 ^ 138) := by
  classical
  have h := prEvent_run_bad_le₂ gImpl (fun c ↦ ¬ Good r c) GFin
    (fun t ↦ if hgCalls t then 1 else 0) (fun t ↦ if gwCalls t then 1 else 0) gSize N
    (65 * N / 2 ^ 256) ((2 ^ 13 - 1) / 2 ^ 138) (fun t c hc z hz ↦ gFin_step t c hc hz)
    (fun t c hc z hz ↦ gSize_step t c hc hz) ?_ Y Q₁ Q₂ (isWeightBound_of_isQueryBoundP h1)
    (isWeightBound_of_isQueryBoundP h2) c₀ hf hN
  · refine h.trans (le_of_eq ?_)
    simp [hg]
  · intro t c hfin hgood hN
    simp only [not_not] at hgood
    have hkeep : ∀ {β : Type} (X : ProbComp (β × GCache)), (∀ z ∈ support X, z.2 = c) →
        Pr{let z ← X}[¬ Good r z.2] = 0 := fun X hX ↦
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb ↦ hb ((hX z hz).symm ▸ hgood)
    rcases t with (n | m) | e
    · refine le_of_eq_of_le (hkeep _ fun z hz ↦ ?_) zero_le
      rcases gStep _ c hz with h | ⟨a, u, h, -, -⟩ | ⟨e, x, h, -, -⟩
      · exact h
      · cases h
      · cases h
    · obtain ⟨a, rfl⟩ := exists_bytes_eq m
      rcases h : c.1 ⟨a.toArray⟩ with _ | u
      · rw [gImpl, SecretEncoding.idealImpl_run_pub_none h, prEvent_map]
        refine (prob_insertH_le hgood hfin h N (by simpa [hgCalls] using hN)).trans ?_
        simp [hgCalls, gwCalls]
      · rw [gImpl, SecretEncoding.idealImpl_run_pub_some h]
        simp only [prEvent_pure]
        simp [hgood]
    · rcases h : c.2 e with _ | x
      · rw [gImpl, SecretEncoding.idealImpl_run_derive_none h, prEvent_map]
        obtain ⟨d, j⟩ := e
        refine (prob_insertG_le hr hgood h).trans ?_
        simp [hgCalls, gwCalls]
      · rw [gImpl, SecretEncoding.idealImpl_run_derive_some h]
        simp only [prEvent_pure]
        simp [hgood]

/-- **A run of the world keeps the side invariant and grows by at most its queries.** -/
theorem run_gFin_gSize {α : Type} (Y : OracleComp GW α) (Q₁ : ℕ)
    (h1 : IsQueryBoundP Y (hgCalls · = true) Q₁) (c₀ : GCache) (hf : GFin c₀) :
    ∀ z ∈ support ((simulateQ gImpl Y).run c₀), GFin z.2 ∧ gSize z.2 ≤ gSize c₀ + Q₁ := by
  have h1' := isWeightBound_of_isQueryBoundP h1
  clear h1
  induction Y using OracleComp.inductionOn generalizing Q₁ c₀ with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hf, Nat.le_add_right _ _⟩
  | query_bind t k ih =>
    intro z hz
    rw [isWeightBound_query_bind_iff] at h1'
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hfw := gFin_step t c₀ hf hw
    have hsw := gSize_step t c₀ hf hw
    obtain ⟨hfz, hsz⟩ := ih w.1 (Q₁ - (if hgCalls t then 1 else 0)) w.2 hfw (h1'.2 w.1) z hz
    exact ⟨hfz, by omega⟩

/-! ## The verifier's nonce search: one fresh try

The challenges of the adversary's root are read label by label (`oracleChallenges`), as the nonce
search tries the nonces. A fresh draw spoils a good cache only if it is the one the search
selects, a valid proof of work after invalid ones, and its challenge accepts the one non-codeword
matrix committed to the root; the search stops at its first valid draw, so along the reading at
most one fresh draw is selected, and its challenge is uniform whatever the proofs of work: the
reading spoils a good cache with probability at most `(2^13 - 1) / 2^128`
(`prob_readVec_not_good_le`), however many draws it samples. -/

/-- **The draws that can spoil a good cache**: if a fresh draw spoils it, the search would select
it and its challenge lies in a set of at most `2^13 - 1` challenges. -/
theorem not_good_insertG_sub {r : ℕ} (hr : r ≤ maxRows) {c : GCache} (hc : Good r c)
    {d : Vector UInt8 32} {j : Fin nLabels} (hfresh : c.2 (d, j) = none) :
    ∃ A : Finset E, A.card ≤ 2 ^ 13 - 1 ∧ ∀ x : Draw,
      ¬ Good r (insertG c (d, j) x) → NewFirst c d j x ∧ x.1 ∈ A := by
  classical
  by_cases hS : ∃ w : Fin (r * 128) → Cell, commitIn (fOf c) w ⊆ domH c ∧
      commitCellsWithHash (fOf c) w = d ∧ w ∉ (leanDaErasureCode r).code
  · obtain ⟨w₀, hw₀, hd₀, hn₀⟩ := hS
    obtain ⟨i, hi⟩ := not_mem_code_row hn₀
    refine ⟨acceptSet (matrixRow w₀ i), card_acceptSet_le hi, fun x hx ↦ ?_⟩
    by_contra hck
    refine hx (good_insertG hc hfresh fun hnew w hw hd hm ↦ ?_)
    have hw0 : w = w₀ := commit_unique hr hc.1 hw hw₀ (hd.trans hd₀.symm)
    rw [hw0] at hm
    exfalso
    apply hck
    refine ⟨hnew, ?_⟩
    rw [mem_acceptSet]
    exact (membershipCheck_iff x.1 w₀).mp hm i
  · push Not at hS
    refine ⟨∅, by simp, fun x hx ↦ absurd (good_insertG hc hfresh fun _ w hw hd _ ↦ hS w hw hd) hx⟩

/-- No cached nonce's draw of root `d` below label `k` has a valid proof of work. -/
def OpenBelow (c : GCache) (d : Vector UInt8 32) (k : ℕ) : Prop :=
  ∀ i : Fin nLabels, i.val ≠ 0 → i.val < k → ∀ y, c.2 (d, i) = some y →
    powValid y.2.lane = false

noncomputable instance (c : GCache) (d : Vector UInt8 32) (k : ℕ) :
    Decidable (OpenBelow c d k) := Classical.propDecidable _

/-- The labels of root `d` below `k` are cached. -/
def CoveredBelow (c : GCache) (d : Vector UInt8 32) (k : ℕ) : Prop :=
  ∀ i : Fin nLabels, i.val < k → c.2 (d, i) ≠ none

theorem openBelow_mono {c : GCache} {d : Vector UInt8 32} {k k' : ℕ} (hk : k' ≤ k)
    (h : OpenBelow c d k) : OpenBelow c d k' :=
  fun i hi0 hik ↦ h i hi0 (by omega)

/-- A bad final cache ignores a pure last step. -/
theorem prEvent_run_bind_pure {α β : Type} (r : ℕ) (X : OracleComp GW α) (f : α → β)
    (c : GCache) :
    Pr{let z ← (simulateQ gImpl (X >>= fun a ↦ pure (f a))).run c}[¬ Good r z.2] =
      Pr{let z ← (simulateQ gImpl X).run c}[¬ Good r z.2] := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure]
  rw [bind_pure_comp, prEvent_map]

/-- An event after a bind is at most the prefix-weighted sum of bounds of the continuation's. -/
theorem prEvent_bind_le_tsum {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop)
    (g : α → ℝ≥0∞) (hg : ∀ x ∈ support mx, Pr{let y ← f x}[P y] ≤ g x) :
    Pr{let y ← mx >>= f}[P y] ≤ ∑' x, Pr{let z ← mx}[z = x] * g x := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ support mx
  · gcongr; exact hg x hx
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]

/-- **A fresh draw at label `k`, then the rest of the reading**: at most `(2^13 - 1) / 2^128` when
no earlier nonce's draw is valid, nothing otherwise. -/
theorem prob_fresh_step_le {β : Type} {r : ℕ} (hr : r ≤ maxRows) {c : GCache} (hc : Good r c)
    {d : Vector UInt8 32} {j : Fin nLabels} (hfresh : c.2 (d, j) = none)
    (F : Draw → ProbComp (β × GCache))
    (hF : ∀ x, Good r (insertG c (d, j) x) →
      Pr{let z ← F x}[¬ Good r z.2] ≤
        if OpenBelow (insertG c (d, j) x) d (j.val + 1) then (2 ^ 13 - 1) / 2 ^ 128 else 0) :
    Pr{let z ← ($ᵗ Draw : ProbComp Draw) >>= F}[¬ Good r z.2] ≤
      if OpenBelow c d j.val then (2 ^ 13 - 1) / 2 ^ 128 else 0 := by
  classical
  obtain ⟨A, hA, hsub⟩ := not_good_insertG_sub hr hc hfresh
  set ε : ℝ≥0∞ := (2 ^ 13 - 1) / 2 ^ 128
  -- the continuation's bound
  let g : Draw → ℝ≥0∞ := fun x ↦
    (if NewFirst c d j x ∧ x.1 ∈ A then 1 else 0) +
      (if OpenBelow (insertG c (d, j) x) d (j.val + 1) then ε else 0)
  have hFg : ∀ x ∈ support ($ᵗ Draw : ProbComp Draw), Pr{let z ← F x}[¬ Good r z.2] ≤ g x := by
    intro x _
    by_cases hg : Good r (insertG c (d, j) x)
    · exact (hF x hg).trans le_add_self
    · refine (prEvent_le_one _).trans (le_add_right ?_)
      rw [ite_eq_left (hsub x hg)]
  refine (prEvent_bind_le_tsum _ F _ g hFg).trans ?_
  -- the weighted sum
  have hsplit : ∑' x, Pr{let z ← ($ᵗ Draw : ProbComp Draw)}[z = x] * g x =
      Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[NewFirst c d j x ∧ x.1 ∈ A] +
        ε * Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[
          OpenBelow (insertG c (d, j) x) d (j.val + 1)] := by
    rw [prEvent_eq_tsum_ite _ (fun x : Draw ↦ NewFirst c d j x ∧ x.1 ∈ A),
      prEvent_eq_tsum_ite _ (fun x : Draw ↦ OpenBelow (insertG c (d, j) x) d (j.val + 1)),
      ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun x ↦ ?_
    simp only [g]
    split_ifs <;> ring
  rw [hsplit]
  -- an open prefix and a new invalid draw keep it open
  have hopen : ∀ x, OpenBelow (insertG c (d, j) x) d (j.val + 1) →
      OpenBelow c d j.val ∧ (j.val ≠ 0 → powValid x.2.lane = false) := by
    intro x hx
    refine ⟨fun i hi0 hik y hy ↦ hx i hi0 (by omega) y ?_, fun hj0 ↦ hx j hj0 (by omega) x
      (by simp [insertG])⟩
    have hne : (d, i) ≠ (d, j) := fun h ↦ by
      have := congrArg Prod.snd h
      simp only at this
      omega
    rw [gcache_inr_inr]
    simp only [hne, ↓reduceIte]
    exact hy
  by_cases hO : OpenBelow c d j.val
  · simp only [hO, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · -- the seed's draw is never selected
      have h0 : Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[NewFirst c d j x ∧ x.1 ∈ A] = 0 :=
        prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ hx.1.1 hj0
      rw [h0, zero_add]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · -- a selected draw needs a valid proof of work; otherwise the prefix stays open
      have h1 : Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[NewFirst c d j x ∧ x.1 ∈ A] ≤
          Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true ∧ x.1 ∈ A] :=
        prEvent_mono _ _ _ fun x hx ↦ ⟨hx.1.2.1, hx.2⟩
      have h2 : Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[
          OpenBelow (insertG c (d, j) x) d (j.val + 1)] ≤
          Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[¬ powValid x.2.lane = true] :=
        prEvent_mono _ _ _ fun x hx h ↦ by rw [(hopen x hx).2 hj0] at h; cases h
      have hone : Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true] +
          Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[¬ powValid x.2.lane = true] ≤ 1 := by
        rw [OracleComp.prEvent_not_eq_one_sub, add_tsub_cancel_of_le (prEvent_le_one _)]
      calc Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[NewFirst c d j x ∧ x.1 ∈ A] +
            ε * Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[
              OpenBelow (insertG c (d, j) x) d (j.val + 1)]
          ≤ Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true] * ε +
            ε * Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[¬ powValid x.2.lane = true] := by
            refine add_le_add (h1.trans ?_) (by gcongr)
            rw [prob_valid_accept_eq]
            gcongr
            rw [card_E, Nat.cast_pow, Nat.cast_ofNat]
            refine ENNReal.div_le_div_right ?_ _
            calc (A.card : ℝ≥0∞) ≤ ((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hA
              _ = 2 ^ 13 - 1 := by rw [ENNReal.natCast_sub]; norm_num
        _ = ε * (Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true] +
            Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[¬ powValid x.2.lane = true]) := by ring
        _ ≤ ε * 1 := by gcongr
        _ = ε := mul_one ε
  · simp only [hO, ↓reduceIte]
    have h0 : Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[NewFirst c d j x ∧ x.1 ∈ A] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ hO fun i hi0 hik y hy ↦
        hx.1.2.2 i hi0 hik y hy
    have h1 : Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[
        OpenBelow (insertG c (d, j) x) d (j.val + 1)] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ hO (hopen x hx).1
    rw [h0, h1, mul_zero, add_zero]

theorem run_gaP (d : Vector UInt8 32) (j : Fin nLabels) (c : GCache) :
    (simulateQ gImpl (challengeQuery (Msg := ByteArray) (Dg := Vector UInt8 32) (Z := Draw) d j)).run c =
      (gImpl (.inr (d, j))).run c := by
  rw [challengeQuery, simulateQ_spec_query]

/-- **Reading root `d`'s draws from label `k` on** spoils a good cache whose labels below `k` are
cached with probability at most `(2^13 - 1) / 2^128` if no earlier nonce's draw is valid, and
not at all otherwise. -/
theorem prob_readFrom_le (r : ℕ) (hr : r ≤ maxRows) (d : Vector UInt8 32) :
    ∀ (m k : ℕ), k + m = nLabels →
    ∀ c : GCache, Good r c → CoveredBelow c d k →
      Pr{let z ← (simulateQ gImpl (((List.finRange nLabels).drop k).mapM
          (challengeQuery (Msg := ByteArray) (Dg := Vector UInt8 32) (Z := Draw) d))).run c}[
          ¬ Good r z.2] ≤
        if OpenBelow c d k then (2 ^ 13 - 1) / 2 ^ 128 else 0
  | 0, k, hk, c, hc, _ => by
    classical
    rw [List.drop_of_length_le (by simp only [List.length_finRange]; omega), List.mapM_nil,
      simulateQ_pure, StateT.run_pure, prEvent_pure]
    simp [hc]
  | m + 1, k, hk, c, hc, hcov => by
    classical
    have hlt : k < nLabels := by omega
    have hdrop : (List.finRange nLabels).drop k =
        (⟨k, hlt⟩ : Fin nLabels) :: (List.finRange nLabels).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hlt),
        List.getElem_finRange]
      rfl
    rw [hdrop, List.mapM_cons, simulateQ_bind, StateT.run_bind, run_gaP]
    set j : Fin nLabels := ⟨k, hlt⟩ with hj
    rcases hcj : c.2 (d, j) with _ | y
    · -- a fresh draw
      rw [gImpl, SecretEncoding.idealImpl_run_derive_none hcj, bind_map_left]
      refine prob_fresh_step_le hr hc hcj _ fun x hgx ↦ ?_
      rw [prEvent_run_bind_pure]
      refine prob_readFrom_le r hr d m (k + 1) (by omega) _ hgx fun i hi ↦ ?_
      change (insertG c (d, j) x).2 (d, i) ≠ none
      rw [gcache_inr_inr]
      split_ifs
      · simp
      · exact hcov i (by
          have : i ≠ j := fun h ↦ by simp_all
          have : i.val ≠ k := fun h ↦ this (Fin.ext h)
          omega)
    · -- a cached draw
      rw [gImpl, SecretEncoding.idealImpl_run_derive_some hcj, pure_bind, prEvent_run_bind_pure]
      refine (prob_readFrom_le r hr d m (k + 1) (by omega) c hc fun i hi ↦ ?_).trans ?_
      · by_cases hik : i.val = k
        · rw [show i = j from Fin.ext hik, hcj]; simp
        · exact hcov i (by omega)
      · by_cases h1 : OpenBelow c d (k + 1)
        · simp [h1, openBelow_mono (Nat.le_succ k) h1]
        · simp [h1]

/-- **The verifier's reading of the root's draws spoils a good cache** with probability at most
`(2^13 - 1) / 2^128`: one fresh try, however many nonces it tries. -/
theorem prob_readVec_not_good_le (r : ℕ) (hr : r ≤ maxRows) (d : Vector UInt8 32) (c : GCache)
    (hc : Good r c) :
    Pr{let z ← (simulateQ gImpl (oracleChallenges (Msg := ByteArray) (Dg := Vector UInt8 32)
        (Z := Draw) (n := nLabels) d)).run c}[¬ Good r z.2] ≤ (2 ^ 13 - 1) / 2 ^ 128 := by
  have h := prob_readFrom_le r hr d nLabels 0 (by omega) c hc fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  rw [List.drop_zero] at h
  refine h.trans ?_
  split_ifs <;> simp

/-- **Reading a root's draws** caches draws of that root alone. -/
theorem mapM_gaP_support (d : Vector UInt8 32) : ∀ (L : List (Fin nLabels)) (c : GCache) {z},
    z ∈ support ((simulateQ gImpl (L.mapM (challengeQuery (Msg := ByteArray)
      (Dg := Vector UInt8 32) (Z := Draw) d))).run c) →
      domH z.2 = domH c ∧ fOf z.2 = fOf c ∧ domG z.2 ⊆ insert d (domG c)
  | [], c, z, hz => by
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl, Set.subset_insert _ _⟩
  | j :: L, c, z, hz => by
    rw [List.mapM_cons, simulateQ_bind, StateT.run_bind, run_gaP, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨q, hq, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨h1, h2, h3⟩ := mapM_gaP_support d L p.2 hq
    have hp' : domH p.2 = domH c ∧ fOf p.2 = fOf c ∧ domG p.2 ⊆ insert d (domG c) := by
      rcases hcj : c.2 (d, j) with _ | y
      · rw [gImpl, SecretEncoding.idealImpl_run_derive_none hcj, support_map] at hp
        obtain ⟨x, -, rfl⟩ := hp
        exact ⟨domH_insertG c _ x, fOf_insertG c _ x, by
          change domG (insertG c (d, j) x) ⊆ _
          rw [domG_insertG]⟩
      · rw [gImpl, SecretEncoding.idealImpl_run_derive_some hcj] at hp
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨rfl, rfl, Set.subset_insert _ _⟩
    refine ⟨h1.trans hp'.1, h2.trans hp'.2.1, h3.trans ?_⟩
    rw [Set.insert_subset_iff]
    exact ⟨Set.mem_insert _ _, hp'.2.2⟩

/-- The draws of root `d` at the labels `L`, as `oracleChallenges` reads them at all labels. -/
noncomputable def readL (L : List (Fin nLabels)) (d : Vector UInt8 32) :
    OracleComp GW MembershipChallenge :=
  drawsVec <$> L.mapM (challengeQuery (Msg := ByteArray) (Dg := Vector UInt8 32) (Z := Draw) d)

theorem readVec_eq_readL (d : Vector UInt8 32) :
    drawsVec <$> oracleChallenges (Msg := ByteArray) (Dg := Vector UInt8 32) (Z := Draw)
      (n := nLabels) d = readL (List.finRange nLabels) d := rfl

/-- After reading a root's draws, the side invariant holds and the cache grew by one root. -/
theorem readL_gFin_gSize (L : List (Fin nLabels)) (d : Vector UInt8 32) (c : GCache)
    (hf : GFin c) {z} (hz : z ∈ support ((simulateQ gImpl (readL L d)).run c)) :
    GFin z.2 ∧ gSize z.2 ≤ gSize c + 1 := by
  rw [readL, simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨h1, -, h3⟩ := mapM_gaP_support d L c hp
  have hfin : (domG p.2).Finite := (hf.2.insert d).subset h3
  refine ⟨⟨by simp only [h1]; exact hf.1, hfin⟩, ?_⟩
  have := Set.ncard_le_ncard h3 (hf.2.insert d)
  have := Set.ncard_insert_le d (domG c)
  simp only [gSize, h1]
  omega

/-! ## Replaying a coin-free run against its final cache -/

/-- **A cache as a partial function**: the oracles answered by its entries, coins by none. -/
def replayImpl (c : GCache) : QueryImpl GW Option
  | .inl (.inl _) => none
  | .inl (.inr m) => c.1 m
  | .inr e => c.2 e

theorem replayImpl_mono {c c' : GCache} (h : c ≤ c') {t : GW.Domain} {v : GW.Range t}
    (hv : replayImpl c t = some v) : replayImpl c' t = some v := by
  rcases t with (n | m) | e
  · cases hv
  · exact h.1 hv
  · exact h.2 hv

/-- One step of the world, not a coin, keeps the cache and records its answer. -/
theorem le_of_mem_support_gImpl (t : GW.Domain) (ht : hgCalls t = true) (c : GCache) {w}
    (hw : w ∈ support ((gImpl t).run c)) : c ≤ w.2 ∧ replayImpl w.2 t = some w.1 := by
  rcases t with (n | m) | e
  · cases ht
  · rcases h : c.1 m with _ | v
    · rw [gImpl, SecretEncoding.idealImpl_run_pub_none h, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact ⟨⟨QueryCache.le_cacheQuery _ h, le_rfl⟩, by simp [replayImpl]⟩
    · rw [gImpl, SecretEncoding.idealImpl_run_pub_some h] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨le_rfl, h⟩
  · rcases h : c.2 e with _ | v
    · rw [gImpl, SecretEncoding.idealImpl_run_derive_none h, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact ⟨⟨le_rfl, QueryCache.le_cacheQuery _ h⟩, by simp [replayImpl]⟩
    · rw [gImpl, SecretEncoding.idealImpl_run_derive_some h] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨le_rfl, h⟩

/-- **A coin-free run is read off its final cache**: replayed against it, the computation
returns the run's result. -/
theorem replay_of_mem_support {α : Type} (X : OracleComp GW α)
    (hX : AllQueriesSatisfy X (hgCalls · = true)) (c : GCache) {z : α × GCache}
    (hz : z ∈ support ((simulateQ gImpl X).run c)) :
    c ≤ z.2 ∧ simulateQ (replayImpl z.2) X = some z.1 := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, rfl⟩
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hX
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hcw, hwt⟩ := le_of_mem_support_gImpl t hX.1 c hw
    obtain ⟨hwz, hrep⟩ := ih w.1 (hX.2 w.1) w.2 hz
    refine ⟨hcw.trans hwz, ?_⟩
    rw [simulateQ_bind, simulateQ_spec_query]
    change (replayImpl z.2 t >>= fun u ↦ simulateQ (replayImpl z.2) (k u)) = some z.1
    rw [replayImpl_mono hwz hwt]
    exact hrep

end LeanDa
end

end

-- LeanDa/Straight.lean
section

@[expose] public section

/-!
# The membership test's soundness by a straight-line argument

The simulated world (the seeded duplex's, `LeanDa.StraightBound`: `H` and the challenges random
oracles, the adversary's permutation calls simulated) is bounded without Benedikt Wagner's
forking step. It is stated for a code-binding adversary, an oracle-free argument `ps` and an
extractor `ext`; the membership game is the case of an adversary that opens no cell, the argument
that accepts everything and the extractor that returns its proof (`LeanDa.End`). After the
adversary and the challenges of its root, the straight-line verdict (`tailH`) commits to the
extracted matrix `w` with `H` and, when the argument's proof verifies and `w` satisfies the
relation, returns whether `w` is not a codeword, or else whether the first opening that disagrees
with `w` verifies.

* **The verdict is a bad cache** (`not_good_of_tail`): in the world of `LeanDa.Straight`, a
  true verdict leaves a cache that is not good: either the draw the nonce search selects was drawn
  when the one matrix committed to the root was not a codeword and passes (with no valid nonce the
  check is on every challenge, which only codewords pass), or `H` collides (the disagreeing
  opening verifies, `verifyCell_agree`), or a fresh answer of `H` hit a digest already carried
  (the matrix's tree completed after the root's draws).
* **The bad cache's probability** is bounded in `LeanDa.StraightBound`.

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA. The
straight-line argument replaces his forking step; it is built on his framework and his games.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common PqDas
open EthLib.Cryptography.Indifferentiability (RomSpec)
open EthLib.Cryptography.Sponge.SeededDuplex (challengeQuery)
open scoped ENNReal

namespace LeanDa

attribute [local irreducible] logMaxRows

/-- A code-binding adversary's output: a commitment with its proof, and the opened cells. -/
abbrev CbOut (r : ℕ) (Proof : Type) :=
  (Vector UInt8 32 × Proof) × List (Fin (r * 128) × Cell × ByteOpening)

/-! ## The straight-line verdict -/

section Tail

variable (r : ℕ) {Crs Proof : Type}
  {rel : Unit × Vector UInt8 32 × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
  (ps : Nark (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell) Crs
      Proof rel)
  (ext : Nark.Extractor (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell)
      Crs Proof)

/-- The first opened cell that disagrees with a matrix. -/
def firstBad (w : Fin (r * 128) → Cell) (l : List (Fin (r * 128) × Cell × ByteOpening)) :
    Option (Fin (r * 128) × Cell × ByteOpening) :=
  l.find? fun o ↦ decide (o.2.1 ≠ w o.1)

open Classical in
/-- **The straight-line verdict**, `H` an oracle: the extracted matrix's root; when the proof
verifies and the matrix satisfies the relation, whether it is not a codeword, or else whether the
first opening that disagrees with it verifies (with a path of the tree's height). -/
noncomputable def tailH (crs : Crs) (out : CbOut r Proof) (l : MembershipChallenge) :
    OracleComp (RomSpec ByteArray (Vector UInt8 32)) Bool := do
  let root ← commitCellsMWithHash hH (ext crs ((), out.1.1, l) out.1.2)
  if ps.verify crs ((), out.1.1, l) out.1.2 = true ∧ root = out.1.1 ∧
      membershipCheckOpt (selectChal l) (ext crs ((), out.1.1, l) out.1.2) = true then
    if ext crs ((), out.1.1, l) out.1.2 ∈ (leanDaErasureCode r).code then
      match firstBad r (ext crs ((), out.1.1, l) out.1.2) out.2 with
      | some o =>
        if o.2.2.path.length = 7 + logMaxRows then verifyCellMWithHash hH r out.1.1 o.1 o.2.1 o.2.2
        else pure false
      | none => pure false
    else pure true
  else pure false

/-! ### Coin-free -/

variable {ι : Type} {spec : OracleSpec ι} (P : ι → Prop)

theorem noCoins_mapM {β γ : Type} (F : β → OracleComp spec γ)
    (hF : ∀ b, AllQueriesSatisfy (F b) P) (l : List β) : AllQueriesSatisfy (l.mapM F) P := by
  induction l with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons b l ih =>
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (hF b) fun _ ↦ allQueriesSatisfy_bind ih fun _ ↦
      allQueriesSatisfy_pure _ _

variable (H : List UInt8 → OracleComp spec (Vector UInt8 32))
  (hHc : ∀ a, AllQueriesSatisfy (H a) P)
include hHc

theorem noCoins_merkleRootM (d : ℕ) :
    ∀ L : ℕ → OracleComp spec (Vector UInt8 32), (∀ i, AllQueriesSatisfy (L i) P) →
      AllQueriesSatisfy (merkleRootMWithHash H d L) P := by
  induction d with
  | zero => intro L hL; exact hL 0
  | succ d ih =>
    intro L hL
    exact ih _ fun i ↦ allQueriesSatisfy_bind (hL _) fun _ ↦
      allQueriesSatisfy_bind (hL _) fun _ ↦ hHc _

theorem noCoins_commitCellsM {r : ℕ} (c : Fin (r * 128) → Cell) :
    AllQueriesSatisfy (commitCellsMWithHash H c) P :=
  allQueriesSatisfy_bind (noCoins_merkleRootM P H hHc _ _ fun _ ↦
    noCoins_merkleRootM P H hHc _ _ fun _ ↦ hHc _) fun _ ↦ hHc _

theorem noCoins_walkM (path : List (Vector UInt8 32)) :
    ∀ (idx : ℕ) (node : Vector UInt8 32), AllQueriesSatisfy (walkMWithHash H idx node path) P := by
  induction path with
  | nil => intro idx node; exact allQueriesSatisfy_pure _ _
  | cons s rest ih => intro idx node; exact allQueriesSatisfy_bind (hHc _) fun _ ↦ ih _ _

theorem noCoins_verifyCellM (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) : AllQueriesSatisfy (verifyCellMWithHash H r com p x τ) P :=
  allQueriesSatisfy_bind (hHc _) fun _ ↦ allQueriesSatisfy_bind (noCoins_walkM P H hHc _ _ _)
    fun _ ↦ allQueriesSatisfy_pure _ _

omit hHc

/-- `H` among coins and `H` is no coin. -/
theorem noCoins_hH (a : List UInt8) : AllQueriesSatisfy (LeanDa.hH a) (·.isRight = true) :=
  (allQueriesSatisfy_query_iff _ _).mpr rfl

theorem noCoins_tailH (crs : Crs) (out : CbOut r Proof) (l : MembershipChallenge) :
    AllQueriesSatisfy (tailH r ps ext crs out l) (·.isRight = true) := by
  classical
  unfold tailH
  refine allQueriesSatisfy_bind (noCoins_commitCellsM _ _ noCoins_hH _) fun root ↦ ?_
  split_ifs
  · split
    · split_ifs
      · exact noCoins_verifyCellM _ _ noCoins_hH _ _ _ _ _
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

end Tail

/-! ## The straight-line world -/

section World

/-- `H` as the straight-line world queries it. -/
theorem noCoins_embG {α : Type} (Y : OracleComp (RomSpec ByteArray (Vector UInt8 32)) α)
    (hY : AllQueriesSatisfy Y (·.isRight = true)) :
    AllQueriesSatisfy (simulateQ embG Y) (hgCalls · = true) := by
  induction Y using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hY
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with n | a
    · exact absurd hY.1 (by simp)
    · exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨rfl, fun u ↦ ih u (hY.2 u)⟩

theorem noCoins_readL (L : List (Fin nLabels)) (d : Vector UInt8 32) :
    AllQueriesSatisfy (readL L d) (hgCalls · = true) := by
  rw [readL, map_eq_bind_pure_comp]
  refine allQueriesSatisfy_bind (noCoins_mapM _ _ (fun j ↦ ?_) _) fun _ ↦ allQueriesSatisfy_pure _ _
  exact (allQueriesSatisfy_query_iff _ _).mpr rfl

/-- A cache's `H` as a partial function on the computations with coins and `H`. -/
def lookupH (c : GCache) : QueryImpl (RomSpec ByteArray (Vector UInt8 32)) Option
  | .inl _ => none
  | .inr m => c.1 m

theorem replay_embG (c : GCache) {α : Type}
    (Y : OracleComp (RomSpec ByteArray (Vector UInt8 32)) α) :
    simulateQ (replayImpl c) (simulateQ embG Y) = simulateQ (lookupH c) Y := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | a
  · simp only [QueryImpl.apply_compose, embG, withDerivationsLift, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, embG, withDerivationsLift, simulateQ_spec_query]
    rfl

/-- **The draws a replay reads** are the cache's. -/
theorem replay_mapM_gaP (c : GCache) (d : Vector UInt8 32) : ∀ (L : List (Fin nLabels))
    (ls : List Draw), simulateQ (replayImpl c) (L.mapM (challengeQuery (Msg := ByteArray)
      (Dg := Vector UInt8 32) (Z := Draw) d)) = some ls →
      ∃ h : ls.length = L.length, ∀ i (hi : i < L.length), c.2 (d, L[i]) = some (ls[i]'(h ▸ hi))
  | [], ls, h => by
    simp only [List.mapM_nil, simulateQ_pure] at h
    cases h
    exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | j :: L, ls, h => by
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure] at h
    rw [show simulateQ (replayImpl c) (challengeQuery (Msg := ByteArray) (Dg := Vector UInt8 32)
      (Z := Draw) d j) = c.2 (d, j) from by simp [challengeQuery, replayImpl]] at h
    simp only [Option.bind_eq_bind', Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hj, ls', hL, rfl⟩ := h
    obtain ⟨hlen, hval⟩ := replay_mapM_gaP c d L ls' hL
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa using hj
    | succ i => simpa using hval i (by simpa using hi)

/-- **A replay of the reading of all labels** reads the cache's draws. -/
theorem replay_readL (c : GCache) (d : Vector UInt8 32) (L : List (Fin nLabels))
    (hlen : L.length = nLabels) (hidx : ∀ i (hi : i < L.length), (L[i]).val = i)
    (l : MembershipChallenge) (h : simulateQ (replayImpl c) (readL L d) = some l) :
    ∀ j : Fin nLabels, c.2 (d, j) = some (l j) := by
  rw [readL, simulateQ_map] at h
  rcases hL : simulateQ (replayImpl c) (L.mapM (challengeQuery (Msg := ByteArray)
    (Dg := Vector UInt8 32) (Z := Draw) d)) with _ | ls
  · rw [hL] at h; cases h
  · rw [hL] at h
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hl, hval⟩ := replay_mapM_gaP c d L ls hL
    intro j
    have hj : j.val < L.length := by rw [hlen]; exact j.isLt
    have hLj : L[j.val] = j := Fin.ext (hidx j.val hj)
    have := hval j.val hj
    rw [hLj] at this
    rw [this]
    show some ls[j.val] = some (ls.getD j.val default)
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hj)]

/-- **A cached draw selected by the nonce search is the first cached valid one.** -/
theorem firstValid_of_selectChal {c : GCache} {d : Vector UInt8 32} {l : MembershipChallenge}
    (hall : ∀ j : Fin nLabels, c.2 (d, j) = some (l j)) {z : E} (hs : selectChal l = some z) :
    ∃ j x, FirstValid c d j x ∧ x.1 = z := by
  rw [selectChal, selectFrom_eq] at hs
  rcases hsi : selIdxFrom (fun j ↦ (l j).2) 0 nonceCount with _ | j₀
  · rw [hsi] at hs; cases hs
  · rw [hsi] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    obtain ⟨h1, h2, h3, h4⟩ := selIdxFrom_spec _ nonceCount 0 j₀ hsi
    have hj : j₀ < nLabels := by simp only [nLabels]; omega
    have hpow : ∀ i (hi : i < nLabels), powAt (fun j ↦ (l j).2) i = (l ⟨i, hi⟩).2 := fun i hi ↦ by
      simp [powAt, hi]
    refine ⟨⟨j₀, hj⟩, l ⟨j₀, hj⟩, ⟨by simp only; omega, hall _, by rw [← hpow]; exact h3,
      fun i hi0 hij y hy ↦ ?_⟩, ?_⟩
    · rw [hall i] at hy
      cases hy
      have := h4 i.val (by omega) hij
      rw [hpow i.val i.isLt] at this
      exact this
    · rw [← hs]
      simp [drawAt, hj]

variable (r : ℕ) {Crs Proof : Type}
  {rel : Unit × Vector UInt8 32 × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
  (ps : Nark (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell) Crs
      Proof rel)
  (ext : Nark.Extractor (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell)
      Crs Proof)

/-- The tail of the simulated world, the draws read at the labels `L`: then the straight-line
verdict. -/
noncomputable def tailL (L : List (Fin nLabels)) (crs : Crs) (out : CbOut r Proof) :
    OracleComp GW Bool :=
  readL L out.1.1 >>= fun l ↦ simulateQ embG (tailH r ps ext crs out l)

/-- **A true verdict leaves a bad cache**, the draws read at all labels. -/
theorem not_good_of_tail (hr : r ≤ maxRows) (L : List (Fin nLabels)) (hlen : L.length = nLabels)
    (hidx : ∀ i (hi : i < L.length), (L[i]).val = i) (crs : Crs) (out : CbOut r Proof)
    (c : GCache) {z : Bool × GCache}
    (hz : z ∈ support ((simulateQ gImpl (tailL r ps ext L crs out)).run c))
    (htrue : z.1 = true) : ¬ Good r z.2 := by
  classical
  intro hgood
  have hnc : AllQueriesSatisfy (tailL r ps ext L crs out) (hgCalls · = true) :=
    allQueriesSatisfy_bind (noCoins_readL L _) fun l ↦
      noCoins_embG _ (noCoins_tailH r ps ext crs out l)
  obtain ⟨-, hrep⟩ := replay_of_mem_support _ hnc c hz
  rw [htrue, tailL, simulateQ_bind] at hrep
  simp only [Option.bind_eq_bind', Option.bind_eq_some_iff] at hrep
  obtain ⟨l, hl, hrep⟩ := hrep
  have hall := replay_readL z.2 out.1.1 L hlen hidx l hl
  rw [replay_embG] at hrep
  set g : List UInt8 → Option (Vector UInt8 32) := fun a ↦ z.2.1 ⟨a.toArray⟩
  have hg : ∀ a u, g a = some u → u = fOf z.2 a := fun a u hu ↦ (fOf_of_mem hu).symm
  have hHg : ∀ a, simulateQ (lookupH z.2) (LeanDa.hH a) = g a := fun a ↦ by
    rw [LeanDa.hH, simulateQ_spec_query]; rfl
  have hpO : ∀ {α} (a : α), simulateQ (lookupH z.2) (pure a :
      OracleComp (RomSpec ByteArray (Vector UInt8 32)) α) = pure a := fun a ↦ simulateQ_pure _ a
  have hbO : ∀ {α β} (x : OracleComp (RomSpec ByteArray (Vector UInt8 32)) α)
      (f : α → OracleComp (RomSpec ByteArray (Vector UInt8 32)) β),
      simulateQ (lookupH z.2) (x >>= f) =
        simulateQ (lookupH z.2) x >>= fun a ↦ simulateQ (lookupH z.2) (f a) :=
    fun x f ↦ simulateQ_bind _ x f
  rw [tailH, hbO, commitCellsM_map (fun x ↦ simulateQ (lookupH z.2) x) hpO hbO] at hrep
  simp only [hHg] at hrep
  change (commitCellsMWithHash g (ext crs ((), out.1.1, l) out.1.2) >>= fun root ↦ _) = some true at hrep
  simp only [Option.bind_eq_bind', Option.bind_eq_some_iff] at hrep
  obtain ⟨root, hroot, hrep⟩ := hrep
  set w := ext crs ((), out.1.1, l) out.1.2 with hwd
  obtain ⟨hroot', hin⟩ := commitCellsM_some (fOf z.2) hg w root hroot
  have hin' : commitIn (fOf z.2) w ⊆ domH z.2 := fun a ha ↦ hin a ha
  by_cases hc : ps.verify crs ((), out.1.1, l) out.1.2 = true ∧ root = out.1.1 ∧
      membershipCheckOpt (selectChal l) w = true
  · rw [ite_eq_left hc] at hrep
    have hcode : w ∈ (leanDaErasureCode r).code := by
      have hm := hc.2.2
      generalize hs : selectChal l = o at hm
      cases o with
      | none => exact mem_code_of_forall_check ((membershipCheckOpt_none w).mp hm)
      | some zz =>
        obtain ⟨j, x, hfv, hx⟩ := firstValid_of_selectChal hall hs
        exact hgood.2 out.1.1 j x hfv w hin' (hroot'.symm.trans hc.2.1) (hx ▸ hm)
    rw [ite_eq_left hcode] at hrep
    rcases hfb : firstBad r w out.2 with _ | o
    · simp [hfb, hpO] at hrep
    · simp only [hfb] at hrep
      by_cases hlen' : o.2.2.path.length = 7 + logMaxRows
      · rw [ite_eq_left hlen', verifyCellM_map (fun x ↦ simulateQ (lookupH z.2) x) hpO hbO] at hrep
        simp only [hHg] at hrep
        obtain ⟨hb, hvin⟩ := verifyCellM_some (fOf z.2) hg out.1.1 o.1 o.2.1 o.2.2 true hrep
        have hag := verifyCell_agree hr hgood.1 hin' (fun a ha ↦ hvin a ha)
          (by rw [← hroot', hc.2.1]; exact hb.symm)
        have hne := List.find?_some (by simpa only [firstBad] using hfb)
        simp only [decide_eq_true_eq] at hne
        exact hne hag
      · rw [ite_eq_right hlen'] at hrep
        simp [hpO] at hrep
  · rw [ite_eq_right hc] at hrep
    simp [hpO] at hrep

end World

end LeanDa
end

end
