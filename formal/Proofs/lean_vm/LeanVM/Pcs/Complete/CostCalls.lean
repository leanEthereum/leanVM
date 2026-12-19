module

public import LeanVM.Pcs.Complete.Run
public import LeanVM.Protocol.Rpm.Cost
public import Common.QueryCost

/-!
# The permutation calls of leanPCS's hashes

Over the permutation call `callKeccakF1600`, a computation weighs (`hashBlocks`) the permutation
calls it makes. This file counts them for the sponge's moves, SHAKE256-320 and Keccak-256, a
Merkle tree and the out-of-domain point: `Calls X N` says `X` makes at most `N` calls.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (findNonceBelow searchM)
open OracleComp OracleSpec

/-- **A computation makes at most `N` permutation calls**: its weight, a call weighing one. -/
abbrev Calls {α : Type} (X : OracleComp KeccakCalls α) (N : ℕ) : Prop :=
  Common.QueryCostAtMost X hashBlocks N

namespace Calls

variable {α β : Type}

/-- A pure computation makes no Keccak call. -/
theorem pure' (a : α) (N : ℕ) : Calls (pure a : OracleComp KeccakCalls α) N := trivial

/-- A larger budget is still a bound on the Keccak calls. -/
theorem mono {X : OracleComp KeccakCalls α} {N M : ℕ} (h : Calls X N) (hNM : N ≤ M) :
    Calls X M := Common.QueryCostAtMost.mono h hNM

/-- The Keccak calls of a bind are at most the sum of the bounds. -/
theorem bind {X : OracleComp KeccakCalls α} {Y : α → OracleComp KeccakCalls β} {a b : ℕ}
    (hX : Calls X a) (hY : ∀ x, Calls (Y x) b) : Calls (X >>= Y) (a + b) :=
  Common.QueryCostAtMost.bind hX hY

/-- Mapping keeps the count. -/
theorem map (f : α → β) {X : OracleComp KeccakCalls α} {N : ℕ} (h : Calls X N) :
    Calls (f <$> X) N := Common.isWeightBound_map f h

/-- One permutation call. -/
theorem queryF (s : KeccakState) : Calls (callKeccakF1600 s) 1 := by
  simpa [callKeccakF1600, hashBlocks] using Common.isWeightBound_query hashBlocks (.inr s)

end Calls

/-! ## Lists and arrays -/

/-- `mapM` over a list makes at most the length times the per-item calls. -/
theorem calls_mapM {α β : Type} (f : α → OracleComp KeccakCalls β) (c : ℕ)
    (hf : ∀ a, Calls (f a) c) : ∀ l : List α, Calls (l.mapM f) (l.length * c)
  | [] => by simpa using Calls.pure' (α := List β) [] 0
  | a :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ((hf a).bind fun _ ↦ (calls_mapM f c hf l).bind fun _ ↦ Calls.pure' _ 0).mono
      (by omega)

/-- `mapM` over an array makes at most the size times the per-item calls. -/
theorem calls_arrayMapM {α β : Type} (f : α → OracleComp KeccakCalls β) (c : ℕ)
    (hf : ∀ a, Calls (f a) c) (xs : Array α) : Calls (xs.mapM f) (xs.size * c) := by
  rw [Array.mapM_eq_mapM_toList]
  simpa using Calls.map List.toArray (calls_mapM f c hf xs.toList)

/-! ## The sponge -/

/-- A duplex step makes one Keccak call. -/
theorem calls_duplex (sp : Sponge) : Calls (duplex callKeccakF1600 sp) 1 := by
  unfold duplex
  exact ((Calls.queryF _).bind fun _ ↦ Calls.pure' _ 0).mono (by omega)

/-- **An absorption makes at most one call.** -/
theorem calls_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    Calls (Compile.absorb callKeccakF1600 sp x tag) 1 := by
  unfold Compile.absorb
  by_cases hc : sp.pending.length = rateScalars
  · simp only [hc, ite_true]
    exact Calls.mono (N := 1 + 0) ((calls_duplex sp).bind fun _ ↦ Calls.pure' _ 0) (by omega)
  · simp only [hc, ite_false, pure_bind]
    exact Calls.pure' _ _

/-- **A squeeze makes at most one call.** -/
theorem calls_squeeze (sp : Sponge) : Calls (squeeze callKeccakF1600 sp) 1 := by
  unfold squeeze
  split
  · exact Calls.pure' _ _
  · exact ((calls_duplex sp).bind fun _ ↦ Calls.pure' _ 0).mono (by omega)

/-- **A nonce takes at most two calls.** -/
theorem calls_absorbNonce (sp : Sponge) (n : E) : Calls (absorbNonce callKeccakF1600 sp n) 2 := by
  unfold absorbNonce
  exact ((calls_absorb sp n _).bind fun s ↦ (calls_duplex s).bind fun _ ↦ Calls.pure' _ 0).mono
    (by omega)

/-- The proof-of-work search makes at most two Keccak calls per attempt. -/
theorem calls_searchM (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), Calls (searchM callKeccakF1600 bits sp n count) (2 * count)
  | 0, _ => Calls.pure' _ _
  | count + 1, n => by
    unfold searchM
    refine Calls.mono (N := 2 + 2 * count) ((calls_absorbNonce sp _).bind fun r ↦ ?_) (by omega)
    split
    · exact Calls.pure' _ _
    · exact calls_searchM bits sp count (n + 1)

/-- **A proof-of-work search takes at most `2 fuel` calls.** -/
theorem calls_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    Calls (findNonceBelow callKeccakF1600 bits sp fuel) (2 * fuel) :=
  calls_searchM bits sp fuel 0

/-! ## The hashes -/

/-- Absorbing one block makes one Keccak call. -/
theorem calls_absorbBlock (state : KeccakState) (block : List UInt8) :
    Calls (absorbBlockWith callKeccakF1600 state block) 1 :=
  Calls.queryF _

/-- Absorbing `k` blocks then finishing makes `k + 1` Keccak calls. -/
theorem calls_shakeAbsorb : ∀ (k : ℕ) (state : KeccakState) (data : Bytes),
    Calls (shakeAbsorbWith callKeccakF1600 k state data) (k + 1)
  | 0, state, data => calls_absorbBlock _ _
  | k + 1, state, data => by
    unfold shakeAbsorbWith
    exact ((calls_absorbBlock _ _).bind fun s ↦ calls_shakeAbsorb k s _).mono (by omega)

/-- **SHAKE256-320 of `L` bytes makes `L / 136 + 1` calls.** -/
theorem calls_shake256_320 (data : Bytes) :
    Calls (shake256_320With callKeccakF1600 data) (data.length / 136 + 1) := by
  unfold shake256_320With
  exact ((calls_shakeAbsorb _ _ _).bind fun _ ↦ Calls.pure' _ 0).mono (by simp [rate])

/-- **Keccak-256 of `L` bytes makes `L / 136 + 1` calls.** -/
theorem calls_keccak256 (data : Bytes) :
    Calls (keccak256With callKeccakF1600 data) (data.length / 136 + 1) := by
  unfold keccak256With
  have : ∀ (k : ℕ) (state : KeccakState) (data : List UInt8),
      Calls (absorbWith callKeccakF1600 k state data) (k + 1) := by
    intro k
    induction k with
    | zero => intro state data; exact calls_absorbBlock _ _
    | succ k ih =>
      intro state data
      unfold absorbWith
      exact ((calls_absorbBlock _ _).bind fun s ↦ ih s _).mono (by omega)
  exact ((this _ _ _).bind fun _ ↦ Calls.pure' _ 0).mono (by simp [rate])

/-- A leaf of at most `W` words takes at most `8 W / 136 + 1` calls. -/
theorem calls_hashLeaf (leaf : List K) {W : ℕ} (h : leaf.length ≤ W) :
    Calls (hashLeafWith callKeccakF1600 leaf) (8 * W / 136 + 1) := by
  unfold hashLeafWith
  refine (calls_shake256_320 _).mono ?_
  rw [flatMap_kBytes_length]
  have : 8 * leaf.length / 136 ≤ 8 * W / 136 := Nat.div_le_div_right (by omega)
  omega

/-- A node takes one call. -/
theorem calls_hashPair (left right : Digest320) :
    Calls (hashPairWith callKeccakF1600 left right) 1 := by
  unfold hashPairWith
  refine (calls_shake256_320 _).mono ?_
  simp [digestBytes_length]

/-! ## The Merkle tree and the out-of-domain point -/

/-- **The levels of a tree of height `k` make at most `2^k` calls**: one for each node above the
leaves. -/
theorem calls_levelsM : ∀ (k : ℕ) (level : Array Digest320),
    Calls (Prover.levelsM callKeccakF1600 k level) (2 ^ k)
  | 0, _ => by
    unfold Prover.levelsM
    exact Calls.pure' _ _
  | k + 1, level => by
    unfold Prover.levelsM
    have h1 : Calls ((Array.range (2 ^ k)).mapM fun j ↦
        hashPairWith callKeccakF1600 (level.getD (2 * j) default)
          (level.getD (2 * j + 1) default)) (2 ^ k) := by
      simpa using calls_arrayMapM (fun j ↦ hashPairWith callKeccakF1600
        (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) 1
        (fun _ ↦ calls_hashPair _ _) (Array.range (2 ^ k))
    exact Calls.mono (N := 2 ^ k + (2 ^ k + 0))
      (h1.bind fun parents ↦ (calls_levelsM k parents).bind fun _ ↦ Calls.pure' _ 0)
      (by rw [Nat.pow_succ]; omega)

/-- **A tree of height `h` over rows of at most `W` words** makes at most
`2^h (8 W / 136 + 1) + 2^h` calls: a leaf each, then the levels. -/
theorem calls_buildTree (height W : ℕ) (word : Word) (hw : ∀ x, (word x).length ≤ W) :
    Calls (Prover.buildTreeM callKeccakF1600 height word)
      (2 ^ height * (8 * W / 136 + 1) + 2 ^ height) := by
  unfold Prover.buildTreeM
  have h1 : Calls ((Array.range (2 ^ height)).mapM fun x ↦ hashLeafWith callKeccakF1600 (word x))
      (2 ^ height * (8 * W / 136 + 1)) := by
    simpa using calls_arrayMapM (fun x ↦ hashLeafWith callKeccakF1600 (word x))
      (8 * W / 136 + 1) (fun x ↦ calls_hashLeaf _ (hw x)) (Array.range (2 ^ height))
  exact Calls.mono (N := 2 ^ height * (8 * W / 136 + 1) + (2 ^ height + 0))
    (h1.bind fun leaves ↦ (calls_levelsM height leaves).bind fun _ ↦ Calls.pure' _ 0)
    (by omega)

/-- **The out-of-domain point of a root makes `n` calls**: a one-block hash for each coordinate. -/
theorem calls_oodPoint (shape : Shape) (root : Digest320) :
    Calls (oodPointWith callKeccakF1600 shape root) shape.n := by
  unfold oodPointWith
  have := calls_mapM (fun b : ℕ ↦ (do
      let digest ← keccak256With callKeccakF1600 ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [b.toUInt8])
      pure (elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24))) :
        OracleComp KeccakCalls E)) 1 (fun b ↦ by
    refine Calls.mono (M := 1) ((calls_keccak256 _).bind fun _ ↦ Calls.pure' _ 0) ?_
    have : "leanPCS-ood".toUTF8.toList.length = 11 := by decide +kernel
    have h2 : "leanPCS-ood".toByteArray.toList.length = 11 := this
    simp [h2, digestBytes_length]) (List.range shape.n)
  simpa using this

/-! ## The claim's bytes -/

/-- An element of `E` is `24` bytes. -/
theorem elementBytes_length (x : E) : (elementBytes x).length = 24 := by
  simp only [elementBytes, List.length_reverse, E.toBytes, List.length_append, kBytes_length]

/-- The bytes of `l` elements of `E` are `24` an element. -/
theorem flatMap_elementBytes_length (l : List E) :
    (l.flatMap elementBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, elementBytes_length]
    omega

/-- **A claim's bytes are `90 + 24 n`**: the header, the commitment, the point and the value. -/
theorem claimBytes_length (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 90 + 24 * shape.n := by
  simp only [claimBytes, Commitment.bytes, List.length_append, flatMap_elementBytes_length,
    Vector.length_toList, digestBytes_length, elementBytes_length, List.length_cons,
    List.length_nil]
  omega

end LeanPcs.Complete

end
