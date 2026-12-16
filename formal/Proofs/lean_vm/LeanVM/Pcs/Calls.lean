module

public import LeanVM.Pcs.Zk.WithHash
public import LeanVM.Pcs.Ladder
public import Common.QueryCost
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenWithHash
import Common.Log2Ceil

/-!
# The calls of leanPCS's honest prover and verifier

Worst-case counts of the permutation calls of the forms with a hash of their own
(`LeanVM.Pcs.Zk.WithHash`), over any oracles whose hash costs the blocks of its padded message and
whose permutation costs one (`HashCost`):

* the pieces: the duplex, a grind, Keccak-256 over the permutation, a Merkle tree, an opening;
* `PCost`: a worst-case budget of a program of the verifier's language for given costs of its
  moves (`Costs`), and the budget of `verifyWhir` (`whirCost`);
* the verifier's run (`pcsRunWithHash_cost`) and the prover's run (`runFromWithHash_cost`, for a
  script whose committed leaves are short, `WordsLe`) within such a budget;
* the commitment and the opening (`commitWithHash_cost`, `proveWithHash_cost`) at a valid shape,
  and the numbers at each valid shape (`calls_le`).
-/

@[expose] public section

namespace LeanPcs.Calls

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open OracleComp OracleSpec

/-- The blocks of the padded message of `len` bytes, the permutation calls of its Keccak-256. -/
def blocks (len : Nat) : Nat := len / 136 + 1

theorem blocks_mono {a b : Nat} (h : a ≤ b) : blocks a ≤ blocks b :=
  Nat.add_le_add_right (Nat.div_le_div_right h) 1

/-- The bytes of `l` words are `8` a word. -/
theorem flatMap_toBytes_length (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, kBytes_length, ih,
      List.length_cons]; omega

/-- The distinct positions of an opening are at most its positions. -/
theorem length_eraseDups_le : ∀ l : List Nat, l.eraseDups.length ≤ l.length
  | [] => le_rfl
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := length_eraseDups_le (as.filter fun b ↦ !b == a)
    have h2 := List.length_filter_le (fun b ↦ !b == a) as
    omega
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The leaves an opening reads: one more for each position, each of at most `bound` words. -/
theorem foldlM_leaves (bound : Nat)
    (g : List (Nat × List K) × Bytes → Nat → Option (List (Nat × List K) × Bytes))
    (hg : ∀ acc q r, g acc q = some r → ∃ x : Nat × List K, r.1 = acc.1 ++ [x] ∧
      x.2.length ≤ bound) :
    ∀ (l : List Nat) (init r : List (Nat × List K) × Bytes), l.foldlM g init = some r →
      r.1.length = init.1.length + l.length ∧ ∀ p ∈ r.1, p ∈ init.1 ∨ p.2.length ≤ bound
  | [], init, r, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨by simp, fun p hp ↦ Or.inl hp⟩
  | q :: l, init, r, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨x, hx, hxl⟩ := hg init q s hs
    obtain ⟨hlen, hmem⟩ := foldlM_leaves bound g hg l s r h
    refine ⟨by rw [hlen, hx]; simp; omega, fun p hp ↦ ?_⟩
    rcases hmem p hp with hp | hp
    · rw [hx] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact Or.inl hp
      · obtain rfl := List.mem_singleton.1 hp
        exact Or.inr hxl
    · exact Or.inr hp

/-- The bytes of `l` elements of `E` are `24` an element. -/
theorem flatMap_elementBytes_length (l : List E) : (l.flatMap elementBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, elementBytes,
      List.length_reverse, E.toBytes, kBytes_length]
    omega

theorem elementBytes_length (x : E) : (elementBytes x).length = 24 := by
  simp only [elementBytes, List.length_reverse, E.toBytes, List.length_append, kBytes_length]

/-- A claim's bytes: `106 + 24 n`. -/
theorem claimBytes_length (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 106 + 24 * shape.n := by
  simp only [claimBytes, Commitment.bytes, List.length_append, flatMap_elementBytes_length,
    Vector.length_toList, digestBytes_length, elementBytes_length, List.length_cons,
    List.length_nil]
  omega

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}

/-- **The costs of the oracles**: a hash of `data` costs at most its blocks, a permutation call at
most one. -/
structure HashCost (w : ι → Nat) (H : Bytes → OracleComp spec Digest256)
    (F : KeccakState → OracleComp spec KeccakState) : Prop where
  hash : ∀ data : Bytes, Common.QueryCostAtMost (H data) w (blocks data.length)
  perm : ∀ x, Common.QueryCostAtMost (F x) w 1

/-- A bind within a budget. -/
theorem cost_bind {α β : Type} {x : OracleComp spec α} {f : α → OracleComp spec β} {a b c : Nat}
    (hx : Common.QueryCostAtMost x w a) (hf : ∀ v, Common.QueryCostAtMost (f v) w b)
    (h : a + b ≤ c) : Common.QueryCostAtMost (x >>= f) w c :=
  (hx.bind hf).mono h

/-- A value costs nothing. -/
theorem cost_pure {α : Type} (a : α) (n : Nat) :
    Common.QueryCostAtMost (pure a : OracleComp spec α) w n :=
  Common.isWeightBound_pure a w n

/-- A list's `mapM` costs at most its length times the cost of one element. -/
theorem mapM_cost {β γ : Type} (f : β → OracleComp spec γ) (c : Nat) :
    ∀ l : List β, (∀ b ∈ l, Common.QueryCostAtMost (f b) w c) →
      Common.QueryCostAtMost (l.mapM f) w (l.length * c)
  | [], _ => by simpa using cost_pure [] 0
  | b :: l, h => by
    rw [List.mapM_cons]
    refine cost_bind (h b (by simp)) (fun _ ↦ cost_bind (mapM_cost f c l fun b hb ↦
      h b (by simp [hb])) (fun _ ↦ cost_pure _ 0) le_rfl) ?_
    simp only [List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- An array's `mapM` costs at most its size times the cost of one element. -/
theorem arrayMapM_cost {β γ : Type} (f : β → OracleComp spec γ) (c : Nat) (arr : Array β)
    (h : ∀ b ∈ arr.toList, Common.QueryCostAtMost (f b) w c) :
    Common.QueryCostAtMost (arr.mapM f) w (arr.size * c) := by
  rw [Array.mapM_eq_mapM_toList, ← Array.length_toList]
  exact Common.isWeightBound_map _ (mapM_cost f c _ h)


/-- A bind's cost, the continuation's from the first's possible outputs. -/
theorem cost_bind_of_support {α β : Type} {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {a b : Nat} (ha : Common.QueryCostAtMost oa w a)
    (hb : ∀ x ∈ support oa, Common.QueryCostAtMost (ob x) w b) :
    Common.QueryCostAtMost (oa >>= ob) w (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => simpa using (hb x (by simp)).mono (Nat.le_add_left b a)
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at ha
    rw [bind_assoc, Common.isWeightBound_query_bind_iff]
    refine ⟨ha.1.trans (Nat.le_add_right a b), fun u ↦ ?_⟩
    refine (ih u (ha.2 u) fun x hx ↦ hb x ?_).mono (by omega)
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, hx⟩

/-- A list's `mapM` returns as many values as the list has. -/
theorem length_of_mem_support_mapM {β γ : Type} (f : β → OracleComp spec γ) :
    ∀ (l : List β) {r : List γ}, r ∈ support (l.mapM f) → r.length = l.length
  | [], r, h => by simp at h; simp [h]
  | b :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨_, _, rs, hrs, rfl⟩ := h
    simp [length_of_mem_support_mapM f l hrs]

variable {H : Bytes → OracleComp spec Digest256} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-! ## The pieces -/

theorem duplex_cost (sp : Sponge) : Common.QueryCostAtMost (duplex F sp) w 1 :=
  cost_bind (hc.perm _) (fun _ ↦ cost_pure _ 0) le_rfl

theorem absorb_cost (sp : Sponge) (x : E) (t : Nat) :
    Common.QueryCostAtMost (absorb F sp x t) w 1 := by
  unfold absorb
  split
  · exact cost_bind (duplex_cost hc sp) (fun _ ↦ cost_pure _ 0) le_rfl
  · exact cost_bind (cost_pure _ 0) (fun _ ↦ cost_pure _ 0) (Nat.zero_le _)

theorem squeeze_cost (sp : Sponge) : Common.QueryCostAtMost (squeeze F sp) w 1 := by
  unfold squeeze
  split
  · exact cost_pure _ 1
  · exact cost_bind (duplex_cost hc sp) (fun _ ↦ cost_pure _ 0) le_rfl

theorem absorbNonce_cost (sp : Sponge) (x : E) :
    Common.QueryCostAtMost (absorbNonce F sp x) w 2 :=
  cost_bind (absorb_cost hc sp x _) (fun _ ↦ cost_bind (duplex_cost hc _)
    (fun _ ↦ cost_pure _ 0) le_rfl) le_rfl

theorem searchM_cost (bits : Nat) (sp : Sponge) : ∀ (start count : Nat),
    Common.QueryCostAtMost (LeanVM.Prover.searchM F bits sp start count) w (2 * count)
  | _, 0 => cost_pure _ _
  | start, count + 1 => by
    refine cost_bind (absorbNonce_cost hc sp _) (fun r ↦ ?_) (b := 2 * count) (by omega)
    split
    · exact cost_pure _ _
    · exact searchM_cost bits sp (start + 1) count

/-- A proof-of-work search costs at most two calls a nonce. -/
theorem findNonceM_cost (bits : Nat) (sp : Sponge) (fuel : Nat) :
    Common.QueryCostAtMost (findNonceM F bits sp fuel) w (2 * fuel) :=
  searchM_cost hc bits sp 0 fuel

theorem absorbWith_cost : ∀ (k : Nat) (s : KeccakState) (d : List UInt8),
    Common.QueryCostAtMost (absorbWith F k s d) w (k + 1)
  | 0, _, _ => hc.perm _
  | k + 1, _, _ => cost_bind (hc.perm _) (fun _ ↦ absorbWith_cost k _ _) (by omega)

/-- **Keccak-256 over the permutation** costs the blocks of the padded message. -/
theorem keccak256With_cost (data : Bytes) :
    Common.QueryCostAtMost (keccak256With F data) w (blocks data.length) :=
  cost_bind (absorbWith_cost hc _ _ _) (fun _ ↦ cost_pure _ 0) le_rfl

theorem levelsWithHash_cost : ∀ (k : Nat) (level : Array Digest256),
    Common.QueryCostAtMost (LeanVM.Prover.levelsWithHash H k level) w (2 ^ k)
  | 0, _ => cost_pure _ _
  | k + 1, level => by
    refine cost_bind (a := 2 ^ k * 1) (b := 2 ^ k) ?_ (fun _ ↦ cost_bind
      (levelsWithHash_cost k _) (fun _ ↦ cost_pure _ 0) le_rfl) (by rw [pow_succ]; omega)
    have h := arrayMapM_cost (w := w) (fun j ↦ H (digestBytes (level.getD (2 * j) default) ++
      digestBytes (level.getD (2 * j + 1) default))) 1 (Array.range (2 ^ k)) fun j _ ↦
        (hc.hash _).mono (by simp [blocks, digestBytes_length])
    rw [Array.size_range] at h
    exact h

/-- **A Merkle tree of `2^height` leaves of at most `L` words** costs at most
`2^height (blocks (8 L) + 1)`. -/
theorem buildTreeWithHash_cost (height L : Nat) (word : LeanVM.Protocol.Compile.Word)
    (hword : ∀ i, (word i).length ≤ L) :
    Common.QueryCostAtMost (LeanVM.Prover.buildTreeWithHash H height word) w
      (2 ^ height * (blocks (8 * L) + 1)) := by
  refine cost_bind (a := 2 ^ height * blocks (8 * L)) (b := 2 ^ height) ?_
    (fun _ ↦ cost_bind (levelsWithHash_cost hc _ _) (fun _ ↦ cost_pure _ 0) le_rfl)
    (by rw [Nat.mul_add, Nat.mul_one])
  have h := arrayMapM_cost (w := w) (fun i ↦ H ((word i).flatMap K.toBytes)) (blocks (8 * L))
    (Array.range (2 ^ height)) fun i _ ↦
      (hc.hash _).mono (blocks_mono (by rw [flatMap_toBytes_length]; have := hword i; omega))
  rw [Array.size_range] at h
  exact h


theorem climbLevelsWithHash_cost : ∀ (height : Nat) (nodes : List (Nat × Digest256))
    (bytes : Bytes), Common.QueryCostAtMost (climbLevelsWithHash H height nodes bytes) w
      (height * nodes.length)
  | 0, _, _ => cost_pure _ _
  | height + 1, nodes, bytes => by
    unfold climbLevelsWithHash
    split
    · exact cost_pure _ _
    · next pairs bytes' hp =>
      have hl := (pairUp_prefix nodes bytes hp).1
      refine (cost_bind_of_support (b := height * pairs.length) (mapM_cost _ 1 pairs
        fun ⟨i, l, r⟩ _ ↦ cost_bind ((hc.hash _).mono (by simp [blocks, digestBytes_length]))
          (fun _ ↦ cost_pure _ 0) le_rfl) fun up hup ↦ ?_).mono ?_
      · rw [← length_of_mem_support_mapM _ _ hup]
        exact cost_bind (b := 0) (climbLevelsWithHash_cost height up bytes')
          (fun r ↦ by split <;> exact cost_pure _ _) (by omega)
      · rw [Nat.succ_mul, Nat.mul_one]
        have := Nat.mul_le_mul_left height hl
        omega

/-- **An opening of leaves of `width` words**, each completed with at most three more, costs at
most `blocks (8 (width + 3)) + height` for each position. -/
theorem pcsOpenWithHash_cost (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) (hrow : row ≤ width)
    (hcomplete : ∀ q l, (complete q l).length ≤ l.length + 3) :
    Common.QueryCostAtMost (pcsOpenWithHash H root height width row complete ps bytes) w
      (ps.length * (blocks (8 * (width + 3)) + height)) := by
  dsimp only [pcsOpenWithHash]
  split
  · exact cost_pure _ _
  · next leaves bytes' hleaves =>
    obtain ⟨hlen, hmem⟩ := foldlM_leaves (width + 3) _ (fun acc q r h ↦ by
      obtain ⟨acc, b⟩ := acc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨words, b'⟩, hw, rfl⟩ := h
      refine ⟨_, rfl, (hcomplete _ _).trans ?_⟩
      have := (takeRowBack_eq_some hw).1
      simp only [List.length_append, List.length_replicate]
      omega) _ _ _ hleaves
    simp only [List.length_nil, Nat.zero_add] at hlen
    have hd : leaves.length ≤ ps.length := by
      rw [hlen, List.length_mergeSort]; exact length_eraseDups_le ps
    refine (cost_bind_of_support (b := height * leaves.length) (mapM_cost _ (blocks (8 * (width + 3)))
      leaves fun ⟨q, leaf⟩ hq ↦ cost_bind ((hc.hash _).mono (blocks_mono ?_))
        (fun _ ↦ cost_pure _ 0) le_rfl) fun nodes hnodes ↦ ?_).mono ?_
    · rw [flatMap_toBytes_length]
      rcases hmem _ hq with h | h
      · simp at h
      · exact Nat.mul_le_mul_left 8 h
    · rw [← length_of_mem_support_mapM _ _ hnodes]
      refine cost_bind (b := 0) (climbLevelsWithHash_cost hc height nodes bytes') (fun r ↦ ?_)
        (by omega)
      split
      · exact cost_pure _ _
      · split <;> exact cost_pure _ _
    · rw [Nat.mul_add ps.length, Nat.mul_comm height leaves.length]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul_right _ hd)

/-- **The out-of-domain points** cost one call for each of their `2 n` coordinates. -/
theorem oodPointsWith_cost (shape : Shape) (root : Digest256) :
    Common.QueryCostAtMost (oodPointsWith F shape root) w (2 * shape.n) := by
  unfold oodPointsWith
  have hcoord : ∀ index b : Nat, Common.QueryCostAtMost (do
      let digest ← keccak256With F ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [index.toUInt8, b.toUInt8])
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))) w 1 := fun index b ↦
    cost_bind ((keccak256With_cost hc _).mono (by
      simp only [blocks, List.length_append, digestBytes_length, List.length_cons,
        List.length_nil]
      decide +kernel)) (fun _ ↦ cost_pure _ 0) le_rfl
  refine cost_bind (mapM_cost _ 1 _ fun b _ ↦ hcoord 0 b) (fun _ ↦ cost_bind
    (mapM_cost _ 1 _ fun b _ ↦ hcoord 1 b) (fun _ ↦ cost_pure _ 0) le_rfl) ?_
  simp only [List.length_range]
  omega

/-- **The claim's seed** costs the blocks of the claim's bytes and one call. -/
theorem claimSeedWith_cost (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    Common.QueryCostAtMost (claimSeedWith F shape commitment claim) w
      (blocks (106 + 24 * shape.n) + 1) :=
  cost_bind (by
    have := keccak256With_cost hc (claimBytes shape commitment claim)
    rwa [claimBytes_length] at this) (fun _ ↦ hc.perm _) le_rfl

end Generic

end LeanPcs.Calls

end
