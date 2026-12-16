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

/-- More bytes, no fewer blocks. -/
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
theorem flatMap_elementBytes_length (l : List E) :
    (l.flatMap elementBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, elementBytes,
      List.length_reverse, E.toBytes, kBytes_length]
    omega

/-- An element of `E` is `24` bytes. -/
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

/-- A duplexing costs one call. -/
theorem duplex_cost (sp : Sponge) : Common.QueryCostAtMost (duplex F sp) w 1 :=
  cost_bind (hc.perm _) (fun _ ↦ cost_pure _ 0) le_rfl

/-- An absorption costs at most one call. -/
theorem absorb_cost (sp : Sponge) (x : E) (t : Nat) :
    Common.QueryCostAtMost (absorb F sp x t) w 1 := by
  unfold absorb
  split
  · exact cost_bind (duplex_cost hc sp) (fun _ ↦ cost_pure _ 0) le_rfl
  · exact cost_bind (cost_pure _ 0) (fun _ ↦ cost_pure _ 0) (Nat.zero_le _)

/-- A squeeze costs at most one call. -/
theorem squeeze_cost (sp : Sponge) : Common.QueryCostAtMost (squeeze F sp) w 1 := by
  unfold squeeze
  split
  · exact cost_pure _ 1
  · exact cost_bind (duplex_cost hc sp) (fun _ ↦ cost_pure _ 0) le_rfl

/-- A nonce's absorption costs at most two calls. -/
theorem absorbNonce_cost (sp : Sponge) (x : E) :
    Common.QueryCostAtMost (absorbNonce F sp x) w 2 :=
  cost_bind (absorb_cost hc sp x _) (fun _ ↦ cost_bind (duplex_cost hc _)
    (fun _ ↦ cost_pure _ 0) le_rfl) le_rfl

/-- A nonce search costs at most two calls a nonce. -/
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

/-- Absorbing `k` whole blocks and the last costs `k + 1` calls. -/
theorem absorbWith_cost : ∀ (k : Nat) (s : KeccakState) (d : List UInt8),
    Common.QueryCostAtMost (absorbWith F k s d) w (k + 1)
  | 0, _, _ => hc.perm _
  | k + 1, _, _ => cost_bind (hc.perm _) (fun _ ↦ absorbWith_cost k _ _) (by omega)

/-- **Keccak-256 over the permutation** costs the blocks of the padded message. -/
theorem keccak256With_cost (data : Bytes) :
    Common.QueryCostAtMost (keccak256With F data) w (blocks data.length) :=
  cost_bind (absorbWith_cost hc _ _ _) (fun _ ↦ cost_pure _ 0) le_rfl

/-- The nodes above `2^k` leaves cost at most `2^k` calls, one a node. -/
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


/-- Climbing `height` levels from `nodes` costs at most `height` calls a node. -/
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
    refine (cost_bind_of_support (b := height * leaves.length)
      (mapM_cost _ (blocks (8 * (width + 3))) leaves fun ⟨q, leaf⟩ hq ↦
        cost_bind ((hc.hash _).mono (blocks_mono ?_)) (fun _ ↦ cost_pure _ 0) le_rfl)
      fun nodes hnodes ↦ ?_).mono ?_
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

/-! ## A budget for a program -/

/-- **The costs of a program's moves**: a read, a sample, a grind, a commitment of `2^h` leaves, an
opening at `p` positions; and the heights and the widths its commitments may have. -/
structure Costs where
  read : Nat
  sample : Nat
  grind : Nat
  commit : Nat → Nat
  query : Nat → Nat
  height : Nat
  width : Nat

/-- **A program within a budget**: on every path its moves cost at most `b`, its commitments have
heights at most `c.height`, rows at most their widths and widths at most `c.width`, its openings
complete a leaf with at most three words, and its value satisfies `post`. -/
def PCost (c : Costs) {α : Type} (post : α → Prop) : PcsProgram α → Nat → Prop
  | .ret a, _ => post a
  | .fail, _ => True
  | .read k, b => c.read ≤ b ∧ ∀ x, PCost c post (k x) (b - c.read)
  | .sample k, b => c.sample ≤ b ∧ ∀ x, PCost c post (k x) (b - c.sample)
  | .grind _ k, b => c.grind ≤ b ∧ PCost c post k (b - c.grind)
  | .commit height width row k, b => height ≤ c.height ∧ row ≤ width ∧ width ≤ c.width ∧
      c.commit height ≤ b ∧ PCost c post k (b - c.commit height)
  | .query _ ps complete k, b => (∀ q l, (complete q l).length ≤ l.length + 3) ∧
      c.query ps.length ≤ b ∧ ∀ leaves, PCost c post (k leaves) (b - c.query ps.length)

namespace PCost

variable {c : Costs} {α β : Type}

/-- A larger budget and a weaker value condition. -/
theorem mono {post post' : α → Prop} (hp : ∀ a, post a → post' a) :
    ∀ {P : PcsProgram α} {b b' : Nat}, PCost c post P b → b ≤ b' → PCost c post' P b'
  | .ret a, _, _, h, _ => hp a h
  | .fail, _, _, _, _ => trivial
  | .read _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩
  | .sample _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩
  | .grind _ _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, mono hp h2 (by omega)⟩
  | .commit _ _ _ _, _, _, ⟨h0, h0', h0'', h1, h2⟩, hb =>
    ⟨h0, h0', h0'', by omega, mono hp h2 (by omega)⟩
  | .query _ _ _ _, _, _, ⟨h0, h1, h2⟩, hb => ⟨h0, by omega, fun x ↦ mono hp (h2 x) (by omega)⟩

/-- **A program, then a continuation**: the continuation runs on the rest of the budget. -/
theorem bind {Q : α → Prop} {post : β → Prop} {f : α → PcsProgram β} :
    ∀ {P : PcsProgram α} {a b : Nat}, PCost c Q P a → a ≤ b →
      (∀ x, Q x → PCost c post (f x) (b - a)) → PCost c post (P >>= f) b
  | .ret x, a, b, h, _, hf => (hf x h).mono (fun _ h ↦ h) (by omega)
  | .fail, _, _, _, _, _ => trivial
  | .read k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, fun x ↦ bind (h2 x) (by omega) fun y hy ↦
      (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .sample k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, fun x ↦ bind (h2 x) (by omega) fun y hy ↦
      (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .grind _ k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, bind h2 (by omega) fun y hy ↦
      (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .commit _ _ _ k, a, b, ⟨h0, h0', h0'', h1, h2⟩, hab, hf => ⟨h0, h0', h0'', by omega,
      bind h2 (by omega) fun y hy ↦ (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .query _ _ _ k, a, b, ⟨h0, h1, h2⟩, hab, hf => ⟨h0, by omega, fun x ↦ bind (h2 x) (by omega)
      fun y hy ↦ (hf y hy).mono (fun _ h ↦ h) (by omega)⟩

end PCost

/-- A stock program lifted keeps its binds. -/
theorem lift_bind {α β : Type} (V : VerifierProgram α) (f : α → VerifierProgram β) :
    PcsProgram.lift (V >>= f) = PcsProgram.lift V >>= fun a ↦ PcsProgram.lift (f a) := by
  induction V with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg PcsProgram.read (funext ih)
  | sample k ih => exact congrArg PcsProgram.sample (funext ih)
  | grind bits k ih => exact congrArg (PcsProgram.grind bits) ih
  | commit h w r k ih => exact congrArg (PcsProgram.commit h w r) ih
  | query i ps k ih => exact congrArg (PcsProgram.query i ps _) (funext ih)

section Pieces

variable {c : Costs}

/-- A read. -/
theorem readScalar_cost : PCost c (fun _ ↦ True) (PcsProgram.lift VerifierProgram.readScalar)
    c.read := ⟨le_rfl, fun _ ↦ trivial⟩

/-- A sample. -/
theorem sampleChallenge_cost :
    PCost c (fun _ ↦ True) (PcsProgram.lift VerifierProgram.sampleChallenge) c.sample :=
  ⟨le_rfl, fun _ ↦ trivial⟩

/-- `n` reads. -/
theorem readScalars_cost : ∀ n,
    PCost c (fun _ ↦ True) (PcsProgram.lift (VerifierProgram.readScalars n)) (n * c.read)
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.readScalars, lift_bind]
    refine PCost.bind readScalar_cost (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ ?_
    rw [lift_bind]
    exact PCost.bind (readScalars_cost n) (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ trivial

/-- `n` samples. -/
theorem sampleChallenges_cost : ∀ n,
    PCost c (fun _ ↦ True) (PcsProgram.lift (VerifierProgram.sampleChallenges n)) (n * c.sample)
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.sampleChallenges, lift_bind]
    refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ ?_
    rw [lift_bind]
    exact PCost.bind (sampleChallenges_cost n) (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ trivial

/-- A grind, or nothing at `0` bits. -/
theorem grindProofOfWork_cost (bits : Nat) :
    PCost c (fun _ ↦ True) (PcsProgram.lift (VerifierProgram.grindProofOfWork bits)) c.grind := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨le_rfl, trivial⟩

/-- A check costs nothing. -/
theorem require_cost (p : Prop) [Decidable p] :
    PCost c (fun _ ↦ True) (PcsProgram.lift (VerifierProgram.require p)) 0 := by
  unfold VerifierProgram.require
  split <;> trivial

/-- A sumcheck of `k` plain rounds of degree two: two reads and a sample a round. -/
theorem sumcheck_cost : ∀ (k : Nat) (claim : E),
    PCost c (fun _ ↦ True) (PcsProgram.lift (sumcheck claim 3 (List.replicate k none)))
      (k * (2 * c.read + c.sample))
  | 0, _ => trivial
  | k + 1, claim => by
    rw [List.replicate_succ, sumcheck, lift_bind]
    refine PCost.bind (Q := fun _ ↦ True) (a := 2 * c.read) ?_ (by rw [Nat.succ_mul k]; omega)
      fun _ _ ↦ ?_
    · rw [sumcheckRoundPoly, lift_bind]
      refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
      rw [lift_bind]
      exact PCost.bind (readScalars_cost 1) (by omega) fun _ _ ↦ trivial
    · rw [lift_bind]
      refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
      rw [lift_bind]
      exact PCost.bind (sumcheck_cost k _) (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ trivial

/-- The loop of `sampleQueries`: a sample a round, at most `remaining` positions. -/
theorem sampleQueriesAux_cost (depth : Nat) : ∀ (fuel remaining : Nat),
    PCost c (fun qs : List Nat ↦ qs.length ≤ remaining)
      (PcsProgram.lift (sampleQueriesAux depth fuel remaining)) (fuel * c.sample)
  | 0, _ => Nat.zero_le _
  | fuel + 1, remaining => by
    rw [sampleQueriesAux]
    split
    · exact Nat.zero_le _
    · rw [lift_bind]
      refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul fuel]; omega) fun x _ ↦ ?_
      dsimp only
      rw [lift_bind]
      refine PCost.bind (sampleQueriesAux_cost depth fuel _) (by rw [Nat.succ_mul fuel]; omega)
        fun rest hrest ↦ ?_
      show _ ≤ _
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- **The query positions**: one sample a round, at most `count` positions. -/
theorem sampleQueries_cost (depth count : Nat) :
    PCost c (fun qs : List Nat ↦ qs.length ≤ count)
      (PcsProgram.lift (sampleQueries depth count)) (count * c.sample) :=
  sampleQueriesAux_cost depth count count

end Pieces

/-! ## The verifier's program -/

/-- The moves of the rounds of a level: `μ̃`, `ε`, and two reads and a sample a fold. -/
def roundsCost (c : Costs) (level : Level) : Nat :=
  c.read + c.sample + level.fold * (2 * c.read + c.sample)

/-- The moves of the code switch from `level` to `next`: the next root, the out-of-domain point
(at most `logDomain` coordinates) and `β`, the value, the grind, the queries, `λ`, the openings. -/
def switchCost (c : Costs) (level next : Level) : Nat :=
  c.commit next.logDomain + level.logDomain * c.sample + level.padLen * c.sample + c.read +
    c.grind + level.queries * c.sample + c.sample + c.query level.queries

/-- The moves of the base case: `μ*`, `γ*`, the answer, the grind, the queries, the sumcheck on the
main cells, the openings. -/
def baseCost (c : Costs) (level : Level) : Nat :=
  c.read + c.sample + level.laneLen * c.read + c.grind + level.queries * c.sample +
    level.mainVars * (2 * c.read + c.sample) + c.query level.queries

/-- **The moves of the WHIR opening** on `levels`. -/
def whirCost (c : Costs) : List Level → Nat
  | [] => 0
  | [level] => roundsCost c level + baseCost c level
  | level :: next :: rest =>
    roundsCost c level + switchCost c level next + whirCost c (next :: rest)

section Program

variable {c : Costs}

/-- The rounds of a level. -/
theorem sumcheckRounds_cost (level : Level) (stateOf : E → WhirState) :
    PCost c (fun _ ↦ True) (LeanPcs.sumcheckRounds level stateOf) (roundsCost c level) := by
  unfold LeanPcs.sumcheckRounds roundsCost
  refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
  refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
  exact PCost.bind (sumcheck_cost _ _) (by omega) fun ⟨_, _⟩ _ ↦ trivial

/-- The code switch from `level` to `next`. -/
theorem codeSwitch_cost (hmono : ∀ a b, a ≤ b → c.query a ≤ c.query b) (index : Nat)
    (level next : Level) (eqs : List E) (s : WhirState) (hlog : level.logLaneLen ≤ level.logDomain)
    (hh : next.logDomain ≤ c.height) (hw : 3 * 2 ^ next.fold ≤ c.width) :
    PCost c (fun _ ↦ True) (LeanPcs.codeSwitch index level next eqs s)
      (switchCost c level next) := by
  unfold LeanPcs.codeSwitch switchCost
  have h1 := Nat.mul_le_mul_right c.sample hlog
  refine PCost.bind (Q := fun _ ↦ True) (a := c.commit next.logDomain)
    ⟨hh, le_rfl, hw, le_rfl, trivial⟩ (by omega) fun _ _ ↦ ?_
  refine PCost.bind (sampleChallenges_cost _) (by omega) fun _ _ ↦ ?_
  refine PCost.bind (sampleChallenges_cost _) (by omega) fun _ _ ↦ ?_
  refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
  refine PCost.bind (grindProofOfWork_cost _) (by omega) fun _ _ ↦ ?_
  refine PCost.bind (sampleQueries_cost _ _) (by omega) fun queries hq ↦ ?_
  refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
  have h2 := hmono _ _ hq
  exact PCost.bind (Q := fun _ ↦ True) (a := c.query queries.length)
    ⟨fun _ l ↦ by simp, le_rfl, fun _ ↦ trivial⟩ (by omega) fun _ _ ↦ trivial

/-- The base case. -/
theorem baseCase_cost (hmono : ∀ a b, a ≤ b → c.query a ≤ c.query b) (index : Nat)
    (level : Level) (eqs : List E) (s : WhirState) :
    PCost c (fun _ ↦ True) (LeanPcs.baseCase index level eqs s) (baseCost c level) := by
  unfold LeanPcs.baseCase baseCost
  refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
  refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
  refine PCost.bind (readScalars_cost _) (by omega) fun _ _ ↦ ?_
  refine PCost.bind (grindProofOfWork_cost _) (by omega) fun _ _ ↦ ?_
  refine PCost.bind (sampleQueries_cost _ _) (by omega) fun queries hq ↦ ?_
  refine PCost.bind (sumcheck_cost _ _) (by omega) fun ⟨_, _⟩ _ ↦ ?_
  refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
  have h2 := hmono _ _ hq
  exact PCost.bind (Q := fun _ ↦ True) (a := c.query queries.length)
    ⟨fun _ l ↦ by simp, le_rfl, fun _ ↦ trivial⟩ (by omega) fun _ _ ↦ trivial

/-- **The verifier's program of the WHIR opening** within `whirCost`, its commitments of heights
at most `c.height` and widths at most `c.width`. -/
theorem whirLevels_cost (hmono : ∀ a b, a ≤ b → c.query a ≤ c.query b) :
    ∀ (levels : List Level) (index : Nat) (stateOf : E → WhirState),
      (∀ l ∈ levels, l.logLaneLen ≤ l.logDomain) →
      (∀ l ∈ levels.tail, l.logDomain ≤ c.height ∧ 3 * 2 ^ l.fold ≤ c.width) →
      PCost c (fun _ ↦ True) (LeanPcs.whirLevels index levels stateOf) (whirCost c levels)
  | [], _, _, _, _ => trivial
  | [level], index, stateOf, _, _ => by
    unfold LeanPcs.whirLevels
    refine PCost.bind (sumcheckRounds_cost level stateOf) (by simp only [whirCost]; omega)
      fun ⟨eqs, s⟩ _ ↦ ?_
    exact PCost.bind (baseCase_cost hmono index level eqs s) (by simp only [whirCost]; omega)
      fun _ _ ↦ trivial
  | level :: next :: rest, index, stateOf, hlog, htail => by
    unfold LeanPcs.whirLevels
    refine PCost.bind (sumcheckRounds_cost level stateOf) (by simp only [whirCost]; omega)
      fun ⟨eqs, s⟩ _ ↦ ?_
    obtain ⟨hh, hw⟩ := htail next (by simp)
    refine PCost.bind (codeSwitch_cost hmono index level next eqs s (hlog level (by simp)) hh hw)
      (by simp only [whirCost]; omega) fun ⟨s', betas⟩ _ ↦ ?_
    refine PCost.bind (whirLevels_cost hmono (next :: rest) (index + 1) (fun _ ↦ s')
      (fun l hl ↦ hlog l (List.mem_cons_of_mem _ hl))
      (fun l hl ↦ htail l (by simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl)))
      (by simp only [whirCost]; omega) fun _ _ ↦ trivial

end Program

/-! ## The runs -/

/-- **The verifier's costs**: a read or a sample one call, a grind two, a commitment two, an
opening at `p` positions `p (blocks (8 (width + 3)) + height)`, for commitments of heights at
most `height` and widths at most `width`. -/
def verifierCosts (height width : Nat) : Costs where
  read := 1
  sample := 1
  grind := 2
  commit _ := 2
  query p := p * (blocks (8 * (width + 3)) + height)
  height := height
  width := width

/-- **The prover's costs**, for `fuel` nonces a grind and committed leaves of at most `L` words: a
read or a sample one call, a grind `2 fuel + 2`, a commitment of `2^h` leaves
`2^h (blocks (8 L) + 1) + 2`, an opening nothing. -/
def proverCosts (fuel L height width : Nat) : Costs where
  read := 1
  sample := 1
  grind := 2 * fuel + 2
  commit h := 2 ^ h * (blocks (8 * L) + 1) + 2
  query _ := 0
  height := height
  width := width

/-- **A script commits leaves of at most `L` words.** -/
def WordsLe (L : Nat) {β : Type} : Script β → Prop
  | .ret _ => True
  | .send _ k => WordsLe L k
  | .sample k => ∀ x, WordsLe L (k x)
  | .grind k => WordsLe L k
  | .commit word k => (∀ i, (word i).length ≤ L) ∧ WordsLe L k
  | .query k => ∀ rows, WordsLe L (k rows)

/-- `WordsLe` of a script that may be absent. -/
def OWordsLe (L : Nat) {β : Type} : Option (Script β) → Prop
  | none => True
  | some S => WordsLe L S

/-! ## The prover's committed leaves -/

namespace WordsLe

variable {L : Nat} {α β : Type}

/-- A script, then a continuation. -/
theorem bind {S : Script α} {f : α → Script β} (hS : WordsLe L S) (hf : ∀ a, WordsLe L (f a)) :
    WordsLe L (S >>= f) := by
  induction S with
  | ret a => exact hf a
  | send x k ih => exact ih hS
  | sample k ih => exact fun x ↦ ih x (hS x)
  | grind k ih => exact ih hS
  | commit word k ih => exact ⟨hS.1, ih hS.2⟩
  | query k ih => exact fun rows ↦ ih rows (hS rows)

/-- Sending commits nothing. -/
theorem sendList : ∀ xs : List E, WordsLe L (Script.sendList xs)
  | [] => trivial
  | _ :: xs => sendList xs

/-- Sampling commits nothing. -/
theorem sampleN : ∀ n, WordsLe L (Script.sampleN n)
  | 0 => trivial
  | n + 1 => bind (fun _ ↦ trivial) fun _ ↦ bind (sampleN n) fun _ ↦ trivial

/-- A grind commits nothing. -/
theorem grindBits (bits : Nat) : WordsLe L (Script.grindBits bits) := by
  unfold Script.grindBits
  split <;> trivial

/-- Following a program that reads nothing commits nothing. -/
theorem follow {α : Type} [Inhabited α] : ∀ V : VerifierProgram α, WordsLe L (Script.follow V)
  | .ret _ => trivial
  | .fail => trivial
  | .read _ => trivial
  | .sample k => fun x ↦ follow (k x)
  | .grind _ k => follow k
  | .commit _ _ _ _ => trivial
  | .query _ _ _ => trivial

/-- A sumcheck prover commits nothing. -/
theorem sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ), WordsLe L (LeanVM.Prover.sumcheckBy round fold modes st)
  | [], _ => trivial
  | _ :: modes, _ => bind (sendList _) fun _ ↦ bind (fun _ ↦ trivial) fun _ ↦
      bind (sumcheckBy round fold modes _) fun _ ↦ trivial

/-- The fold rounds commit nothing. -/
theorem foldRoundsA (k : Nat) (wt p : Array E) : WordsLe L (LeanVM.Prover.foldRoundsA k wt p) :=
  bind (sumcheckBy _ _ _ _) fun _ ↦ trivial

end WordsLe

/-- A later level's leaf: three words for each lane and for the mask lane `g`. -/
theorem encodeNext_length (level : Level) (lanes : List (List E)) (g : List E) (x : Nat) :
    (Prover.encodeNext level lanes g x).length ≤ 3 * (lanes.length + 1) := by
  have key : ∀ codes : List (Array E),
      (Prover.encodeNext.leavesOf codes x).length = 3 * codes.length := by
    intro codes
    induction codes with
    | nil => rfl
    | cons a l ih =>
      simp only [Prover.encodeNext.leavesOf, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega
  rw [Prover.encodeNext, key, List.length_map, List.length_append]
  split <;> simp

/-- A level has `2^(ℓ_i)` lanes. -/
theorem levelLanes_length {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (randomness : Prover.LaneRandomness A) :
    (Prover.levelLanes level message randomness).length = 2 ^ level.fold := by
  simp [Prover.levelLanes, Prover.messageLanes]

/-- A level's rounds commit nothing. -/
theorem wordsLe_sumcheckRounds {L : Nat} (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) : WordsLe L (Prover.sumcheckRounds level lanes weightsOf) :=
  WordsLe.bind trivial fun _ ↦ WordsLe.bind (fun _ ↦ trivial) fun _ ↦ WordsLe.foldRoundsA _ _ _

/-- A code switch commits leaves of `3 (2^(ℓ_(i+1)) + 1)` words at most. -/
theorem wordsLe_codeSwitch {L : Nat} (level next : Level) (folded : Array E × Array E)
    (randomness : Prover.SwitchRandomness) (hL : 3 * (2 ^ next.fold + 1) ≤ L) :
    WordsLe L (Prover.codeSwitch level next folded randomness) := by
  unfold Prover.codeSwitch
  refine WordsLe.bind ⟨fun x ↦ (encodeNext_length _ _ _ x).trans ?_, trivial⟩ fun _ ↦ ?_
  · rw [levelLanes_length]; exact hL
  refine WordsLe.bind (WordsLe.sampleN _) fun _ ↦ WordsLe.bind (WordsLe.sampleN _) fun _ ↦ ?_
  refine WordsLe.bind trivial fun _ ↦ WordsLe.bind (WordsLe.grindBits _) fun _ ↦ ?_
  refine WordsLe.bind (WordsLe.follow _) fun _ ↦ WordsLe.bind (fun _ ↦ trivial) fun _ ↦ ?_
  exact WordsLe.bind (fun _ ↦ trivial) fun _ ↦ trivial

/-- The base case commits nothing. -/
theorem wordsLe_baseCase {L : Nat} (level : Level) (folded : Array E × Array E) (g : List E) :
    WordsLe L (Prover.baseCase level folded g) := by
  unfold Prover.baseCase
  refine WordsLe.bind trivial fun _ ↦ WordsLe.bind (fun _ ↦ trivial) fun _ ↦ ?_
  refine WordsLe.bind (WordsLe.sendList _) fun _ ↦ WordsLe.bind (WordsLe.grindBits _) fun _ ↦ ?_
  refine WordsLe.bind (WordsLe.follow _) fun _ ↦ WordsLe.bind (WordsLe.foldRoundsA _ _ _)
    fun _ ↦ ?_
  exact WordsLe.bind (fun _ ↦ trivial) fun _ ↦ trivial

/-- **The prover's levels** commit leaves of at most `L` words, `L` bounding
`3 (2^(ℓ_i) + 1)` on every level after the first. -/
theorem wordsLe_whirLevels {L : Nat} :
    ∀ (levels : List Level) (coins : List Prover.SwitchRandomness) (lanes : List (List E))
      (g : List E) (weightsOf : E → List (List E)),
    (∀ l ∈ levels.tail, 3 * (2 ^ l.fold + 1) ≤ L) →
    WordsLe L (Prover.whirLevels levels coins lanes g weightsOf)
  | [], _, _, _, _, _ => by rw [Prover.whirLevels]; trivial
  | [level], _, lanes, g, weightsOf, _ => by
    rw [Prover.whirLevels]
    exact WordsLe.bind (wordsLe_sumcheckRounds _ _ _) fun _ ↦ wordsLe_baseCase _ _ _
  | _ :: _ :: _, [], _, _, _, _ => by rw [Prover.whirLevels]; trivial
  | level :: next :: rest, randomness :: coins, lanes, _, weightsOf, h => by
    rw [Prover.whirLevels]
    exact WordsLe.bind (wordsLe_sumcheckRounds _ _ _) fun _ ↦
      WordsLe.bind (wordsLe_codeSwitch _ _ _ _ (h next (by simp))) fun ⟨_, _⟩ ↦
        wordsLe_whirLevels (next :: rest) coins _ _ _ fun l hl ↦ h l (by
          simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl)

/-- **The prover's program** commits leaves of at most `L` words. -/
theorem wordsLe_proveWhir {L : Nat} (levels : List Level) (lanes : List (List K))
    (claims : List (List E × E)) (coins : List Prover.SwitchRandomness)
    (h : ∀ l ∈ levels.tail, 3 * (2 ^ l.fold + 1) ≤ L) :
    WordsLe L (Prover.proveWhir levels lanes claims coins) := by
  unfold Prover.proveWhir
  split
  · trivial
  · exact wordsLe_whirLevels _ _ _ _ _ h

namespace OWordsLe

variable {L : Nat} {β : Type} {S : Option (Script β)}

/-- After a send. -/
theorem afterSend (h : OWordsLe L S) : OWordsLe L (Script.afterSend S) := by
  rcases S with _ | S
  · trivial
  · cases S <;> trivial

/-- After a sample. -/
theorem afterSample (x : E) (h : OWordsLe L S) : OWordsLe L (Script.afterSample x S) := by
  rcases S with _ | S
  · trivial
  · cases S <;> first | trivial | exact h x

/-- After a grind. -/
theorem afterGrind (h : OWordsLe L S) : OWordsLe L (Script.afterGrind S) := by
  rcases S with _ | S
  · trivial
  · cases S <;> trivial

/-- After a commitment. -/
theorem afterCommit (h : OWordsLe L S) : OWordsLe L (Script.afterCommit S) := by
  rcases S with _ | S
  · trivial
  · cases S <;> first | trivial | exact h.2

/-- After an opening. -/
theorem afterQuery (rows : List (List K)) (h : OWordsLe L S) :
    OWordsLe L (Script.afterQuery rows S) := by
  rcases S with _ | S
  · trivial
  · cases S <;> first | trivial | exact h rows

/-- The matrix a script commits has rows of at most `L` words. -/
theorem wordOf (h : OWordsLe L S) (i : Nat) : (Script.wordOf S i).length ≤ L := by
  rcases S with _ | S
  · exact Nat.zero_le _
  · cases S <;> first | exact Nat.zero_le _ | exact h.1 i

end OWordsLe

/-! ## The commitment and the opening -/

/-- **The calls of `commit`**: the tree of level `0`, `2^(d_0 + ν_0)` leaves of `2^(ℓ_0)` words,
and the `2 n` coordinates of the out-of-domain points. -/
def commitCalls (shape : Shape) : Nat :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => 2 ^ first.logDomain * (blocks (8 * 2 ^ first.fold) + 1) + 2 * shape.n
  | _ => 0

/-- **What the levels fit in**: every level's out-of-domain point has at most `logDomain`
coordinates and its code at most `2^height` points; the first level's leaves have at most `width`
words; a later level's leaves at most `width` words and, with the mask lane, at most `L`. -/
structure Fits (shape : Shape) (levels : List Level) (height width L : Nat) : Prop where
  logLaneLen : ∀ l ∈ levels, l.logLaneLen ≤ l.logDomain
  height : ∀ l ∈ levels, l.logDomain ≤ height
  first : shape.lanes ≤ width
  tail : ∀ l ∈ levels.tail, 3 * (2 ^ l.fold + 1) ≤ L ∧ 3 * 2 ^ l.fold ≤ width

/-- **The verifier's calls on the opening of a claim**: the out-of-domain points, the claim's
seed, and the moves of `verifyWhir`. -/
def verifierCalls (shape : Shape) (levels : List Level) (height width : Nat) : Nat :=
  2 * shape.n + (blocks (106 + 24 * shape.n) + 1) + whirCost (verifierCosts height width) levels

/-- **The calls of `prove`**, `fuel` nonces a grind: the out-of-domain points, the claim's seed,
the prover's run beside `verifyWhir` and the verifier's run. -/
def proveCalls (shape : Shape) (levels : List Level) (fuel height width L : Nat) : Nat :=
  2 * shape.n + (blocks (106 + 24 * shape.n) + 1) +
    whirCost (proverCosts fuel L height width) levels + whirCost (verifierCosts height width) levels

section Runs

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest256} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The verifier's run within its program's budget**, from roots of heights at most `height`
and rows at most their widths at most `width`. -/
theorem pcsRunWithHash_cost (height width : Nat) {α : Type} {post : α → Prop} :
    ∀ (P : PcsProgram α) (s : VerifierProgramState) (b : Nat),
      PCost (verifierCosts height width) post P b →
      (∀ r ∈ s.roots, r.2.1 ≤ height ∧ r.2.2.2 ≤ r.2.2.1 ∧ r.2.2.1 ≤ width) →
      Common.QueryCostAtMost (pcsRunWithHash H F P s) w b := by
  intro P
  induction P with
  | ret a => intro s b _ _; exact cost_pure _ _
  | fail => intro s b _ _; exact cost_pure _ _
  | read k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold pcsRunWithHash
    split
    · exact cost_bind (absorb_cost hc _ _ _) (fun _ ↦ ih _ _ _ (h2 _) hr) (by
        simp only [verifierCosts] at h1 ⊢; omega)
    · exact cost_pure _ _
  | sample k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold pcsRunWithHash
    exact cost_bind (squeeze_cost hc _) (fun ⟨_, _⟩ ↦ ih _ _ _ (h2 _) hr) (by
      simp only [verifierCosts] at h1 ⊢; omega)
  | grind bits k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold pcsRunWithHash
    split
    · refine cost_bind (absorbNonce_cost hc _ _) (fun ⟨_, _⟩ ↦ ?_) (b := b - 2) (by
        simp only [verifierCosts] at h1 ⊢; omega)
      dsimp only
      split
      · exact ih _ _ h2 hr
      · exact cost_pure _ _
    · exact cost_pure _ _
  | commit ht wd row k ih =>
    intro s b hP hr
    obtain ⟨h0, h0', h0'', h1, h2⟩ := hP
    unfold pcsRunWithHash
    split
    · refine cost_bind (absorb_cost hc _ _ _) (fun _ ↦ cost_bind (absorb_cost hc _ _ _)
        (fun _ ↦ ih _ _ h2 ?_) le_rfl) (by simp only [verifierCosts] at h1 ⊢; omega)
      intro r hrm
      rcases List.mem_append.1 hrm with hrm | hrm
      · exact hr r hrm
      · obtain rfl := List.mem_singleton.1 hrm
        exact ⟨h0, h0', h0''⟩
    · exact cost_pure _ _
  | query i ps complete k ih =>
    intro s b hP hr
    obtain ⟨h0, h1, h2⟩ := hP
    unfold pcsRunWithHash
    split
    · next root ht wd row hroot =>
      obtain ⟨hh, hrw, hwd⟩ := hr _ (List.mem_of_getElem? hroot)
      dsimp only at hh hrw hwd
      refine cost_bind (pcsOpenWithHash_cost hc root ht wd row complete ps s.proof hrw h0)
        (fun r ↦ ?_) (b := b - (verifierCosts height width).query ps.length) ?_
      · split
        · exact ih _ _ _ (h2 _) hr
        · exact cost_pure _ _
      · simp only [verifierCosts] at h1 ⊢
        have := Nat.mul_le_mul_left ps.length (Nat.add_le_add
          (blocks_mono (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hwd 3))) hh)
        omega
    · exact cost_pure _ _

/-- **The prover's run within its program's budget**, its script committing leaves of at most `L`
words. -/
theorem runFromWithHash_cost (fuel L height width : Nat) {α β : Type} {post : α → Prop} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat)) (b : Nat),
      PCost (proverCosts fuel L height width) post P b → OWordsLe L S →
      Common.QueryCostAtMost (Prover.runFromWithHash H F fuel P S sp cs) w b := by
  intro P
  induction P with
  | ret a => intro S sp cs b _ _; exact cost_pure _ _
  | fail => intro S sp cs b _ _; exact cost_pure _ _
  | read k ih =>
    intro S sp cs b hP hS
    obtain ⟨h1, h2⟩ := hP
    simp only [proverCosts] at h1 h2
    refine cost_bind (b := b - 1) (absorb_cost hc _ _ _) (fun _ ↦ ?_) (by omega)
    exact cost_bind (b := 0) (ih _ _ _ _ _ (h2 _) hS.afterSend) (fun _ ↦ cost_pure _ _)
      (by omega)
  | sample k ih =>
    intro S sp cs b hP hS
    obtain ⟨h1, h2⟩ := hP
    simp only [proverCosts] at h1 h2
    exact cost_bind (b := b - 1) (squeeze_cost hc _)
      (fun ⟨x, _⟩ ↦ ih _ _ _ _ _ (h2 _) (hS.afterSample x)) (by omega)
  | grind bits k ih =>
    intro S sp cs b hP hS
    obtain ⟨h1, h2⟩ := hP
    simp only [proverCosts] at h1 h2
    refine cost_bind (findNonceM_cost hc _ _ _) (fun r ↦ ?_) (b := b - 2 * fuel) (by omega)
    split
    · exact cost_pure _ _
    · refine cost_bind (b := b - 2 * fuel - 2) (absorbNonce_cost hc _ _) (fun ⟨_, _⟩ ↦ ?_)
        (by omega)
      exact cost_bind (b := 0) (ih _ _ _ _ h2 hS.afterGrind) (fun _ ↦ cost_pure _ _) (by omega)
  | commit ht wd row k ih =>
    intro S sp cs b hP hS
    obtain ⟨-, -, -, h1, h2⟩ := hP
    simp only [proverCosts] at h1 h2
    refine cost_bind (buildTreeWithHash_cost hc ht L _ hS.wordOf) (fun _ ↦ ?_)
      (b := b - 2 ^ ht * (blocks (8 * L) + 1)) (by omega)
    refine cost_bind (b := b - 2 ^ ht * (blocks (8 * L) + 1) - 1) (absorb_cost hc _ _ _)
      (fun _ ↦ ?_) (by omega)
    refine cost_bind (b := b - 2 ^ ht * (blocks (8 * L) + 1) - 2) (absorb_cost hc _ _ _)
      (fun _ ↦ ?_) (by omega)
    exact cost_bind (b := 0) (ih _ _ _ _ h2 hS.afterCommit) (fun _ ↦ cost_pure _ _) (by omega)
  | query i ps complete k ih =>
    intro S sp cs b hP hS
    obtain ⟨-, -, h2⟩ := hP
    simp only [proverCosts, Nat.sub_zero] at h2
    unfold Prover.runFromWithHash
    split
    · exact cost_pure _ _
    · exact cost_bind (b := 0) (ih _ _ _ _ _ (h2 _) (hS.afterQuery _)) (fun _ ↦ cost_pure _ _)
        (by omega)

/-- **The commitment** costs at most `commitCalls`. -/
theorem commitWithHash_cost (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : Prover.LaneRandomness K) :
    Common.QueryCostAtMost (Prover.commitWithHash H F shape words randomness) w
      (commitCalls shape) := by
  unfold Prover.commitWithHash commitCalls
  split
  · next first rest hl =>
    rw [hl]
    refine cost_bind (buildTreeWithHash_cost hc _ (2 ^ first.fold) _ fun x ↦ ?_)
      (fun _ ↦ cost_bind (oodPointsWith_cost hc _ _) (fun _ ↦ cost_pure _ 0) le_rfl) le_rfl
    simp [Prover.encodeFirst, Prover.encodeFirst.leavesOf, levelLanes_length]
  · next hl =>
    split
    · next first rest hl' => exact absurd hl' (hl first rest)
    · exact cost_pure _ _

omit hc in
/-- The verifier's program on a valid shape's levels. -/
theorem verifyWhir_verifierCost {shape : Shape} {levels : List Level} {height width L : Nat}
    (hf : Fits shape levels height width L) (claims : List (List E × E)) :
    PCost (verifierCosts height width) (fun _ ↦ True) (verifyWhir levels claims)
      (whirCost (verifierCosts height width) levels) :=
  whirLevels_cost (fun _ _ hab ↦ Nat.mul_le_mul_right _ hab) levels 0 _ hf.logLaneLen
    fun l hl ↦ ⟨hf.height l (List.mem_of_mem_tail hl), (hf.tail l hl).2⟩

omit hc in
/-- The prover's program on a valid shape's levels. -/
theorem verifyWhir_proverCost {shape : Shape} {levels : List Level} {height width L : Nat}
    (hf : Fits shape levels height width L) (fuel : Nat) (claims : List (List E × E)) :
    PCost (proverCosts fuel L height width) (fun _ ↦ True) (verifyWhir levels claims)
      (whirCost (proverCosts fuel L height width) levels) :=
  whirLevels_cost (fun _ _ _ ↦ le_rfl) levels 0 _ hf.logLaneLen
    fun l hl ↦ ⟨hf.height l (List.mem_of_mem_tail hl), (hf.tail l hl).2⟩

/-- **The opening** costs at most `proveCalls` on levels it fits. -/
theorem proveWithHash_cost {shape : Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) (coins : List Prover.SwitchRandomness) (fuel : Nat)
    {levels : List Level} (hl : ladder shape.n shape.logInvRate = some levels)
    {height width L : Nat} (hf : Fits shape levels height width L) :
    Common.QueryCostAtMost (Prover.proveWithHash H F committed point coins fuel) w
      (proveCalls shape levels fuel height width L) := by
  unfold Prover.proveWithHash
  split
  · next levels' first rest hl' =>
    rw [hl] at hl'
    obtain rfl := Option.some.inj hl'
    unfold proveCalls
    refine cost_bind (oodPointsWith_cost hc _ _) (fun _ ↦ ?_) (b := blocks (106 + 24 * shape.n) +
      1 + whirCost (proverCosts fuel L height width) (first :: rest) +
        whirCost (verifierCosts height width) (first :: rest)) (by omega)
    refine cost_bind (claimSeedWith_cost hc _ _ _) (fun _ ↦ ?_) (b :=
      whirCost (proverCosts fuel L height width) (first :: rest) +
        whirCost (verifierCosts height width) (first :: rest)) (by omega)
    refine cost_bind (runFromWithHash_cost hc fuel L height width _ _ _ _ _
      (verifyWhir_proverCost hf fuel _) (wordsLe_proveWhir _ _ _ _ fun l hl ↦ (hf.tail l hl).1))
      (fun r ↦ ?_) (Nat.le_refl _)
    split
    · exact cost_pure _ _
    · refine cost_bind (b := 0) (pcsRunWithHash_cost hc height width _ _ _
        (verifyWhir_verifierCost hf _) ?_) (fun r ↦ by split <;> exact cost_pure _ _) (by omega)
      intro r hr
      obtain rfl := List.mem_singleton.1 hr
      exact ⟨hf.height _ (by simp), le_rfl, hf.first⟩
  · exact cost_pure _ _

end Runs

/-! ## The numbers at each valid shape -/

/-- The largest code length's exponent among the levels. -/
def maxLogDomain (levels : List Level) : Nat := (levels.map Level.logDomain).foldr max 0

/-- Every level's code is at most the largest. -/
theorem le_maxLogDomain {levels : List Level} {l : Level} (h : l ∈ levels) :
    l.logDomain ≤ maxLogDomain levels := by
  induction levels with
  | nil => simp at h
  | cons a t ih =>
    simp only [maxLogDomain, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Whether the shape `(n, logInvRate)` has levels whose commitment costs at most `2^33` calls,
whose opening with `2^25` nonces a grind at most `2^33`, and whose verifier at most `2^14`. -/
def checkCalls (n logInvRate : Nat) : Bool :=
  match ladder n logInvRate with
  | some levels =>
    decide (commitCalls ⟨n, logInvRate⟩ ≤ 2 ^ 33) &&
      decide (proveCalls ⟨n, logInvRate⟩ levels (2 ^ 25) (maxLogDomain levels) 64 51 ≤ 2 ^ 33) &&
      decide (verifierCalls ⟨n, logInvRate⟩ levels (maxLogDomain levels) 64 ≤ 2 ^ 14)
  | none => false

/-- The numbers hold at each of the 68 valid shapes, by one kernel check. -/
theorem checkCalls_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkCalls n)) = true := by
  decide +kernel

/-- **The numbers at a valid shape**: its levels' commitment costs at most `2^33` calls, the
opening with `2^25` nonces a grind at most `2^33`, and the verifier at most `2^14`. -/
theorem calls_le {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) :
    commitCalls shape ≤ 2 ^ 33 ∧
      proveCalls shape levels (2 ^ 25) (maxLogDomain levels) 64 51 ≤ 2 ^ 33 ∧
      verifierCalls shape levels (maxLogDomain levels) 64 ≤ 2 ^ 14 := by
  obtain ⟨n, r⟩ := shape
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 hl
  unfold minVariables at h1
  unfold maxVariables at h2
  have hc := List.all_eq_true.1 checkCalls_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
  unfold checkCalls at hc
  rw [hl] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- **A valid shape's levels fit** in heights `maxLogDomain`, widths `64` and later leaves of `51`
words. -/
theorem fits {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) :
    Fits shape levels (maxLogDomain levels) 64 51 := by
  obtain ⟨levels', hl', hf⟩ := ladder_facts h
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  refine ⟨fun l hm ↦ ?_, fun _ hm ↦ le_maxLogDomain hm, ?_, fun l hm ↦ ?_⟩
  · have hb := hf.level_bounds l hm
    rw [Level.logLaneLen, log2Ceil_eq_clog]
    exact Nat.clog_le_of_le_pow hb.2.2.2.2.2.1.le
  · exact (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _) :
      2 ^ min (shape.n - 12) Whir.initialFold ≤ 2 ^ Whir.initialFold)
  · rw [(hf.rest l hm).1]
    omega

section Valid

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest256} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The commitment at a valid shape** makes at most `2^33` permutation calls. -/
theorem commitWithHash_le {shape : Shape} (h : shape.Valid) (words : Vector K (2 ^ shape.n))
    (randomness : Prover.LaneRandomness K) :
    Common.QueryCostAtMost (Prover.commitWithHash H F shape words randomness) w (2 ^ 33) := by
  obtain ⟨levels, hl, -⟩ := ladder_facts h
  exact (commitWithHash_cost hc shape words randomness).mono (calls_le h hl).1

/-- **The opening at a valid shape**, `2^25` nonces a grind, makes at most `2^33` permutation
calls, its verifier's run included. -/
theorem proveWithHash_le {shape : Shape} (h : shape.Valid) (committed : Prover.Committed shape)
    (point : Vector E shape.n) (coins : List Prover.SwitchRandomness) :
    Common.QueryCostAtMost (Prover.proveWithHash H F committed point coins (2 ^ 25)) w
      (2 ^ 33) := by
  obtain ⟨levels, hl, -⟩ := ladder_facts h
  exact (proveWithHash_cost hc committed point coins _ hl (fits h hl)).mono (calls_le h hl).2.1

/-- **The verifier's run at a valid shape**, from roots of heights at most `maxLogDomain` and
widths at most `64`, makes at most `whirCost` permutation calls; with the out-of-domain points
(`oodPointsWith_cost`) and the claim's seed (`claimSeedWith_cost`), at most `verifierCalls ≤ 2^14`
(`calls_le`). -/
theorem verifyWhir_run_cost {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) (claims : List (List E × E))
    (s : VerifierProgramState)
    (hroots : ∀ r ∈ s.roots, r.2.1 ≤ maxLogDomain levels ∧ r.2.2.2 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 64) :
    Common.QueryCostAtMost (pcsRunWithHash H F (verifyWhir levels claims) s) w
      (whirCost (verifierCosts (maxLogDomain levels) 64) levels) :=
  pcsRunWithHash_cost hc _ _ _ s _ (verifyWhir_verifierCost (fits h hl) claims) hroots

end Valid

end LeanPcs.Calls

end
