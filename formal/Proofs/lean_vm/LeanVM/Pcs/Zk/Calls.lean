module

public import LeanVM.Pcs.Zk.Transfer
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.KeccakHash

/-!
# The calls of leanPCS's honest prover in the layout

Worst-case counts of the permutation calls of the forms with a tree hash of their own
(`LeanVM.Pcs.Zk.WithHash`), over any oracles whose tree hash costs the blocks of its SHAKE-padded
message and whose permutation costs one (`HashCost`).

* the pieces: the duplex, a grind, Keccak-256 and SHAKE256-320 over the permutation, a Merkle
  tree, an opening;
* `PCost`: a worst-case budget of a program of the verifier's language for given costs of its
  moves (`Costs`), and the budget of `verifyWhir` (`levelCost` a level);
* the verifier's run (`runH_cost`) and the prover's run (`runFromH_cost`, for a script whose
  committed leaves are short, `WordsLe`) within such a budget;
* the numbers at each valid shape (`ladder_crude`), the commitment and the opening in the layout
  (`zkCommitH_cost`, `proveStopH_cost`, `zkProveStopH_cost'`), and `honestCalls`.

The bounds are generous: heights at most `54`, at most `7` levels, `2^32` scalars on the last
level.
-/

@[expose] public section

namespace LeanPcs.Zk.Calls

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceBelow grindTries)
open OracleComp OracleSpec

/-- The blocks of the padded message of `len` bytes. -/
def blocks (len : Nat) : Nat := len / 136 + 1

/-- More bytes, no fewer blocks. -/
theorem blocks_mono {a b : Nat} (h : a ≤ b) : blocks a ≤ blocks b :=
  Nat.add_le_add_right (Nat.div_le_div_right h) 1

/-- **A SHAKE256 hash of `n` bytes calls the permutation `⌊n / 136⌋ + 1` times**: the blocks of
the padding of its input of the hash. -/
theorem shakePad_length (msg : List UInt8) :
    (Common.padding320.pad (hKey msg)).length = blocks msg.length := by
  rw [Common.padding320_pad_length, hKey, Common.tagSplit_concat (t := shakeTag) (by decide)]
  rfl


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

/-- A digest of SHAKE256-320 is `40` bytes. -/
theorem digestBytes_length (d : Digest320) : (LeanPcs.digestBytes d).length = 40 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- A claim's bytes: `90 + 24 n`. -/
theorem claimBytes_length (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 90 + 24 * shape.n := by
  simp only [claimBytes, Commitment.bytes, List.length_append, flatMap_elementBytes_length,
    Vector.length_toList, digestBytes_length, elementBytes_length, List.length_cons,
    List.length_nil]
  omega

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}

/-- **The costs of the oracles**: the tree hash of `data` costs at most the blocks of its padded
message, a permutation call at most one. -/
structure HashCost (w : ι → Nat) (H : Bytes → OracleComp spec Digest320)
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

variable {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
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
theorem findNonceBelow_cost (bits : Nat) (sp : Sponge) (fuel : Nat) :
    Common.QueryCostAtMost (findNonceBelow F bits sp fuel) w (2 * fuel) :=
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

/-- Absorbing `k` whole blocks and the last costs `k + 1` calls, in SHAKE256. -/
theorem shakeAbsorbWith_cost : ∀ (k : Nat) (s : KeccakState) (d : List UInt8),
    Common.QueryCostAtMost (shakeAbsorbWith F k s d) w (k + 1)
  | 0, _, _ => hc.perm _
  | k + 1, _, _ => cost_bind (hc.perm _) (fun _ ↦ shakeAbsorbWith_cost k _ _) (by omega)

/-- **SHAKE256-320 over the permutation** costs the blocks of the padded message. -/
theorem shake256_320With_cost (data : Bytes) :
    Common.QueryCostAtMost (shake256_320With F data) w (blocks data.length) :=
  cost_bind (shakeAbsorbWith_cost hc _ _ _) (fun _ ↦ cost_pure _ 0) le_rfl

/-- The nodes above `2^k` leaves cost at most `2^k` calls, one a node. -/
theorem levelsH_cost : ∀ (k : Nat) (level : Array Digest320),
    Common.QueryCostAtMost (Prover.levelsH H k level) w (2 ^ k)
  | 0, _ => cost_pure _ _
  | k + 1, level => by
    refine cost_bind (a := 2 ^ k * 1) (b := 2 ^ k) ?_ (fun _ ↦ cost_bind
      (levelsH_cost k _) (fun _ ↦ cost_pure _ 0) le_rfl) (by rw [pow_succ]; omega)
    have h := arrayMapM_cost (w := w) (fun j ↦ hashPairH H (level.getD (2 * j) default)
      (level.getD (2 * j + 1) default)) 1 (Array.range (2 ^ k)) fun j _ ↦
        (hc.hash _).mono (by simp [blocks, digestBytes_length])
    rw [Array.size_range] at h
    exact h

/-- **A Merkle tree of `2^height` leaves of at most `L` words** costs at most
`2^height (blocks (8 L) + 1)`. -/
theorem buildTreeH_cost (height L : Nat) (word : LeanVM.Protocol.Compile.Word)
    (hword : ∀ i, (word i).length ≤ L) :
    Common.QueryCostAtMost (Prover.buildTreeH H height word) w
      (2 ^ height * (blocks (8 * L) + 1)) := by
  refine cost_bind (a := 2 ^ height * blocks (8 * L)) (b := 2 ^ height) ?_
    (fun _ ↦ cost_bind (levelsH_cost hc _ _) (fun _ ↦ cost_pure _ 0) le_rfl)
    (by rw [Nat.mul_add, Nat.mul_one])
  have h := arrayMapM_cost (w := w) (fun i ↦ hashLeafH H (word i)) (blocks (8 * L))
    (Array.range (2 ^ height)) fun i _ ↦
      (hc.hash _).mono (blocks_mono (by
        rw [flatMap_toBytes_length]; have := hword i; omega))
  rw [Array.size_range] at h
  exact h



/-- **The out-of-domain point** costs one call for each of its `n` coordinates. -/
theorem oodPointWith_cost (shape : Shape) (root : Digest320) :
    Common.QueryCostAtMost (oodPointWith F shape root) w shape.n := by
  unfold oodPointWith
  have h11 : ("leanPCS-ood".toUTF8.toList).length = 11 := by decide +kernel
  have h := mapM_cost (w := w) (spec := spec) (fun b : Nat ↦ do
      let digest ← keccak256With F ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ LeanPcs.digestBytes root ++ [b.toUInt8])
      pure (elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24)))) 1
    (List.range shape.n) fun b _ ↦
      cost_bind ((keccak256With_cost hc _).mono (by
        simp only [blocks, List.length_append, h11, digestBytes_length, List.length_cons,
          List.length_nil]
        omega)) (fun _ ↦ cost_pure _ 0) le_rfl
  simpa using h

/-- **The claim's seed** costs the blocks of the claim's bytes and one call. -/
theorem claimSeedWith_cost (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    Common.QueryCostAtMost (claimSeedWith F shape commitment claim) w
      (blocks (90 + 24 * shape.n) + 1) :=
  cost_bind (by
    have := shake256_320With_cost hc (claimBytes shape commitment claim)
    rwa [claimBytes_length] at this) (fun _ ↦ hc.perm _) le_rfl

end Generic

/-- A level's pairs are at most its nodes. -/
theorem pairUp_length : ∀ (nodes : List (Nat × Digest320)) (bytes : Bytes)
    {pairs : List (Nat × Digest320 × Digest320)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) → pairs.length ≤ nodes.length
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact le_rfl
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact le_rfl
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := pairUp_length tl bytes hps
      simp only [List.length_cons]; omega
    · simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := pairUp_length ((j, next) :: tl) b0 hps
      simp only [List.length_cons] at hl ⊢; omega
termination_by nodes => nodes.length

section Generic2

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- Climbing `height` levels from `nodes` costs at most `height` calls a node. -/
theorem climbLevelsH_cost : ∀ (height : Nat) (nodes : List (Nat × Digest320))
    (bytes : Bytes), Common.QueryCostAtMost (climbLevelsH H height nodes bytes) w
      (height * nodes.length)
  | 0, _, _ => cost_pure _ _
  | height + 1, nodes, bytes => by
    unfold climbLevelsH
    split
    · exact cost_pure _ _
    · next pairs bytes' hp =>
      have hl := pairUp_length nodes bytes hp
      refine (cost_bind_of_support (b := height * pairs.length) (mapM_cost _ 1 pairs
        fun ⟨i, l, r⟩ _ ↦ cost_bind ((hc.hash _).mono (by simp [blocks, digestBytes_length]))
          (fun _ ↦ cost_pure _ 0) le_rfl) fun up hup ↦ ?_).mono ?_
      · rw [← length_of_mem_support_mapM _ _ hup]
        exact climbLevelsH_cost height up bytes'
      · rw [Nat.succ_mul, Nat.mul_one]
        have := Nat.mul_le_mul_left height hl
        omega

/-- **An opening of leaves of `width` words** costs at most `blocks (8 width) + height` for each
position. -/
theorem openH_cost (root : Digest320) (height width row : Nat) (ps : List Nat) (bytes : Bytes)
    (hrow : row ≤ width) :
    Common.QueryCostAtMost (openH H root height width row ps bytes) w
      (ps.length * (blocks (8 * width) + height)) := by
  dsimp only [openH]
  split
  · exact cost_pure _ _
  · next leaves bytes' hleaves =>
    obtain ⟨hlen, hmem⟩ := foldlM_leaves width _ (fun acc q r h ↦ by
      obtain ⟨acc, b⟩ := acc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨words, b'⟩, hw, rfl⟩ := h
      refine ⟨_, rfl, ?_⟩
      have := (takeRowBack_eq_some hw).1
      simp only [List.length_append, List.length_replicate]
      omega) _ _ _ hleaves
    simp only [List.length_nil, Nat.zero_add] at hlen
    have hd : leaves.length ≤ ps.length := by
      rw [hlen, List.length_mergeSort]; exact length_eraseDups_le ps
    refine (cost_bind_of_support (b := height * leaves.length)
      (mapM_cost _ (blocks (8 * width)) leaves fun ⟨q, leaf⟩ hq ↦
        cost_bind ((hc.hash _).mono (blocks_mono ?_)) (fun _ ↦ cost_pure _ 0) le_rfl)
      fun nodes hnodes ↦ ?_).mono ?_
    · rw [flatMap_toBytes_length]
      rcases hmem _ hq with h | h
      · simp at h
      · exact Nat.mul_le_mul_left 8 h
    · rw [← length_of_mem_support_mapM _ _ hnodes]
      refine cost_bind (b := 0) (climbLevelsH_cost hc height nodes bytes') (fun r ↦ ?_)
        (by omega)
      split
      · exact cost_pure _ _
      · split <;> exact cost_pure _ _
    · rw [Nat.mul_add ps.length, Nat.mul_comm height leaves.length]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul_right _ hd)

end Generic2


/-! ## A budget for a program -/

/-- **The costs of a program's moves**: a read, a sample, a grind, a commitment of `2^h` leaves,
an opening at `p` positions; and the heights and the widths its commitments may have. -/
structure Costs where
  read : Nat
  sample : Nat
  grind : Nat
  commit : Nat → Nat
  query : Nat → Nat
  height : Nat
  width : Nat

/-- **A program within a budget**: on every path its moves cost at most `b`, its commitments have
heights at most `c.height`, rows at most their widths and widths at most `c.width`, and its value
satisfies `post`. -/
def PCost (c : Costs) {α : Type} (post : α → Prop) : VerifierProgram α → Nat → Prop
  | .ret a, _ => post a
  | .fail, _ => True
  | .read k, b => c.read ≤ b ∧ ∀ x, PCost c post (k x) (b - c.read)
  | .sample k, b => c.sample ≤ b ∧ ∀ x, PCost c post (k x) (b - c.sample)
  | .grind _ k, b => c.grind ≤ b ∧ PCost c post k (b - c.grind)
  | .commit height width row k, b => height ≤ c.height ∧ row ≤ width ∧ width ≤ c.width ∧
      c.commit height ≤ b ∧ PCost c post k (b - c.commit height)
  | .query _ ps k, b => c.query ps.length ≤ b ∧
      ∀ leaves, PCost c post (k leaves) (b - c.query ps.length)

namespace PCost

variable {c : Costs} {α β : Type}

/-- A larger budget and a weaker value condition. -/
theorem mono {post post' : α → Prop} (hp : ∀ a, post a → post' a) :
    ∀ {P : VerifierProgram α} {b b' : Nat}, PCost c post P b → b ≤ b' → PCost c post' P b'
  | .ret a, _, _, h, _ => hp a h
  | .fail, _, _, _, _ => trivial
  | .read _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩
  | .sample _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩
  | .grind _ _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, mono hp h2 (by omega)⟩
  | .commit _ _ _ _, _, _, ⟨h0, h0', h0'', h1, h2⟩, hb =>
    ⟨h0, h0', h0'', by omega, mono hp h2 (by omega)⟩
  | .query _ _ _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩

/-- **A program, then a continuation**: the continuation runs on the rest of the budget. -/
theorem bind {Q : α → Prop} {post : β → Prop} {f : α → VerifierProgram β} :
    ∀ {P : VerifierProgram α} {a b : Nat}, PCost c Q P a → a ≤ b →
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
  | .query _ _ k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, fun x ↦ bind (h2 x) (by omega)
      fun y hy ↦ (hf y hy).mono (fun _ h ↦ h) (by omega)⟩

end PCost

section Pieces

variable {c : Costs}

/-- A read. -/
theorem readScalar_cost : PCost c (fun _ ↦ True) VerifierProgram.readScalar c.read :=
  ⟨le_rfl, fun _ ↦ trivial⟩

/-- A sample. -/
theorem sampleChallenge_cost :
    PCost c (fun _ ↦ True) VerifierProgram.sampleChallenge c.sample :=
  ⟨le_rfl, fun _ ↦ trivial⟩

/-- `n` reads. -/
theorem readScalars_cost : ∀ n,
    PCost c (fun _ ↦ True) (VerifierProgram.readScalars n) (n * c.read)
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.readScalars]
    refine PCost.bind readScalar_cost (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ ?_
    exact PCost.bind (readScalars_cost n) (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ trivial

/-- `n` samples. -/
theorem sampleChallenges_cost : ∀ n,
    PCost c (fun _ ↦ True) (VerifierProgram.sampleChallenges n) (n * c.sample)
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.sampleChallenges]
    refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ ?_
    exact PCost.bind (sampleChallenges_cost n) (by rw [Nat.succ_mul n]; omega) fun _ _ ↦ trivial

/-- A grind, or nothing at `0` bits. -/
theorem grindProofOfWork_cost (bits : Nat) :
    PCost c (fun _ ↦ True) (VerifierProgram.grindProofOfWork bits) c.grind := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨le_rfl, trivial⟩

/-- A check costs nothing. -/
theorem require_cost (p : Prop) [Decidable p] :
    PCost c (fun _ ↦ True) (VerifierProgram.require p) 0 := by
  unfold VerifierProgram.require
  split <;> trivial

/-- An opening costs its query count. -/
theorem queryOpenings_cost (i : Nat) (ps : List Nat) :
    PCost c (fun _ ↦ True) (VerifierProgram.queryOpenings i ps) (c.query ps.length) :=
  ⟨le_rfl, fun _ ↦ trivial⟩

/-- A round polynomial of degree two in plain mode: two reads. -/
theorem sumcheckRoundPoly_cost (claim : E) :
    PCost c (fun _ ↦ True) (sumcheckRoundPoly 3 claim none) (2 * c.read) := by
  unfold sumcheckRoundPoly
  refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
  exact PCost.bind (readScalars_cost 1) (by omega) fun _ _ ↦ trivial

/-- A sumcheck of `k` plain rounds of degree two: two reads and a sample a round. -/
theorem sumcheck_cost : ∀ (k : Nat) (claim : E),
    PCost c (fun _ ↦ True) (sumcheck claim 3 (List.replicate k none))
      (k * (2 * c.read + c.sample))
  | 0, _ => trivial
  | k + 1, claim => by
    rw [List.replicate_succ, sumcheck]
    refine PCost.bind (Q := fun _ ↦ True) (a := 2 * c.read) (sumcheckRoundPoly_cost _)
      (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    exact PCost.bind (sumcheck_cost k _) (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ trivial

/-- The fold rounds of a level: two reads, a grind and a sample a round. -/
theorem foldRounds_cost (bits : Nat) : ∀ (k : Nat) (claim : E),
    PCost c (fun _ ↦ True) (foldRounds bits k claim) (k * (2 * c.read + c.grind + c.sample))
  | 0, _ => trivial
  | k + 1, claim => by
    rw [foldRounds]
    refine PCost.bind (Q := fun _ ↦ True) (a := 2 * c.read) (sumcheckRoundPoly_cost _)
      (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    refine PCost.bind (grindProofOfWork_cost bits) (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    exact PCost.bind (foldRounds_cost bits k _) (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ trivial

/-- The loop of `sampleQueries`: a sample a round, at most `remaining` positions. -/
theorem sampleQueriesAux_cost (depth : Nat) : ∀ (fuel remaining : Nat),
    PCost c (fun qs : List Nat ↦ qs.length ≤ remaining)
      (sampleQueriesAux depth fuel remaining) (fuel * c.sample)
  | 0, _ => Nat.zero_le _
  | fuel + 1, remaining => by
    rw [sampleQueriesAux]
    split
    · exact Nat.zero_le _
    · refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul fuel]; omega) fun x _ ↦ ?_
      dsimp only
      refine PCost.bind (sampleQueriesAux_cost depth fuel _) (by rw [Nat.succ_mul fuel]; omega)
        fun rest hrest ↦ ?_
      show _ ≤ _
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- **The query positions**: one sample a round, at most `count` positions. -/
theorem sampleQueries_cost (depth count : Nat) :
    PCost c (fun qs : List Nat ↦ qs.length ≤ count)
      (sampleQueries depth count) (count * c.sample) :=
  sampleQueriesAux_cost depth count count

end Pieces


/-! ## The verifier's program -/

/-- **The moves of one level** of `whirLevels`, at most: its fold rounds, the commitment of the
next level, the out-of-domain point, the queries and their openings, or on the last level the
`2^32` scalars of the message at most, the queries and a sumcheck. -/
def levelCost (c : Costs) : Nat :=
  6 * (2 * c.read + c.grind + c.sample) + c.commit c.height + 2 ^ 32 * c.read + c.grind +
    340 * c.sample + c.query 300 + 64 * c.read

section Program

variable {c : Costs}

/-- **The verifier's program of the WHIR levels** within `levelCost` a level, on levels that fold
at most `6` variables and open at most `300` positions, commit later levels of heights at most
`c.height` (`32` and a rate exponent) and widths at most `c.width` (`192`), from at most `32`
variables. -/
theorem whirLevels_cost (hmC : ∀ a b, a ≤ b → c.commit a ≤ c.commit b)
    (hmQ : ∀ a b, a ≤ b → c.query a ≤ c.query b) (logN laneFolds : Nat)
    (evaluateBasis : List E → E) (hN : logN ≤ 32) (hwidth : 192 ≤ c.width) :
    ∀ (levels : List Level) (index : Nat) (s : WhirState),
      (∀ l ∈ levels, l.whir.fold ≤ 6 ∧ l.whir.queries ≤ 300) →
      (∀ l ∈ levels.tail, 32 + l.whir.logInvRate ≤ c.height) →
      PCost c (fun _ ↦ True) (LeanPcs.whirLevels logN laneFolds evaluateBasis index levels s)
        (levels.length * levelCost c)
  | [], _, _, _, _ => trivial
  | ⟨level, g⟩ :: rest, index, s, hl, ht => by
    have hlv := hl ⟨level, g⟩ (by simp)
    dsimp only at hlv
    have hmu : ∀ n, logN - n ≤ 32 := fun n ↦ (Nat.sub_le _ _).trans hN
    have hB : 6 * (2 * c.read + c.grind + c.sample) + c.commit c.height + 32 * c.sample + c.read +
        c.grind + 300 * c.sample + c.sample + c.query 300 + 0 ≤ levelCost c := by
      unfold levelCost; omega
    have hB' : 6 * (2 * c.read + c.grind + c.sample) + 2 ^ 32 * c.read + c.grind +
        300 * c.sample + c.query 300 + 32 * (2 * c.read + c.sample) ≤ levelCost c := by
      unfold levelCost; omega
    have hfold : PCost c (fun _ ↦ True) (foldRounds g level.fold s.claim)
        (6 * (2 * c.read + c.grind + c.sample)) :=
      (foldRounds_cost g level.fold _).mono (fun _ h ↦ h) (Nat.mul_le_mul_right _ hlv.1)
    rcases rest with _ | ⟨⟨next, g'⟩, rest'⟩
    · -- the final level
      unfold LeanPcs.whirLevels
      simp only [List.length_singleton, Nat.one_mul]
      refine PCost.bind (Q := fun _ ↦ True) hfold (by omega) fun ⟨alphas, claim⟩ _ ↦ ?_
      dsimp only
      refine PCost.bind (Q := fun _ ↦ True) (a := 2 ^ 32 * c.read)
        ((readScalars_cost _).mono (fun _ h ↦ h)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hmu _)))) (by omega)
        fun _ _ ↦ ?_
      refine PCost.bind (grindProofOfWork_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind ((sampleQueries_cost _ _).mono (fun _ h ↦ h)
        (Nat.mul_le_mul_right _ hlv.2)) (a := 300 * c.sample) (by omega) fun queries hq ↦ ?_
      refine PCost.bind ((queryOpenings_cost _ _).mono (fun _ h ↦ h)
        (hmQ _ 300 (hq.trans hlv.2))) (a := c.query 300) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind ((sumcheck_cost _ _).mono (fun _ h ↦ h)
        (Nat.mul_le_mul_right _ (hmu _))) (a := 32 * (2 * c.read + c.sample)) (by omega)
        fun ⟨_, _⟩ _ ↦ ?_
      refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
      trivial
    · -- a level before the last
      have hnext := ht ⟨next, g'⟩ (by simp)
      have hnl := hl ⟨next, g'⟩ (by simp)
      dsimp only at hnext hnl
      have hp : 2 ^ next.fold ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hnl.1
      have e1 : (rest'.length + 1 + 1) * levelCost c =
          (rest'.length + 1) * levelCost c + levelCost c := Nat.succ_mul _ _
      have e2 : (rest'.length + 1) * levelCost c = rest'.length * levelCost c + levelCost c :=
        Nat.succ_mul _ _
      unfold LeanPcs.whirLevels
      simp only [List.length_cons]
      refine PCost.bind (Q := fun _ ↦ True) hfold (by omega) fun ⟨alphas, claim⟩ _ ↦ ?_
      dsimp only
      have hh : ∀ mu, mu ≤ 32 → levelHeight mu next ≤ c.height := fun mu hmu ↦ by
        unfold levelHeight; omega
      refine PCost.bind (Q := fun _ ↦ True) (a := c.commit c.height) ?_ (by omega) fun _ _ ↦ ?_
      · have := hh _ (hmu (s.alphas ++ alphas).length)
        exact ⟨this, le_rfl, by omega, hmC _ _ this, trivial⟩
      refine PCost.bind ((sampleChallenges_cost _).mono (fun _ h ↦ h)
        (Nat.mul_le_mul_right _ (hmu _))) (a := 32 * c.sample) (by omega) fun _ _ ↦ ?_
      refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
      refine PCost.bind (grindProofOfWork_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind ((sampleQueries_cost _ _).mono (fun _ h ↦ h)
        (Nat.mul_le_mul_right _ hlv.2)) (a := 300 * c.sample) (by omega) fun queries hq ↦ ?_
      refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
      refine PCost.bind ((queryOpenings_cost _ _).mono (fun _ h ↦ h)
        (hmQ _ 300 (hq.trans hlv.2))) (a := c.query 300) (by omega) fun _ _ ↦ ?_
      refine (whirLevels_cost hmC hmQ logN laneFolds evaluateBasis hN hwidth
        (⟨next, g'⟩ :: rest') _ _ (fun l hm ↦ hl l (List.mem_cons_of_mem _ hm))
        (fun l hm ↦ ht l (by simpa using List.mem_cons_of_mem _ hm))).mono (fun _ h ↦ h) ?_
      simp only [List.length_cons]
      omega

/-- **The verifier's program of an opening** within `sample + levels * levelCost`. -/
theorem verifyWhir_cost (hmC : ∀ a b, a ≤ b → c.commit a ≤ c.commit b)
    (hmQ : ∀ a b, a ≤ b → c.query a ≤ c.query b) (hwidth : 192 ≤ c.width) (levels : List Level)
    (n : Nat) (point : List E) (value : E) (oodPoint : List E) (oodValue : E) (hN : n ≤ 32)
    (hl : ∀ l ∈ levels, l.whir.fold ≤ 6 ∧ l.whir.queries ≤ 300)
    (ht : ∀ l ∈ levels.tail, 32 + l.whir.logInvRate ≤ c.height) :
    PCost c (fun _ ↦ True) (verifyWhir levels n point value oodPoint oodValue)
      (c.sample + levels.length * levelCost c) := by
  unfold verifyWhir
  refine PCost.bind (Q := fun _ ↦ True) sampleChallenge_cost (Nat.le_add_right _ _) fun _ _ ↦ ?_
  refine (whirLevels_cost hmC hmQ _ _ _ hN hwidth levels 0 _ hl ht).mono (fun _ h ↦ h) ?_
  omega

end Program

/-! ## The runs -/

/-- **The verifier's costs**: a read or a sample one call, a grind two, a commitment two, an
opening at `p` positions `p (blocks (8 width) + height)`, for commitments of heights at most
`height` and widths at most `width`. -/
def verifierCosts (height width : Nat) : Costs where
  read := 1
  sample := 1
  grind := 2
  commit _ := 2
  query p := p * (blocks (8 * width) + height)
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

section Runs

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The verifier's run within its program's budget**, from roots of heights at most `height`
and rows at most their widths at most `width`. -/
theorem runH_cost (height width : Nat) {α : Type} {post : α → Prop} :
    ∀ (P : VerifierProgram α) (s : PcsState) (b : Nat),
      PCost (verifierCosts height width) post P b →
      (∀ r ∈ s.roots, r.2.1 ≤ height ∧ r.2.2.2 ≤ r.2.2.1 ∧ r.2.2.1 ≤ width) →
      Common.QueryCostAtMost (runH H F P s) w b := by
  intro P
  induction P with
  | ret a => intro s b _ _; exact cost_pure _ _
  | fail => intro s b _ _; exact cost_pure _ _
  | read k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold runH
    split
    · exact cost_bind (absorb_cost hc _ _ _) (fun _ ↦ ih _ _ _ (h2 _) hr) (by
        simp only [verifierCosts] at h1 ⊢; omega)
    · exact cost_pure _ _
  | sample k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold runH
    exact cost_bind (squeeze_cost hc _) (fun ⟨_, _⟩ ↦ ih _ _ _ (h2 _) hr) (by
      simp only [verifierCosts] at h1 ⊢; omega)
  | grind bits k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold runH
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
    unfold runH
    split
    · refine cost_bind (absorb_cost hc _ _ _) (fun _ ↦ cost_bind (absorb_cost hc _ _ _)
        (fun _ ↦ ih _ _ h2 ?_) le_rfl) (by simp only [verifierCosts] at h1 ⊢; omega)
      intro r hrm
      rcases List.mem_append.1 hrm with hrm | hrm
      · exact hr r hrm
      · obtain rfl := List.mem_singleton.1 hrm
        exact ⟨h0, h0', h0''⟩
    · exact cost_pure _ _
  | query i ps k ih =>
    intro s b hP hr
    obtain ⟨h1, h2⟩ := hP
    unfold runH
    split
    · next root ht wd row hroot =>
      obtain ⟨hh, hrw, hwd⟩ := hr _ (List.mem_of_getElem? hroot)
      dsimp only at hh hrw hwd
      refine cost_bind (openH_cost hc root ht wd row ps s.proof hrw)
        (fun r ↦ ?_) (b := b - (verifierCosts height width).query ps.length) ?_
      · split
        · exact ih _ _ _ (h2 _) hr
        · exact cost_pure _ _
      · simp only [verifierCosts] at h1 ⊢
        have := Nat.mul_le_mul_left ps.length (Nat.add_le_add
          (blocks_mono (Nat.mul_le_mul_left 8 hwd)) hh)
        omega
    · exact cost_pure _ _

end Runs


/-! ## The prover's committed leaves -/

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

/-- The fold rounds with grinds commit nothing. -/
theorem groundFoldRounds (bits : Nat) : ∀ (k : Nat) (wt p : Array E),
    WordsLe L (Prover.groundFoldRounds bits k wt p)
  | 0, _, _ => trivial
  | k + 1, wt, p => by
    unfold Prover.groundFoldRounds
    exact bind (sendList _) fun _ ↦ bind (grindBits _) fun _ ↦ bind (fun _ ↦ trivial) fun _ ↦
      groundFoldRounds bits k _ _

end WordsLe

/-- A flat map of triples has three words for each element. -/
theorem length_flatMap_triple (f g h : Nat → K) (l : List Nat) :
    (l.flatMap fun j ↦ [f j, g j, h j]).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

/-- The words of a later level's leaf are `3 · 2^k`. -/
theorem levelWordFast_length (κ k R : Nat) (g : Array E) (x : Nat) :
    (LeanVM.Prover.levelWordFast κ k R g x).length = 3 * 2 ^ k := by
  unfold LeanVM.Prover.levelWordFast LeanVM.Prover.levelWordFast.levelWordOf
  rw [length_flatMap_triple, List.length_range]


/-- **The prover's levels** commit leaves of at most `L` words, `L` bounding `3 · 2^(ℓ_i)` on
every level after the first. -/
theorem wordsLe_levelsA {L : Nat} :
    ∀ (levels : List Level) (mu : Nat) (w p : Array E),
      (∀ l ∈ levels.tail, 3 * 2 ^ l.whir.fold ≤ L) →
      WordsLe L (Prover.levelsA mu levels w p)
  | [], _, _, _, _ => by unfold Prover.levelsA; trivial
  | ⟨level, g⟩ :: rest, mu, w, p, h => by
    unfold Prover.levelsA
    refine WordsLe.bind (WordsLe.groundFoldRounds _ _ _ _) fun ⟨w, p⟩ ↦ ?_
    dsimp only
    rcases rest with _ | ⟨⟨next, g'⟩, rest'⟩
    · exact WordsLe.bind (WordsLe.sendList _) fun _ ↦ WordsLe.bind (WordsLe.grindBits _) fun _ ↦
        WordsLe.bind (WordsLe.follow _) fun _ ↦ WordsLe.bind (fun _ ↦ trivial) fun _ ↦
          WordsLe.bind (WordsLe.foldRoundsA _ _ _) fun _ ↦ trivial
    · have hnext : 3 * 2 ^ next.fold ≤ L := h ⟨next, g'⟩ (by simp)
      refine WordsLe.bind ⟨fun x ↦ ?_, trivial⟩ fun _ ↦ ?_
      · rw [levelWordFast_length]; exact hnext
      refine WordsLe.bind (WordsLe.sampleN _) fun _ ↦ WordsLe.bind trivial fun _ ↦ ?_
      refine WordsLe.bind (WordsLe.grindBits _) fun _ ↦ WordsLe.bind (WordsLe.follow _) fun _ ↦ ?_
      refine WordsLe.bind (fun _ ↦ trivial) fun _ ↦ WordsLe.bind (fun _ ↦ trivial) fun _ ↦ ?_
      exact wordsLe_levelsA (⟨next, g'⟩ :: rest') _ _ _ fun l hl ↦ h l (by
        simp only [List.tail_cons] at hl ⊢; exact List.mem_cons_of_mem _ hl)

/-- **The prover's program** commits leaves of at most `L` words. -/
theorem wordsLe_proveWhir {L : Nat} (levels : List Level) (n : Nat) (words : Array K)
    (point oodPoint : List E) (h : ∀ l ∈ levels.tail, 3 * 2 ^ l.whir.fold ≤ L) :
    WordsLe L (Prover.proveWhir levels n words point oodPoint) :=
  WordsLe.bind (fun _ ↦ trivial) fun _ ↦ wordsLe_levelsA _ _ _ _ h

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


section Runs2

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The prover's run within its program's budget**, its script committing leaves of at most `L`
words. -/
theorem runFromH_cost (fuel L height width : Nat) {α β : Type} {post : α → Prop} :
    ∀ (P : VerifierProgram α) (S : Option (Script β)) (sp : Sponge)
      (cs : List (Prover.Tree × Nat)) (b : Nat),
      PCost (proverCosts fuel L height width) post P b → OWordsLe L S →
      Common.QueryCostAtMost (Prover.runFromH H F fuel P S sp cs) w b := by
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
    refine cost_bind (findNonceBelow_cost hc _ _ _) (fun r ↦ ?_) (b := b - 2 * fuel) (by omega)
    split
    · exact cost_pure _ _
    · refine cost_bind (b := b - 2 * fuel - 2) (absorbNonce_cost hc _ _) (fun ⟨_, _⟩ ↦ ?_)
        (by omega)
      exact cost_bind (b := 0) (ih _ _ _ _ h2 hS.afterGrind) (fun _ ↦ cost_pure _ _) (by omega)
  | commit ht wd row k ih =>
    intro S sp cs b hP hS
    obtain ⟨-, -, -, h1, h2⟩ := hP
    simp only [proverCosts] at h1 h2
    refine cost_bind (buildTreeH_cost hc ht L _ hS.wordOf) (fun _ ↦ ?_)
      (b := b - 2 ^ ht * (blocks (8 * L) + 1)) (by omega)
    refine cost_bind (b := b - 2 ^ ht * (blocks (8 * L) + 1) - 1) (absorb_cost hc _ _ _)
      (fun _ ↦ ?_) (by omega)
    refine cost_bind (b := b - 2 ^ ht * (blocks (8 * L) + 1) - 2) (absorb_cost hc _ _ _)
      (fun _ ↦ ?_) (by omega)
    exact cost_bind (b := 0) (ih _ _ _ _ h2 hS.afterCommit) (fun _ ↦ cost_pure _ _) (by omega)
  | query i ps k ih =>
    intro S sp cs b hP hS
    obtain ⟨-, h2⟩ := hP
    simp only [proverCosts, Nat.sub_zero] at h2
    unfold Prover.runFromH
    split
    · exact cost_pure _ _
    · exact cost_bind (b := 0) (ih _ _ _ _ _ (h2 _) (hS.afterQuery _)) (fun _ ↦ cost_pure _ _)
        (by omega)

end Runs2


/-! ## The levels of a valid shape -/

/-- **What the cost needs of the levels**: at most `7`, each folding at most `6` variables, opening
at most `300` positions, with a rate exponent of at most `22`. -/
def Crude (levels : List Level) : Prop :=
  levels.length ≤ 7 ∧ ∀ l ∈ levels, l.whir.fold ≤ 6 ∧ l.whir.queries ≤ 300 ∧
    l.whir.logInvRate ≤ 22

instance (levels : List Level) : Decidable (Crude levels) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Whether the ladder of the shape `(n, logInvRate)` is `some` levels, the first among them, that
are `Crude`. -/
def checkCrude (n logInvRate : Nat) : Bool :=
  match ladder n logInvRate with
  | some (first :: rest) => decide (Crude (first :: rest))
  | _ => false

/-- The ladder is crude at each of the 68 valid shapes, by one kernel check. -/
theorem checkCrude_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkCrude n)) = true := by
  decide +kernel

/-- **The levels of a valid shape**: a first level and the others, `Crude`. -/
theorem ladder_crude {shape : Shape} (h : shape.Valid) :
    ∃ (first : Level) (rest : List Level), ladder shape.n shape.logInvRate = some (first :: rest) ∧
      Crude (first :: rest) := by
  obtain ⟨n, r⟩ := shape
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 ⊢
  unfold LeanPcs.minVariables at h1
  unfold LeanPcs.maxVariables at h2
  have hc := List.all_eq_true.1 checkCrude_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
  unfold checkCrude at hc
  split at hc
  · rename_i first rest hl
    exact ⟨first, rest, hl, of_decide_eq_true hc⟩
  · exact absurd hc (by simp)


/-! ## The commitment and the opening -/

/-- The first level's tree is at most `2^54` leaves. -/
theorem levelHeight_le {shape : Shape} (hv : shape.Valid) {first : Level} {rest : List Level}
    (hcr : Crude (first :: rest)) : levelHeight shape.n first.whir ≤ 54 := by
  have h1 := (hcr.2 first (by simp)).2.2
  have h2 := hv.2.1
  unfold levelHeight
  unfold LeanPcs.maxVariables at h2
  omega

/-- A leaf of the first level has `64` words. -/
theorem stackWordFast_length (μ R : Nat) (stack : Array K) (x : Nat) :
    (LeanVM.Prover.stackWordFast μ R stack x).length = 64 := by
  unfold LeanVM.Prover.stackWordFast LeanVM.Prover.stackWordFast.stackWordOf
  simp

section Stopped

variable {A B : Type}

/-- **The stopped program is within the budget of the program.** -/
theorem pCost_stopInK {c : Costs} {post : A → Prop}
    (P : VerifierProgram A) :
    ∀ (s n b : Nat), PCost c post P b → PCost c post (stopInK s n P) b := by
  induction P with
  | ret a => intro s n b h; exact h
  | fail => intro s n b _; trivial
  | read k ih => intro s n b h; exact ⟨h.1, fun x ↦ ih x s n _ (h.2 x)⟩
  | sample k ih =>
    intro s n b h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · refine ⟨h.1, fun x ↦ ?_⟩
        show PCost c post (if inK x then .fail else stopInK 0 n (k x)) _
        split
        · trivial
        · exact ih x 0 n _ (h.2 x)
    · exact ⟨h.1, fun x ↦ ih x s n _ (h.2 x)⟩
  | grind bits k ih => intro s n b h; exact ⟨h.1, ih s n _ h.2⟩
  | commit ht w r k ih => intro s n b h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih s n _ h.2.2.2.2⟩
  | query i ps k _ => intro s n b h; exact h

/-- **The stopped script commits the leaves of the script.** -/
theorem wordsLe_stopScript [Inhabited B] {L : Nat} (S : Script B) :
    ∀ s n : Nat, WordsLe L S → WordsLe L (stopScript s n S) := by
  induction S with
  | ret a => intro s n h; exact h
  | send x k ih => intro s n h; exact ih s n h
  | sample k ih =>
    intro s n h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · intro c
        show WordsLe L (if inK c then .ret default else stopScript 0 n (k c))
        split
        · trivial
        · exact ih c 0 n (h c)
    · exact fun c ↦ ih c s n (h c)
  | grind k ih => intro s n h; exact ih s n h
  | commit w k ih => intro s n h; exact ⟨h.1, ih s n h.2⟩
  | query k _ => intro s n h; exact h

end Stopped

section Counts

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The commitment** costs at most `5 · 2^54 + 32` calls: the tree of the first level and the
out-of-domain point. -/
theorem commitH_cost {shape : Shape} (hv : shape.Valid) (words : Vector K (2 ^ shape.n)) :
    Common.QueryCostAtMost (Prover.commitH H F shape words) w (2 ^ 54 * 5 + 32) := by
  obtain ⟨first, rest, hl, hcr⟩ := ladder_crude hv
  simp only [Prover.commitH, hl]
  have hh := levelHeight_le hv hcr
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  refine cost_bind (a := 2 ^ 54 * 5) (b := 32) ((buildTreeH_cost hc _ 64 _
    (fun x ↦ (stackWordFast_length _ _ _ _).le)).mono ?_) (fun _ ↦ cost_bind
      ((oodPointWith_cost hc _ _).mono hn) (fun _ ↦ cost_pure _ 0) le_rfl) le_rfl
  have : 2 ^ levelHeight shape.n first.whir ≤ 2 ^ 54 := Nat.pow_le_pow_right (by norm_num) hh
  have h5 : blocks (8 * 64) + 1 = 5 := by decide
  rw [h5]
  exact Nat.mul_le_mul_right 5 this

/-- **The commitment in the layout** on `k` masks costs at most `k (5 · 2^54 + 64)` calls. -/
theorem zkCommitH_cost {n : Nat} (logInvRate : Nat) (hv : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (Prover.Zk.commitH H F logInvRate data masks) w
        (masks.length * (2 ^ 54 * 5 + 64))
  | [] => cost_pure _ _
  | masks :: rest => by
    unfold Prover.Zk.commitH
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · refine cost_bind (a := 2 ^ 54 * 5 + 32) (b := 32 + rest.length * (2 ^ 54 * 5 + 64))
        (commitH_cost hc hv.1 _) (fun r ↦ ?_) (by omega)
      rcases r with _ | committed
      · exact cost_pure _ _
      · refine cost_bind (a := 32) (b := rest.length * (2 ^ 54 * 5 + 64))
          ((oodPointWith_cost hc _ _).mono (by
            have := hv.1.2.1
            unfold LeanPcs.maxVariables at this
            exact this))
          (fun _ ↦ ?_) (by omega)
        split
        · exact cost_pure _ _
        · exact (zkCommitH_cost logInvRate hv data rest).mono (by omega)


/-- **The stopped opening** costs at most the opening's. -/
theorem proveStopH_cost {shape : Shape} (hv : shape.Valid) (committed : Prover.Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    Common.QueryCostAtMost (proveStopH H F committed point fuel) w
      (32 + 8 + (1 + 7 * levelCost (proverCosts fuel 192 54 192))) := by
  obtain ⟨first, rest, hl, hcr⟩ := ladder_crude hv
  simp only [proveStopH, hl]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  have hcb := hcr.2
  refine cost_bind (a := 32)
    (b := 8 + (1 + 7 * levelCost (proverCosts fuel 192 54 192)))
    ((oodPointWith_cost hc _ _).mono hn) (fun _ ↦ ?_) (by omega)
  refine cost_bind (a := 8) (b := 1 + 7 * levelCost (proverCosts fuel 192 54 192))
    ((claimSeedWith_cost hc _ _ _).mono ?_) (fun _ ↦ ?_) le_rfl
  · have : blocks (90 + 24 * shape.n) ≤ blocks (90 + 24 * 32) :=
      blocks_mono (by omega)
    have h7 : blocks (90 + 24 * 32) = 7 := by decide
    omega
  refine runFromH_cost hc fuel 192 54 192 (post := fun _ ↦ True) _ _ _ _ _
    (pCost_stopInK _ _ _ _ ?_)
    (wordsLe_stopScript _ _ _ (wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_))
  · refine (verifyWhir_cost (c := proverCosts fuel 192 54 192) ?_ (fun _ _ _ ↦ le_rfl)
      (le_refl _) (first :: rest) _ _ _ _ _ hn (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩)
      (fun l hm ↦ ?_)).mono (fun _ h ↦ h) ?_
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcb l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
    · have := hcr.1
      have := Nat.mul_le_mul_right (levelCost (proverCosts fuel 192 54 192)) this
      show 1 + _ ≤ _
      omega
  · have := (hcb l (List.mem_of_mem_tail hm)).1
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    omega

/-- **The verifier's run of an opening** (`verifyFoldsH`) costs at most
`40 + 1 + 7 · levelCost` calls, at the verifier's costs. -/
theorem verifyFoldsH_cost {shape : Shape} (hv : shape.Valid) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    Common.QueryCostAtMost (verifyFoldsH H F shape commitment claim proof) w
      (32 + 8 + (1 + 7 * levelCost (verifierCosts 54 192))) := by
  obtain ⟨first, rest, hl, hcr⟩ := ladder_crude hv
  simp only [verifyFoldsH, hl]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  have hcb := hcr.2
  refine cost_bind (a := 32) (b := 8 + (1 + 7 * levelCost (verifierCosts 54 192)))
    ((oodPointWith_cost hc _ _).mono hn) (fun _ ↦ ?_) (by omega)
  refine cost_bind (a := 8) (b := 1 + 7 * levelCost (verifierCosts 54 192))
    ((claimSeedWith_cost hc _ _ _).mono ?_) (fun _ ↦ ?_) le_rfl
  · have : blocks (90 + 24 * shape.n) ≤ blocks (90 + 24 * 32) :=
      blocks_mono (by omega)
    have h7 : blocks (90 + 24 * 32) = 7 := by decide
    omega
  refine cost_bind (a := 1 + 7 * levelCost (verifierCosts 54 192)) (b := 0)
    (runH_cost hc 54 192 (post := fun _ ↦ True) _ _ _ ?_ ?_) (fun r ↦ ?_) (by omega)
  · refine (verifyWhir_cost (c := verifierCosts 54 192) ?_ ?_ (by decide) (first :: rest) _ _ _ _ _
      hn (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩) (fun l hm ↦ ?_)).mono (fun _ h ↦ h) ?_
    · intro a b hab; exact le_rfl
    · intro a b hab; exact Nat.mul_le_mul_right _ hab
    · have := (hcb l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
    · have := hcr.1
      have := Nat.mul_le_mul_right (levelCost (verifierCosts 54 192)) this
      show 1 + _ ≤ _
      omega
  · intro r hr
    obtain rfl := List.mem_singleton.1 hr
    refine ⟨levelHeight_le hv hcr, le_rfl, ?_⟩
    unfold Shape.lanes Whir.initialFold
    norm_num
  · split
    · exact cost_pure _ _
    · exact cost_pure _ _


/-- **The stopped opening in the layout** costs at most the opening's and the verifier's run's. -/
theorem zkProveStopH_cost' {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (committed : Prover.Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : Nat) :
    Common.QueryCostAtMost (zkProveStopH H F committed p fuel) w
      ((32 + 8 + (1 + 7 * levelCost (proverCosts fuel 192 54 192))) +
        (32 + 8 + (1 + 7 * levelCost (verifierCosts 54 192)))) := by
  unfold zkProveStopH
  split
  · exact cost_pure _ _
  · refine cost_bind (proveStopH_cost hc hv.1 _ _ _) (fun r ↦ ?_) (b := 32 + 8 + (1 + 7 *
      levelCost (verifierCosts 54 192))) le_rfl
    rcases r with _ | proof
    · exact cost_pure _ _
    · refine cost_bind (verifyFoldsH_cost hc hv.1 _ _ _) (fun r ↦ ?_) (b := 0)
        (by omega)
      rcases r with _ | folds
      · exact cost_pure _ _
      · exact cost_pure _ _

end Counts

end LeanPcs.Zk.Calls

namespace LeanPcs.Zk

open LeanPcs.Zk.Calls
open LeanVM.Prover (grindTries)

/-- **The costs of `ZSpec`'s oracles**: the tree hash costs the blocks of its padded message, a
permutation call one. -/
theorem hashCost_zCost : HashCost zCost callH callPi where
  hash data := by
    have h := Common.isWeightBound_query (spec := ZSpec) zCost (.inr (.inl data))
    rw [show zCost (.inr (.inl data)) = blocks data.length from shakePad_length data] at h
    exact h
  perm x := Common.isWeightBound_query (spec := ZSpec) zCost (.inr (.inr (.forward x)))

/-- **The honest prover's calls** in the layout: `commit` on at most `zkAttempts` masks and `prove`
each make at most `2^81` permutation calls, `prove` the stopped opening, a call of SHAKE256-320
counted by the blocks of its padded message. -/
theorem honestCalls : HonestCalls where
  commit n logInvRate hv data masks hm := by
    refine (zkCommitH_cost hashCost_zCost logInvRate hv data masks).mono ?_
    have := Nat.mul_le_mul_right (2 ^ 54 * 5 + 64) hm
    unfold zkAttempts at this
    omega
  prove n logInvRate hv committed p := by
    refine (zkProveStopH_cost' hashCost_zCost hv committed p grindTries).mono ?_
    unfold grindTries
    simp only [levelCost, proverCosts, verifierCosts, blocks]
    norm_num

end LeanPcs.Zk

end
