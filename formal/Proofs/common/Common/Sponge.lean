module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Common.Defs
public import Common.Game2

/-!
# Sponge

In parts:

* The random-permutation model
* The sponge construction and Keccak-256
-/

@[expose] public section

/-!
## The random-permutation model

A *random permutation* of a finite state type `S` is a uniformly random bijection `π : S ≃ S`
that every party may query in both directions: forward, `π x`, and inverse, `π⁻¹ y`
(`permutationOracleSpec S`).

Sampling `π` eagerly is out of reach for `S` the 1600-bit Keccak state, so the model samples it
lazily, as the lazily sampled random oracle samples a function. The state of the lazy
permutation (`lazyRandomPermutation`) is the list of edges `(x, π x)` fixed so far, newest first. A forward
query at a point `x` the list answers returns the recorded `π x`; a fresh forward query draws
`π x` uniformly from the points outside the current range, records the edge and returns it. An
inverse query is the same with domain and range exchanged.

What is proved here: a fresh answer is uniform over the points not yet used
(`prEvent_uniformAvoiding`), and the lazily sampled random function in both directions
(`lazyFun`) that the indifferentiability proof compares the lazy permutation with.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

variable {S : Type}

section Lookup

variable [DecidableEq S]

/-- A recorded forward answer comes from an edge of the log. -/
theorem mem_of_fwdLookup_eq_some {E : PermutationEdges S} {x y : S} (h : forwardLookup E x = some y) :
    (x, y) ∈ E := by
  induction E with
  | nil => simp [forwardLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : a = x
    · subst hx
      simp only [forwardLookup, ↓reduceIte, Option.some.injEq] at h
      simp [h]
    · simp only [forwardLookup, hx, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A recorded inverse answer comes from an edge of the log. -/
theorem mem_of_invLookup_eq_some {E : PermutationEdges S} {x y : S} (h : inverseLookup E y = some x) :
    (x, y) ∈ E := by
  induction E with
  | nil => simp [inverseLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hy : b = y
    · subst hy
      simp only [inverseLookup, ↓reduceIte, Option.some.injEq] at h
      simp [h]
    · simp only [inverseLookup, hy, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The log has no forward answer at `x` exactly when `x` is not an input of the log. -/
theorem fwdLookup_eq_none_iff {E : PermutationEdges S} {x : S} :
    forwardLookup E x = none ↔ x ∉ E.map Prod.fst := by
  induction E with
  | nil => simp [forwardLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : a = x
    · subst hx
      simp [forwardLookup]
    · simp [forwardLookup, hx, ih, Ne.symm hx]

/-- The log has no inverse answer at `y` exactly when `y` is not an output of the log. -/
theorem invLookup_eq_none_iff {E : PermutationEdges S} {y : S} :
    inverseLookup E y = none ↔ y ∉ E.map Prod.snd := by
  induction E with
  | nil => simp [inverseLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hy : b = y
    · subst hy
      simp [inverseLookup]
    · simp [inverseLookup, hy, ih, Ne.symm hy]

end Lookup

section Sampling

variable [Fintype S] [DecidableEq S] [SampleableType S]

/-- **A fresh answer is uniform over the unused points:** a draw outside `l` satisfies an event
`p` with probability `#{y ∉ l | p y} / #{y ∉ l}`. -/
theorem prEvent_uniformAvoiding {l : List S} (h : ∃ y, y ∉ l) (p : S → Prop)
    [DecidablePred p] :
    Pr{let y ← uniformAvoiding l}[p y] =
      (Finset.univ.filter fun y ↦ y ∉ l ∧ p y).card /
        ((Finset.univ.filter fun y ↦ y ∉ l).card : ℝ≥0∞) := by
  rw [uniformAvoiding, dite_eq_left_of_eq_true (eq_true h), prEvent_map]
  let : Nonempty {y // y ∉ l} := ⟨⟨h.choose, h.choose_spec⟩⟩
  let : SampleableType {y // y ∉ l} := SampleableType.subtype S (· ∉ l)
  rw [SampleableType.prEvent_uniformSample, Fintype.card_subtype]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∉ l) p)

end Sampling

section LazyPerm

variable [Fintype S] [DecidableEq S] [SampleableType S]

/-- A lazily sampled random *function* in both directions: a recorded point is answered from the
log, a fresh answer is uniform over all of `S` (it may repeat a used point). Not a model of a
permutation: the indifferentiability proof compares `lazyRandomPermutation` with it. -/
noncomputable def lazyFun : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun A =>
      match forwardLookup A x with
      | some y => pure (y, A)
      | none => (fun y ↦ (y, (x, y) :: A)) <$> ($ᵗ S)
  | .inverse y => StateT.mk fun A =>
      match inverseLookup A y with
      | some x => pure (x, A)
      | none => (fun x ↦ (x, (x, y) :: A)) <$> ($ᵗ S)

end LazyPerm

end Common
end

@[expose] public section

/-!
## The sponge construction and Keccak-256

The sponge construction of Bertoni, Daemen, Peeters and Van Assche ("On the indifferentiability
of the sponge construction", EUROCRYPT 2008) over a permutation `π` of a state split into an
outer part, the *rate*, and an inner part, the *capacity*. A message is padded into rate-sized
blocks; each block is XORed into the rate and the state is permuted; the output is a prefix of
the rate of the final state.

The abstract sponge here (`absorbAll`, `spongeWith`) works over states `(Dg × E) × C`: the rate
is `Dg × E`, of which the output is the first component `Dg`, and the capacity is `C`. The
padding is any injective map from messages to nonempty block lists with a decoder
(`Padding`). The monad `m` is arbitrary: `π` may be a pure function (`Id`), a query to a random
permutation oracle (`OracleComp`), or any other effect.

The concrete instance is Keccak-256, as leanVM computes it (`crates/verifier/src/hash.rs`,
`keccak_hash`): the state is 200 bytes, the 25 little-endian 64-bit lanes of Keccak-f[1600]; the
rate is its first 136 bytes, the capacity its last 64 bytes (512 bits); the digest is its first 32
bytes; the padding is `0x01 ‖ 0^* ‖ 0x80` (Keccak's domain byte `0x01`, not SHA-3's `0x06`), merged
into `0x81` when one byte is left in the last block. `keccak256With π` is this sponge over any
permutation `π` of the 200-byte state.

The padding is injective with a computable decoder (`keccakPadding`): the decoder strips the
padding and accepts exactly the padded messages.
-/


namespace Common

/-! ## Exclusive-or with cancellation -/

/-- An exclusive-or such that `a ^^^ (a ^^^ b) = b`: absorbing a block into a state is
invertible, and the block is recovered from the states before and after. -/
class XorCancel (α : Type) [XorOp α] : Prop where
  /-- XOR with `a` is an involution. -/
  xor_cancel : ∀ a b : α, a ^^^ (a ^^^ b) = b

/-- Byte vectors XOR bytewise. -/
instance (n : ℕ) : XorCancel (Vector UInt8 n) where
  xor_cancel a b := by
    apply Vector.ext
    intro i hi
    change (Vector.zipWith (· ^^^ ·) a (Vector.zipWith (· ^^^ ·) a b))[i] = b[i]
    simp only [Vector.getElem_zipWith]
    rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]

/-! ## The abstract sponge -/

variable {Dg E C : Type}

section Xor

variable [XorOp Dg] [XorOp E]

/-- Absorbing keeps the capacity. -/
@[simp] theorem absorb_cap (s : SpState Dg E C) (B : Dg × E) : (absorb s B).2 = s.2 := rfl

@[simp] theorem absorbAll_nil {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C))
    (s : SpState Dg E C) : absorbAll π s [] = pure s := rfl

theorem absorbAll_cons {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C))
    (s : SpState Dg E C) (B : Dg × E) (bs : List (Dg × E)) :
    absorbAll π s (B :: bs) = (π (absorb s B) >>= fun y ↦ absorbAll π y bs) := rfl

/-- Absorbing commutes with a bijection of the rate that commutes with XOR. -/
theorem absorb_mapRate {Dg' E' : Type} [XorOp Dg'] [XorOp E'] (e : (Dg × E) ≃ (Dg' × E'))
    (he : ∀ a b, e (rxor a b) = rxor (e a) (e b)) (s : SpState Dg E C) (B : Dg × E) :
    absorb (SpState.mapRate e s) (e B) = SpState.mapRate e (absorb s B) :=
  Prod.ext (he s.1 B).symm rfl

/-- The block between two states, through a bijection of the rate that commutes with XOR. -/
theorem blockTo_mapRate {Dg' E' : Type} [XorOp Dg'] [XorOp E'] (e : (Dg × E) ≃ (Dg' × E'))
    (he : ∀ a b, e (rxor a b) = rxor (e a) (e b)) (s x : SpState Dg E C) :
    blockTo (SpState.mapRate e s) (SpState.mapRate e x) = e (blockTo s x) :=
  (he s.1 x.1).symm

/-- **Absorbing through a bijection of the rate** that commutes with XOR: the blocks and the
permutation read through it give the states read through it. -/
theorem absorbAll_mapRate {Dg' E' : Type} [XorOp Dg'] [XorOp E'] {m : Type → Type} [Monad m]
    [LawfulMonad m] (e : (Dg × E) ≃ (Dg' × E'))
    (he : ∀ a b, e (rxor a b) = rxor (e a) (e b)) (π : SpState Dg E C → m (SpState Dg E C)) :
    ∀ (s : SpState Dg E C) (bs : List (Dg × E)),
      absorbAll (fun y ↦ SpState.mapRate e <$> π ((SpState.mapRate e).symm y))
          (SpState.mapRate e s) (bs.map e) =
        SpState.mapRate e <$> absorbAll π s bs
  | s, [] => by simp
  | s, B :: bs => by
    rw [List.map_cons, absorbAll_cons, absorbAll_cons, absorb_mapRate e he,
      Equiv.symm_apply_apply, bind_map_left, map_bind]
    exact bind_congr fun y ↦ absorbAll_mapRate e he π y bs

variable [XorCancel Dg] [XorCancel E]

/-- XOR on the rate is an involution in its second argument. -/
theorem rxor_cancel (a b : Dg × E) : rxor a (rxor a b) = b := by
  simp [rxor, XorCancel.xor_cancel]

/-- Absorbing `blockTo s x` into `s` gives `x` when `s` and `x` share their capacity. -/
theorem absorb_blockTo {s x : SpState Dg E C} (h : s.2 = x.2) : absorb s (blockTo s x) = x := by
  obtain ⟨⟨a, b⟩, c⟩ := s
  obtain ⟨⟨a', b'⟩, c'⟩ := x
  simp only at h
  subst h
  simp only [absorb, blockTo]
  rw [rxor_cancel]

/-- The block absorbed into `s` is recovered from the result. -/
theorem blockTo_absorb (s : SpState Dg E C) (B : Dg × E) : blockTo s (absorb s B) = B :=
  rxor_cancel s.1 B

/-- Absorbing is injective in the block. -/
theorem absorb_injective (s : SpState Dg E C) : Function.Injective (absorb s) := by
  intro B B' h
  rw [← blockTo_absorb s B, h, blockTo_absorb]

end Xor

namespace Padding

variable {Msg Blk : Type}

/-- The laws of a padding: the decoder recognises exactly the paddings, and a padded message has
at least one block. -/
class Lawful (P : Padding Msg Blk) : Prop where
  /-- The decoder recognises exactly the paddings. -/
  unpad_eq_some_iff : ∀ β m, P.unpad β = some m ↔ P.pad m = β
  /-- A padded message has at least one block. -/
  pad_ne_nil : ∀ m, P.pad m ≠ []

variable (P : Padding Msg Blk) [P.Lawful]

/-- The decoder recognises exactly the paddings. -/
theorem unpad_eq_some_iff (β : List Blk) (m : Msg) : P.unpad β = some m ↔ P.pad m = β :=
  Lawful.unpad_eq_some_iff β m

/-- A padded message has at least one block. -/
theorem pad_ne_nil (m : Msg) : P.pad m ≠ [] := Lawful.pad_ne_nil m

/-- The decoder inverts the padding. -/
@[simp] theorem unpad_pad (m : Msg) : P.unpad (P.pad m) = some m :=
  (P.unpad_eq_some_iff _ m).mpr rfl

/-- A lawful padding read through a bijection of the blocks is lawful. -/
instance {Blk' : Type} (e : Blk ≃ Blk') : (P.mapEquiv e).Lawful where
  unpad_eq_some_iff β m := by
    change P.unpad (β.map e.symm) = some m ↔ (P.pad m).map e = β
    rw [P.unpad_eq_some_iff]
    constructor
    · intro h
      rw [h, List.map_map]
      simp
    · intro h
      rw [← h, List.map_map]
      simp
  pad_ne_nil m := by
    change (P.pad m).map e ≠ []
    simpa using P.pad_ne_nil m

end Padding

variable [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]

/-! ## Keccak-256's padding -/

/-- The bytes of a block made of 136 bytes are those bytes. -/
theorem KBlock.toBytes_ofBytes {bs : List UInt8} (h : bs.length = 136) :
    (KBlock.ofBytes bs).toBytes = bs := by
  apply List.ext_getElem
  · simp [KBlock.toBytes, KBlock.ofBytes, h]
  intro i h1 h2
  simp only [KBlock.toBytes, KBlock.ofBytes] at h1 ⊢
  rw [List.getElem_append]
  split_ifs with hi
  · simp only [Vector.toList_ofFn, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · simp only [Vector.toList_ofFn, List.getElem_ofFn, List.length_ofFn]
    simp only [Vector.toList_ofFn, List.length_ofFn] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
    omega

/-- Splitting a list whose length is a multiple of 136 into blocks and back gives the list. -/
theorem blocksToBytes_toBlocks (bs : List UInt8) (h : bs.length % 136 = 0) :
    blocksToBytes (toBlocks bs) = bs := by
  induction bs using toBlocks.induct with
  | case1 => simp [toBlocks, blocksToBytes]
  | case2 b bs ih =>
    rw [toBlocks]
    simp only [blocksToBytes, List.flatMap_cons] at ih ⊢
    have hlen : 136 ≤ (b :: bs).length := by
      have : 0 < (b :: bs).length := by simp
      omega
    rw [KBlock.toBytes_ofBytes (by simp only [List.length_take]; omega),
      ih (by simp only [List.length_drop]; omega), List.take_append_drop]

/-- Keccak-256's padded bytes are the padding with the suffix byte `0x01`. -/
theorem keccakPadBytes_eq (msg : List UInt8) : keccakPadBytes msg = padBytesWith 0x01 msg := rfl

/-- The bytes padded with a suffix byte have a length that is a positive multiple of 136. -/
theorem padBytesWith_length (suffix : UInt8) (msg : List UInt8) :
    (padBytesWith suffix msg).length = 136 * (msg.length / 136 + 1) := by
  unfold padBytesWith
  split_ifs with h
  · simp; omega
  · simp; omega

/-- The padded bytes have a length that is a positive multiple of 136. -/
theorem keccakPadBytes_length (msg : List UInt8) :
    (keccakPadBytes msg).length = 136 * (msg.length / 136 + 1) :=
  padBytesWith_length 0x01 msg

/-- Stripping the padding of a nonzero suffix byte recovers the message and the suffix byte. -/
theorem stripPadWith_padBytesWith {suffix : UInt8} (hs : suffix ≠ 0) (msg : List UInt8) :
    stripPadWith (padBytesWith suffix msg) = (msg, suffix) := by
  have hz : ∀ (k : ℕ) (l : List UInt8),
      List.dropWhile (· = (0 : UInt8)) (List.replicate k 0 ++ (suffix :: l)) = suffix :: l := by
    intro k l
    induction k with
    | zero => simp [hs]
    | succ k ih => simp [List.replicate_succ, ih]
  unfold padBytesWith
  split_ifs with h
  · have hne : suffix ^^^ 0x80 ≠ 0x80 := fun e ↦ hs (by
      have h2 := congrArg (· ^^^ (0x80 : UInt8)) e
      simpa only [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using h2)
    simp [stripPadWith, hne, UInt8.xor_assoc]
  · simp only [stripPadWith, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate]
    simp [hz]

/-- Stripping the padding recovers the message. -/
theorem stripPad_keccakPadBytes (msg : List UInt8) : stripPad (keccakPadBytes msg) = msg := by
  unfold keccakPadBytes
  split_ifs with h
  · simp [stripPad]
  · have hz : ∀ k, List.dropWhile (· = (0 : UInt8)) (List.replicate k 0 ++ (1 :: msg.reverse)) =
        1 :: msg.reverse := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    simp only [stripPad, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate]
    simp [hz]

/-- Padded block lists are never empty. -/
theorem keccakPad_ne_nil (msg : List UInt8) : keccakPad msg ≠ [] := by
  unfold keccakPad
  have hlen := keccakPadBytes_length msg
  cases h : keccakPadBytes msg with
  | nil => rw [h] at hlen; simp at hlen
  | cons b bs => rw [toBlocks]; exact List.cons_ne_nil _ _

/-- The decoder inverts the padding. -/
theorem keccakUnpad_keccakPad (msg : List UInt8) : keccakUnpad (keccakPad msg) = some msg := by
  have hb : blocksToBytes (keccakPad msg) = keccakPadBytes msg :=
    blocksToBytes_toBlocks _ (by rw [keccakPadBytes_length]; omega)
  simp [keccakUnpad, hb, stripPad_keccakPadBytes]

/-- **The laws of a padding into bytes**: lawful when the padded bytes are a positive number of
whole blocks and `strip` inverts the padding. -/
theorem bytesPadding_lawful {Msg : Type} (pad : Msg → List UInt8) (strip : List UInt8 → Msg)
    (hlen : ∀ m, (pad m).length % 136 = 0 ∧ pad m ≠ []) (hstrip : ∀ m, strip (pad m) = m) :
    (bytesPadding pad strip).Lawful where
  unpad_eq_some_iff β m := by
    constructor
    · intro h
      simp only [bytesPadding] at h
      split_ifs at h with hp
      cases h
      exact hp
    · rintro rfl
      simp only [bytesPadding, blocksToBytes_toBlocks _ (hlen m).1, hstrip, ↓reduceIte]
  pad_ne_nil m := by
    obtain ⟨-, hne⟩ := hlen m
    change toBlocks (pad m) ≠ []
    cases h : pad m with
    | nil => exact absurd h hne
    | cons b bs => rw [toBlocks]; exact List.cons_ne_nil _ _

/-- **The Keccak-256 padding's laws.** -/
instance : keccakPadding.Lawful :=
  bytesPadding_lawful keccakPadBytes stripPad
    (fun m ↦ ⟨by rw [keccakPadBytes_length]; omega, fun h ↦ by
      have := keccakPadBytes_length m
      rw [h] at this
      simp at this⟩) stripPad_keccakPadBytes

/-! ## Keccak-256 -/

/-- **Keccak-256 over a permutation `π` of the state**, in any monad: the sponge with rate 136
bytes, capacity 64 bytes, the Keccak padding, the all-zero initial state, and the first 32 bytes of
the final state as the digest. -/
def keccak256With {m : Type → Type} [Monad m] (π : KState → m KState) (msg : List UInt8) :
    m DigestBytes :=
  spongeWith keccakPadding KState.zero π msg

end Common
end
