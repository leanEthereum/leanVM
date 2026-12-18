module

public import LeanVM.Protocol.Compile.Rom.Encoding
public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle
public import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.RunWithHash
public import LeanVM.Protocol.OpenWithHashC

/-!
# Logs, failure and word extraction

In order:

* logs and failure: when an answer was guessed before it was drawn (`BadH`, `BadF`, `Fail`), its
  count, the order of a log without failure, and the seedings;
* word extraction from the random oracle (`extract`), well shaped and stable under prefixes of the
  log.
-/

namespace LeanVM.Protocol.Compile.Rom

@[expose] public section

/-!
## Logs and failure

A log is the ordered list of the fresh queries to the two random oracles, the hash
`H : Bytes → Digest dw`, of digests of `dw` words, and the permutation `F : KState → KState`, with
their answers (`LeanVM.Protocol.Rom.loggedRO`). The verifier's trees and seed are hashed at a hash
kit (`HashKit dw`): a message `x` of theirs is the oracle's input `x ++ kit.tag`, and
`kit.hashAt ℓ` is the hash a log gives on messages. The random-oracle theorem reads the compiled verifier's
computation back out of a log; that reading is sound only if no answer was guessed before it was
drawn. Here is that condition.

### Failure

A hash entry whose input is programmed (`HashRefs.prog`) does not fail: its answer was not drawn.
A fresh hash answer `u` at an input `x` that is not programmed, appended to the log `ℓ`, *fails*
(`BadH`) if

* `u` is the output of a hash entry of `ℓ` (a collision);
* `u` is the chunk of `8 dw` bytes of `x`, or of a hash input `y` of `ℓ`, at one of the offsets at
  which that input holds earlier answers (`HashRefs.offsOf`): a prediction. Merkle node inputs
  carry their children at `0` and `8 dw`. For the stock seedings (`Seeds`) every input has the
  offsets `0`, `32` and the seeding offsets `σ.offs`;
* `u` is a value a permutation input of `ℓ` refers to (`RefOf`): for an input of nonzero capacity,
  which continues a state, a root it absorbs (`RootOf`): two adjacent waiting scalars with tag `1`
  that encode it, or the last waiting scalar of the input that produced the state (the first
  permutation entry whose output has the input's capacity, `predIn`) and the first one of this
  input, a root straddling a forced permutation; for an input of zero capacity, a seed's, the IV it
  carries in its first `dw` lanes (`laneDigest`).

A fresh permutation answer `u` at the input `s` *fails* (`BadF`) if its capacity, lanes
`16..25` (`capOf`), is the capacity of an output of `ℓ` (a collision of chaining values), or of
`s` or an input of `ℓ` (a prediction: a permutation input carries the capacity of the state it
continues), or zero (the capacity of the seed's input).

`Fail ℓ` holds if some entry of `ℓ` fails with respect to the entries before it.

### The count

An input has at most `2 + extra` offsets (`HashRefs.offsOf_le`; `extra = |σ.offs|` for the stock
seedings). At most `(4 + extra) · (|ℓ| + 1)` hash answers fail (`sum_badH_le`): `3 + extra` per
hash entry (its output and its input's chunks), four per permutation input (three pairs of slots
and a straddling root, or one IV), and the `2 + extra` chunks of `x`; and each of at most
`2|ℓ| + 2` capacities excludes a `2^-576 ≤ 2^-(64 dw)` fraction of the permutation's answers
(`sum_badF_div_le`), a digest being no wider than the capacity.

### Order

In a log without failure, an entry whose output a later input refers to comes before it
(`lt_of_chunk`, `lt_of_cap`, `lt_of_rootOf`, `lt_of_laneDigest`), hash outputs are distinct
(`hOut_ne`), and so are the capacities of permutation outputs (`fCap_ne`), none of them zero. For
the hash entries these hold of the entries that are not programmed, a hypothesis that fills
itself for a stock family of seedings, which programs nothing.

### The seeding

leanVM's seed is `F(seedInput(H(tag ‖ bytecode), pi))`. A seeding (`Seed`) is
a list of hash steps, each input a function of the answers before it, then one permutation step
whose input is a function of all of them. The theorem takes a family of seedings, one per
statement: the adversary chooses the statement. In a stock family (`Seeds`) every hash answer of a
seeding is referred to by a later step, at a byte offset among `σ.offs`, or by the permutation
input's first four lanes (`Seeds.refs`); the permutation inputs have zero capacity (`Seeds.cap0`);
and the permutation input names its statement for answers without collisions (`Seeds.inj`).

The decoder and the potential read a family with statement-given roots (`SeedsGen`): the
statement may give the roots of commitments that the proof does not carry (`SeedsGen.pre`), each
held by a hash step of its seeding (`SeedsGen.preRefs`), and the history at which the seed puts
the program is a function of the words extracted for them (`SeedsGen.rootH`). A stock family is
one with no such root (`Seeds.gen`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open scoped ENNReal

/- The enumerations of the digests and of `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {dw : ℕ}

/-! ### Logs -/

/-- An entry of the log: a hash query or a permutation query, with its answer, the hash's a digest
of `dw` words. -/
abbrev Entry (dw : ℕ) : Type := LogEntry Bytes (Digest dw) KeccakState KeccakState

/-- The oracles' log: the fresh queries in order, with their answers. -/
abbrev Log (dw : ℕ) : Type := List (Entry dw)

/-- The hash answer a log gives (its first hash entry with the input). -/
abbrev lookH (ℓ : Log dw) : Bytes → Option (Digest dw) := lookL ℓ

/-- The permutation answer a log gives (its first permutation entry with the input). -/
abbrev lookF (ℓ : Log dw) : KeccakState → Option KeccakState := lookR ℓ

/-- The hash inputs of a log. -/
def hIns (ℓ : Log dw) : List Bytes := (leftOf ℓ).map Prod.fst

/-- The hash outputs of a log. -/
def hOuts (ℓ : Log dw) : List (Digest dw) := (leftOf ℓ).map Prod.snd

/-- The permutation inputs of a log. -/
def fIns (ℓ : Log dw) : List KeccakState := (rightOf ℓ).map Prod.fst

/-- The permutation outputs of a log. -/
def fOuts (ℓ : Log dw) : List KeccakState := (rightOf ℓ).map Prod.snd

theorem length_leftOf_add_rightOf : ∀ ℓ : Log dw, (leftOf ℓ).length + (rightOf ℓ).length = ℓ.length
  | [] => rfl
  | .inl _ :: ℓ => by
    have := length_leftOf_add_rightOf ℓ
    simp only [leftOf, rightOf, List.filterMap_cons, List.length_cons] at this ⊢
    omega
  | .inr _ :: ℓ => by
    have := length_leftOf_add_rightOf ℓ
    simp only [leftOf, rightOf, List.filterMap_cons, List.length_cons] at this ⊢
    omega

theorem lookH_cons_inl (x : Bytes) (u : Digest dw) (ℓ : Log dw) (y : Bytes) :
    lookH (.inl (x, u) :: ℓ) y = if x = y then some u else lookH ℓ y := rfl

theorem lookH_cons_inr (p : KeccakState × KeccakState) (ℓ : Log dw) (y : Bytes) :
    lookH (.inr p :: ℓ) y = lookH ℓ y := rfl

theorem lookF_cons_inl (p : Bytes × Digest dw) (ℓ : Log dw) (s : KeccakState) :
    lookF (.inl p :: ℓ) s = lookF ℓ s := rfl

theorem lookF_cons_inr (s : KeccakState) (u : KeccakState) (ℓ : Log dw) (s' : KeccakState) :
    lookF (.inr (s, u) :: ℓ) s' = if s = s' then some u else lookF ℓ s' := rfl

/-- A hash lookup is the first hash entry with the input. -/
theorem lookH_eq_some_iff (ℓ : Log dw) (x : Bytes) (v : Digest dw) :
    lookH ℓ x = some v ↔
      ∃ (i : ℕ) (hi : i < ℓ.length), ℓ[i] = .inl (x, v) ∧ lookH (ℓ.take i) x = none := by
  induction ℓ with
  | nil => simp
  | cons e ℓ ih =>
    rcases e with ⟨y, u⟩ | p
    · rw [lookH_cons_inl]
      by_cases he : y = x
      · subst he
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨0, by simp, by simp, by simp⟩
        · rintro ⟨i, hi, hei, hn⟩
          cases i with
          | zero => simp at hei; exact hei
          | succ i => simp [lookH_cons_inl] at hn
      · simp only [he, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨i, hi, hei, hn⟩
          exact ⟨i + 1, by simpa using hi, by simpa using hei, by
            simp [lookH_cons_inl, he, hn]⟩
        · rintro ⟨i, hi, hei, hn⟩
          cases i with
          | zero => simp at hei; exact absurd hei.1 he
          | succ i =>
            refine ⟨i, by simpa using hi, by simpa using hei, ?_⟩
            simpa [lookH_cons_inl, he] using hn
    · rw [lookH_cons_inr, ih]
      constructor
      · rintro ⟨i, hi, hei, hn⟩
        exact ⟨i + 1, by simpa using hi, by simpa using hei, by simp [lookH_cons_inr, hn]⟩
      · rintro ⟨i, hi, hei, hn⟩
        cases i with
        | zero => simp at hei
        | succ i =>
          exact ⟨i, by simpa using hi, by simpa using hei, by
            simpa [lookH_cons_inr] using hn⟩

/-- A permutation lookup is the first permutation entry with the input. -/
theorem lookF_eq_some_iff (ℓ : Log dw) (s v : KeccakState) :
    lookF ℓ s = some v ↔
      ∃ (i : ℕ) (hi : i < ℓ.length), ℓ[i] = .inr (s, v) ∧ lookF (ℓ.take i) s = none := by
  induction ℓ with
  | nil => simp
  | cons e ℓ ih =>
    rcases e with p | ⟨y, u⟩
    · rw [lookF_cons_inl, ih]
      constructor
      · rintro ⟨i, hi, hei, hn⟩
        exact ⟨i + 1, by simpa using hi, by simpa using hei, by simp [lookF_cons_inl, hn]⟩
      · rintro ⟨i, hi, hei, hn⟩
        cases i with
        | zero => simp at hei
        | succ i =>
          exact ⟨i, by simpa using hi, by simpa using hei, by
            simpa [lookF_cons_inl] using hn⟩
    · rw [lookF_cons_inr]
      by_cases he : y = s
      · subst he
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨0, by simp, by simp, by simp⟩
        · rintro ⟨i, hi, hei, hn⟩
          cases i with
          | zero => simp at hei; exact hei
          | succ i => simp [lookF_cons_inr] at hn
      · simp only [he, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨i, hi, hei, hn⟩
          exact ⟨i + 1, by simpa using hi, by simpa using hei, by
            simp [lookF_cons_inr, he, hn]⟩
        · rintro ⟨i, hi, hei, hn⟩
          cases i with
          | zero => simp at hei; exact absurd hei.1 he
          | succ i =>
            refine ⟨i, by simpa using hi, by simpa using hei, ?_⟩
            simpa [lookF_cons_inr, he] using hn

theorem lookH_append_of_some {ℓ : Log dw} {x : Bytes} {v : Digest dw} (h : lookH ℓ x = some v)
    (ℓ' : Log dw) : lookH (ℓ ++ ℓ') x = some v := by
  have h' : lookL ℓ x = some v := h
  show lookL (ℓ ++ ℓ') x = some v
  rw [lookL_append, h', Option.some_or]

theorem lookF_append_of_some {ℓ : Log dw} {s v : KeccakState} (h : lookF ℓ s = some v)
    (ℓ' : Log dw) : lookF (ℓ ++ ℓ') s = some v := by
  have h' : lookR ℓ s = some v := h
  show lookR (ℓ ++ ℓ') s = some v
  rw [lookR_append, h', Option.some_or]

/-- A hash lookup in a prefix is a lookup in the log. -/
theorem lookH_of_prefix {ℓ ℓ' : Log dw} (hp : ℓ <+: ℓ') {x : Bytes} {v : Digest dw}
    (h : lookH ℓ x = some v) : lookH ℓ' x = some v := by
  obtain ⟨r, rfl⟩ := hp
  exact lookH_append_of_some h r

/-- A permutation lookup in a prefix is a lookup in the log. -/
theorem lookF_of_prefix {ℓ ℓ' : Log dw} (hp : ℓ <+: ℓ') {s v : KeccakState}
    (h : lookF ℓ s = some v) : lookF ℓ' s = some v := by
  obtain ⟨r, rfl⟩ := hp
  exact lookF_append_of_some h r

/-- An entry is found by a hash lookup in every prefix that contains it, if no earlier entry has
its input. -/
theorem lookH_take_of_first {ℓ : Log dw} {i : ℕ} (hi : i < ℓ.length) {x : Bytes} {v : Digest dw}
    (hei : ℓ[i] = .inl (x, v)) (hn : lookH (ℓ.take i) x = none) {m : ℕ} (hm : i < m) :
    lookH (ℓ.take m) x = some v := by
  rw [lookH_eq_some_iff]
  exact ⟨i, by simp; omega, by simpa using hei, by rwa [List.take_take, min_eq_left hm.le]⟩

theorem lookF_append_inr_self {ℓ : Log dw} {s : KeccakState} (h : lookF ℓ s = none) (u : KeccakState) :
    lookF (ℓ ++ [.inr (s, u)]) s = some u := by
  rw [lookF, lookR_append, lookR_inr]; simp [h]

theorem lookF_append_inr_of_ne {ℓ : Log dw} {s s' : KeccakState} (h : s' ≠ s) (u : KeccakState) :
    lookF (ℓ ++ [.inr (s, u)]) s' = lookF ℓ s' := by
  rw [lookF, lookR_append, lookR_inr]; simp [Ne.symm h]

theorem lookF_append_inl (ℓ : Log dw) (p : Bytes × Digest dw) (s : KeccakState) :
    lookF (ℓ ++ [.inl p]) s = lookF ℓ s := by
  rw [lookF, lookR_append, lookR_inl]; simp

/-! ### The hash on messages -/

/-- **The hash a log gives on messages, at a kit**: the log's answer at the message followed by
the kit's suffix. -/
def _root_.LeanVM.Protocol.Compile.HashKit.hashAt (kit : HashKit dw) (ℓ : Log dw) :
    Bytes → Option (Digest dw) :=
  fun x ↦ lookH ℓ (x ++ kit.tag)

/-- leanVM's kit has no suffix: its hash on messages is the log's. -/
@[simp] theorem hashAt_keccak (ℓ : Log 4) : HashKit.keccak.hashAt ℓ = lookH ℓ :=
  funext fun x ↦ congrArg (lookH ℓ) (List.append_nil x)

/-- A message's answer is the first hash entry with the message and the suffix. -/
theorem hashAt_eq_some_iff (kit : HashKit dw) (ℓ : Log dw) (x : Bytes) (v : Digest dw) :
    kit.hashAt ℓ x = some v ↔
      ∃ (i : ℕ) (hi : i < ℓ.length), ℓ[i] = .inl (x ++ kit.tag, v) ∧
        kit.hashAt (ℓ.take i) x = none :=
  lookH_eq_some_iff ℓ (x ++ kit.tag) v

/-- A message's answer in a prefix is its answer in the log. -/
theorem hashAt_of_prefix {kit : HashKit dw} {ℓ ℓ' : Log dw} (hp : ℓ <+: ℓ') {x : Bytes}
    {v : Digest dw} (h : kit.hashAt ℓ x = some v) : kit.hashAt ℓ' x = some v :=
  lookH_of_prefix hp h

/-- An entry answers its message in every prefix that contains it, if no earlier entry does. -/
theorem hashAt_take_of_first {kit : HashKit dw} {ℓ : Log dw} {i : ℕ} (hi : i < ℓ.length)
    {x : Bytes} {v : Digest dw} (hei : ℓ[i] = .inl (x ++ kit.tag, v))
    (hn : kit.hashAt (ℓ.take i) x = none) {m : ℕ} (hm : i < m) :
    kit.hashAt (ℓ.take m) x = some v :=
  lookH_take_of_first hi hei hn hm

theorem mem_hIns_of_getElem {ℓ : Log dw} {i : ℕ} (hi : i < ℓ.length) {x : Bytes} {u : Digest dw}
    (h : ℓ[i] = .inl (x, u)) : x ∈ hIns ℓ :=
  List.mem_map.mpr ⟨(x, u), mem_leftOf.mpr (h ▸ List.getElem_mem hi), rfl⟩

theorem mem_hOuts_of_getElem {ℓ : Log dw} {i : ℕ} (hi : i < ℓ.length) {x : Bytes} {u : Digest dw}
    (h : ℓ[i] = .inl (x, u)) : u ∈ hOuts ℓ :=
  List.mem_map.mpr ⟨(x, u), mem_leftOf.mpr (h ▸ List.getElem_mem hi), rfl⟩

theorem mem_fIns_of_getElem {ℓ : Log dw} {i : ℕ} (hi : i < ℓ.length) {s u : KeccakState}
    (h : ℓ[i] = .inr (s, u)) : s ∈ fIns ℓ :=
  List.mem_map.mpr ⟨(s, u), mem_rightOf.mpr (h ▸ List.getElem_mem hi), rfl⟩

theorem mem_fOuts_of_getElem {ℓ : Log dw} {i : ℕ} (hi : i < ℓ.length) {s u : KeccakState}
    (h : ℓ[i] = .inr (s, u)) : u ∈ fOuts ℓ :=
  List.mem_map.mpr ⟨(s, u), mem_rightOf.mpr (h ▸ List.getElem_mem hi), rfl⟩

/-! ### The seeding -/

/-- A seeding: hash steps, each input a function of the answers before it, then a permutation
step whose input is a function of all the hash answers. The seed is the permutation's answer. -/
structure Seed (dw : ℕ) where
  /-- The hash steps. -/
  hs : List (List (Digest dw) → Bytes)
  /-- The permutation step's input. -/
  fin : List (Digest dw) → KeccakState

/-- The hash steps from the answers `ds` so far. -/
def Seed.hsRun {m : Type → Type} [Monad m] (H : Bytes → m (Digest dw)) :
    List (List (Digest dw) → Bytes) → List (Digest dw) → m (List (Digest dw))
  | [], ds => pure ds
  | f :: fs, ds => do
    let d ← H (f ds)
    Seed.hsRun H fs (ds ++ [d])

/-- The seed, computed with a hash function and a permutation in any monad. -/
def Seed.run {m : Type → Type} [Monad m] (H : Bytes → m (Digest dw)) (F : KeccakState → m KeccakState)
    (σ : Seed dw) : m KeccakState := do
  let ds ← Seed.hsRun H σ.hs []
  F (σ.fin ds)

/-- The answers `ds` answer the hash steps of the seeding under the answers `H`. -/
def Answered (H : Bytes → Option (Digest dw)) (σ : Seed dw) (ds : List (Digest dw)) : Prop :=
  ds.length = σ.hs.length ∧
    ∀ (i : ℕ) (hi : i < ds.length), ∃ f, σ.hs[i]? = some f ∧ H (f (ds.take i)) = some ds[i]

theorem hsRun_option {H : Bytes → Option (Digest dw)} :
    ∀ (fs : List (List (Digest dw) → Bytes)) (ds₀ ds : List (Digest dw)),
      Seed.hsRun H fs ds₀ = some ds →
        ∃ ds', ds = ds₀ ++ ds' ∧ ds'.length = fs.length ∧
          ∀ (i : ℕ) (hi : i < ds'.length), ∃ f, fs[i]? = some f ∧
            H (f (ds.take (ds₀.length + i))) = some ds'[i]
  | [], ds₀, ds, h => by
    simp only [Seed.hsRun, pure, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, fun i hi ↦ by simp at hi⟩
  | f :: fs, ds₀, ds, h => by
    simp only [Seed.hsRun, bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨ds', rfl, hl, hall⟩ := hsRun_option fs (ds₀ ++ [d]) ds h
    refine ⟨d :: ds', by simp, by simp [hl], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      refine ⟨f, rfl, ?_⟩
      simpa [List.take_append_of_le_length] using hd
    | succ i =>
      obtain ⟨g, hg, hH⟩ := hall i (by simpa using hi)
      refine ⟨g, by simpa using hg, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hH

/-- A seeding run through answers in `Option` answers its hash steps. -/
theorem answered_of_hsRun {H : Bytes → Option (Digest dw)} {σ : Seed dw} {ds : List (Digest dw)}
    (h : Seed.hsRun H σ.hs [] = some ds) : Answered H σ ds := by
  obtain ⟨ds', rfl, hl, hall⟩ := hsRun_option σ.hs [] ds h
  refine ⟨by simpa using hl, fun i hi ↦ ?_⟩
  obtain ⟨f, hf, hH⟩ := hall i (by simpa using hi)
  exact ⟨f, hf, by simpa using hH⟩

/-- Answers that are injective: one answer, one input. -/
def AnswersInj (H : Bytes → Option (Digest dw)) : Prop :=
  ∀ x y v, H x = some v → H y = some v → x = y

/-- Answers that are injective off the inputs that satisfy `S`: one answer, one input, among the
other inputs. -/
def AnswersInjOff (S : Bytes → Prop) (H : Bytes → Option (Digest dw)) : Prop :=
  ∀ x y v, ¬ S x → ¬ S y → H x = some v → H y = some v → x = y

/-- **What the failure condition reads of the hash inputs**, at a hash kit: the byte offsets at
which an input holds earlier answers (`offsOf`), at most `2 + extra` of them, a Merkle node's
input holding its children at `0` and `8 dw`; and the *programmed* inputs (`prog`), whose answers
are fixed in advance and not drawn (`LeanVM.Protocol.Rom.loggedROProg`), so that the failure
condition does not read them. Both are read on the oracle's inputs, the kit's suffix included. No
Merkle node's or leaf's input is programmed. -/
structure HashRefs {dw : ℕ} (kit : HashKit dw) where
  /-- The byte offsets at which a hash input holds earlier answers. -/
  offsOf : Bytes → List ℕ
  /-- The offsets an input has beyond two. -/
  extra : ℕ
  /-- The inputs whose answers are programmed. -/
  prog : Bytes → Prop
  /-- An input has at most `2 + extra` offsets. -/
  offsOf_le : ∀ y, (offsOf y).length ≤ 2 + extra
  /-- A Merkle node's input holds its children at `0` and `8 dw`. -/
  node : ∀ a b : Digest dw, 0 ∈ offsOf (nodeBytes a b ++ kit.tag) ∧
    8 * dw ∈ offsOf (nodeBytes a b ++ kit.tag)
  /-- No Merkle node's input is programmed. -/
  nodeOff : ∀ a b : Digest dw, ¬ prog (nodeBytes a b ++ kit.tag)
  /-- No leaf's input is programmed. -/
  leafOff : ∀ leaf : List K, ¬ prog (leaf.flatMap K.toBytes ++ kit.tag)

/-- The messages whose input in the oracle is programmed. -/
def HashRefs.progM {kit : HashKit dw} (R : HashRefs kit) : Bytes → Prop :=
  fun x ↦ R.prog (x ++ kit.tag)

/-- **A family of seedings**, one per statement `x : X`: the seeding `seed x`, and the history
`root x` of the verifier program at which its seed puts the sponge. Every hash answer of a
seeding is referred to by a later hash step, at an offset among `offs`, or by the first four
lanes of the permutation input; the permutation inputs have zero capacity; and the permutation
input, computed through answers without collisions, names its statement. -/
structure Seeds (X : Type) where
  /-- The seeding of a statement. -/
  seed : X → Seed 4
  /-- The history at which the seed puts the program. -/
  root : X → List Ev
  /-- The byte offsets at which hash steps carry earlier answers. -/
  offs : List ℕ
  /-- Every hash answer is referred to later. -/
  refs : ∀ x (ds : List Digest256), ds.length = (seed x).hs.length → ∀ (i : ℕ) (hi : i < ds.length),
    laneDigest ((seed x).fin ds) = ds[i] ∨
      ∃ j f, i < j ∧ (seed x).hs[j]? = some f ∧ ∃ o ∈ offs, chunkAt 4 o (f (ds.take j)) =
        digestBytes ds[i]
  /-- The permutation inputs have zero capacity. -/
  cap0 : ∀ x ds, capOf ((seed x).fin ds) = 0
  /-- The permutation input names the statement, for answers without collisions. -/
  inj : ∀ H : Bytes → Option Digest256, AnswersInj H → ∀ x x' ds ds', Answered H (seed x) ds →
    Answered H (seed x') ds' → (seed x).fin ds = (seed x').fin ds' → x = x'

/-- What the failure condition reads of the hash inputs for a stock family of seedings: every
input holds earlier answers at `0`, `32` and the seeding offsets. -/
def Seeds.refsOf {X : Type} (σ : Seeds X) : HashRefs HashKit.keccak where
  offsOf _ := 0 :: 32 :: σ.offs
  extra := σ.offs.length
  prog _ := False
  offsOf_le _ := by simp only [List.length_cons]; omega
  node _ _ := ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  nodeOff _ _ := id
  leafOff _ := id

/-- A stock family of seedings programs no input. -/
instance {X : Type} (σ : Seeds X) : DecidablePred σ.refsOf.prog := fun _ ↦ instDecidableFalse

/-- A stock family of seedings is read by the failure condition as `Seeds.refsOf`. -/
instance {X : Type} : CoeOut (Seeds X) (HashRefs HashKit.keccak) := ⟨Seeds.refsOf⟩

/-- **A family of seedings with statement-given roots**, one per statement `x : X`, at a hash kit.
Beside the seeding `seed x`, the statement gives the roots `pre x` of commitments the proof does
not carry, each with its height, leaf width and row width, and the history at which the seed puts
the program is `root x` of the words extracted for those roots, one per root in order
(`SeedsGen.rootH`). What the failure condition reads of the hash inputs is the family's own
(`toHashRefs`): every hash answer of a seeding is referred to by a later hash step, at one of its
input's offsets, or by the first `dw` lanes of the permutation input (`refs`), and every
statement-given root by a hash step of the seeding, at one of its input's offsets (`preRefs`). No
hash step of a seeding is programmed (`seedOff`), and the permutation input names its statement
for answers without collisions off the programmed inputs (`inj`). A stock family is
`Seeds.gen`. -/
structure SeedsGen {dw : ℕ} (kit : HashKit dw) (X : Type) extends HashRefs kit where
  /-- The seeding of a statement. -/
  seed : X → Seed dw
  /-- The roots the statement gives, each with its height, leaf width and row width. -/
  pre : X → List (Digest dw × ℕ × ℕ × ℕ)
  /-- The history at which the seed puts the program, from the words of the statement's roots. -/
  root : X → List Word → List Ev
  /-- Every hash answer is referred to later. -/
  refs : ∀ x (ds : List (Digest dw)), ds.length = (seed x).hs.length →
    ∀ (i : ℕ) (hi : i < ds.length), laneDigest ((seed x).fin ds) = ds[i] ∨
      ∃ j f, i < j ∧ (seed x).hs[j]? = some f ∧ ∃ o ∈ offsOf (f (ds.take j) ++ kit.tag),
        chunkAt dw o (f (ds.take j) ++ kit.tag) = Merkle.digestBytes ds[i]
  /-- Every root the statement gives is held by a hash step of its seeding. -/
  preRefs : ∀ x (ds : List (Digest dw)), ds.length = (seed x).hs.length → ∀ r ∈ pre x,
    ∃ (j : ℕ) (f : List (Digest dw) → Bytes), (seed x).hs[j]? = some f ∧
      ∃ o ∈ offsOf (f (ds.take j) ++ kit.tag),
        chunkAt dw o (f (ds.take j) ++ kit.tag) = Merkle.digestBytes r.1
  /-- No hash step of a seeding is programmed. -/
  seedOff : ∀ x, ∀ f ∈ (seed x).hs, ∀ ds, ¬ prog (f ds ++ kit.tag)
  /-- The permutation inputs have zero capacity. -/
  cap0 : ∀ x ds, capOf ((seed x).fin ds) = 0
  /-- The permutation input names the statement, for answers without collisions off the programmed
  inputs. -/
  inj : ∀ H : Bytes → Option (Digest dw), AnswersInjOff toHashRefs.progM H → ∀ x x' ds ds',
    Answered H (seed x) ds → Answered H (seed x') ds' → (seed x).fin ds = (seed x').fin ds' →
      x = x'

/-- A family of seedings is read by the failure condition as its `HashRefs`. -/
instance {kit : HashKit dw} {X : Type} : CoeOut (SeedsGen kit X) (HashRefs kit) :=
  ⟨SeedsGen.toHashRefs⟩

/-- **A stock family of seedings as a family with statement-given roots**: no such root, and the
root history of the family. -/
def Seeds.gen {X : Type} (σ : Seeds X) : SeedsGen HashKit.keccak X where
  toHashRefs := σ.refsOf
  seed := σ.seed
  pre _ := []
  root x _ := σ.root x
  refs x ds hds i hi := (σ.refs x ds hds i hi).imp id fun ⟨j, f, hij, hf, o, ho, hc⟩ ↦
    ⟨j, f, hij, hf, o, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho),
      (congrArg (chunkAt 4 o) (List.append_nil _)).trans hc⟩
  preRefs _ _ _ _ hr := absurd hr List.not_mem_nil
  seedOff _ _ _ _ := id
  cap0 := σ.cap0
  inj H hH := σ.inj H fun x y v hx hy ↦ hH x y v id id hx hy

@[simp] theorem Seeds.gen_toHashRefs {X : Type} (σ : Seeds X) : σ.gen.toHashRefs = σ.refsOf := rfl

/-- A stock family of seedings programs no input. -/
instance {X : Type} (σ : Seeds X) : DecidablePred σ.gen.prog := fun _ ↦ instDecidableFalse

/-! ### Failure -/

/-- The root two adjacent waiting scalars of tag `1`, in slots `i` and `i + 1` of a permutation
input, encode. -/
def pairRoot (kit : HashKit dw) (t : KeccakState) (i : ℕ) : Option (Digest dw) :=
  if slotTag t i = 1 ∧ slotTag t (i + 1) = 1 then some (kit.ofScalars (slotE t i, slotE t (i + 1)))
  else none

/-- The input that produced the state a permutation input continues: the first permutation
entry of the log whose output has the input's capacity. -/
def predIn (ℓ : Log dw) (t : KeccakState) : Option KeccakState :=
  ((rightOf ℓ).find? fun e ↦ decide (capOf e.2 = capOf t)).map Prod.fst

/-- The root straddling a forced permutation: the last waiting scalar of the input before, and
the first of this one, both of tag `1`. -/
def straddleRoot (kit : HashKit dw) (ℓ : Log dw) (t : KeccakState) : Option (Digest dw) :=
  (predIn ℓ t).bind fun t' ↦
    if slotTag t' 3 = 1 ∧ slotTag t 0 = 1 then some (kit.ofScalars (slotE t' 3, slotE t 0))
    else none

/-- The permutation input `t` absorbs the root `r` in the log `ℓ`. -/
def RootOf (kit : HashKit dw) (ℓ : Log dw) (t : KeccakState) (r : Digest dw) : Prop :=
  (∃ i < 3, pairRoot kit t i = some r) ∨ straddleRoot kit ℓ t = some r

/-- The values the permutation input `t` refers to in the log `ℓ`: at the zero capacity, a seed's
input, the IV in its first `dw` lanes; at any other, a state's continuation, the roots it
absorbs. -/
def RefOf (kit : HashKit dw) (ℓ : Log dw) (t : KeccakState) (u : Digest dw) : Prop :=
  if capOf t = 0 then laneDigest t = u else RootOf kit ℓ t u

/-- A fresh hash answer `u` at `x` appended to `ℓ` fails. -/
def BadH {kit : HashKit dw} (R : HashRefs kit) (ℓ : Log dw) (x : Bytes) (u : Digest dw) : Prop :=
  u ∈ hOuts ℓ ∨
    (∃ y ∈ x :: hIns ℓ, ∃ o ∈ R.offsOf y, chunkAt dw o y = Merkle.digestBytes u) ∨
    ∃ t ∈ fIns ℓ, RefOf kit ℓ t u

/-- A fresh permutation answer `u` at `s` appended to `ℓ` fails. -/
def BadF (ℓ : Log dw) (s u : KeccakState) : Prop :=
  (∃ v ∈ fOuts ℓ, capOf v = capOf u) ∨ (∃ y ∈ s :: fIns ℓ, capOf y = capOf u) ∨ capOf u = 0

/-- A fresh entry appended to `ℓ` fails: a hash entry whose input is not programmed, by its
answer; a permutation entry, by its answer. A programmed entry does not fail. -/
def BadEntry {kit : HashKit dw} (R : HashRefs kit) (ℓ : Log dw) : Entry dw → Prop
  | .inl (x, u) => ¬ R.prog x ∧ BadH R ℓ x u
  | .inr (s, u) => BadF ℓ s u

/-- Some entry of the log failed with respect to the entries before it. -/
def Fail {kit : HashKit dw} (R : HashRefs kit) (ℓ : Log dw) : Prop :=
  ∃ (i : ℕ) (hi : i < ℓ.length), BadEntry R (ℓ.take i) ℓ[i]

variable {kit : HashKit dw}

theorem not_fail_nil (R : HashRefs kit) : ¬ Fail R [] := fun ⟨_, hi, _⟩ ↦ by simp at hi

/-- The log with one more entry fails exactly if the log fails or the entry does. -/
theorem fail_append (R : HashRefs kit) (ℓ : Log dw) (e : Entry dw) :
    Fail R (ℓ ++ [e]) ↔ Fail R ℓ ∨ BadEntry R ℓ e := by
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · left
      refine ⟨i, hi', ?_⟩
      rwa [List.getElem_append_left hi', List.take_append_of_le_length hi'.le] at h
    · right
      simpa using h
  · rintro (⟨i, hi, h⟩ | h)
    · refine ⟨i, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
    · exact ⟨ℓ.length, by simp, by simpa using h⟩

/-- A prefix of a log without failure has no failure. -/
theorem not_fail_take {R : HashRefs kit} {ℓ : Log dw} (h : ¬ Fail R ℓ) (n : ℕ) :
    ¬ Fail R (ℓ.take n) := by
  rintro ⟨i, hi, hb⟩
  simp only [List.length_take] at hi
  refine h ⟨i, by omega, ?_⟩
  rwa [List.take_take, min_eq_left (by omega), List.getElem_take] at hb

/-! ### The count of failing answers -/

section Count

/-- Sums over a finite type commute with sums over a list. -/
theorem sum_list_sum_comm {β γ : Type} [Fintype γ] (L : List β) (f : β → γ → ℝ≥0∞) :
    ∑ u, (L.map fun x ↦ f x u).sum = (L.map fun x ↦ ∑ u, f x u).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- A list sum of terms bounded by `c`. -/
theorem list_sum_le {β : Type} (L : List β) (f : β → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ x ∈ L, f x ≤ c) :
    (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm (L.length * c : ℝ≥0∞)]
    exact add_le_add (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

/-- An indicator of an existential over a list is at most the list sum of the indicators. -/
theorem ind_exists_le {β : Type} (L : List β) (q : β → Prop) :
    ind (∃ x ∈ L, q x) ≤ (L.map fun x ↦ ind (q x)).sum := by
  by_cases h : ∃ x ∈ L, q x
  · obtain ⟨x, hx, hq⟩ := h
    rw [ind_of ⟨x, hx, hq⟩]
    calc (1 : ℝ≥0∞) = ind (q x) := (ind_of hq).symm
      _ ≤ _ := List.single_le_sum (fun _ _ ↦ bot_le) _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · rw [ind_of_not h]; exact bot_le

/-- The roots an input absorbs: at most four. -/
theorem sum_rootOf_le (kit : HashKit dw) (ℓ : Log dw) (t : KeccakState) : ∑ u, ind (RootOf kit ℓ t u) ≤ 4 := by
  have hpair : ∀ i, ∑ u, ind (pairRoot kit t i = some u) ≤ 1 := fun i ↦
    sum_ind_le_one fun u u' hu hu' ↦ Option.some.inj (hu.symm.trans hu')
  have hstr : ∑ u, ind (straddleRoot kit ℓ t = some u) ≤ 1 :=
    sum_ind_le_one fun u u' hu hu' ↦ Option.some.inj (hu.symm.trans hu')
  have hpt : ∀ u, ind (RootOf kit ℓ t u) ≤
      ([0, 1, 2].map fun i ↦ ind (pairRoot kit t i = some u)).sum + ind (straddleRoot kit ℓ t = some u) := by
    intro u
    refine (ind_or_le _ _).trans (add_le_add ?_ le_rfl)
    refine (ind_mono fun ⟨i, hi, h⟩ ↦ ⟨i, ?_, h⟩).trans (ind_exists_le [0, 1, 2] _)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  calc ∑ u, ind (RootOf kit ℓ t u)
      ≤ ∑ u, (([0, 1, 2].map fun i ↦ ind (pairRoot kit t i = some u)).sum +
          ind (straddleRoot kit ℓ t = some u)) := Finset.sum_le_sum fun u _ ↦ hpt u
    _ = ([0, 1, 2].map fun i ↦ ∑ u, ind (pairRoot kit t i = some u)).sum +
          ∑ u, ind (straddleRoot kit ℓ t = some u) := by
        rw [Finset.sum_add_distrib, sum_list_sum_comm]
    _ ≤ ([0, 1, 2] : List ℕ).length * 1 + 1 :=
        add_le_add (list_sum_le _ _ _ fun i _ ↦ hpair i) hstr
    _ = 4 := by norm_num

/-- The values an input refers to: one IV at the zero capacity, else at most four roots. -/
theorem sum_refOf_le (kit : HashKit dw) (ℓ : Log dw) (t : KeccakState) : ∑ u, ind (RefOf kit ℓ t u) ≤ 4 := by
  by_cases h0 : capOf t = 0
  · simp only [RefOf, h0, ↓reduceIte]
    exact (sum_ind_le_one fun u u' hu hu' ↦ hu.symm.trans hu').trans (by norm_num)
  · simp only [RefOf, h0, ↓reduceIte]
    exact sum_rootOf_le kit ℓ t

/-- **The count of failing hash answers**: at most `(4 + extra) · (|ℓ| + 1)` digests fail at a
fresh input. -/
theorem sum_badH_le (R : HashRefs kit) (ℓ : Log dw) (x : Bytes) :
    ∑ u, ind (BadH R ℓ x u) ≤ ((4 + R.extra) * (ℓ.length + 1) : ℕ) := by
  set L := x :: hIns ℓ
  have hpt : ∀ u, ind (BadH R ℓ x u) ≤
      ((hOuts ℓ).map fun v ↦ ind (v = u)).sum +
        (L.map fun y ↦ ((R.offsOf y).map fun o ↦ ind (chunkAt dw o y = Merkle.digestBytes u)).sum).sum +
        ((fIns ℓ).map fun t ↦ ind (RefOf kit ℓ t u)).sum := by
    intro u
    refine (ind_or_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (add_assoc _ _ _).symm
    · exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le _ _)
    refine (ind_or_le _ _).trans (add_le_add ?_ ?_)
    · refine (ind_exists_le _ _).trans (List.sum_le_sum fun y _ ↦ ind_exists_le _ _)
    · exact ind_exists_le _ _
  have h1 : ∀ v ∈ hOuts ℓ, ∑ u, ind (v = u) ≤ 1 := fun v _ ↦
    sum_ind_le_one fun u u' hu hu' ↦ hu.symm.trans hu'
  have h2 : ∀ y ∈ L, ∑ u : Digest dw, ((R.offsOf y).map fun o ↦ ind (chunkAt dw o y = Merkle.digestBytes u)).sum ≤
      ((2 + R.extra : ℕ) : ℝ≥0∞) := by
    intro y _
    rw [sum_list_sum_comm]
    have := list_sum_le (R.offsOf y) (fun o ↦ ∑ u : Digest dw, ind (chunkAt dw o y = Merkle.digestBytes u)) 1 fun o _ ↦
      sum_ind_le_one fun u u' hu hu' ↦ Merkle.digestBytes_injective (hu.symm.trans hu')
    rw [mul_one] at this
    exact this.trans (by exact_mod_cast R.offsOf_le y)
  have h3 : ∀ t ∈ fIns ℓ, ∑ u, ind (RefOf kit ℓ t u) ≤ 4 := fun t _ ↦ sum_refOf_le kit ℓ t
  have hlen := length_leftOf_add_rightOf ℓ
  calc ∑ u, ind (BadH R ℓ x u)
      ≤ ∑ u, (((hOuts ℓ).map fun v ↦ ind (v = u)).sum +
          (L.map fun y ↦ ((R.offsOf y).map fun o ↦ ind (chunkAt dw o y = Merkle.digestBytes u)).sum).sum +
          ((fIns ℓ).map fun t ↦ ind (RefOf kit ℓ t u)).sum) :=
        Finset.sum_le_sum fun u _ ↦ hpt u
    _ = ((hOuts ℓ).map fun v ↦ ∑ u, ind (v = u)).sum +
          (L.map fun y ↦
            ∑ u, ((R.offsOf y).map fun o ↦ ind (chunkAt dw o y = Merkle.digestBytes u)).sum).sum +
          ((fIns ℓ).map fun t ↦ ∑ u, ind (RefOf kit ℓ t u)).sum := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_list_sum_comm, sum_list_sum_comm,
          sum_list_sum_comm]
    _ ≤ (hOuts ℓ).length * 1 + L.length * ((2 + R.extra : ℕ) : ℝ≥0∞) + (fIns ℓ).length * 4 :=
        add_le_add (add_le_add (list_sum_le _ _ _ h1) (list_sum_le _ _ _ h2))
          (list_sum_le _ _ _ h3)
    _ ≤ _ := by
        simp only [hOuts, fIns, L, hIns, List.length_map, List.length_cons, mul_one]
        have : ((leftOf ℓ).length : ℝ≥0∞) + (rightOf ℓ).length = ℓ.length := by
          exact_mod_cast hlen
        push_cast
        rw [← this]
        set a : ℝ≥0∞ := ((leftOf ℓ).length : ℝ≥0∞)
        set b : ℝ≥0∞ := ((rightOf ℓ).length : ℝ≥0∞)
        set o : ℝ≥0∞ := (R.extra : ℝ≥0∞)
        have e1 : a + (a + 1) * (2 + o) + b * 4 = a * (3 + o) + b * 4 + (2 + o) := by ring
        have e2 : (4 + o) * (a + b + 1) = a * (3 + o) + a + (b * 4 + b * o) + (4 + o) := by
          ring
        rw [e1, e2]
        have h24 : (2 : ℝ≥0∞) + o ≤ 4 + o := by gcongr; norm_num
        calc a * (3 + o) + b * 4 + (2 + o) ≤ a * (3 + o) + b * 4 + (4 + o) := by gcongr
          _ ≤ a * (3 + o) + a + (b * 4 + b * o) + (4 + o) := by
            gcongr
            · exact le_self_add
            · exact le_self_add

/-- **The count of failing permutation answers**: the answer's capacity avoids at most
`2|ℓ| + 2` values, each with probability at most `2^-(64 dw)`. -/
theorem sum_badF_div_le (kit : HashKit dw) (ℓ : Log dw) (s : KeccakState) :
    (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState ≤ ((2 * ℓ.length + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (64 * dw) := by
  set C : List (Fin 9 → UInt64) := (fOuts ℓ).map capOf ++ (s :: fIns ℓ).map capOf ++ [0]
  have hpt : ∀ u, ind (BadF ℓ s u) ≤ (C.map fun c ↦ ind (capOf u = c)).sum := by
    intro u
    refine le_trans (ind_mono fun h ↦ ?_) (ind_exists_le C _)
    rcases h with ⟨v, hv, h⟩ | ⟨y, hy, h⟩ | h
    · exact ⟨capOf v, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hv)),
        h.symm⟩
    · exact ⟨capOf y, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hy)),
        h.symm⟩
    · exact ⟨0, List.mem_append_right _ (List.mem_singleton_self 0), h⟩
  have hC : C.length ≤ 2 * ℓ.length + 2 := by
    have := length_leftOf_add_rightOf ℓ
    simp [C, fOuts, fIns]
    omega
  calc (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState
      ≤ (∑ u, (C.map fun c ↦ ind (capOf u = c)).sum) / Fintype.card KeccakState := by
        gcongr with u; exact hpt u
    _ = (C.map fun c ↦ (∑ u, ind (capOf u = c)) / Fintype.card KeccakState).sum := by
        rw [sum_list_sum_comm, div_eq_mul_inv, ← List.sum_map_mul_right]
        simp only [div_eq_mul_inv]
    _ ≤ C.length * 2⁻¹ ^ (64 * dw) := list_sum_le _ _ _ fun c _ ↦
        sum_capOf_div_le_pow c (by have := kit.width_le; omega)
    _ ≤ _ := by gcongr

/-- The failure term of one fresh answer at a log of `k` entries: `(4 + extra)(k + 1) / 2^(64 dw)`
bounds the probability that it collides with or predicts one of the values the log refers to. -/
noncomputable def failStep (R : HashRefs kit) (k : ℕ) : ℝ≥0∞ :=
  ((4 + R.extra) * (k + 1) : ℕ) / 2 ^ (64 * dw)

/-- The failure term of `N` fresh answers, `failStep R k` summed over `k < N`:
`(4 + extra) N (N + 1) / 2^(64 dw + 1)` bounds the probability that some answer collides with or
predicts one of the values the log before it refers to. -/
noncomputable def failBound (R : HashRefs kit) (N : ℕ) : ℝ≥0∞ :=
  ((4 + R.extra) * (N * (N + 1)) : ℕ) / 2 ^ (64 * dw + 1)

/-- The failure terms of the first `N` answers sum to `failBound R N`. -/
theorem sum_failStep (R : HashRefs kit) (N : ℕ) :
    ∑ k ∈ Finset.range N, failStep R k = failBound R N := by
  have hsum : ∀ n, 2 * ∑ k ∈ Finset.range n, (4 + R.extra) * (k + 1) =
      (4 + R.extra) * (n * (n + 1)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [failBound, ← hsum, Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm _ (2 : ℝ≥0∞),
    ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top, Nat.cast_sum]
  simp only [failStep, div_eq_mul_inv, Finset.sum_mul]

/-- The sum of the step increments of the first `N` answers. -/
theorem sum_step (R : HashRefs kit) (εmax : ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ Finset.range N, (εmax + failStep R k) = N * εmax + failBound R N := by
  rw [Finset.sum_add_distrib, sum_failStep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Count

/-! ### Order facts without failure -/

section Order

variable {R : HashRefs kit} {ℓ : Log dw}

/-- Without failure, the output of a hash entry that is not programmed differs from the outputs
before it. -/
theorem hOut_ne (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length) (hij : i < j)
    {x y : Bytes} {u v : Digest dw} (hei : ℓ[i] = .inl (x, u)) (hej : ℓ[j] = .inl (y, v))
    (hy : ¬ R.prog y := by exact not_false) : u ≠ v := by
  rintro rfl
  have hb := h
  refine hb ⟨j, hj, ?_⟩
  rw [hej]
  exact ⟨hy, Or.inl (mem_hOuts_of_getElem (ℓ := ℓ.take j) (i := i) (by simp; omega)
    (by simpa using hei))⟩

/-- Without failure, two hash entries with one output, neither programmed, are one entry. -/
theorem index_eq_of_hOut (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length)
    {x y : Bytes} {u : Digest dw} (hei : ℓ[i] = .inl (x, u)) (hej : ℓ[j] = .inl (y, u))
    (hx : ¬ R.prog x := by exact not_false) (hy : ¬ R.prog y := by exact not_false) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd rfl (hOut_ne h hi hj hij hei hej hy)
  · rfl
  · exact absurd rfl (hOut_ne h hj hi hij hej hei hx)

/-- Without failure, the capacities of permutation outputs are distinct. -/
theorem fCap_ne (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length) (hij : i < j)
    {s t u v : KeccakState} (hei : ℓ[i] = .inr (s, u)) (hej : ℓ[j] = .inr (t, v)) :
    capOf u ≠ capOf v := by
  intro hc
  refine h ⟨j, hj, ?_⟩
  rw [hej]
  exact Or.inl ⟨u, mem_fOuts_of_getElem (ℓ := ℓ.take j) (i := i) (by simp; omega)
    (by simpa using hei), hc⟩

/-- Without failure, no permutation output has the zero capacity. -/
theorem fCap_ne_zero (h : ¬ Fail R ℓ) {i : ℕ} (hi : i < ℓ.length) {s u : KeccakState}
    (hei : ℓ[i] = .inr (s, u)) : capOf u ≠ 0 := by
  intro hc
  refine h ⟨i, hi, ?_⟩
  rw [hei]
  exact Or.inr (Or.inr hc)

/-- Without failure, a permutation entry whose output's capacity a permutation input carries
comes before it. -/
theorem lt_of_cap (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length)
    {s t u v : KeccakState} (hei : ℓ[i] = .inr (s, u)) (hej : ℓ[j] = .inr (t, v))
    (hc : capOf t = capOf u) : i < j := by
  by_contra hji
  refine h ⟨i, hi, ?_⟩
  rw [hei]
  refine Or.inr (Or.inl ⟨t, ?_, hc⟩)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hji) with hlt | rfl
  · exact List.mem_cons_of_mem _ (mem_fIns_of_getElem (ℓ := ℓ.take i) (i := j) (by simp; omega)
      (by simpa using hej))
  · rw [hei] at hej
    cases hej
    exact List.mem_cons_self

/-- Without failure, a hash entry, not programmed, whose output is a chunk of a hash input, at
one of the input's offsets, comes before it. -/
theorem lt_of_chunk (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length)
    {x y : Bytes} {u v : Digest dw} (hei : ℓ[i] = .inl (x, u)) (hej : ℓ[j] = .inl (y, v)) {o : ℕ}
    (ho : o ∈ R.offsOf y) (hc : chunkAt dw o y = Merkle.digestBytes u)
    (hx : ¬ R.prog x := by exact not_false) : i < j := by
  by_contra hji
  refine h ⟨i, hi, ?_⟩
  rw [hei]
  refine ⟨hx, Or.inr (Or.inl ⟨y, ?_, o, ho, hc⟩)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hji) with hlt | rfl
  · exact List.mem_cons_of_mem _ (mem_hIns_of_getElem (ℓ := ℓ.take i) (i := j) (by simp; omega)
      (by simpa using hej))
  · rw [hei] at hej
    cases hej
    exact List.mem_cons_self

/-- Without failure, a hash entry, not programmed, whose output is the IV a permutation input
carries comes before it. -/
theorem lt_of_laneDigest (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length)
    {x : Bytes} {u : Digest dw} {t v : KeccakState} (hei : ℓ[i] = .inl (x, u))
    (hej : ℓ[j] = .inr (t, v)) (h0 : capOf t = 0) (hc : laneDigest t = u)
    (hx : ¬ R.prog x := by exact not_false) : i < j := by
  by_contra hji
  have hne : j ≠ i := fun e ↦ by subst e; rw [hei] at hej; cases hej
  refine h ⟨i, hi, ?_⟩
  rw [hei]
  exact ⟨hx, Or.inr (Or.inr ⟨t, mem_fIns_of_getElem (ℓ := ℓ.take i) (i := j) (by simp; omega)
    (by simpa using hej), by simpa [RefOf, h0] using hc⟩)⟩

/-- The predecessor found in a prefix is found in every longer prefix. -/
theorem predIn_take_mono {ℓ : Log dw} {j i : ℕ} (hji : j ≤ i) {t t' : KeccakState}
    (h : predIn (ℓ.take j) t = some t') : predIn (ℓ.take i) t = some t' := by
  obtain ⟨n, rfl⟩ : ∃ n, i = j + n := ⟨i - j, by omega⟩
  have hsplit : ℓ.take (j + n) = ℓ.take j ++ (ℓ.drop j).take n := by
    rw [List.take_add]
  unfold predIn at h ⊢
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  refine Option.map_eq_some_iff.mpr ⟨e, ?_, rfl⟩
  rw [hsplit, rightOf_append, List.find?_append, he]
  rfl

/-- Roots absorbed in a prefix are absorbed in every longer prefix. -/
theorem rootOf_take_mono {ℓ : Log dw} {j i : ℕ} (hji : j ≤ i) {t : KeccakState} {r : Digest dw}
    (h : RootOf kit (ℓ.take j) t r) : RootOf kit (ℓ.take i) t r := by
  rcases h with h | h
  · exact Or.inl h
  · right
    unfold straddleRoot at h ⊢
    rcases hp : predIn (ℓ.take j) t with _ | t'
    · rw [hp] at h; simp at h
    · rw [hp] at h; rw [predIn_take_mono hji hp]; exact h

/-- Without failure, a hash entry, not programmed, whose output is a root a permutation input
absorbs comes before it. -/
theorem lt_of_rootOf (h : ¬ Fail R ℓ) {i j : ℕ} (hi : i < ℓ.length) (hj : j < ℓ.length)
    {x : Bytes} {u : Digest dw} {t v : KeccakState} (hei : ℓ[i] = .inl (x, u))
    (hej : ℓ[j] = .inr (t, v)) (h0 : capOf t ≠ 0) (hr : RootOf kit (ℓ.take j) t u)
    (hx : ¬ R.prog x := by exact not_false) : i < j := by
  by_contra hji
  have hne : j ≠ i := fun e ↦ by subst e; rw [hei] at hej; cases hej
  refine h ⟨i, hi, ?_⟩
  rw [hei]
  exact ⟨hx, Or.inr (Or.inr ⟨t, mem_fIns_of_getElem (ℓ := ℓ.take i) (i := j) (by simp; omega)
    (by simpa using hej), by simpa [RefOf, h0] using rootOf_take_mono (by omega) hr⟩)⟩

end Order

end

/-!
## Word extraction from the random oracle

The compiled verifier authenticates rows by a pruned opening, each row of which climbs a Merkle
path to the root (`LeanVM.Protocol.Compile.openWithHash_some`, `Merkle.openOne`). The
random-oracle theorem replaces each commitment of the interactive reading by the word the oracle's
answers determine under the root (`extract`): at position `p`, an opening that climbs to the root
at `p` through answered queries, if there is one, gives the row; otherwise the row is zero.
Extracted words are well shaped (`wellShaped_extract`).

The hash is a partial function `H : Bytes → Option (Digest dw)` on messages (the answers recorded
so far); the climb runs in `Option`, a missing answer failing it.

* **Openings read the extracted rows** (`extract_eq_of_openOne`). If `H` is injective on its
  answers off the programmed inputs (no collision; no node's or leaf's input is programmed), an
  accepted opening at position `q` has the leaf the extraction
  chooses at `q mod 2^height`: two climbs to one root through injective answers pass through
  the same nodes (`climb_inj`), and leaves of one length with one hash are equal.
* **Extraction is stable** (`extract_take_eq_off`, `extract_take_eq`), the hash on messages a
  log gives at the kit (`HashKit.hashAt`). Without failure, if every
  hash entry answering the root, the programmed ones apart, comes before the `j`-th entry
  (`HEntriesBeforeOff`), the word extracted from the first
  `j` entries is the word extracted from the whole log: each node of an accepted climb is an
  aligned chunk of its parent's input, so its entry comes before the parent's (`climb_take`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

variable {dw : ℕ} {kit : HashKit dw}

/-! ### Climbs through partial answers -/

/-- One level of a climb: the parent's input at the position's low bit. -/
def nodeInput (node s : Digest dw) (q : ℕ) : Bytes :=
  if q % 2 = 0 then Merkle.digestBytes node ++ Merkle.digestBytes s else Merkle.digestBytes s ++ Merkle.digestBytes node

theorem climb_cons (H : Bytes → Option (Digest dw)) (node : Digest dw) (q : ℕ) (s : Digest dw)
    (ss : List (Digest dw)) :
    Merkle.climb (m := Option) H node q (s :: ss) =
      (H (nodeInput node s q)).bind fun p ↦ Merkle.climb (m := Option) H p (q / 2) ss := by
  simp only [Merkle.climb, nodeInput]
  split <;> rfl

theorem nodeInput_mod (node s : Digest dw) (q n : ℕ) (hn : n ≠ 0) :
    nodeInput node s (q % 2 ^ n) = nodeInput node s q := by
  simp only [nodeInput, Nat.mod_mod_of_dvd q (dvd_pow_self 2 hn)]

/-- A climb reads the position modulo two to the length of the path. -/
theorem climb_mod (H : Bytes → Option (Digest dw)) :
    ∀ (node : Digest dw) (q : ℕ) (path : List (Digest dw)),
      Merkle.climb (m := Option) H node q path = Merkle.climb (m := Option) H node (q % 2 ^ path.length) path
  | _, _, [] => rfl
  | node, q, s :: ss => by
    rw [climb_cons, climb_cons, List.length_cons, nodeInput_mod _ _ _ _ (Nat.succ_ne_zero _)]
    have hd : q % 2 ^ (ss.length + 1) / 2 % 2 ^ ss.length = q / 2 % 2 ^ ss.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    congr 1
    funext p
    rw [climb_mod H p (q / 2) ss, climb_mod H p (q % 2 ^ (ss.length + 1) / 2) ss, hd]

/-- The node input determines the node, given the sibling side. -/
theorem nodeInput_inj {n n' s s' : Digest dw} {q : ℕ}
    (h : nodeInput n s q = nodeInput n' s' q) : n = n' := by
  unfold nodeInput at h
  split at h
  · exact (pairInput_inj h).1
  · exact (pairInput_inj h).2

/-- No Merkle node's input is programmed. -/
theorem HashRefs.nodeInputOff (R : HashRefs kit) (node s : Digest dw) (q : ℕ) :
    ¬ R.prog (nodeInput node s q ++ kit.tag) := by
  unfold nodeInput
  split <;> exact R.nodeOff _ _

/-- Two climbs of one length to one root through answers injective off the programmed inputs
start at one node. -/
theorem climb_inj {R : HashRefs kit} {H : Bytes → Option (Digest dw)} (hH : AnswersInjOff R.progM H)
    {r : Digest dw} :
    ∀ (path path' : List (Digest dw)) (n n' : Digest dw) (q : ℕ), path.length = path'.length →
      Merkle.climb (m := Option) H n q path = some r → Merkle.climb (m := Option) H n' q path' = some r →
        n = n'
  | [], [], n, n', _, _, h, h' => by
    simp only [Merkle.climb] at h h'
    exact (Option.some.inj h).trans (Option.some.inj h').symm
  | s :: ss, s' :: ss', n, n', q, hl, h, h' => by
    rw [climb_cons, Option.bind_eq_some_iff] at h h'
    obtain ⟨p, hp, hc⟩ := h
    obtain ⟨p', hp', hc'⟩ := h'
    have := climb_inj hH ss ss' p p' (q / 2) (by simpa using hl) hc hc'
    subst this
    exact nodeInput_inj (hH _ _ _ (R.nodeInputOff _ _ _) (R.nodeInputOff _ _ _) hp hp')

/-- An accepted opening: the shapes match, the leaf is answered, and the climb reaches the
root. -/
theorem openOne_eq_some_true_iff (H : Bytes → Option (Digest dw)) (r : Digest dw) (ht w q : ℕ)
    (o : Merkle.Opening dw) :
    Merkle.openOne (m := Option) H r ht w q o = some true ↔
      o.leaf.length = w ∧ o.path.length = ht ∧ ∃ ld, H (o.leaf.flatMap K.toBytes) = some ld ∧
        Merkle.climb (m := Option) H ld q o.path = some r := by
  unfold Merkle.openOne
  by_cases hs : o.leaf.length = w ∧ o.path.length = ht
  · simp only [hs, and_self, ↓reduceIte, true_and]
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq,
      Vector.toList_inj]
    constructor
    · rintro ⟨ld, hld, top, htop, rfl⟩
      exact ⟨ld, hld, htop⟩
    · rintro ⟨ld, hld, htop⟩
      exact ⟨ld, hld, r, htop, rfl⟩
  · simp only [hs, ↓reduceIte, pure, Option.some.injEq, Bool.false_eq_true, false_iff]
    tauto

/-! ### Extraction -/

open Classical in
/-- The leaf of an opening with the property `A`, if any, and the zero row of width `w`
otherwise. -/
noncomputable def pickLeaf (A : Merkle.Opening dw → Prop) (w : ℕ) : List K :=
  if h : ∃ o, A o then (Classical.choose h).leaf else List.replicate w 0

/-- The word a root commits to under the answers `H`: at position `p`, the leaf of an accepted
opening at `p`, if any, and the zero row of the width otherwise. -/
noncomputable def extract (H : Bytes → Option (Digest dw)) (r : Digest dw) (ht w : ℕ) : Word := fun p ↦
  pickLeaf (fun o ↦ Merkle.openOne (m := Option) H r ht w p o = some true) w

/-- Extracted words are well shaped. -/
theorem wellShaped_extract (H : Bytes → Option (Digest dw)) (r : Digest dw) (ht w : ℕ) :
    WellShaped w (extract H r ht w) := by
  intro p
  unfold extract pickLeaf
  split
  · rename_i h
    exact ((openOne_eq_some_true_iff _ _ _ _ _ _).mp (Classical.choose_spec h)).1
  · simp

/-- Two accepted openings at one position through answers injective off the programmed inputs
have one leaf. -/
theorem leaf_eq_of_openOne {R : HashRefs kit} {H : Bytes → Option (Digest dw)}
    (hH : AnswersInjOff R.progM H) {r : Digest dw}
    {ht w q : ℕ} {o o' : Merkle.Opening dw} (h : Merkle.openOne (m := Option) H r ht w q o = some true)
    (h' : Merkle.openOne (m := Option) H r ht w q o' = some true) : o.leaf = o'.leaf := by
  rw [openOne_eq_some_true_iff] at h h'
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  obtain ⟨hw', hl', ld', hld', hc'⟩ := h'
  have := climb_inj hH _ _ ld ld' q (hl.trans hl'.symm) hc hc'
  subst this
  exact flatMap_kBytes_inj (hw.trans hw'.symm) (hH _ _ _ (R.leafOff _) (R.leafOff _) hld hld')

/-- An accepted opening at `q` is accepted at `q mod 2^height`. -/
theorem openOne_mod {H : Bytes → Option (Digest dw)} {r : Digest dw} {ht w q : ℕ} {o : Merkle.Opening dw}
    (h : Merkle.openOne (m := Option) H r ht w q o = some true) :
    Merkle.openOne (m := Option) H r ht w (q % 2 ^ ht) o = some true := by
  rw [openOne_eq_some_true_iff] at h ⊢
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  refine ⟨hw, hl, ld, hld, ?_⟩
  rw [climb_mod, hl, Nat.mod_mod, ← hl, ← climb_mod]
  exact hc

/-- **An accepted opening reads the extracted row.** -/
theorem extract_eq_of_openOne {R : HashRefs kit} {H : Bytes → Option (Digest dw)}
    (hH : AnswersInjOff R.progM H) {r : Digest dw}
    {ht w q : ℕ} {o : Merkle.Opening dw} (h : Merkle.openOne (m := Option) H r ht w q o = some true) :
    extract H r ht w (q % 2 ^ ht) = o.leaf := by
  have hm := openOne_mod h
  unfold extract pickLeaf
  split
  · rename_i hex
    exact leaf_eq_of_openOne hH (Classical.choose_spec hex) hm
  · rename_i hex
    exact absurd ⟨o, hm⟩ hex

/-! ### Stability of extraction -/

/-- More answers keep every climb. -/
theorem climb_mono {H H' : Bytes → Option (Digest dw)} (hH : ∀ x v, H x = some v → H' x = some v) :
    ∀ (n : Digest dw) (q : ℕ) (path : List (Digest dw)) (r : Digest dw),
      Merkle.climb (m := Option) H n q path = some r → Merkle.climb (m := Option) H' n q path = some r
  | _, _, [], _, h => h
  | n, q, s :: ss, r, h => by
    rw [climb_cons, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p, hp, hc⟩ := h
    exact ⟨p, hH _ _ hp, climb_mono hH p (q / 2) ss r hc⟩

/-- More answers keep every accepted opening. -/
theorem openOne_mono {H H' : Bytes → Option (Digest dw)} (hH : ∀ x v, H x = some v → H' x = some v)
    {r : Digest dw} {ht w q : ℕ} {o : Merkle.Opening dw} (h : Merkle.openOne (m := Option) H r ht w q o = some true) :
    Merkle.openOne (m := Option) H' r ht w q o = some true := by
  rw [openOne_eq_some_true_iff] at h ⊢
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  exact ⟨hw, hl, ld, hH _ _ hld, climb_mono hH _ _ _ _ hc⟩

/-- The answers a log without failure gives on messages are injective off the programmed
inputs. -/
theorem answersInjOff_hashAt {R : HashRefs kit} {ℓ : Log dw} (hf : ¬ Fail R ℓ) :
    AnswersInjOff R.progM (kit.hashAt ℓ) := by
  intro x y v hpx hpy hx hy
  obtain ⟨i, hi, hei, -⟩ := (hashAt_eq_some_iff kit ℓ x v).mp hx
  obtain ⟨j, hj, hej, -⟩ := (hashAt_eq_some_iff kit ℓ y v).mp hy
  have := index_eq_of_hOut hf hi hj hei hej hpx hpy
  subst this
  rw [hei] at hej
  exact List.append_cancel_right (Prod.mk.inj (Sum.inl.inj hej)).1

/-- The hash answers of a log without failure, for a stock family of seedings, are injective. -/
theorem answersInj_lookH {X : Type} {σ : Seeds X} {ℓ : Log 4} (hf : ¬ Fail σ.refsOf ℓ) :
    AnswersInj (lookH ℓ) := by
  have h := answersInjOff_hashAt hf
  rw [hashAt_keccak] at h
  exact fun x y v hx hy ↦ h x y v id id hx hy

/-- Every hash entry with output `r` comes before the `j`-th. -/
def HEntriesBefore (ℓ : Log dw) (r : Digest dw) (j : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < ℓ.length) (x : Bytes), ℓ[i] = .inl (x, r) → i < j

/-- Every hash entry with output `r` whose input does not satisfy `S` comes before the `j`-th. -/
def HEntriesBeforeOff (S : Bytes → Prop) (ℓ : Log dw) (r : Digest dw) (j : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < ℓ.length) (x : Bytes), ℓ[i] = .inl (x, r) → ¬ S x → i < j

/-- Without failure, a climb in the log whose root's entries, the programmed ones apart, all come
before the `j`-th is a climb in the first `j` entries, and so are the entries of its start. -/
theorem climb_take {R : HashRefs kit} {ℓ : Log dw} (hf : ¬ Fail R ℓ) {j : ℕ} {r : Digest dw}
    (hr : HEntriesBeforeOff R.prog ℓ r j) :
    ∀ (path : List (Digest dw)) (n : Digest dw) (q : ℕ),
      Merkle.climb (m := Option) (kit.hashAt ℓ) n q path = some r →
        Merkle.climb (m := Option) (kit.hashAt (ℓ.take j)) n q path = some r ∧
          HEntriesBeforeOff R.prog ℓ n j
  | [], n, q, h => by
    simp only [Merkle.climb, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hr⟩
  | s :: ss, n, q, h => by
    rw [climb_cons, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, hc⟩ := h
    obtain ⟨hc', hpj⟩ := climb_take hf hr ss p (q / 2) hc
    obtain ⟨k, hk, hek, hn⟩ := (hashAt_eq_some_iff kit ℓ _ p).mp hp
    have hkj : k < j := hpj k hk _ hek (R.nodeInputOff _ _ _)
    refine ⟨?_, fun i hi x hin hx ↦ ?_⟩
    · rw [climb_cons, hashAt_take_of_first hk hek hn hkj]
      exact hc'
    · unfold nodeInput at hek
      split at hek
      · exact lt_trans (lt_of_chunk hf hi hk hin hek (o := 0) (R.node _ _).1
          (chunkAt_zero_node _ _ _) hx) hkj
      · exact lt_trans (lt_of_chunk hf hi hk hin hek (o := 8 * dw) (R.node _ _).2
          (chunkAt_width_node _ _ _) hx) hkj

/-- Without failure, an accepted opening in the log is accepted in the first `j` entries, if
every entry answering the root, the programmed ones apart, comes before the `j`-th. -/
theorem openOne_take {R : HashRefs kit} {ℓ : Log dw} (hf : ¬ Fail R ℓ) {j : ℕ} {r : Digest dw}
    (hr : HEntriesBeforeOff R.prog ℓ r j) {ht w q : ℕ} {o : Merkle.Opening dw}
    (h : Merkle.openOne (m := Option) (kit.hashAt ℓ) r ht w q o = some true) :
    Merkle.openOne (m := Option) (kit.hashAt (ℓ.take j)) r ht w q o = some true := by
  rw [openOne_eq_some_true_iff] at h ⊢
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  obtain ⟨hc', hldj⟩ := climb_take hf hr o.path ld q hc
  obtain ⟨k, hk, hek, hn⟩ := (hashAt_eq_some_iff kit ℓ _ ld).mp hld
  exact ⟨hw, hl, ld, hashAt_take_of_first hk hek hn (hldj k hk _ hek (R.leafOff _)), hc'⟩

/-- **Extraction is stable.** Without failure, if every entry answering the root, the programmed
ones apart, comes before the `j`-th, the word extracted from the first `j` entries is the word
extracted from the log. -/
theorem extract_take_eq_off {R : HashRefs kit} {ℓ : Log dw} (hf : ¬ Fail R ℓ) {j : ℕ}
    {r : Digest dw} (hr : HEntriesBeforeOff R.prog ℓ r j) (ht w : ℕ) :
    extract (kit.hashAt (ℓ.take j)) r ht w = extract (kit.hashAt ℓ) r ht w := by
  have hpre : ∀ x v, kit.hashAt (ℓ.take j) x = some v → kit.hashAt ℓ x = some v := fun x v h ↦
    hashAt_of_prefix (List.take_prefix j ℓ) h
  have heq : ∀ p,
      (fun o ↦ Merkle.openOne (m := Option) (kit.hashAt (ℓ.take j)) r ht w p o = some true) =
        (fun o ↦ Merkle.openOne (m := Option) (kit.hashAt ℓ) r ht w p o = some true) := fun p ↦
    funext fun o ↦ propext ⟨openOne_mono hpre, openOne_take hf hr⟩
  funext p
  show pickLeaf _ w = pickLeaf _ w
  rw [heq p]

/-- **Extraction is stable**, every entry answering the root coming before the `j`-th. -/
theorem extract_take_eq {R : HashRefs kit} {ℓ : Log dw} (hf : ¬ Fail R ℓ) {j : ℕ} {r : Digest dw}
    (hr : HEntriesBefore ℓ r j) (ht w : ℕ) :
    extract (kit.hashAt (ℓ.take j)) r ht w = extract (kit.hashAt ℓ) r ht w :=
  extract_take_eq_off hf (fun i hi x h _ ↦ hr i hi x h) ht w

/-! ### The statement's roots -/

/-- The words extracted for roots under the answers `H`, one per root. -/
noncomputable def preWords (H : Bytes → Option (Digest dw)) (pre : List (Digest dw × ℕ × ℕ × ℕ)) :
    List Word :=
  pre.map fun r ↦ extract H r.1 r.2.1 r.2.2.1

/-- **The root history of a statement under the answers `H`**: the family's root, of the words
extracted for the statement's roots. -/
noncomputable def SeedsGen.rootH {X : Type} (σ : SeedsGen kit X) (x : X)
    (H : Bytes → Option (Digest dw)) : List Ev :=
  σ.root x (preWords H (σ.pre x))

/-- The root history of a stock family is the family's, whatever the answers. -/
@[simp] theorem Seeds.gen_rootH {X : Type} (σ : Seeds X) (x : X) (H : Bytes → Option Digest256) :
    σ.gen.rootH x H = σ.root x := rfl

end

end

end LeanVM.Protocol.Compile.Rom
