module

public import LeanVM.Privacy.Native.Labelled
public import Spec.Verifier.Transcript

/-!
# Structured native calls: padded hashes and duplex steps, each with its label

The native layer (`doc/zk/recursion/paper/10-native.md`, Section 10.1) needs to know, for every
query the honest prover makes, which computation it belongs to. An honest attempt touches the
native permutation in two ways only: Keccak-256 of a message (N.1.1 to N.1.5) and one step of the
transcript's duplex sponge (N.1.6, N.1.7). `SQ β` is the free monad over these two operations.
A duplex step names only its rate and whether it advances the sponge: the state it starts from is
threaded by the interpretation, so the format facts F1 to F3 hold by construction.

* `SQ.hash m k` hashes the message `m`, its padded blocks (`blocks`) absorbed from the zero
  state, each XORed into the first seventeen lanes (N.1.1), and continues with the digest.
* `SQ.duplex r adv k` permutes the input `duplexIn r y`: the rate `r` over the first sixteen
  lanes of the current state `y`, its last nine kept (N.1.6). The continuation receives the
  output `z`; the sponge moves to `z` when `adv z`, and stays at `y` otherwise, as a failed
  proof-of-work candidate leaves it (N.1.7).

**Labels and block strings (Definition N.4.1).** `SQ.toL a` interprets an `SQ` as a labelled
querier (`LQuerier Label`), each native call one forward query. Block `j` of the padded hash of
`m` carries `Label.blk m j`; a duplex step of attempt `a` carries `Label.main a c s`, with `c`
the number of failed candidates before it at its parent and `s` its block string, latest block
first: the duplex call's block is its input's first seventeen lanes XOR its parent's output's
(`duplexBlock`). `Label.str` gives a label's block string; `Chains.lean` proves that every query
asks the input of its label's string in the record. The programmed calls are the duplex steps at
main position at least four (`Label.programmed`, Definition N.3.1), and the key
`(attempt, position, candidate)` of a duplex label occurs at most once on every branch
(`SQ.keysOnce_toL`), the condition the independent tape experiment needs; attempts with distinct
indices in sequence keep it (`SQ.keysIn_toL`, `LQuerier.KeysOnce.bind`).

**Faithfulness.** Forgetting the labels gives the computation interpreted with the
specification's operations (`SQ.forget_toL`): `SQ.interp` hashes with the specification's
`keccak256With` (`forget_hashQ`) and permutes the duplex input, which is the specification's
`duplexInput` of a sponge (`duplexInput_eq`, `duplex_ask`); the sponge's first call is the duplex
step of the seed's rate from the zero state (`seedInput_eq`).
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-! ## Blocks, inputs and digests -/

/-- A block as the permutation absorbs it: seventeen lanes, XORed into the first seventeen lanes
of a state (N.1.1). -/
abbrev Block : Type := Fin 17 → UInt64

/-- The lane `i` of a block, `0` past its seventeen lanes. -/
def blockLane (b : Block) (i : Nat) : UInt64 := if h : i < 17 then b ⟨i, h⟩ else 0

/-- The state a block string starts from, and Keccak-256's initial state (N.1.1, `y_0 = 0`). -/
def zeroState : KeccakState := Vector.replicate 25 0

/-- **The input absorbing the block `b` into the state `y`**: the first seventeen lanes of `y`
XORed with `b`, the last eight kept. With `y` the output at a block string `s` it is the input
`ι(s·b)` of Definition N.4.1, and with `y = zeroState` the input `ι(b)`. -/
def absorbLanes (y : KeccakState) (b : Block) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then Keccak.lane y i ^^^ blockLane b i else Keccak.lane y i

/-- The block of `136` bytes: lane `i` holds bytes `8i` to `8i + 7`, little-endian. -/
def blockOfBytes (bytes : List UInt8) : Block := fun i ↦ littleEndianLane bytes i

/-- The blocks Keccak-256 absorbs from `data` given `n` whole blocks, as `absorbWith` reads
them: the whole blocks of `136` bytes, then the padded last block. -/
def padBlocks : Nat → List UInt8 → List Block
  | 0, data => [blockOfBytes (padBlock data)]
  | n + 1, data => blockOfBytes (data.take rate) :: padBlocks n (data.drop rate)

/-- **The padded block string of a message** (N.1.1, N.4.1), first block first. -/
def blocks (m : List UInt8) : List Block := padBlocks (m.length / rate) m

/-- The digest a state gives, its first four lanes (`pre`, N.0.1), as `keccak256With` reads it
from the last state. -/
def digestOf (y : KeccakState) : Digest256 :=
  #v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3]

/-- The rate of a duplex step: the sixteen lanes it writes. -/
abbrev Rate : Type := Fin 16 → UInt64

/-- The lane `i` of a rate, `0` past its sixteen lanes. -/
def rateLane (r : Rate) (i : Nat) : UInt64 := if h : i < 16 then r ⟨i, h⟩ else 0

/-- **The input of a duplex step** with rate `r` from the state `y` (N.1.6): `r` over the first
sixteen lanes, the last nine lanes of `y` kept (`keep`). -/
def duplexIn (r : Rate) (y : KeccakState) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 16 then rateLane r i else Keccak.lane y i

/-- **The block of a duplex step** (N.4.1): the first seventeen lanes of its input XOR those of
the state it starts from. Lane `16`, kept by the step, is zero. -/
def duplexBlock (r : Rate) (y : KeccakState) : Block :=
  fun i ↦ if i.val < 16 then rateLane r i ^^^ Keccak.lane y i else 0

/-- Lane `i < 25` of a state built lane by lane. -/
theorem lane_ofFn (f : Fin 25 → UInt64) {i : Nat} (h : i < 25) :
    Keccak.lane (Vector.ofFn f) i = f ⟨i, h⟩ := by
  simp [Keccak.lane, h]

/-- Two states are equal when their lanes are. -/
theorem state_ext {y y' : KeccakState} (h : ∀ i < 25, Keccak.lane y i = Keccak.lane y' i) :
    y = y' := by
  refine Vector.ext fun i hi ↦ ?_
  simpa [Keccak.lane, hi] using h i hi

/-- A duplex step's input absorbs its block into the state it starts from. -/
theorem absorbLanes_duplexBlock (r : Rate) (y : KeccakState) :
    absorbLanes y (duplexBlock r y) = duplexIn r y := by
  refine state_ext fun i hi ↦ ?_
  rw [absorbLanes, duplexIn, lane_ofFn _ hi, lane_ofFn _ hi]
  by_cases h16 : i < 16
  · have h17 : i < 17 := by omega
    simp only [h16, h17, ↓reduceIte, blockLane, duplexBlock, ↓reduceDIte]
    rw [← UInt64.xor_assoc, UInt64.xor_comm (Keccak.lane y i), UInt64.xor_assoc,
      UInt64.xor_self, UInt64.xor_zero]
  · by_cases h17 : i < 17
    · simp [h16, h17, blockLane, duplexBlock]
    · simp [h16, h17]

/-- A duplex step's block determines its rate, given the state it starts from. -/
theorem duplexBlock_inj {r r' : Rate} {y : KeccakState} (h : duplexBlock r y = duplexBlock r' y) :
    r = r' := by
  funext i
  have hi := congrFun h ⟨i.val, by omega⟩
  simpa [duplexBlock, rateLane, i.isLt, UInt64.xor_left_inj] using hi

/-- Absorbing the block of some bytes is the specification's absorbed input. -/
theorem absorbLanes_blockOfBytes (y : KeccakState) (bytes : List UInt8) :
    absorbLanes y (blockOfBytes bytes) = Vector.ofFn fun i ↦
      if i.val < 17 then Keccak.lane y i ^^^ littleEndianLane bytes i else Keccak.lane y i := by
  refine congrArg Vector.ofFn (funext fun i ↦ ?_)
  by_cases h : i.val < 17 <;> simp [h, blockLane, blockOfBytes]

/-- The rate the sponge's waiting scalars write: their lanes (`pendingLanes`), zero after
them. -/
def spongeRate (pending : List (E × Nat)) : Rate := fun i ↦ (pendingLanes pending).getD i 0

/-- **The specification's duplex input** is the duplex step of the waiting scalars' rate from
the sponge's state. -/
theorem duplexInput_eq (sp : Sponge) :
    duplexInput sp = duplexIn (spongeRate sp.pending) sp.state :=
  congrArg Vector.ofFn (funext fun i ↦ by
    by_cases h : i.val < 16 <;> simp [h, rateLane, spongeRate])

/-- **The specification's duplex step** over the forward query asks the duplex step's input. -/
theorem duplex_ask (sp : Sponge) :
    Compile.duplex Querier.ask sp =
      .forward (duplexIn (spongeRate sp.pending) sp.state) fun z ↦ .done ⟨z, [], sp.ground⟩ := by
  rw [Compile.duplex, ← duplexInput_eq]
  rfl

/-- The rate of the sponge's first call: lanes `0` to `3` the IV, `4` to `7` the public
input (N.1.6, `ι_0`). -/
def seedRate (iv publicInput : Digest256) : Rate :=
  fun i ↦ Keccak.lane (seedInput iv publicInput) i

/-- **The sponge's first input** is the duplex step of the seed's rate from the zero state: its
capacity lanes are zero (F1). -/
theorem seedInput_eq (iv publicInput : Digest256) :
    seedInput iv publicInput = duplexIn (seedRate iv publicInput) zeroState := by
  refine state_ext fun i hi ↦ ?_
  rw [duplexIn, lane_ofFn _ hi]
  by_cases h16 : i < 16
  · simp [h16, rateLane, seedRate]
  · have h4 : ¬i < 4 := by omega
    have h8 : ¬i < 8 := by omega
    simp only [h16, ↓reduceIte]
    rw [seedInput, lane_ofFn _ hi]
    simp [h4, h8, zeroState, Keccak.lane, hi]

/-! ## Structured queriers -/

/-- **A structured querier** (Section 10.1): a computation whose native calls are padded hashes
of messages and duplex steps of the transcript's sponge, each chosen from the earlier answers,
returning a value of `β`. The sponge's state is not named: an interpretation threads it. -/
inductive SQ (β : Type) : Type where
  /-- Return a value. -/
  | done (b : β) : SQ β
  /-- Hash the message `m` with Keccak-256 and continue with the digest. -/
  | hash (m : List UInt8) (k : Digest256 → SQ β) : SQ β
  /-- Permute the rate `r` over the sponge's kept lanes and continue with the output `z`; the
  sponge moves to `z` when `advance z`, and keeps its state otherwise. -/
  | duplex (r : Rate) (advance : KeccakState → Bool) (k : KeccakState → SQ β) : SQ β

namespace SQ

variable {β γ δ : Type}

/-- Continue every leaf with another structured querier. -/
protected def bind : SQ β → (β → SQ γ) → SQ γ
  | done b, f => f b
  | hash m k, f => hash m fun d ↦ (k d).bind f
  | duplex r adv k, f => duplex r adv fun z ↦ (k z).bind f

/-- Structured queriers form a monad: `pure` returns, `bind` continues every leaf. -/
instance : Monad SQ where
  pure := done
  bind := SQ.bind

/-- Continuing with the leaves themselves changes nothing. -/
theorem bind_done (q : SQ β) : q.bind done = q := by
  induction q with
  | done b => rfl
  | hash m k ih => exact congrArg (hash m) (funext ih)
  | duplex r adv k ih => exact congrArg (duplex r adv) (funext ih)

/-- Two successive continuations are one continuation. -/
theorem bind_assoc (q : SQ β) (f : β → SQ γ) (g : γ → SQ δ) :
    (q.bind f).bind g = q.bind fun b ↦ (f b).bind g := by
  induction q with
  | done b => rfl
  | hash m k ih => exact congrArg (hash m) (funext ih)
  | duplex r adv k ih => exact congrArg (duplex r adv) (funext ih)

/-- The monad laws hold. -/
instance : LawfulMonad SQ := LawfulMonad.mk' SQ
  (id_map := fun q ↦ bind_done q)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := bind_assoc)

end SQ

/-! ## Labels -/

/-- **The label of a native call** (Definition N.3.1, N.4.1). -/
inductive Label : Type where
  /-- Block `j` (from `1`) of the padded hash of the message `m`. -/
  | blk (m : List UInt8) (j : Nat) : Label
  /-- A duplex step of attempt `att` after `cand` failed candidates at its parent, with its block
  string `s`, latest block first: its main position (from `1`, the seed) is `s.length`. -/
  | main (att cand : Nat) (s : List Block) : Label

namespace Label

/-- **The block string of a label** (Definition N.4.1), latest block first: the first `j` padded
blocks of the message, or the duplex step's string. -/
def str : Label → List Block
  | blk m j => ((blocks m).take j).reverse
  | main _ _ s => s

/-- **Programmed calls** (Definition N.3.1): the duplex steps at main position at least four,
grind candidates included. -/
def programmed : Label → Bool
  | main _ _ s => decide (4 ≤ s.length)
  | blk _ _ => false

/-- The key of a duplex step, `(attempt, main position, candidate)`: the index of its tape in
the independent tape experiment. A hash block has none. -/
def key : Label → Option (Nat × Nat × Nat)
  | main a c s => some (a, s.length, c)
  | blk _ _ => none

end Label

/-! ## The labelled interpretation -/

/-- Absorb the blocks `bs` of `m` from the state `y`, block `j + 1` of `m` next, and return the
digest of the last output. -/
def absorbQ (m : List UInt8) : Nat → List Block → KeccakState →
    LQuerier Label KeccakState Digest256
  | _, [], y => .done (digestOf y)
  | j, b :: bs, y => .forward (.blk m (j + 1)) (absorbLanes y b) fun z ↦ absorbQ m (j + 1) bs z

/-- **The padded hash of `m`** as labelled queries: block `j` asks `absorbLanes` of the previous
output and the block, label `blk m j` (N.1.1). -/
def hashQ (m : List UInt8) : LQuerier Label KeccakState Digest256 :=
  absorbQ m 0 (blocks m) zeroState

/-- Absorbing the padded blocks is the specification's absorption followed by the digest. -/
theorem forget_absorbQ (m : List UInt8) :
    ∀ (n j : Nat) (y : KeccakState) (data : List UInt8),
      (absorbQ m j (padBlocks n data) y).forget =
        absorbWith Querier.ask n y data >>= fun st ↦ pure (digestOf st)
  | 0, j, y, data => by
    simp only [padBlocks, absorbQ, LQuerier.forget, absorbWith, absorbBlockWith,
      absorbLanes_blockOfBytes]
    rfl
  | n + 1, j, y, data => by
    simp only [padBlocks, absorbQ, LQuerier.forget, absorbWith, absorbBlockWith,
      absorbLanes_blockOfBytes, forget_absorbQ m n, bind_assoc]
    rfl

/-- **The labelled padded hash is the specification's Keccak-256** over the forward query. -/
theorem forget_hashQ (m : List UInt8) : (hashQ m).forget = keccak256With Querier.ask m := by
  rw [hashQ, blocks, forget_absorbQ]
  rfl

namespace SQ

variable {β : Type}

/-- **The labelled querier of attempt `a`** from the sponge's state `y`, whose block string is
`s` (latest block first), after `c` failed candidates at it: a hash asks `hashQ`, a duplex step
asks `duplexIn r y` with label `main a c (duplexBlock r y :: s)`, and the sponge moves to the
output if it advances. -/
def toLAt (a : Nat) : SQ β → KeccakState → List Block → Nat → LQuerier Label KeccakState β
  | done b, _, _, _ => .done b
  | hash m k, y, s, c => hashQ m >>= fun d ↦ (k d).toLAt a y s c
  | duplex r adv k, y, s, c =>
    .forward (.main a c (duplexBlock r y :: s)) (duplexIn r y) fun z ↦
      if adv z then (k z).toLAt a z (duplexBlock r y :: s) 0 else (k z).toLAt a y s (c + 1)

/-- **The labelled querier of attempt `a`**, its sponge starting at the zero state. -/
def toL (a : Nat) (q : SQ β) : LQuerier Label KeccakState β := q.toLAt a zeroState [] 0

/-- **The computation interpreted with the specification's operations** over a permutation `π`
in any monad, from the sponge's state `y`: a hash is `keccak256With π`, a duplex step `π` at its
input. -/
def interp {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) :
    SQ β → KeccakState → m β
  | done b, _ => pure b
  | hash msg k, y => keccak256With π msg >>= fun d ↦ (k d).interp π y
  | duplex r adv k, y => π (duplexIn r y) >>= fun z ↦ (k z).interp π (if adv z then z else y)

/-- **Forgetting the labels** gives the computation interpreted with the specification's
operations over the forward query, from every state, string and candidate count. -/
theorem forget_toLAt (a : Nat) (q : SQ β) :
    ∀ (y : KeccakState) (s : List Block) (c : Nat),
      (q.toLAt a y s c).forget = q.interp Querier.ask y := by
  induction q with
  | done b => intro _ _ _; rfl
  | hash m k ih =>
    intro y s c
    simp only [toLAt, interp, LQuerier.forget_bind, forget_hashQ, ih]
  | duplex r adv k ih =>
    intro y s c
    refine congrArg (Querier.forward (duplexIn r y)) (funext fun z ↦ ?_)
    cases h : adv z <;> simp only [h, Bool.false_eq_true, ↓reduceIte, ih, Querier.bind]

/-- **Forgetting the labels** of attempt `a` gives the computation interpreted with the
specification's operations over the forward query, from the zero state. -/
theorem forget_toL (a : Nat) (q : SQ β) : (q.toL a).forget = q.interp Querier.ask zeroState :=
  forget_toLAt a q _ _ _

/-- **Distinct candidates** (N.1.7): along every branch, a duplex step's rate differs from the
rates `rs` of the steps since the last one that advanced the sponge, the failed candidates at
the current parent. The honest prover's candidates differ in their nonce. -/
def Cands : SQ β → List Rate → Prop
  | done _, _ => True
  | hash _ k, rs => ∀ d, (k d).Cands rs
  | duplex r adv k, rs => r ∉ rs ∧ ∀ z, (k z).Cands (if adv z then [] else r :: rs)

end SQ

/-! ## Each duplex key once on every branch -/

namespace LQuerier

variable {L α β : Type} {κ : Type}

/-- **Keys occur once.** Along every branch, every key `key` gives a forward query's label is
outside `U` and outside the keys of the earlier queries. -/
def KeysOnce (key : L → Option κ) : LQuerier L α β → (κ → Prop) → Prop
  | done _, _ => True
  | forward ℓ _ f, U => (∀ c, key ℓ = some c → ¬U c) ∧
    ∀ y, (f y).KeysOnce key fun c ↦ U c ∨ key ℓ = some c
  | inverse _ f, U => ∀ x, (f x).KeysOnce key U

/-- Fewer keys to avoid keep the keys once. -/
theorem KeysOnce.mono {key : L → Option κ} :
    ∀ {q : LQuerier L α β} {U V : κ → Prop}, q.KeysOnce key U → (∀ c, V c → U c) →
      q.KeysOnce key V
  | done _, _, _, _, _ => trivial
  | forward _ _ _, _, _, ⟨h, hf⟩, hVU =>
    ⟨fun c hc hV ↦ h c hc (hVU c hV), fun y ↦ (hf y).mono fun c ↦ Or.imp_left (hVU c)⟩
  | inverse _ _, _, _, h, hVU => fun x ↦ (h x).mono hVU

/-- **Keys within `S`.** Along every branch, every key of a forward query's label is in `S`. -/
def KeysIn (key : L → Option κ) : LQuerier L α β → (κ → Prop) → Prop
  | done _, _ => True
  | forward ℓ _ f, S => (∀ c, key ℓ = some c → S c) ∧ ∀ y, (f y).KeysIn key S
  | inverse _ f, S => ∀ x, (f x).KeysIn key S

/-- **Keys once in sequence.** If `q` asks its keys once, outside `U`, and only keys of `S`,
and every continuation asks its keys once outside `U` and `S`, then `q` followed by `k` asks
its keys once outside `U`. -/
theorem KeysOnce.bind {γ : Type} {key : L → Option κ} {k : β → LQuerier L α γ}
    {S : κ → Prop} :
    ∀ {q : LQuerier L α β} {U : κ → Prop}, q.KeysOnce key U → q.KeysIn key S →
      (∀ b, (k b).KeysOnce key fun c ↦ U c ∨ S c) → (q >>= k).KeysOnce key U
  | done b, _, _, _, hk => (hk b).mono fun _ h ↦ Or.inl h
  | forward _ _ _, _, ⟨h, hf⟩, ⟨hS, hSf⟩, hk => ⟨h, fun y ↦ KeysOnce.bind (hf y) (hSf y)
      fun b ↦ (hk b).mono fun c hc ↦ hc.elim (fun h' ↦ h'.elim Or.inl fun h'' ↦ Or.inr (hS c h''))
        Or.inr⟩
  | inverse _ _, _, h, hS, hk => fun x ↦ KeysOnce.bind (h x) (hS x) hk

end LQuerier

/-- The hash's queries carry no key: a continuation with keys once from `U` keeps them once. -/
theorem keysOnce_absorbQ_bind {β : Type} (m : List UInt8) (g : Digest256 → LQuerier Label
    KeccakState β) (U : Nat × Nat × Nat → Prop) (hg : ∀ d, (g d).KeysOnce Label.key U) :
    ∀ (j : Nat) (bs : List Block) (y : KeccakState),
      (absorbQ m j bs y >>= g).KeysOnce Label.key U
  | _, [], y => hg (digestOf y)
  | j, _ :: bs, _ =>
    ⟨fun _ h ↦ (nomatch h), fun z ↦ (keysOnce_absorbQ_bind m g U hg (j + 1) bs z).mono
      fun _ h ↦ h.elim id fun h ↦ (nomatch h)⟩

/-- The hash's queries carry no key: a continuation with keys in `S` keeps them in `S`. -/
theorem keysIn_absorbQ_bind {β : Type} (m : List UInt8)
    (g : Digest256 → LQuerier Label KeccakState β) (S : Nat × Nat × Nat → Prop)
    (hg : ∀ d, (g d).KeysIn Label.key S) :
    ∀ (j : Nat) (bs : List Block) (y : KeccakState), (absorbQ m j bs y >>= g).KeysIn Label.key S
  | _, [], y => hg (digestOf y)
  | j, _ :: bs, _ => ⟨fun _ h ↦ (nomatch h), fun z ↦ keysIn_absorbQ_bind m g S hg (j + 1) bs z⟩

namespace SQ

variable {β : Type}

/-- The labelled querier of attempt `a` asks only keys of attempt `a`. -/
theorem keysIn_toLAt (a : Nat) (q : SQ β) :
    ∀ (y : KeccakState) (s : List Block) (c : Nat),
      (q.toLAt a y s c).KeysIn Label.key fun k ↦ k.1 = a := by
  induction q with
  | done b => intro _ _ _; trivial
  | hash m k ih =>
    intro y s c
    exact keysIn_absorbQ_bind m _ _ (fun d ↦ ih d y s c) 0 (blocks m) zeroState
  | duplex r adv k ih =>
    intro y s c
    refine ⟨fun k' hk ↦ by cases hk; rfl, fun z ↦ ?_⟩
    show LQuerier.KeysIn Label.key (if adv z then _ else _) _
    cases adv z
    · exact ih z y s (c + 1)
    · exact ih z z _ 0

/-- **The labelled querier of attempt `a` asks only keys of attempt `a`**: with
`LQuerier.KeysOnce.bind`, attempts with distinct indices in sequence ask every key once. -/
theorem keysIn_toL (a : Nat) (q : SQ β) : (q.toL a).KeysIn Label.key fun k ↦ k.1 = a :=
  keysIn_toLAt a q _ _ _

/-- The keys `U` holds of attempt `a` come before position `n` and candidate `c`: an earlier
position, or position `n` with an earlier candidate. -/
def Before (a n c : Nat) (U : Nat × Nat × Nat → Prop) : Prop :=
  ∀ k, U k → k.1 = a → k.2.1 < n ∨ (k.2.1 = n ∧ k.2.2 < c)

/-- From a state whose string is `s`, after `c` candidates, every key of attempt `a` that `U`
holds comes earlier: the labelled querier asks each key once. -/
theorem keysOnce_toLAt (a : Nat) (q : SQ β) :
    ∀ (y : KeccakState) (s : List Block) (c : Nat) (U : Nat × Nat × Nat → Prop),
      Before a (s.length + 1) c U → (q.toLAt a y s c).KeysOnce Label.key U := by
  induction q with
  | done b => intro _ _ _ _ _; trivial
  | hash m k ih =>
    intro y s c U hU
    exact keysOnce_absorbQ_bind m _ U (fun d ↦ ih d y s c U hU) 0 (blocks m) zeroState
  | duplex r adv k ih =>
    intro y s c U hU
    refine ⟨fun k' hk hUk ↦ ?_, fun z ↦ ?_⟩
    · cases hk
      rcases hU _ hUk rfl with h | ⟨_, h⟩
      · exact absurd h (by simp)
      · exact absurd h (Nat.lt_irrefl c)
    · show LQuerier.KeysOnce Label.key (if adv z then _ else _) _
      cases h : adv z with
      | true =>
        simp only [↓reduceIte]
        refine ih z z (duplexBlock r y :: s) 0 _ fun k' hk ha ↦ Or.inl ?_
        rcases hk with hk | hk
        · rcases hU k' hk ha with h | ⟨h, _⟩ <;> simp only [List.length_cons] <;> omega
        · cases hk
          simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ih z y s (c + 1) _ fun k' hk ha ↦ ?_
        rcases hk with hk | hk
        · rcases hU k' hk ha with h | ⟨h, h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, by omega⟩
        · cases hk
          exact Or.inr ⟨by simp, Nat.lt_succ_self c⟩

/-- **Each duplex key once** (Definition N.3.1, the tapes of `IND`): the labelled querier of
attempt `a`, started when no key of attempt `a` is used, asks every key
`(a, position, candidate)` at most once on every branch, and none that `U` holds. -/
theorem keysOnce_toL (a : Nat) (q : SQ β) (U : Nat × Nat × Nat → Prop)
    (hU : ∀ k, U k → k.1 ≠ a) : (q.toL a).KeysOnce Label.key U :=
  keysOnce_toLAt a q _ _ _ U fun k hk ha ↦ absurd ha (hU k hk)

end SQ

end LeanVM.Privacy
