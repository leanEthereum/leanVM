module

public import ProverAsm.Model.Whir.StackOpen.Lift
public import ProverAsm.Model.Whir.Induce.Lanes
public import Bridge.ProverAsm.Statement.Whir.X64

/-!
# The opening's weight in memory, on the model

The byte layouts, at the pinned compiler's offsets (`-Zprint-type-sizes` on the pinned build of
`pcs_x86v3clmul` for `x86v3clmul`'s target features), of the values `stack_open::basis` and
`whir_lanes` hold, as the Rust-shaped model holds them (`ProverAsm.Model.Whir.StackOpen.Terms`,
`ProverAsm.Model.Whir.Induce.LaneRounds`):

| type | bytes | fields |
| --- | --- | --- |
| `InitialBasis` | 160 | `a` (`Vec<F192>`) at `0`, `terms` at `24` |
| `Terms` | 136 | `gamma` at `0`, `ranges` (`Vec<Range<usize>>`, 16 bytes each) at `24`, `patterns` at `48`, `rings` at `72`, `repeats` (`Vec<bool>`) at `96`, `lane_vars` at `120`, `low_vars` at `128` |
| `Pattern` | 120 | `factors` (`Vec<Factor>`, 32 bytes each: the tag byte, `0` `Fixed` with its bit at `1`, `1` `Eq` with its point at `8`) at `0`, `claims` (`Vec<usize>`) at `24`, `low` at `48`, `active` (`Vec<bool>`) at `96` |
| `Low` | 48 | `table` (`Vec<F192x8>`) at `0`, `packed` (`Vec<Weights8>`) at `24` |
| `Ring` | 120 | `fold` (`BitFold`) at `0`, `e_hi` at `56`, `point` at `80`, `x_offset` at `104`, `first` at `112` |
| `BitFold` | 56 | `tables` (`Vec<[F192; 259]>`) at `0`, `nibbles` (`Vec<[[u8; 32]; 2]>`) at `24`, `n_chunks` at `48` |
| `RingWeight` | 4632 | `point` at `0`, `weights` (`[F192; 192]`) at `24` |
| `LaneRounds` | 248 | `stack` (`Vec<F64>`) at `0`, `terms` at `24`, `a` at `160`, `p` at `184`, `rs` at `208`, `lane_block` at `232`, `n_terms` at `240` |

The packed forms the model holds as the table they pack are laid out as the tier packs them:
`F192x8` (`x86v3clmul`: two `F192x4`s, each three 32-byte registers, register `k` limb `k` of four
entries: `planar8`), `Weights8` (`lo`, `hi`, `c2`, eight words each: `pairs8`), the byte tables of
`BitFold` (`lookup_tables`: entry `v < 256` of chunk `c` the sum of the chunk's weights at `v`'s
set bits, then three zero entries: `lookupTables`) and its nibble tables (`nibble_tables` for AVX2:
`nibbleTables`). `F192x8` and `Weights8` buffers are 64-byte aligned; the others 8-byte.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir
open ProverAsm.Model.Whir.StackOpen

/-! ## Vectors of anything -/

/-- A `Vec<T>` at `a` of `xs`, elements of `size` bytes in the buffer at `ptr` aligned to `align`,
each element as `elem` says. -/
def VecOfAt {α : Type} (d : DataMem) (a ptr : BitVec 64) (size align : Nat)
    (elem : BitVec 64 → α → Prop) (xs : List α) : Prop :=
  (∃ cap, UsizeAt d a cap ∧ xs.length ≤ cap ∧ cap < 2 ^ 63) ∧ UsizeAt d (off a 8) ptr.toNat ∧
    UsizeAt d (off a 16) xs.length ∧ ptr ≠ 0 ∧ ptr.toNat % align = 0 ∧ NoWrap ptr (size * xs.length) ∧
    ∀ i (h : i < xs.length), elem (off ptr (size * i)) xs[i]

/-- An `F192` at `a`. -/
def EAt (d : DataMem) (a : BitVec 64) (x : E) : Prop := BytesAt d a x.toBytes

/-- A `bool` at `a`. -/
def BoolAt (d : DataMem) (a : BitVec 64) (b : Bool) : Prop := BytesAt d a [if b then 1 else 0]

/-- A `Vec<F192>` at `a` of `xs`, its buffer somewhere. -/
def VecEOf (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  ∃ ptr, VecOfAt d a ptr 24 8 (EAt d) xs

/-! ## Packed tables -/

/-- Limb `k` of `x`. -/
def limbOf (x : E) (k : Nat) : K := if k = 0 then x.limb 0 else if k = 1 then x.limb 1 else x.limb 2

/-- The `F192x8`s of the whole groups of eight of `t`, in `x86v3clmul`'s planes: byte `96h + 32k +
8i` of group `g` holds limb `k` of entry `8g + 4h + i`. -/
def planar8 (t : Array E) : List UInt8 :=
  (List.range (t.size / 8)).flatMap fun g ↦ (List.range 2).flatMap fun h ↦ (List.range 3).flatMap
    fun k ↦ (List.range 4).flatMap fun i ↦ (limbOf (t.getD (8 * g + 4 * h + i) 0) k).toBytes

/-- The `Weights8`s of the whole groups of eight of `t`: `lo` the pairs `(c0, c1)` of the even
entries, `hi` of the odd, `c2` the pairs `(c2 even, c2 odd)`. -/
def pairs8 (t : Array E) : List UInt8 :=
  (List.range (t.size / 8)).flatMap fun g ↦
    let e := fun i ↦ t.getD (8 * g + i) 0
    ((List.range 4).flatMap fun j ↦ (e (2 * j)).c0.toBytes ++ (e (2 * j)).c1.toBytes) ++
    ((List.range 4).flatMap fun j ↦ (e (2 * j + 1)).c0.toBytes ++ (e (2 * j + 1)).c1.toBytes) ++
    ((List.range 4).flatMap fun j ↦ (e (2 * j)).c2.toBytes ++ (e (2 * j + 1)).c2.toBytes)

/-- The byte tables of the weights `w`: per whole group of eight, `259` entries, entry `v < 256` the
sum of the group's weights at `v`'s set bits, the last three zero. -/
def lookupTables (w : Array E) : List E :=
  (List.range (w.size / 8)).flatMap fun c ↦
    ((List.range 256).map fun v ↦ (List.range 8).foldl
      (fun s b ↦ if v.testBit b then s + w.getD (8 * c + b) 0 else s) 0) ++ [0, 0, 0]

/-- Byte `o < 24` of `x`'s limbs, little-endian. -/
def byteOf (x : E) (o : Nat) : UInt8 := (x.toBytes.getD o 0)

/-- AVX2's nibble tables of the weights `w`: per whole group of eight and output byte `o < 24`, two
halves of `32` bytes, byte `i` of half `h` the XOR of byte `o` of the weights `4h + t` over the set
bits `t` of `i mod 16`. -/
def nibbleTables (w : Array E) : List UInt8 :=
  (List.range (w.size / 8)).flatMap fun c ↦ (List.range 24).flatMap fun o ↦
    (List.range 2).flatMap fun h ↦ (List.range 32).map fun i ↦
      (List.range 4).foldl (fun acc t ↦
        if (i % 16).testBit t then acc ^^^ byteOf (w.getD (8 * c + 4 * h + t) 0) o else acc) 0

/-! ## The terms -/

/-- `Factor` at `a`, 32 bytes. -/
def FactorAt (d : DataMem) (a : BitVec 64) : Factor → Prop
  | .fixed b => BytesAt d a [0] ∧ BoolAt d (off a 1) b
  | .eq p => BytesAt d a [1] ∧ EAt d (off a 8) p

/-- A `Vec<T>` of 64-byte aligned elements holding the bytes `bytes`, `n` elements of `size`. -/
def PackedAt (d : DataMem) (a : BitVec 64) (size n : Nat) (bytes : List UInt8) : Prop :=
  ∃ ptr, VecOfAt d a ptr size 64 (fun _ _ ↦ True) (List.replicate n ()) ∧ BytesAt d ptr bytes

/-- **`Pattern` at `a`** of the model's `p`. -/
def PatternAt (d : DataMem) (a : BitVec 64) (p : Pattern) : Prop :=
  (∃ ptr, VecOfAt d a ptr 32 8 (FactorAt d) p.factors) ∧
    (∃ ptr, VecOfAt d (off a 24) ptr 8 8 (UsizeAt d) p.claims) ∧
    PackedAt d (off a 48) 192 (p.low.size / 8) (planar8 p.low) ∧
    PackedAt d (off a 72) 192 (p.low.size / 8) (pairs8 p.low) ∧
    ∃ ptr, VecOfAt d (off a 96) ptr 1 1 (BoolAt d) p.active.toList

/-- **`BitFold` at `a`** of the weights `w`. -/
def BitFoldAt (d : DataMem) (a : BitVec 64) (w : Array E) : Prop :=
  (∃ ptr, VecOfAt d a ptr (24 * 259) 8 (fun _ _ ↦ True) (List.replicate (w.size / 8) ()) ∧
      BytesAt d ptr ((lookupTables w).flatMap E.toBytes)) ∧
    (∃ ptr, VecOfAt d (off a 24) ptr 64 1 (fun _ _ ↦ True) (List.replicate (24 * (w.size / 8)) ()) ∧
      BytesAt d ptr (nibbleTables w)) ∧
    UsizeAt d (off a 48) (w.size / 8)

/-- **`Ring` at `a`** of the model's `r`. -/
def RingAt (d : DataMem) (a : BitVec 64) (r : Ring) : Prop :=
  BitFoldAt d a r.fold ∧ VecEOf d (off a 56) r.eHi.toList ∧ VecEOf d (off a 80) r.point ∧
    UsizeAt d (off a 104) r.xOffset ∧ UsizeAt d (off a 112) r.first

/-- Bytes of a `Terms`. -/
abbrev termsBytes : Nat := 136

/-- **`Terms` at `a`** of the model's `T`. -/
def TermsAt (d : DataMem) (a : BitVec 64) (T : Terms) : Prop :=
  VecEOf d a T.gamma.toList ∧
    (∃ ptr, VecOfAt d (off a 24) ptr 16 8 (fun p r ↦ UsizeAt d p r.1 ∧ UsizeAt d (off p 8) r.2) T.ranges) ∧
    (∃ ptr, VecOfAt d (off a 48) ptr 120 8 (PatternAt d) T.patterns) ∧
    (∃ ptr, VecOfAt d (off a 72) ptr 120 8 (RingAt d) T.rings) ∧
    (∃ ptr, VecOfAt d (off a 96) ptr 1 1 (BoolAt d) T.repeats.toList) ∧
    UsizeAt d (off a 120) T.laneVars ∧ UsizeAt d (off a 128) T.lowVars

/-- Bytes of an `InitialBasis`. -/
abbrev basisBytes : Nat := 160

/-- **`InitialBasis` at `a`** of the model's `B`. -/
def BasisAt (d : DataMem) (a : BitVec 64) (B : InitialBasis) : Prop :=
  VecEOf d a B.a.toList ∧ TermsAt d (off a 24) B.terms

/-- Bytes of a `RingWeight`. -/
abbrev ringWeightBytes : Nat := 4632

/-- **`RingWeight` at `a`** of the model's `rw`: its point, then its `192` weights. -/
def RingWeightAt (d : DataMem) (a : BitVec 64) (rw : RingWeight) : Prop :=
  VecEOf d a rw.point ∧ rw.weights.size = 192 ∧ EsAt d (off a 24) rw.weights.toList

/-! ## The level-0 rounds -/

/-- Bytes of a `LaneRounds`. -/
abbrev laneRoundsBytes : Nat := 248

/-- **`LaneRounds` at `a`** of the model's `lr`, its terms `T`. -/
def LaneRoundsAt (d : DataMem) (a : BitVec 64) (lr : ProverAsm.Model.Whir.Induce.LaneRounds) (T : Terms) :
    Prop :=
  (∃ ptr, VecKAt d a ptr lr.stack.toList) ∧ TermsAt d (off a 24) T ∧ VecEOf d (off a 160) lr.a.toList ∧
    VecEOf d (off a 184) lr.p.toList ∧ VecEOf d (off a 208) lr.rs ∧ UsizeAt d (off a 232) lr.laneBlock ∧
    UsizeAt d (off a 240) lr.nTerms ∧ lr.nTerms = T.nTerms ∧ lr.laneBlock = 2 ^ T.laneVars

end ProverAsm.Contract.Whir

end
