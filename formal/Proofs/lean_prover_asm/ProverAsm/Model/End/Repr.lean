module

public import ProverAsm.Model.End.Entry
public import Spec.Verifier.Lib
import ProverAsm.Heavy

/-!
# `ProgramRepr`'s instance: the pinned build's `Program` and witness element in memory

`shimRepr`: the Rust values `start` returns and `cpu::prove` reads, as the pinned build lays them
out (`rustc_prover/shim/asm/prover-x86v3clmul.s`), read off `Program::new`'s result stores
(`.LBB188_325`), `start`'s copy of `CompiledProgram` into its argument (`.LBB19_133`),
`decode_hint`'s stores (`.LBB18_65`), the drop glues of `Program` (`.Lfunc_begin13`) and of
`HashMap<u32, Vec<RHint>>` (`.Lfunc_begin11`).

**`isa::Program`**, 216 bytes (`progOf`), byte offsets:

| bytes | field | |
|---|---|---|
| 0–24 | `compiled.prog: Vec<Op>` | `(cap, ptr, len)`, `Op` 48 bytes (`OpAt`) |
| 24–48 | `compiled.fn_ranges` | empty, no buffer (`start` passes `Vec::new()`) |
| 48–72 | `compiled.src_lines` | empty, no buffer |
| 72–120 | `compiled.hints: HashMap<u32, Vec<RHint>>` | control bytes, bucket mask, growth left, items, hasher (`HintsAt`) |
| 120–124 | `compiled.main_frame: u32` | |
| 128–152 | `stacked_bytecode: Vec<u64>` | |
| 152–176 | `bytecode.blocks: Vec<Vec<(K, Vec<u16>)>>` | its shape only (`BlocksShape`) |
| 176–184 | `bytecode.len` | the stacked bytecode's length |
| 184–216 | `bytecode.fiat_shamir_iv` | Keccak-256 of the tag and the stacked words (`fiatShamirIv`) |

The hash table keeps `mask + 1` buckets of 32 bytes below its control bytes (bucket `i` from
`ctrl - 32 (i + 1)`: the `u32` key, then the `Vec<RHint>` at `8`), a control byte below `0x80`
for a full bucket; its iteration visits the full buckets by index, and the entries they hold, in
that order, are a permutation of the model's (`Decoded.hints`, the insertion order). The model has
no hash: `cpu::prove` only iterates the map. An `RHint` is 40 bytes (`RHintAt`), its variant's tag
the `u32` at `0` in declaration order, its fields as `decode_hint` stores them; `AllocArm`'s
`Vec<u32>`, `WitnessStack`'s and `WitnessHeap`'s name at `16`, `Print`'s label at `8` (its bytes
not stated: the model has no label). The values of `bytecode.blocks` are not stated: `cpu::prove`
reads the stacked bytecode and the IV, and the drop the blocks' shape.

The program's heap blocks `bl` are those it owns, in its drop's order (`progBlocks`): `prog`'s
buffer, the hint map's (each full bucket's `RHint`s', its buffer, then the table's), the stacked
bytecode's, `bytecode.blocks`'. `progOf` reads memory through `restrict d bl` alone, `d` with every
byte outside `bl` unmapped, so it depends on memory only in `bl` (`progOf_frame`).

**The witness element** `(String, Vec<Vec<F192>>)`, 48 bytes (`ElemAt`): the name's `String` at
`0`, the columns' `Vec` at `24`, each column a `Vec<F192>` (24 bytes) of `F192` (`c0`, `c1`, `c2`).
`witnessElem` reads memory through the restriction to its 48 bytes and its blocks (`elemBlocks`).

The layout of `isa::Op` is `ProverX64V3Clmul.Shim.DecodeOp.OpAt`'s (`prover-fv/b-progdrop`,
`decode_op`'s machine proof), restated here (`OpAt`) until that branch is integrated.
-/

namespace ProverAsm.Model.End.Repr

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)

@[expose] public section

/-! ## Memory restricted to blocks -/

/-- `d` restricted to the blocks `bl`: a byte outside them is not data memory. -/
def restrict (d : DataMem) (bl : List HeapBlock) : DataMem :=
  d.filter fun a _ ↦ bl.any fun b ↦ decide ((a - b.1).toNat < b.2)

theorem restrict_get? (d : DataMem) (bl : List HeapBlock) (a : BitVec 64) :
    (restrict d bl).get? a = (d.get? a).filter fun _ ↦ bl.any fun b ↦ decide ((a - b.1).toNat < b.2) := by
  simp only [restrict, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter']

theorem addr_of_lt {a b : BitVec 64} : b + BitVec.ofNat 64 (a - b).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **A restriction sees only its blocks**: memory that agrees on them restricts alike. -/
theorem restrict_congr {d d' : DataMem} {bl : List HeapBlock}
    (h : ∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    restrict d' bl = restrict d bl := by
  apply Std.ExtHashMap.ext_getElem?
  intro a
  have e := restrict_get? d bl a
  have e' := restrict_get? d' bl a
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e e'
  rw [e, e']
  cases hin : bl.any fun b ↦ decide ((a - b.1).toNat < b.2) with
  | false => simp
  | true =>
    obtain ⟨b, hb, hlt⟩ := List.any_eq_true.mp hin
    have := h b hb _ (of_decide_eq_true hlt)
    rw [addr_of_lt] at this
    simp only [Std.ExtHashMap.get?_eq_getElem?] at this
    rw [this]

/-- A byte of the restriction lies in one of its blocks. -/
theorem restrict_mem {d : DataMem} {bl : List HeapBlock} {a : BitVec 64}
    (h : ((restrict d bl).get? a).isSome) : ∃ b ∈ bl, ∃ i < b.2, a = b.1 + BitVec.ofNat 64 i := by
  rw [restrict_get?] at h
  cases hin : bl.any fun b ↦ decide ((a - b.1).toNat < b.2) with
  | false => rw [hin] at h; simp at h
  | true =>
    obtain ⟨b, hb, hlt⟩ := List.any_eq_true.mp hin
    exact ⟨b, hb, _, of_decide_eq_true hlt, addr_of_lt.symm⟩

theorem filter_true' (o : Option UInt8) : o.filter (fun _ ↦ true) = o := by
  cases o <;> rfl

/-- The restriction reads `d` in its blocks. -/
theorem restrict_of_mem {d : DataMem} {bl : List HeapBlock} {b : HeapBlock} (hb : b ∈ bl) {i : Nat}
    (hi : i < b.2) (hw : i < 2 ^ 64) :
    (restrict d bl).get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := by
  rw [restrict_get?]
  have hin : (bl.any fun b' ↦ decide ((b.1 + BitVec.ofNat 64 i - b'.1).toNat < b'.2)) = true :=
    List.any_eq_true.mpr ⟨b, hb, decide_eq_true (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; exact hi)⟩
  rw [hin]
  exact filter_true' _

/-! ## Reads -/

/-- The little-endian number in the `n` bytes of `bs` from `o`. -/
def bsWord (bs : List UInt8) (o n : Nat) : Nat :=
  ((List.range n).map fun i ↦ (bs.getD (o + i) 0).toNat * 256 ^ i).sum

/-- The byte at `a + o`. -/
def byteAt (d : DataMem) (a : BitVec 64) (o : Nat) : Nat :=
  ((d.get? (a + BitVec.ofNat 64 o)).getD 0).toNat

/-- The `u32` at `a + o`. -/
def u32At (d : DataMem) (a : BitVec 64) (o : Nat) : Nat :=
  ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) 4

/-- The `u64` at `a + o`. -/
def u64At (d : DataMem) (a : BitVec 64) (o : Nat) : Nat :=
  ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) 8

/-- The `j`th of the elements of `size` bytes from `ptr`. -/
def elemAddr (ptr size j : Nat) : BitVec 64 := BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j)

/-- A `Vec<T>`'s capacity `cap` and buffer `ptr` holding `xs`, elements of `size` bytes aligned to
`align`, each element's `size` bytes data memory and holding its value as `elem` says. -/
def VecBody {α : Type} (d : DataMem) (size align : Nat) (elem : BitVec 64 → α → Prop)
    (cap ptr : Nat) (xs : List α) : Prop :=
  xs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0 ∧ ptr % align = 0 ∧
    ∀ j (h : j < xs.length), Mapped d (elemAddr ptr size j) size ∧ elem (elemAddr ptr size j) xs[j]

/-- A `Vec<T>` (`(cap, ptr, len)`, 24 bytes) at `a + o` holding `xs`. -/
def VecIn {α : Type} (d : DataMem) (a : BitVec 64) (o size align : Nat)
    (elem : BitVec 64 → α → Prop) (xs : List α) : Prop :=
  Mapped d (a + BitVec.ofNat 64 o) 24 ∧ u64At d a (o + 16) = xs.length ∧
    VecBody d size align elem (u64At d a o) (u64At d a (o + 8)) xs

/-! ## `isa::Op` -/

/-- `isa::DerefMode`'s discriminant. -/
def derefIdx : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- Three `u32` offsets at `4`, `8`, `12`. -/
def Offs3 (d : DataMem) (a : BitVec 64) (x y z : Nat) : Prop :=
  u32At d a 4 = x ∧ u32At d a 8 = y ∧ u32At d a 12 = z

/-- **`isa::Op` at `a`** holds `op`: the tag byte at `0` in declaration order; the three `u32`
offsets of `Xor`, `Mul`, `Deref`, `Jump` at `4`, `8`, `12`; `Deref`'s mode byte at `1`; `Set`'s
offset at `4` and its constant's limbs at `8`, `16`, `24`; `Keccak`'s flag bytes at `1` to `7`
(`in_odd`, `out_odd`, `val`, `state`, `two`, the place's tag and byte `2c`), its offsets `m` at `8`
to `20`, `tail`, `b8`, `cap`, `out` at `24` to `36`, `x` at `40`, `44`. -/
def OpAt (d : DataMem) (a : BitVec 64) : Op → Prop
  | .xor x y z => byteAt d a 0 = 0 ∧ Offs3 d a x y z
  | .mul x y z => byteAt d a 0 = 1 ∧ Offs3 d a x y z
  | .set o k => byteAt d a 0 = 2 ∧ u32At d a 4 = o ∧ u64At d a 8 = k.c0.lane.toNat ∧
      u64At d a 16 = k.c1.lane.toNat ∧ u64At d a 24 = k.c2.lane.toNat
  | .deref o1 o2 o3 mode => byteAt d a 0 = 3 ∧ byteAt d a 1 = derefIdx mode ∧ Offs3 d a o1 o2 o3
  | .jump x y z => byteAt d a 0 = 4 ∧ Offs3 d a x y z
  | .keccak m tail b8 cap out x f => byteAt d a 0 = 5 ∧
      byteAt d a 1 = f.odd.toNat ∧ byteAt d a 2 = f.outOdd.toNat ∧ byteAt d a 3 = f.val.toNat ∧
      byteAt d a 4 = f.state.toNat ∧ byteAt d a 5 = f.two.toNat ∧
      byteAt d a 6 = f.place.isSome.toNat ∧ (∀ c, f.place = some c → byteAt d a 7 = 2 * c.val) ∧
      u32At d a 8 = m[0] ∧ u32At d a 12 = m[1] ∧ u32At d a 16 = m[2] ∧ u32At d a 20 = m[3] ∧
      u32At d a 24 = tail ∧ u32At d a 28 = b8 ∧ u32At d a 32 = cap ∧ u32At d a 36 = out ∧
      u32At d a 40 = x[0] ∧ u32At d a 44 = x[1]

/-! ## `isa::RHint` -/

/-- A `BitsDest` at `a + o`: its tag (`0` stack, `1` heap) and its offset, two `u32`. -/
def DestAt (d : DataMem) (a : BitVec 64) (o : Nat) : LeanVM.Prover.Exec.BitsDest → Prop
  | .stack x => u32At d a o = 0 ∧ u32At d a (o + 4) = x
  | .heap x => u32At d a o = 1 ∧ u32At d a (o + 4) = x

/-- An `Option<u32>` at `a + o`: its tag `u32`, then the value. -/
def OptAt (d : DataMem) (a : BitVec 64) (o : Nat) : Option Nat → Prop
  | none => u32At d a o = 0
  | some c => u32At d a o = 1 ∧ u32At d a (o + 4) = c

/-- A `String` at `a + o` holding `s`. -/
def StrIn (d : DataMem) (a : BitVec 64) (o : Nat) (s : String) : Prop :=
  VecIn d a o 1 1 (fun e b ↦ d.get? e = some b) s.toUTF8.toList

/-- **`isa::RHint` at `a`** holds `h`: its tag at `0`, its fields as `decode_hint` stores them
(`.LBB18_65`: `u32` at `4`, `8`, `12`, `16`, `20`, a word at `24`; a `BitsDest` its tag and offset;
`DigitDecomposeExp`'s `Option<u32>` at `32`), its `Vec` or `String` at `16` (`Print`'s label at
`8`, of any bytes). -/
def RHintAt (d : DataMem) (a : BitVec 64) : RHint → Prop
  | .frameAddress off => u32At d a 0 = 0 ∧ u32At d a 4 = off
  | .allocFrames ptr size stop si tail => u32At d a 0 = 1 ∧ u32At d a 4 = ptr ∧
      u32At d a 8 = size ∧ u32At d a 12 = stop ∧ u32At d a 16 = tail ∧
      u64At d a 24 = si.lane.toNat
  | .alloc ptr size => u32At d a 0 = 2 ∧ u32At d a 4 = ptr ∧ u32At d a 8 = size
  | .allocDyn ptr size => u32At d a 0 = 3 ∧ u32At d a 4 = ptr ∧ u32At d a 8 = size
  | .allocArm ptr sel sizes => u32At d a 0 = 4 ∧ u32At d a 4 = ptr ∧ u32At d a 8 = sel ∧
      VecIn d a 16 4 4 (fun e s ↦ u32At d e 0 = s) sizes
  | .cellAddress ptr cell => u32At d a 0 = 5 ∧ u32At d a 4 = ptr ∧ u32At d a 8 = cell
  | .witnessStack name base len => u32At d a 0 = 6 ∧ u32At d a 4 = base ∧ u32At d a 8 = len ∧
      StrIn d a 16 name
  | .witnessHeap name ptr lo len => u32At d a 0 = 7 ∧ u32At d a 4 = ptr ∧ u32At d a 8 = lo ∧
      u32At d a 12 = len ∧ StrIn d a 16 name
  | .log2Ceil bits dst nbits floor => u32At d a 0 = 8 ∧ u32At d a 4 = dst ∧
      u32At d a 8 = nbits ∧ u32At d a 12 = floor ∧ DestAt d a 16 bits
  | .bitDecompose value bits nbits => u32At d a 0 = 9 ∧ u32At d a 4 = value ∧
      u32At d a 8 = nbits ∧ DestAt d a 12 bits
  | .bitDecomposeExp value bits nbits => u32At d a 0 = 10 ∧ u32At d a 4 = value ∧
      u32At d a 8 = nbits ∧ DestAt d a 12 bits
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => u32At d a 0 = 11 ∧
      u32At d a 4 = value ∧ u32At d a 8 = nbits ∧ u32At d a 12 = ndigits ∧
      u32At d a 16 = digitBits ∧ u32At d a 20 = start ∧ DestAt d a 24 dst ∧ OptAt d a 32 startCell
  | .windowsExp value dest pos start width count => u32At d a 0 = 12 ∧ u32At d a 4 = value ∧
      u32At d a 8 = pos ∧ u32At d a 12 = start ∧ u32At d a 16 = width ∧ u32At d a 20 = count ∧
      DestAt d a 24 dest
  | .fieldLimbs value base len => u32At d a 0 = 13 ∧ u32At d a 4 = value ∧ u32At d a 8 = base ∧
      u32At d a 12 = len
  | .inverse value dst => u32At d a 0 = 14 ∧ u32At d a 4 = value ∧ u32At d a 8 = dst
  | .print cell => u32At d a 0 = 15 ∧ u32At d a 4 = cell ∧ Mapped d (a + BitVec.ofNat 64 8) 24 ∧
      u64At d a 24 ≤ u64At d a 8 ∧ u64At d a 8 < 2 ^ 63 ∧ u64At d a 16 ≠ 0 ∧
      Mapped d (BitVec.ofNat 64 (u64At d a 16)) (u64At d a 24)

/-! ## The hint map -/

/-- Bucket `i` of the table whose control bytes are at `ctrl`: its 32 bytes below them. -/
def bucketAt (ctrl i : Nat) : BitVec 64 := BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (i + 1))

/-- The full buckets of a table of `mask + 1` buckets, by index: control byte below `0x80`. -/
def fullIdx (d : DataMem) (ctrl mask : Nat) : List Nat :=
  (List.range (mask + 1)).filter fun i ↦ byteAt d (BitVec.ofNat 64 ctrl) i < 0x80

/-- **The `HashMap<u32, Vec<RHint>>`** of control bytes `ctrl`, bucket mask `mask` and `items`
entries holds the model's `hints`: none in the empty singleton (`mask` `0`); else the control bytes
data memory, `items` buckets full, and the entries of the full buckets by index (each its `u32` key
and its `Vec<RHint>`) a permutation of `hints`. -/
def HintsAt (d : DataMem) (ctrl mask items : Nat) (hints : List (Nat × List RHint)) : Prop :=
  (mask = 0 → hints = [] ∧ items = 0) ∧
  (mask ≠ 0 → Mapped d (BitVec.ofNat 64 ctrl) (mask + 1) ∧ (fullIdx d ctrl mask).length = items ∧
    ∃ es : List (Nat × List RHint), es.Perm hints ∧ es.length = items ∧
      ∀ t (h : t < es.length),
        Mapped d (bucketAt ctrl ((fullIdx d ctrl mask).getD t 0)) 32 ∧
        u32At d (bucketAt ctrl ((fullIdx d ctrl mask).getD t 0)) 0 = es[t].1 ∧
        VecIn d (bucketAt ctrl ((fullIdx d ctrl mask).getD t 0)) 8 40 8 (RHintAt d) es[t].2)

/-! ## `bytecode.blocks` -/

/-- **`bytecode.blocks`' shape** (`Vec<Vec<(K, Vec<u16>)>>` of capacity `cap`, buffer `ptr`,
length `len`): each inner `Vec` (24 bytes) and each of its elements (32 bytes, the `Vec<u16>` at
`8`) data memory, no longer than its capacity, below `2^63`. -/
def BlocksShape (d : DataMem) (cap ptr len : Nat) : Prop :=
  len ≤ cap ∧ cap < 2 ^ 63 ∧ ∀ j < len,
    Mapped d (elemAddr ptr 24 j) 24 ∧ u64At d (elemAddr ptr 24 j) 16 ≤ u64At d (elemAddr ptr 24 j) 0 ∧
    u64At d (elemAddr ptr 24 j) 0 < 2 ^ 63 ∧ ∀ k < u64At d (elemAddr ptr 24 j) 16,
      Mapped d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) 32 ∧
      u64At d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) 24 ≤
        u64At d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) 8 ∧
      u64At d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) 8 < 2 ^ 63

/-! ## The blocks -/

/-- The `n` elements of `size` bytes from `ptr`, each's blocks `f`, in order. -/
def arrayBlocks (size ptr n : Nat) (f : BitVec 64 → List HeapBlock) : List HeapBlock :=
  (List.range n).flatMap fun j ↦ f (elemAddr ptr size j)

/-- The blocks of the `RHint` at `e`: `AllocArm`'s sizes, a witness hint's name, `Print`'s label. -/
def rhintBlocks (d : DataMem) (e : BitVec 64) : List HeapBlock :=
  match u32At d e 0 with
  | 4 => vecBlock 4 (u64At d e 16) (u64At d e 24)
  | 6 | 7 => vecBlock 1 (u64At d e 16) (u64At d e 24)
  | 15 => vecBlock 1 (u64At d e 8) (u64At d e 16)
  | _ => []

/-- The blocks of the bucket at `b`: its `RHint`s', then its `Vec`'s buffer. -/
def bucketBlocks (d : DataMem) (b : BitVec 64) : List HeapBlock :=
  arrayBlocks 40 (u64At d b 16) (u64At d b 24) (rhintBlocks d) ++ vecBlock 40 (u64At d b 8) (u64At d b 16)

/-- The blocks of the hint map: each full bucket's by index, then the table's (none for the empty
singleton). -/
def hintsBlocks (d : DataMem) (ctrl mask items : Nat) : List HeapBlock :=
  if mask = 0 then [] else
    ((fullIdx d ctrl mask).take items).flatMap (fun i ↦ bucketBlocks d (bucketAt ctrl i)) ++
      [(BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16)]

/-- The blocks of `bytecode.blocks`: for each inner `Vec`, its elements' `Vec<u16>`, then its
buffer; then the outer buffer. -/
def bytecodeBlocks (d : DataMem) (cap ptr len : Nat) : List HeapBlock :=
  arrayBlocks 24 ptr len (fun o ↦
      arrayBlocks 32 (u64At d o 8) (u64At d o 16) (fun e ↦ vecBlock 2 (u64At d e 8) (u64At d e 16)) ++
        vecBlock 32 (u64At d o 0) (u64At d o 8)) ++
    vecBlock 24 cap ptr

/-- The blocks of the `CompiledProgram` in the bytes `bs` (`0` to `128`), in its drop's order:
`prog`'s buffer, the hint map's (`fn_ranges` and `src_lines` own none). -/
def compiledBlocks (bs : List UInt8) (d : DataMem) : List HeapBlock :=
  vecBlock 48 (bsWord bs 0 8) (bsWord bs 8 8) ++
    hintsBlocks d (bsWord bs 72 8) (bsWord bs 80 8) (bsWord bs 96 8)

/-- The blocks `Program::new` adds (bytes `128` to `216`): the stacked bytecode's buffer,
`bytecode.blocks`'. -/
def stackedBlocks (bs : List UInt8) (d : DataMem) : List HeapBlock :=
  vecBlock 8 (bsWord bs 128 8) (bsWord bs 136 8) ++
    bytecodeBlocks d (bsWord bs 152 8) (bsWord bs 160 8) (bsWord bs 168 8)

/-- **The blocks a `Program` of bytes `bs` owns**, in its drop's order: the compiled program's,
then the stacked bytecode's and `bytecode.blocks`'. -/
def progBlocks (bs : List UInt8) (d : DataMem) : List HeapBlock :=
  compiledBlocks bs d ++ stackedBlocks bs d

/-! ## The program -/

/-- **A `CompiledProgram` of bytes `bs` holds the instructions `prog` and the hint map `hints`**
in `d` (bytes `0` to `120`; `main_frame` at `120` apart): its instructions; no function ranges nor
source lines; its hint map. -/
def CompiledAt (d : DataMem) (bs : List UInt8) (prog : List Op) (hints : List (Nat × List RHint)) :
    Prop :=
  bsWord bs 16 8 = prog.length ∧ VecBody d 48 8 (OpAt d) (bsWord bs 0 8) (bsWord bs 8 8) prog ∧
    bsWord bs 24 8 = 0 ∧ bsWord bs 40 8 = 0 ∧ bsWord bs 48 8 = 0 ∧ bsWord bs 64 8 = 0 ∧
    HintsAt d (bsWord bs 72 8) (bsWord bs 80 8) (bsWord bs 96 8) hints

/-- **The bytes `128` to `216` of a `Program` hold the stacked bytecode `stacked`** in `d`, as
`Program::new` writes them: the stacked words; `bytecode`'s blocks (`⌈len / 2^14⌉` of them, their
shape), length and IV. -/
def StackedAt (d : DataMem) (bs : List UInt8) (stacked : Array Nat) : Prop :=
  bsWord bs 144 8 = stacked.size ∧
    VecBody d 8 8 (fun a w ↦ u64At d a 0 = w) (bsWord bs 128 8) (bsWord bs 136 8) stacked.toList ∧
    bsWord bs 168 8 = (stacked.size + 2 ^ 14 - 1) / 2 ^ 14 ∧
    BlocksShape d (bsWord bs 152 8) (bsWord bs 160 8) (bsWord bs 168 8) ∧
    bsWord bs 176 8 = stacked.size ∧
    bs.drop 184 = LeanVM.Protocol.KeccakHash.digestBytes
      (LeanVM.Protocol.Verifier.fiatShamirIv (stacked.map ProverAsm.Model.Shim.kOf).toList)

/-- **A `Program` of bytes `bs` holds `p`** in `d`, its heap the blocks `bl` (its own, `progBlocks`):
its compiled program (`CompiledAt`), `main`'s frame, its stacked bytecode (`StackedAt`). -/
def ProgLayout (d : DataMem) (bs : List UInt8) (p : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) : Prop :=
  bl = progBlocks bs d ∧ CompiledAt d bs p.decoded.prog p.decoded.hints ∧
    bsWord bs 120 4 = p.decoded.mainFrame ∧ StackedAt d bs p.stacked

/-! ## The witness element -/

/-- A column `Vec<F192>` at `c` holding `vs`: each `F192`'s limbs `c0`, `c1`, `c2`. -/
def ColAt (d : DataMem) (c : BitVec 64) (vs : List E) : Prop :=
  VecIn d c 0 24 8 (fun a v ↦ u64At d a 0 = v.c0.lane.toNat ∧ u64At d a 8 = v.c1.lane.toNat ∧
    u64At d a 16 = v.c2.lane.toNat) vs

/-- **The witness element `(String, Vec<Vec<F192>>)` at `e`** holds `x`: its 48 bytes data memory,
the name's `String` at `0`, the columns' `Vec` at `24`. -/
def ElemAt (d : DataMem) (e : BitVec 64) (x : String × List (List E)) : Prop :=
  Mapped d e 48 ∧ StrIn d e 0 x.1 ∧ VecIn d e 24 24 8 (ColAt d) x.2

/-! ## Frames -/

/-- A word whose bytes agree. -/
theorem wordOf_agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Runtime.wordOf d' a n = ProverAsm.Runtime.wordOf d a n := by
  unfold ProverAsm.Runtime.wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

theorem addr_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Memory agreeing with `d` where `restrict d S` holds a byte. -/
theorem agree_of_restrict {d d' : DataMem} {S : List HeapBlock}
    (hS : ∀ b ∈ S, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    {a : BitVec 64} (h : ((restrict d S).get? a).isSome) : d'.get? a = d.get? a := by
  obtain ⟨b, hb, i, hi, rfl⟩ := restrict_mem h
  exact hS b hb i hi

/-- Where the restriction holds a byte, it is `d`'s. -/
theorem restrict_eq {d : DataMem} {S : List HeapBlock} {a : BitVec 64}
    (h : ((restrict d S).get? a).isSome) : (restrict d S).get? a = d.get? a := by
  rw [restrict_get?] at h ⊢
  cases hin : S.any fun b ↦ decide ((a - b.1).toNat < b.2) with
  | false => rw [hin] at h; simp at h
  | true => exact filter_true' _

/-- A word that `restrict d S` holds reads alike in memory agreeing with `d` on `S`. -/
theorem u64_of_restrict {d d' : DataMem} {S : List HeapBlock}
    (hS : ∀ b ∈ S, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    {a : BitVec 64} (hm : Mapped (restrict d S) a 8) :
    ProverAsm.Runtime.wordOf d' a 8 = ProverAsm.Runtime.wordOf (restrict d S) a 8 :=
  wordOf_agree fun i hi ↦ (agree_of_restrict hS (hm i hi)).trans (restrict_eq (hm i hi)).symm

/-- **The element's blocks read alike** in memory agreeing with `d` on its 48 bytes and its
blocks, where it holds a value. -/
theorem elemBlocks_congr {d d' : DataMem} {e : BitVec 64} {x : String × List (List E)}
    (h : ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x)
    (hS : ∀ b ∈ (e, 48) :: elemBlocks d e, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    elemBlocks d' e = elemBlocks d e := by
  have h48 : ∀ i < 48, d'.get? (e + BitVec.ofNat 64 i) = d.get? (e + BitVec.ofNat 64 i) :=
    hS (e, 48) List.mem_cons_self
  have hf : ∀ k < 6, fieldOf d' e k = fieldOf d e k := fun k hk ↦
    wordOf_agree fun i hi ↦ by rw [addr_add]; exact h48 _ (by omega)
  obtain ⟨-, -, hv, hlen, -, -, -, -, hcols⟩ := h
  -- The columns' headers: fields 0, 1 of each, held by the restriction.
  have hp : u64At (restrict d ((e, 48) :: elemBlocks d e)) e 32 = fieldOf d e 4 :=
    wordOf_agree fun i hi ↦ by
      rw [addr_add]; exact restrict_of_mem List.mem_cons_self (by omega) (by omega)
  have hcol : ∀ j < x.2.length, ∀ k < 2,
      fieldOf d' (BitVec.ofNat 64 (fieldOf d e 4) + BitVec.ofNat 64 (24 * j)) k =
        fieldOf d (BitVec.ofNat 64 (fieldOf d e 4) + BitVec.ofNat 64 (24 * j)) k := by
    intro j hj k hk
    have hm := (hcols j hj).1
    simp only [elemAddr, show (24 : Nat) + 8 = 32 from rfl, hp] at hm
    have hm' : Mapped (restrict d ((e, 48) :: elemBlocks d e))
        (BitVec.ofNat 64 (fieldOf d e 4) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * k)) 8 :=
      fun i hi ↦ by rw [addr_add]; exact hm _ (by omega)
    exact (u64_of_restrict hS hm').trans (u64_of_restrict (d' := d) (fun _ _ _ _ ↦ rfl) hm').symm
  have hl : fieldOf d e 5 = x.2.length := by
    rw [← hlen]
    exact (wordOf_agree fun i hi ↦ by
      rw [addr_add]; exact restrict_of_mem List.mem_cons_self (by omega) (by omega)).symm
  unfold elemBlocks innerBlocks
  rw [hf 0 (by omega), hf 1 (by omega), hf 3 (by omega), hf 4 (by omega), hf 5 (by omega)]
  congr 2
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj' : j < x.2.length := by
    rw [← hl]; simpa using (List.mem_range'.mp hj)
  rw [hcol j hj' 0 (by omega), hcol j hj' 1 (by omega)]

/-- **`ProgramRepr`'s instance**: the pinned build's `Program` (`ProgLayout`) and witness element
(`ElemAt`), each read through the restriction of memory to its own bytes and blocks. -/
def shimRepr : ProgramRepr where
  progOf d bs p bl := ProgLayout (restrict d bl) bs p bl
  progOf_frame h hb := by
    rw [restrict_congr hb]
    exact h
  witnessElem d e x := ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x
  witnessElem_frame {d d' e x} h h48 hbl := by
    have hS : ∀ b ∈ (e, 48) :: elemBlocks d e, ∀ i < b.2,
        d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := by
      intro b hb i hi
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h48 i hi
      · exact hbl b hb i hi
    show ElemAt (restrict d' ((e, 48) :: elemBlocks d' e)) e x
    rw [elemBlocks_congr h hS, restrict_congr hS]
    exact h

end

#guard_axioms shimRepr
#guard_axioms elemBlocks_congr
#guard_axioms restrict_congr

end ProverAsm.Model.End.Repr
