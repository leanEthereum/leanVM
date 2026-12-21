module

public import Spec.Prover.Prove
public import Spec.Prover.Execute
public import Bridge.Elf.X64.Basic
public import Bridge.Elf.X64.Spec.Mem

/-!
# The byte layouts of the prover's entry points

`leanvm_prover_prove` and `leanvm_prover_execute` (the pinned shim,
`formal/Bridge/rustc_prover/shim`) take one pointer to their Rust arguments (`Args`) and one to
their Rust result. This module states, for each Rust value they read or write, which bytes of
memory hold which Lean value. Every offset is the pinned compiler's (Rust 1.99.1 at the pinned
flags): `-Zprint-type-sizes` on the shim and on
`isa` gives the field order of each struct and enum, and the pinned assembly the niche values of the
results (`leanvm_prover_prove`, `cpu::prove`, `cpu::prove_execution`).

Each predicate takes the region `R` that the bytes it reads must lie in: the end statements take `R`
apart from every byte the entry may write.

- Scalars: `NatAt R d a n v`, the `n` bytes from `a` hold `v` little-endian; `KAt`, `F192At` (`E`'s
  three limbs, `repr(C)`), `OffAt` (an offset `n` as `u32`, the operand `g^n`).
- `Vec<T>` (`VecAt`): the capacity at `0`, the buffer's address at `8`, the length at `16`;
  `String` (`StringAt`) is a `Vec<u8>` of the string's UTF-8 bytes; a slice (`SliceAt`) is its
  address and its length.
- The witness streams (`WitnessEntryAt`): `(String, Vec<Vec<F192>>)`, the name at `0`, the entries
  at `24`.
- An instruction (`OpAt`): `isa::Op`, 48 bytes, its variant in byte `0`.
- A hint (`HintAt`): `isa::RHint`, 40 bytes, its variant in the `u32` at `0`.
- The hints (`HintsAt`): `HashMap<u32, Vec<RHint>>`, a `hashbrown` table of `(u32, Vec<RHint>)`
  buckets, 32 bytes each, below its control bytes.
- The program (`ProgramAt`): `isa::Program`, its `CompiledProgram` at `0`, its stacked bytecode at
  `128`, its `verifier::Bytecode` at `152`.
- The arguments (`ArgsAt`): `Args`, 80 bytes.
-/

namespace ProverAsm.Statement

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Prover.Exec LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Scalars -/

/-- The address `k` bytes after `a`. -/
abbrev at' (a : BitVec 64) (k : Nat) : BitVec 64 := a + BitVec.ofNat 64 k

/-- The `n`-byte little-endian encoding of `v`. -/
def leBytes (n v : Nat) : List UInt8 := (List.range n).map fun i ↦ UInt8.ofNat (v / 256 ^ i % 256)

/-- The `bs.length` bytes from `a` hold `bs` and lie in `R`. -/
def BytesIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop :=
  BytesAt d a bs ∧ ∀ i < bs.length, R (at' a i)

/-- The `n` bytes from `a`, in `R`, hold `v < 256^n`, little-endian. -/
def NatAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (n v : Nat) : Prop :=
  v < 256 ^ n ∧ BytesIn R d a (leBytes n v)

/-- A `bool`: the byte `0` or `1`. -/
def BoolAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (b : Bool) : Prop :=
  NatAt R d a 1 b.toNat

/-- A `K` word: its lane, 8 bytes. -/
def KAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (x : K) : Prop :=
  NatAt R d a 8 x.lane.toNat

/-- An `F192` (`primitives::field::F192`, `repr(C)`): the limbs `c0`, `c1`, `c2` at `0`, `8`,
`16`. -/
def F192At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (x : E) : Prop :=
  KAt R d a x.c0 ∧ KAt R d (at' a 8) x.c1 ∧ KAt R d (at' a 16) x.c2

/-- An instruction's offset (`isa::Off`, a `u32`): the `u32` `n` whose g-power `g^n` is the operand
`o`. -/
def OffAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (o : K) : Prop :=
  ∃ n, NatAt R d a 4 n ∧ o = g ^ n

/-! ## Vectors, strings and slices -/

/-- The `xs.length` elements of `size` bytes from `ptr`, element `i` at `ptr + size · i` as `elem`
says, the buffer not wrapping around. -/
def ElemsAt {α : Type} (size : Nat) (elem : DataMem → BitVec 64 → α → Prop) (d : DataMem)
    (ptr : Nat) (xs : List α) : Prop :=
  ptr + size * xs.length ≤ 2 ^ 64 ∧
    ∀ i (h : i < xs.length), elem d (BitVec.ofNat 64 (ptr + size * i)) xs[i]

/-- A slice `&[T]` given by its address `ptr`: nonzero and aligned to `align`, its elements as
`ElemsAt`. -/
def SliceAt {α : Type} (size align : Nat) (elem : DataMem → BitVec 64 → α → Prop) (d : DataMem)
    (ptr : Nat) (xs : List α) : Prop :=
  ptr ≠ 0 ∧ ptr % align = 0 ∧ ElemsAt size elem d ptr xs

/-- A `Vec<T>` at `a` holding `xs`: the capacity at `0` (at least the length, below `2^63`, the
niche its enclosing enums use), the buffer's address at `8`, the length at `16`, the buffer a slice
of `xs`. -/
def VecAt {α : Type} (R : BitVec 64 → Prop) (size align : Nat)
    (elem : DataMem → BitVec 64 → α → Prop) (d : DataMem) (a : BitVec 64) (xs : List α) : Prop :=
  ∃ cap ptr, NatAt R d a 8 cap ∧ NatAt R d (at' a 8) 8 ptr ∧ NatAt R d (at' a 16) 8 xs.length ∧
    xs.length ≤ cap ∧ cap < 2 ^ 63 ∧ SliceAt size align elem d ptr xs

/-- A `String` holding `s`: a `Vec<u8>` of its UTF-8 bytes. -/
def StringAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (s : String) : Prop :=
  VecAt R 1 1 (fun d p b ↦ BytesIn R d p [b]) d a s.toUTF8.toList

/-! ## The witness streams -/

/-- A witness stream, `(String, Vec<Vec<F192>>)`: its name at `0`, its entries at `24`, each a
`Vec<F192>`. -/
def WitnessEntryAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (w : String × List (List E)) : Prop :=
  StringAt R d a w.1 ∧ VecAt R 24 8 (VecAt R 24 8 (F192At R)) d (at' a 24) w.2

/-! ## Instructions -/

/-- `isa::DerefMode`'s byte: `Cell`, `Pc`, `Fp` in that order. -/
def derefModeByte : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- `isa::KeccakFlags`, 7 bytes: `in_odd`, `out_odd`, `val`, `state`, `two`, then `place`, an
`Option<u8>` (its tag byte, then the byte offset `2c` of a placed write `c`). -/
def KeccakFlagsAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (f : KeccakFlags) : Prop :=
  BoolAt R d a f.odd ∧ BoolAt R d (at' a 1) f.outOdd ∧ BoolAt R d (at' a 2) f.val ∧
    BoolAt R d (at' a 3) f.state ∧ BoolAt R d (at' a 4) f.two ∧
    match f.place with
    | none => NatAt R d (at' a 5) 1 0
    | some c => NatAt R d (at' a 5) 1 1 ∧ NatAt R d (at' a 6) 1 (2 * c.val)

/-- An instruction, `isa::Op`: its variant in byte `0` (`Xor`, `Mul`, `Set`, `Deref`, `Jump`,
`Keccak` in that order), its offsets as `u32`s from byte `4`, a `Set`'s immediate at `8`, a
`Deref`'s mode in byte `1`, a `Keccak`'s flags from byte `1` and its offsets `m` from `8`, `tail`,
`b8`, `cap`, `out` from `24`, `x` from `40`. -/
def OpAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : LeanIsaInstruction → Prop
  | .xor oA oB oC => NatAt R d a 1 0 ∧ OffAt R d (at' a 4) oA ∧ OffAt R d (at' a 8) oB ∧
      OffAt R d (at' a 12) oC
  | .mulNative oA oB oC => NatAt R d a 1 1 ∧ OffAt R d (at' a 4) oA ∧ OffAt R d (at' a 8) oB ∧
      OffAt R d (at' a 12) oC
  | .setConstant o k => NatAt R d a 1 2 ∧ OffAt R d (at' a 4) o ∧ F192At R d (at' a 8) k
  | .deref o1 o2 o3 mode => NatAt R d a 1 3 ∧ NatAt R d (at' a 1) 1 (derefModeByte mode) ∧
      OffAt R d (at' a 4) o1 ∧ OffAt R d (at' a 8) o2 ∧ OffAt R d (at' a 12) o3
  | .jump oc od of => NatAt R d a 1 4 ∧ OffAt R d (at' a 4) oc ∧ OffAt R d (at' a 8) od ∧
      OffAt R d (at' a 12) of
  | .keccak om otail ob8 ocap oout ox flags => NatAt R d a 1 5 ∧
      KeccakFlagsAt R d (at' a 1) flags ∧
      (∀ j : Fin 4, OffAt R d (at' a (8 + 4 * j.val)) (om j)) ∧ OffAt R d (at' a 24) otail ∧
      OffAt R d (at' a 28) ob8 ∧ OffAt R d (at' a 32) ocap ∧ OffAt R d (at' a 36) oout ∧
      ∀ j : Fin 2, OffAt R d (at' a (40 + 4 * j.val)) (ox j)

/-! ## Hints -/

/-- A `u32`. -/
abbrev U32At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  NatAt R d a 4 n

/-- `isa::BitsDest`, 8 bytes: its variant in the `u32` at `0` (`Stack`, `Heap`), its offset at
`4`. -/
def BitsDestAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : BitsDest → Prop
  | .stack base => U32At R d a 0 ∧ U32At R d (at' a 4) base
  | .heap ptr => U32At R d a 1 ∧ U32At R d (at' a 4) ptr

/-- An `Option<u32>`, 8 bytes: its tag in the `u32` at `0`, the value at `4`. -/
def OptU32At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : Option Nat → Prop
  | none => U32At R d a 0
  | some n => U32At R d a 1 ∧ U32At R d (at' a 4) n

/-- A hint, `isa::RHint`, 40 bytes: its variant in the `u32` at `0`, in the order `FrameAddress`,
`AllocFrames`, `Alloc`, `AllocDyn`, `AllocArm`, `CellAddress`, `WitnessStack`, `WitnessHeap`,
`Log2Ceil`, `BitDecompose`, `BitDecomposeExp`, `DigitDecomposeExp`, `WindowsExp`, `FieldLimbs`,
`Inverse`, `Print`; its fields at the pinned compiler's offsets. A `Print` hint has no `Hint`: the
statement's executor has no print. -/
def HintAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : Hint → Prop
  | .frameAddress offset => U32At R d a 0 ∧ U32At R d (at' a 4) offset
  | .allocFrames ptr size stop startInverse tail => U32At R d a 1 ∧ U32At R d (at' a 4) ptr ∧
      U32At R d (at' a 8) size ∧ U32At R d (at' a 12) stop ∧ U32At R d (at' a 16) tail ∧
      KAt R d (at' a 24) startInverse
  | .alloc ptr size => U32At R d a 2 ∧ U32At R d (at' a 4) ptr ∧ U32At R d (at' a 8) size
  | .allocDyn ptr size => U32At R d a 3 ∧ U32At R d (at' a 4) ptr ∧ U32At R d (at' a 8) size
  | .allocArm ptr sel sizes => U32At R d a 4 ∧ U32At R d (at' a 4) ptr ∧
      U32At R d (at' a 8) sel ∧ VecAt R 4 4 (U32At R) d (at' a 16) sizes
  | .cellAddress ptr cell => U32At R d a 5 ∧ U32At R d (at' a 4) ptr ∧ U32At R d (at' a 8) cell
  | .witnessStack stream base len => U32At R d a 6 ∧ U32At R d (at' a 4) base ∧
      U32At R d (at' a 8) len ∧ StringAt R d (at' a 16) stream
  | .witnessHeap stream ptr lo len => U32At R d a 7 ∧ U32At R d (at' a 4) ptr ∧
      U32At R d (at' a 8) lo ∧ U32At R d (at' a 12) len ∧ StringAt R d (at' a 16) stream
  | .log2Ceil bits dst nbits floor => U32At R d a 8 ∧ U32At R d (at' a 4) dst ∧
      U32At R d (at' a 8) nbits ∧ U32At R d (at' a 12) floor ∧ BitsDestAt R d (at' a 16) bits
  | .bitDecompose value bits nbits => U32At R d a 9 ∧ U32At R d (at' a 4) value ∧
      U32At R d (at' a 8) nbits ∧ BitsDestAt R d (at' a 12) bits
  | .bitDecomposeExp value bits nbits => U32At R d a 10 ∧ U32At R d (at' a 4) value ∧
      U32At R d (at' a 8) nbits ∧ BitsDestAt R d (at' a 12) bits
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => U32At R d a 11 ∧
      U32At R d (at' a 4) value ∧ U32At R d (at' a 8) nbits ∧ U32At R d (at' a 12) ndigits ∧
      U32At R d (at' a 16) digitBits ∧ U32At R d (at' a 20) start ∧
      BitsDestAt R d (at' a 24) dst ∧ OptU32At R d (at' a 32) startCell
  | .windowsExp value dest pos start width count => U32At R d a 12 ∧ U32At R d (at' a 4) value ∧
      U32At R d (at' a 8) pos ∧ U32At R d (at' a 12) start ∧ U32At R d (at' a 16) width ∧
      U32At R d (at' a 20) count ∧ BitsDestAt R d (at' a 24) dest
  | .fieldLimbs value base len => U32At R d a 13 ∧ U32At R d (at' a 4) value ∧
      U32At R d (at' a 8) base ∧ U32At R d (at' a 12) len
  | .inverse value dst => U32At R d a 14 ∧ U32At R d (at' a 4) value ∧ U32At R d (at' a 8) dst

/-- `hashbrown`'s control byte of an empty bucket. -/
def ctrlEmpty : Nat := 0xFF

/-- The hints, `HashMap<u32, Vec<RHint>>` at `a`, 48 bytes: its `RawTableInner` (the control
bytes' address at `0`, the bucket mask at `8`, the items at `24`) then its `RandomState`. It holds
`hs`, each a pc and its hints, in some order: either the empty singleton table (mask `0`, sixteen
empty control bytes, no item), or `b = mask + 1` buckets, a power of two, bucket `i` the 32 bytes
below `ctrl - 32 i` (its pc at `0`, its `Vec<RHint>` at `8`), full exactly when control byte `i` is
below `0x80`, the `16` trailing control bytes `b + j` repeating byte `j` for `j < b` and empty
after, and the full buckets holding `hs`. -/
def HintsAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (hs : List (Nat × List Hint)) :
    Prop :=
  ∃ ctrl mask : Nat, NatAt R d a 8 ctrl ∧ NatAt R d (at' a 8) 8 mask ∧
    NatAt R d (at' a 24) 8 hs.length ∧
    ((hs = [] ∧ mask = 0 ∧ BytesIn R d (BitVec.ofNat 64 ctrl) (List.replicate 16 255)) ∨
     (∃ (b : Nat) (bytes : List Nat) (full : List (Nat × Nat × List Hint)),
        b = mask + 1 ∧ (∃ k, b = 2 ^ k) ∧ 32 * b ≤ ctrl ∧ ctrl + b + 16 ≤ 2 ^ 64 ∧
        bytes.length = b ∧
        (∀ i < b, NatAt R d (at' (BitVec.ofNat 64 ctrl) i) 1 (bytes.getD i 0)) ∧
        (∀ j < 16, NatAt R d (at' (BitVec.ofNat 64 ctrl) (b + j)) 1 (bytes.getD j ctrlEmpty)) ∧
        (∀ i < b, (bytes.getD i 0 < 0x80 ↔ ∃ e ∈ full, e.1 = i)) ∧
        (∀ e ∈ full, e.1 < b ∧
          U32At R d (BitVec.ofNat 64 (ctrl - 32 * (e.1 + 1))) e.2.1 ∧
          VecAt R 40 8 (HintAt R) d (BitVec.ofNat 64 (ctrl - 32 * (e.1 + 1) + 8)) e.2.2) ∧
        (full.map (·.1)).Nodup ∧ (full.map (·.2)).Perm hs))

/-! ## The program and the arguments -/

/-- `(String, u32, u32)`, 32 bytes: a function's name, entry and length (`fn_ranges`). -/
def FnRangeAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (f : String × Nat × Nat) :
    Prop :=
  StringAt R d a f.1 ∧ U32At R d (at' a 24) f.2.1 ∧ U32At R d (at' a 28) f.2.2

/-- The program, `isa::Program` at `a`: its `CompiledProgram` at `0` (the instructions `prog` at
`0`, `fn_ranges` at `24`, `src_lines` at `48`, the hints at `72`, `main_frame` at `120`), the
stacked bytecode at `128` (`bytecodeWords`), and its `verifier::Bytecode` at `152`, whose
Fiat-Shamir IV at `184` is `fiatShamirIv` of the bytecode. The names and source lines, read only to
name a fault's site, are any; the `Bytecode`'s blocks, which the prover does not read, are any
bytes. -/
def ProgramAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (prog : LeanIsaProgram)
    (adv : Advice) : Prop :=
  VecAt R 48 8 (OpAt R) d a ((List.finRange (2 ^ prog.logSize)).map prog.instructions) ∧
    (∃ fns, VecAt R 32 8 (FnRangeAt R) d (at' a 24) fns) ∧
    (∃ lines, VecAt R 4 4 (U32At R) d (at' a 48) lines) ∧
    HintsAt R d (at' a 72) adv.hints ∧ U32At R d (at' a 120) adv.mainFrame ∧
    VecAt R 8 8 (KAt R) d (at' a 128) (bytecodeWords prog) ∧
    BytesIn R d (at' a 184) (digestBytes (fiatShamirIv (bytecodeWords prog)))

/-- The arguments, `Args` at `a`, 80 bytes: the program's address at `0`, the witness streams'
slice at `8` (address) and `16` (length), the public input's two words at `24` and `48`, the rate
`log_inv_rate` at `72`. -/
def ArgsAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (progPtr : BitVec 64)
    (streams : List (String × List (List E))) (input : PublicInput) (rho : Nat) : Prop :=
  NatAt R d a 8 progPtr.toNat ∧
    (∃ ptr, NatAt R d (at' a 8) 8 ptr ∧ NatAt R d (at' a 16) 8 streams.length ∧
      SliceAt 48 8 (WitnessEntryAt R) d ptr streams) ∧
    F192At R d (at' a 24) input.word0 ∧ F192At R d (at' a 48) input.word1 ∧
    NatAt R d (at' a 72) 8 rho

end

end ProverAsm.Statement
