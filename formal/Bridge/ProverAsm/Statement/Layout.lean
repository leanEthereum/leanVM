module

public import Spec.Prover.Prove
public import Spec.Prover.Execute
public import Bridge.Elf.X64.Basic
public import Bridge.Elf.X64.Spec.Mem

/-!
# The byte layouts of the prover's entry points

`leanvm_prover_prove` and `leanvm_prover_execute` (the pinned shim,
`formal/Bridge/rustc_prover/shim`, its C header in `formal/Bridge/rustc_prover/README.md`) take a
flat input of little-endian 64-bit words and write into a buffer the caller gives. This module
states which words spell which input (`InputAt`), what the output's struct holds (`OutputAt`), and
the words an execution is written as (`executionWords`).

- Words and bytes: `NatAt R d a n v`, the `n` bytes from `a`, in the region `R`, hold `v`
  little-endian; `WordsAt`, consecutive words.
- The input (`struct leanvm_prover_input`, 24 words): eight areas, each a pointer and a count below
  `2^32` (a nonzero count needs a nonzero pointer, 8-byte aligned for words), `main`'s frame, the
  public input's six words and the rate. `Areas` is their contents, `Encodes x A` that they spell
  the input `x`: the instructions as records of 12 words (`OpRec`), the hints as records of 11
  words by pc ascending (`HintRec`), the `AllocArm` sizes, the names, the streams, their entries'
  value counts and their values. Unused words are zero.
- The output (`struct leanvm_prover_output`, 4 words): the buffer's address and capacity, which the
  entries read, then the result's length and a fault's pc, which they write.

The Rust layouts of the prover's internal values (`Vec`, `cpu::Memory`), which
`Bridge.ProverAsm.Statement.Stages` uses, are here too: they are the pinned compiler's
(`-Zprint-type-sizes` on the pinned build).
-/

namespace ProverAsm.Statement

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Prover.Exec LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Words and bytes -/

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

/-- A `u32`. -/
abbrev U32At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  NatAt R d a 4 n

/-- A word, `uint64_t`. -/
abbrev WordAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (w : Nat) : Prop :=
  NatAt R d a 8 w

/-- The words `ws` from `a`, not wrapping around. -/
def WordsAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (ws : List Nat) : Prop :=
  a.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ ∀ i (h : i < ws.length), WordAt R d (at' a (8 * i)) ws[i]

/-- A `K` word: its lane, 8 bytes. -/
def KAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (x : K) : Prop :=
  NatAt R d a 8 x.lane.toNat

/-- An `F192` (`primitives::field::F192`, `repr(C)`): the limbs `c0`, `c1`, `c2` at `0`, `8`,
`16`. -/
def F192At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (x : E) : Prop :=
  KAt R d a x.c0 ∧ KAt R d (at' a 8) x.c1 ∧ KAt R d (at' a 16) x.c2

/-- The three words of an `E` word: `c0`, `c1`, `c2`. -/
def limbWords (x : E) : List Nat := [x.c0.lane.toNat, x.c1.lane.toNat, x.c2.lane.toNat]

/-! ## Rust's vectors and memory, for the stages' layouts -/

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

/-- The cells of a page, `cpu::execute::PAGE`. -/
def pageCells : Nat := 2 ^ 16

/-- A memory image of `2^κ` cells (`cpu::Memory`, 32 bytes at `a`): its pages, a `Vec` of page
addresses at `0`, each `2^16` cells of 32 bytes, a cell's word its first 24 (`execute::Cell`,
`repr(C)`), and its length `2^κ` at `24`. A cell past the last page holds `0`. -/
def MemoryAt (d : DataMem) (a : BitVec 64) (κ : Nat) (img : MemoryImage κ) : Prop :=
  NatAt (fun _ ↦ True) d (at' a 24) 8 (2 ^ κ) ∧
    ∃ pages : List Nat, VecAt (fun _ ↦ True) 8 8 (fun d p v ↦ NatAt (fun _ ↦ True) d p 8 v) d a
        pages ∧
      ∀ i : Fin (2 ^ κ),
        match pages[i.val / pageCells]? with
        | some page =>
          F192At (fun _ ↦ True) d (BitVec.ofNat 64 (page + 32 * (i.val % pageCells))) (img i)
        | none => img i = 0

/-! ## The input's records -/

/-- `n` zero words. -/
def zeros (n : Nat) : List Nat := List.replicate n 0

/-- An offset `n`, a word below `2^32`, whose g-power is the operand `o`. -/
def OffWord (n : Nat) (o : K) : Prop := n < 2 ^ 32 ∧ o = g ^ n

/-- A `DEREF`'s mode word: `0` cell, `1` pc, `2` fp. -/
def derefModeWord : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- **An instruction record**, 12 words: the tag (`0` XOR, `1` MUL, `2` SET, `3` DEREF, `4` JUMP,
`5` KECCAK), then the operands, offsets as their exponents: `XOR`, `MUL`, `JUMP` their three
offsets; `SET` its offset and the immediate's three words; `DEREF` its three offsets and its mode;
`KECCAK` its offsets `m`, `tail`, `b8`, `cap`, `out`, `x` and its flags' bytecode word
(`keccakFlagWord`). The words after the operands are zero. -/
def OpRec (rec : List Nat) : LeanIsaInstruction → Prop
  | .xor a b c => ∃ na nb nc, OffWord na a ∧ OffWord nb b ∧ OffWord nc c ∧
      rec = [0, na, nb, nc] ++ zeros 8
  | .mulNative a b c => ∃ na nb nc, OffWord na a ∧ OffWord nb b ∧ OffWord nc c ∧
      rec = [1, na, nb, nc] ++ zeros 8
  | .setConstant o k => ∃ n, OffWord n o ∧ rec = [2, n] ++ limbWords k ++ zeros 7
  | .deref o1 o2 o3 mode => ∃ n1 n2 n3, OffWord n1 o1 ∧ OffWord n2 o2 ∧ OffWord n3 o3 ∧
      rec = [3, n1, n2, n3, derefModeWord mode] ++ zeros 7
  | .jump oc od of => ∃ nc nd nf, OffWord nc oc ∧ OffWord nd od ∧ OffWord nf of ∧
      rec = [4, nc, nd, nf] ++ zeros 8
  | .keccak om otail ob8 ocap oout ox flags =>
      ∃ (m : Fin 4 → Nat) (nt nb nc no : Nat) (nx : Fin 2 → Nat),
        (∀ j, OffWord (m j) (om j)) ∧ OffWord nt otail ∧ OffWord nb ob8 ∧ OffWord nc ocap ∧
        OffWord no oout ∧ (∀ j, OffWord (nx j) (ox j)) ∧
        rec = [5, m 0, m 1, m 2, m 3, nt, nb, nc, no, nx 0, nx 1, (keccakFlagWord flags).lane.toNat]

/-- A `BitsDest`'s two words: `0` stack or `1` heap, then the offset. -/
def bitsDestWords : BitsDest → List Nat
  | .stack base => [0, base]
  | .heap ptr => [1, ptr]

/-- A hint's kind, in `isa::RHint`'s order (`15`, `Print`, has no `Hint`). -/
def hintKind : Hint → Nat
  | .frameAddress .. => 0
  | .allocFrames .. => 1
  | .alloc .. => 2
  | .allocDyn .. => 3
  | .allocArm .. => 4
  | .cellAddress .. => 5
  | .witnessStack .. => 6
  | .witnessHeap .. => 7
  | .log2Ceil .. => 8
  | .bitDecompose .. => 9
  | .bitDecomposeExp .. => 10
  | .digitDecomposeExp .. => 11
  | .windowsExp .. => 12
  | .fieldLimbs .. => 13
  | .inverse .. => 14

/-- A hint's fields as words, in `isa::RHint`'s order, a stream's name as its index in `names`: a
`BitsDest` two words, `AllocFrames`' `start_inverse` its lane, `AllocArm`'s sizes their count, an
optional start cell two words (`0, 0` for none, `1, c` for `c`). -/
def HintFields (names : List String) (p : List Nat) : Hint → Prop
  | .frameAddress offset => p = [offset]
  | .allocFrames ptr size stop startInverse tail =>
      p = [ptr, size, stop, startInverse.lane.toNat, tail]
  | .alloc ptr size => p = [ptr, size]
  | .allocDyn ptr size => p = [ptr, size]
  | .allocArm ptr sel sizes => p = [ptr, sel, sizes.length]
  | .cellAddress ptr cell => p = [ptr, cell]
  | .witnessStack stream base len => ∃ i, names[i]? = some stream ∧ p = [i, base, len]
  | .witnessHeap stream ptr lo len => ∃ i, names[i]? = some stream ∧ p = [i, ptr, lo, len]
  | .log2Ceil bits dst nbits floor => p = bitsDestWords bits ++ [dst, nbits, floor]
  | .bitDecompose value bits nbits => p = [value] ++ bitsDestWords bits ++ [nbits]
  | .bitDecomposeExp value bits nbits => p = [value] ++ bitsDestWords bits ++ [nbits]
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      p = [value] ++ bitsDestWords dst ++ [nbits, ndigits, digitBits, start] ++
        (match startCell with
          | none => [0, 0]
          | some c => [1, c])
  | .windowsExp value dest pos start width count =>
      p = [value] ++ bitsDestWords dest ++ [pos, start, width, count]
  | .fieldLimbs value base len => p = [value, base, len]
  | .inverse value dst => p = [value, dst]

/-- The field a hint holds as a whole word: `AllocFrames`' `start_inverse`, its fourth. -/
def hintWideField : Hint → Option Nat
  | .allocFrames .. => some 3
  | _ => none

/-- **A hint record**, 11 words: the pc, the kind, the fields (`HintFields`), each below `2^32` but
a wide one, then zeros. -/
def HintRec (names : List String) (rec : List Nat) (pc : Nat) (h : Hint) : Prop :=
  ∃ p, HintFields names p h ∧ p.length ≤ 9 ∧
    (∀ j (hj : j < p.length), hintWideField h = some j ∨ p[j] < 2 ^ 32) ∧
    rec = pc :: hintKind h :: p ++ zeros (9 - p.length)

/-- An `AllocArm` hint's sizes, which the `arm_sizes` area holds; none for another hint. -/
def hintArmSizes : Hint → List Nat
  | .allocArm _ _ sizes => sizes
  | _ => []

/-- The hints, a pc and a hint each, in the order of `hs`'s pcs and each pc's list. -/
def hintList (hs : List (Nat × List Hint)) : List (Nat × Hint) :=
  hs.flatMap fun e ↦ e.2.map (e.1, ·)

/-- `as` and `bs` have one length and `r` relates their entries in place. -/
def AllPairs {α β : Type} (r : α → β → Prop) (as : List α) (bs : List β) : Prop :=
  as.length = bs.length ∧ ∀ i (h : i < as.length) (h' : i < bs.length), r as[i] bs[i]

/-! ## The input -/

/-- What a prove or an execute is called on: the program, its advice, the public input and the
rate `2^-rho` (read by `prove` only). -/
structure Input where
  prog : LeanIsaProgram
  adv : Advice
  input : PublicInput
  rho : Nat

/-- The contents of the input's areas and words. -/
structure Areas where
  /-- The instruction records, 12 words each. -/
  instructions : List (List Nat)
  /-- The hint records, 11 words each. -/
  hints : List (List Nat)
  armSizes : List Nat
  /-- The names, whose UTF-8 bytes and byte counts are two areas. -/
  names : List String
  /-- The stream records: a name's index and an entry count. -/
  streams : List (Nat × Nat)
  /-- Each entry's value count. -/
  entries : List Nat
  values : List E

/-- **The areas spell the input `x`**: the instructions pc by pc; the nonempty hint lists, in an
order whose pcs ascend, as records, and every `AllocArm`'s sizes (each below `2^32`) in hint order;
the streams in order, each its name's index and its entry count, then every entry's value count and
every value. -/
def Encodes (x : Input) (A : Areas) : Prop :=
  AllPairs OpRec A.instructions
      ((List.finRange (2 ^ x.prog.logSize)).map x.prog.instructions) ∧
    (∃ hs : List (Nat × List Hint), hs.Perm (x.adv.hints.filter (!·.2.isEmpty)) ∧
      (hs.map (·.1)).Pairwise (· < ·) ∧
      AllPairs (fun rec e ↦ HintRec A.names rec e.1 e.2) A.hints (hintList hs) ∧
      A.armSizes = (hintList hs).flatMap (hintArmSizes ·.2)) ∧
    (∀ s ∈ A.armSizes, s < 2 ^ 32) ∧
    AllPairs (fun r s ↦ A.names[r.1]? = some s.1 ∧ r.2 = s.2.length) A.streams x.adv.streams ∧
    A.entries = x.adv.streams.flatMap (·.2.map List.length) ∧
    A.values = x.adv.streams.flatMap (·.2.flatten)

/-- An area of words at `ptr`: its count below `2^32`, and if nonzero, a nonzero 8-byte aligned
pointer to the words `ws`. -/
def WordArea (R : BitVec 64 → Prop) (d : DataMem) (ptr count : Nat) (ws : List Nat) : Prop :=
  count < 2 ^ 32 ∧ (count ≠ 0 → ptr ≠ 0 ∧ ptr % 8 = 0 ∧ WordsAt R d (BitVec.ofNat 64 ptr) ws)

/-- An area of bytes at `ptr`: its count below `2^32`, and if nonzero, a nonzero pointer to the
bytes `bs`, not wrapping around. -/
def ByteArea (R : BitVec 64 → Prop) (d : DataMem) (ptr : Nat) (bs : List UInt8) : Prop :=
  bs.length < 2 ^ 32 ∧
    (bs ≠ [] → ptr ≠ 0 ∧ ptr + bs.length ≤ 2 ^ 64 ∧ BytesIn R d (BitVec.ofNat 64 ptr) bs)

/-- The public input's six words: word 0's `c0`, `c1`, `c2`, then word 1's. -/
def publicInputWords (p : PublicInput) : List Nat := limbWords p.word0 ++ limbWords p.word1

/-- The names' UTF-8 bytes, one after another. -/
def nameBytes (names : List String) : List UInt8 := names.flatMap (·.toUTF8.toList)

/-- **The input `x` at `inp`** (`struct leanvm_prover_input`): its 24 words, nonzero and 8-byte
aligned, the eight areas they name, and the areas' contents `A` spelling `x` (`Encodes`); `main`'s
frame below `2^32`; the rate the word `rho`. Every byte read lies in `R`. -/
def InputAt (R : BitVec 64 → Prop) (d : DataMem) (inp : BitVec 64) (x : Input) : Prop :=
  inp ≠ 0 ∧ inp.toNat % 8 = 0 ∧ x.adv.mainFrame < 2 ^ 32 ∧
    ∃ (A : Areas) (pI pH pA pNB pNL pS pE pV : Nat), Encodes x A ∧
      WordsAt R d inp
        ([pI, A.instructions.length, pH, A.hints.length, pA, A.armSizes.length,
          pNB, (nameBytes A.names).length, pNL, A.names.length, pS, A.streams.length,
          pE, A.entries.length, pV, A.values.length, x.adv.mainFrame] ++
          publicInputWords x.input ++ [x.rho]) ∧
      WordArea R d pI A.instructions.length A.instructions.flatten ∧
      WordArea R d pH A.hints.length A.hints.flatten ∧
      WordArea R d pA A.armSizes.length A.armSizes ∧
      ByteArea R d pNB (nameBytes A.names) ∧
      WordArea R d pNL A.names.length (A.names.map (·.toUTF8.size)) ∧
      WordArea R d pS A.streams.length (A.streams.flatMap fun r ↦ [r.1, r.2]) ∧
      WordArea R d pE A.entries.length A.entries ∧
      WordArea R d pV A.values.length (A.values.flatMap limbWords)

/-! ## The output -/

/-- **The output's struct at `outp`** (`struct leanvm_prover_output`), nonzero and 8-byte aligned:
the buffer's address `buf` and its capacity `cap`, in units of `unit` bytes, at words `0` and `1`;
words `2` and `3` data memory; a buffer of nonzero capacity nonzero, aligned to `unit`, data memory
that does not wrap around. -/
def OutputAt (d : DataMem) (outp buf : BitVec 64) (cap unit : Nat) : Prop :=
  outp ≠ 0 ∧ outp.toNat % 8 = 0 ∧ WordsAt (fun _ ↦ True) d outp [buf.toNat, cap] ∧
    Mapped d (at' outp 16) 16 ∧
    (cap ≠ 0 → buf ≠ 0 ∧ buf.toNat % unit = 0 ∧ Mapped d buf (unit * cap) ∧ NoWrap buf (unit * cap))

/-- The output's words the entries write: the result's length and a fault's pc. -/
def OutputWritten (d : DataMem) (outp : BitVec 64) (length faultPc : Nat) : Prop :=
  WordAt (fun _ ↦ True) d (at' outp 16) length ∧ WordAt (fun _ ↦ True) d (at' outp 24) faultPc

/-- **The words an execution is written as**: the step count, the memory's cell count `2^κ`, the
count of unconstrained reads (none for an execution of `Exec.execute`), then each cell's three
words. -/
def executionWords {prog : LeanIsaProgram} (t : Execution prog) : List Nat :=
  [t.stepCount, 2 ^ t.logMemorySize, 0] ++
    (List.finRange (2 ^ t.logMemorySize)).flatMap fun i ↦ limbWords (t.memory i)

end

end ProverAsm.Statement
