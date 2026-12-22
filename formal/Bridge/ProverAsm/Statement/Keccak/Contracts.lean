module

public import Bridge.ProverAsm.Statement.Keccak.Spec
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.Elf.X64.Spec.Got

/-!
# The contracts of the prover's Keccak entry points (x86-64, `x86v3clmul`)

A contract per entry symbol of the pinned tier (`rustc_prover/shim/asm/prover-x86v3clmul.s`) that
the prover calls for Keccak, each a `Spec` at the symbol's label: from the entry, in a state that
meets the precondition, the function returns to the address at RSP, RSP 8 above, with the
postcondition. Arguments are System V (RDI, RSI, RDX, RCX, R8, R9), a slice two of them (pointer,
length), a `[u64; 25]` 200 bytes of little-endian lanes (`lanesOf`). Every contract keeps the
callee-saved registers and the mapped memory (`Saved`) and changes no byte outside its outputs and
its stack (`stackOf`: its pushes, its frame, its red zone, and its callees' return addresses and
stacks). Each is entered with the direction flag clear, as the System V ABI asks. `keccak_f`,
`first_nonce` and `linear`, which call nothing, also return with it clear (`FrameDf`).
`hash_many_from_state_uninit` and `LeafHasher::hash` do not promise it: they call `memcpy` and
`memset`, whose runtime contracts (`Runtime/Libc.lean`) do not say that they keep it. None says
anything of the vector registers, which the System V ABI makes caller-saved.

| contract | symbol | arguments | result |
| --- | --- | --- | --- |
| `KeccakFSpec` | `keccak256::keccak_f` | RDI `&mut [u64; 25]` | the lanes become `keccakF1600` of them |
| `FirstNonceSpec` | `keccak256::lanes::first_nonce` | RDI `&[u64; 25]`, RSI `at`, RDX..RCX the nonces, R8 `mask` | RAX:RDX `Option<u64>`, `firstPassing` |
| `HashManySpec S` | `keccak256::lanes::hash_many_from_state_uninit` | RDI, RSI `data`, RDX `len`, RCX `&[u64; 25]`, R8, R9 `out` | `out` holds `hashMany` |
| `LinearSpec` | `keccak256::positions::linear::<[u64; 8], witness::xor>` | RDI `a`, RSI `out`, 1600 positions each | `out` holds `linearSliced a` |
| `LeafHashSpec S` | `pcs::merkle::LeafHasher::hash` | RDI `&LeafHasher`, RSI, RDX `rows`, RCX, R8 `out` (digests) | `out` holds `leafDigests` |

The pinned code is specialised by fat LTO: `first_nonce`'s `out` is the grind's `3` (`grindLane`) and
is passed in no register; `linear`'s slices are 1600 positions and their lengths are passed in none.

Each precondition rules out the function's panics: `first_nonce`'s bounds check on `at < 25`,
`hash_many_from_state_uninit`'s `assert_eq!` on the lengths, `LeafHasher::hash`'s divisions and
chunk sizes. With it the run returns, so the contracts are `Spec`s, not `SpecOrStop`s.

The read-only data each function reads is a hypothesis (`TableAt`): the round constants
(`rcLabel`), the constant pools of the AVX2 code (`.LCPI<n>_<k>`: lane indices, the byte shuffles
of the rotations by 8 and 56, padding and round-constant words) and `positions`' `PI` and `RHO`.
Data that only a panic path reads (its `Location`) needs none.

The callees: `hash_many_from_state_uninit` calls `keccak_f` (the scalar remainder) and `memcpy`
through its GOT slot; `LeafHasher::hash` calls `hash_many_from_state_uninit`, and `memset` and
`memcpy` through their GOT slots. Their machine proofs take the callees' contracts
(`HashManyCallees`, `LeafHashCallees`: `KeccakFSpec`, `HashManySpec`, the runtime's `MemcpySpec`
and `MemsetSpec` with a scratch stack of `S` bytes) and the placement of their code.
-/

@[expose] public section

namespace ProverAsm.Statement.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## Symbols and read-only data -/

/-- `keccak256::keccak_f`. -/
def keccakFSym : Label := "_RNvCs98BHyqgxN8V_20keccak256_x86v3clmul8keccak_f"

/-- `keccak256::lanes::first_nonce`. -/
def firstNonceSym : Label := "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce"

/-- `keccak256::lanes::hash_many_from_state_uninit`. -/
def hashManySym : Label :=
  "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes27hash_many_from_state_uninit"

/-- `keccak256::positions::linear::<[u64; 8], keccak_gkr::witness::xor>`. -/
def linearSym : Label :=
  "_RINvNtCs98BHyqgxN8V_20keccak256_x86v3clmul9positions6linearAyj8_NvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3xorEB14_"

/-- `<pcs::merkle::LeafHasher>::hash`. -/
def leafHashSym : Label := "_RNvMs2_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_10LeafHasher4hash"

/-- The round constants' label. -/
def rcLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.142"

/-- The round constants: the 24 words of `keccakRC`, little-endian. -/
def rcBytes : List UInt8 := keccakRC.flatMap wordBytes

/-- The bytes of words. -/
def wordsBytes (ws : List UInt64) : List UInt8 := ws.flatMap wordBytes

/-- `keccak_f`'s read-only data: the round constants. -/
def keccakFTables : List (Label × List UInt8) := [(rcLabel, rcBytes)]

/-- `vpshufb`'s control for a rotation left by 8 of each of four words: byte `8k + i` takes byte
`8k + (i - 1) % 8`. -/
def rot8Shuffle : List UInt8 :=
  (List.range 32).map fun i ↦ (8 * (i / 8) + (i % 8 + 7) % 8).toUInt8

/-- `vpshufb`'s control for a rotation left by 56 of each of four words: byte `8k + i` takes byte
`8k + (i + 1) % 8`. -/
def rot56Shuffle : List UInt8 :=
  (List.range 32).map fun i ↦ (8 * (i / 8) + (i % 8 + 1) % 8).toUInt8

/-- `first_nonce`'s read-only data: the round constants, the lane indices `0..4`, the two
shuffles and the round constant `keccakRC[22]`. -/
def firstNonceTables : List (Label × List UInt8) :=
  [(rcLabel, rcBytes), (".LCPI202_0", wordsBytes [0, 1, 2, 3]), (".LCPI202_1", rot8Shuffle),
    (".LCPI202_2", rot56Shuffle), (".LCPI202_3", wordsBytes [keccakRC.getD 22 0])]

/-- `hash_many_from_state_uninit`'s read-only data: the round constants, the two shuffles, the
padding's last bit (`END_BIT`) and the round constants `keccakRC[22]` and `keccakRC[23]`. -/
def hashManyTables : List (Label × List UInt8) :=
  [(rcLabel, rcBytes), (".LCPI203_0", rot8Shuffle), (".LCPI203_1", rot56Shuffle),
    (".LCPI203_2", wordsBytes [0x8000000000000000]), (".LCPI203_3", wordsBytes [keccakRC.getD 22 0]),
    (".LCPI203_4", wordsBytes [keccakRC.getD 23 0])]

/-- `positions`' `PI` (`[usize; 25]`), where π sends each lane: `keccakPi`. -/
def piBytes : List UInt8 := wordsBytes ((List.range 25).map fun i ↦ (keccakPi i).toUInt64)

/-- `positions`' `RHO` (`[u32; 25]`), each lane's rotation: `keccakRho`. -/
def rhoBytes : List UInt8 := keccakRho.flatMap fun r ↦ (wordBytes r.toUInt64).take 4

/-- `linear`'s read-only data: `PI` and `RHO`. -/
def linearTables : List (Label × List UInt8) :=
  [(".Lanon.1c3fde9392cb6b7d548c96c127253740.37", piBytes),
    (".Lanon.1c3fde9392cb6b7d548c96c127253740.38", rhoBytes)]

/-- The alignment a table's address needs: `32` for the tables the code reads with an aligned
32-byte move (`vmovdqa`, which faults on a misaligned address in Kraken's semantics as on the
machine), which the assembly places in `.rodata.cst32` with `.p2align 5`; `1` for the others. -/
def tableAlign (l : Label) : Nat :=
  if l ∈ [".LCPI202_0", ".LCPI202_1", ".LCPI202_2", ".LCPI203_0", ".LCPI203_1"] then 32 else 1

/-! ## Stacks -/

/-- `keccak_f`'s stack: 6 pushes, a 104-byte frame and the 128-byte red zone below it. -/
def keccakFStack : Nat := 48 + 104 + 128

/-- `first_nonce`'s stack: 3 pushes, at most 31 bytes to align RSP to 32, a 2624-byte frame. -/
def firstNonceStack : Nat := 24 + 32 + 2624

/-- `hash_many_from_state_uninit`'s stack: 6 pushes, at most 31 bytes to align RSP to 32, a
3136-byte frame, then a callee's return address and the larger of `keccak_f`'s stack and `memcpy`'s
scratch stack of `S` bytes. -/
def hashManyStack (S : Nat) : Nat := 48 + 32 + 3136 + 8 + max keccakFStack S

/-- `linear`'s stack: 3 pushes and a 40960-byte frame. -/
def linearStack : Nat := 24 + 40960

/-- `LeafHasher::hash`'s stack: 6 pushes, a 16584-byte frame (the 16 KiB staging tile among it),
then a callee's return address and the larger of `hash_many_from_state_uninit`'s stack and the
scratch stack of `memset` and `memcpy`. -/
def leafHashStack (S : Nat) : Nat := 48 + 16584 + 8 + max (hashManyStack S) S

/-- The lowest address of the `n` bytes below RSP. -/
def stackOf (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

section
variable [Labels]

/-! ## Memory -/

/-- The `len` bytes from `a` are data memory, do not wrap around, and are apart from the `n` bytes
of stack below RSP and the return address. -/
def BufAt (m : MachineData) (n : Nat) (a : BitVec 64) (len : Nat) : Prop :=
  Mapped m.dmem a len ∧ NoWrap a len ∧ Apart a len (stackOf m n) (n + 8)

/-- The table `t` holds its bytes at its label, apart from the stack, aligned to
`tableAlign t.1`. -/
def TableAt (m : MachineData) (n : Nat) (t : Label × List UInt8) : Prop :=
  BytesAt m.dmem (label t.1).toBitVec t.2 ∧ BufAt m n (label t.1).toBitVec t.2.length ∧
    (label t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- Each table of `ts` holds its bytes at its label, apart from the stack. -/
def TablesAt (m : MachineData) (n : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, TableAt m n t

/-- The tables' regions: each label's address and its byte count. -/
def tableRegions (ts : List (Label × List UInt8)) : List (BitVec 64 × Nat) :=
  ts.map fun t ↦ ((label t.1).toBitVec, t.2.length)

/-- The `len` bytes from `a`, written, are apart from each of the tables. -/
def ApartTables (a : BitVec 64) (len : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, Apart a len (label t.1).toBitVec t.2.length

/-- The return: the bytes outside `written` and the `n` bytes below the entry RSP are as they
were, and the callee-saved registers and the mapped memory are kept. -/
def Frame (n : Nat) (written : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  SameOutside m.dmem m'.dmem (fun p ↦ written p ∨ InRange (stackOf m n) n p) ∧ Saved m m'

/-- `Frame`, and the direction flag clear on return, as the System V ABI asks. -/
def FrameDf (n : Nat) (written : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  Frame n written m m' ∧ m'.df = false

/-! ## `keccak_f(a)` -/

/-- `keccak_f`'s precondition: the stack, the round constants, the state at RDI writable. -/
def KeccakFPre (m : MachineData) : Prop :=
  let a := reg m .rdi
  m.df = false ∧ StackOk m keccakFStack ∧ TablesAt m keccakFStack keccakFTables ∧
    BufAt m keccakFStack a 200 ∧ ApartTables a 200 keccakFTables

/-- `keccak_f`'s postcondition: the 200 bytes at RDI are the lanes of `keccakF1600` of theirs. -/
def KeccakFPost (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  BytesAt m'.dmem a (lanesBytes (keccakF1600 (lanesOf (bytesOf m.dmem a 200)))) ∧
    FrameDf keccakFStack (InRange a 200) m m'

/-! ## `first_nonce(template, at, start..stop, 3, mask)` -/

/-- `first_nonce`'s precondition: the stack, its tables, the template at RDI, and `at < 25`. -/
def FirstNoncePre (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m firstNonceStack ∧ TablesAt m firstNonceStack firstNonceTables ∧
    BufAt m firstNonceStack (reg m .rdi) 200 ∧ (reg m .rsi).toNat < 25

/-- `first_nonce`'s postcondition: the `Option<u64>` in RAX (its tag) and RDX (its value) is
`firstPassing` of the template, `at`, the range and the mask; no memory changes but the stack. -/
def FirstNoncePost (m m' : MachineData) : Prop :=
  (match firstPassing (lanesOf (bytesOf m.dmem (reg m .rdi) 200)) (reg m .rsi).toNat
      (UInt64.ofBitVec (reg m .rdx)) (UInt64.ofBitVec (reg m .rcx)) (UInt64.ofBitVec (reg m .r8)) with
    | none => reg m' .rax = 0
    | some nonce => reg m' .rax = 1 ∧ reg m' .rdx = nonce.toBitVec) ∧
    FrameDf firstNonceStack (fun _ ↦ False) m m'

/-! ## `hash_many_from_state_uninit(data, len, state, out)` -/

/-- `hash_many_from_state_uninit`'s precondition, with a scratch stack of `S` bytes for `memcpy`:
`data` (RDI, RSI bytes), `len` (RDX), `state` (RCX, 200 bytes) and `out` (R8, R9 bytes) data memory,
`out` a whole number `n` of digests and `data` `n` inputs of `len` bytes (the Rust's `assert_eq!`),
`out` below `2^63` bytes (a slice's bound, `isize::MAX`, which the code's check of the lengths
assumes), `out` writable and apart from what is read; its tables, and `memcpy`'s GOT slot. -/
def HashManyPre (S : Nat) (m : MachineData) : Prop :=
  let n := hashManyStack S
  let data := reg m .rdi; let dataLen := (reg m .rsi).toNat; let len := (reg m .rdx).toNat
  let st := reg m .rcx; let out := reg m .r8; let outLen := (reg m .r9).toNat
  m.df = false ∧ StackOk m n ∧ TablesAt m n hashManyTables ∧
    outLen % 32 = 0 ∧ outLen < 2 ^ 63 ∧ dataLen = outLen / 32 * len ∧
    BufAt m n data dataLen ∧ BufAt m n st 200 ∧ BufAt m n out outLen ∧
    Apart out outLen data dataLen ∧ Apart out outLen st 200 ∧ ApartTables out outLen hashManyTables ∧
    GotAt m n [(out, outLen)] ["memcpy"]

/-- `hash_many_from_state_uninit`'s postcondition: `out` holds the digests `hashMany` of the
inputs from the state's lanes. -/
def HashManyPost (S : Nat) (m m' : MachineData) : Prop :=
  let data := reg m .rdi; let dataLen := (reg m .rsi).toNat; let len := (reg m .rdx).toNat
  let st := reg m .rcx; let out := reg m .r8; let outLen := (reg m .r9).toNat
  BytesAt m'.dmem out
      (hashMany (bytesOf m.dmem data dataLen) len (lanesOf (bytesOf m.dmem st 200)) (outLen / 32)) ∧
    Frame (hashManyStack S) (InRange out outLen) m m'

/-! ## `positions::linear(a, out, xor)` on `[u64; 8]` -/

/-- `linear`'s precondition: the 1600 positions of `a` (RDI) and of `out` (RSI) data memory, apart,
`out` writable; `PI` and `RHO`. -/
def LinearPre (m : MachineData) : Prop :=
  let a := reg m .rdi; let out := reg m .rsi
  m.df = false ∧ StackOk m linearStack ∧ TablesAt m linearStack linearTables ∧
    BufAt m linearStack a positionsBytes ∧ BufAt m linearStack out positionsBytes ∧
    Apart out positionsBytes a positionsBytes ∧ ApartTables out positionsBytes linearTables

/-- `linear`'s postcondition: `out` holds `linearSliced` of `a`. -/
def LinearPost (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let out := reg m .rsi
  BytesAt m'.dmem out (linearSliced (bytesOf m.dmem a positionsBytes)) ∧
    FrameDf linearStack (InRange out positionsBytes) m m'

/-! ## `LeafHasher::hash(rows, out)` -/

/-- A `LeafHasher` at `p`, as the pinned compiler lays the enum out: the tag (a `u32`, `0` for
`Direct`, `1` for `Staged`), `row_bytes` at `8`; for `Staged` `image` at `16` and `state` at `24`,
for `Direct` `state` at `16`. -/
def LeafHasherAt (d : DataMem) (p : BitVec 64) (staged : Bool) (rowBytes image : Nat) : Prop :=
  WordAt d p 4 (if staged then 1 else 0) ∧ WordAt d (p + 8#64) 8 rowBytes ∧
    (staged → WordAt d (p + 16#64) 8 image)

/-- Where a `LeafHasher`'s `state` is. -/
def leafStateAddr (p : BitVec 64) (staged : Bool) : BitVec 64 := if staged then p + 24#64 else p + 16#64

/-- `LeafHasher::hash`'s precondition, with a scratch stack of `S` bytes for `memset` and `memcpy`:
the hasher at RDI, `rows` (RSI, RDX bytes) `n` rows of `row_bytes`, `out`
(RCX) `n` digests (R8), each slice below `2^63` bytes (`isize::MAX`), `out` writable and apart from what is read; `hash_many_from_state_uninit`'s
tables, and the GOT slots of `memset` and `memcpy`.

A `Staged` hasher needs more, else the code panics: `0 < image ≤ STAGE_TILE_BYTES` (the Rust's
assertion, and `STAGE_TILE_BYTES / image` divides by it), `0 < row_bytes` (it divides by it and
chunks `out` by the rows a tile holds), and `STAGE_TILE_BYTES * row_bytes < 2^64`: the rows are
chunked by `per_tile * row_bytes` with `per_tile ≤ STAGE_TILE_BYTES / image`, a product that must not
wrap (a zero chunk size panics, any other wrap fails `hash_many_from_state_uninit`'s `assert_eq!`).
A `Direct` hasher hashes the rows in place, which `hash_many_from_state_uninit`'s contract covers for
every `row_bytes`. -/
def LeafHashPre (S : Nat) (m : MachineData) : Prop :=
  let n := leafHashStack S
  let h := reg m .rdi; let rows := reg m .rsi; let rowsLen := (reg m .rdx).toNat
  let out := reg m .rcx; let count := (reg m .r8).toNat
  m.df = false ∧ StackOk m n ∧ TablesAt m n hashManyTables ∧
    (∃ staged rowBytes image, LeafHasherAt m.dmem h staged rowBytes image ∧
      (staged → 0 < image ∧ image ≤ stageTileBytes ∧ 0 < rowBytes ∧
        stageTileBytes * rowBytes < 2 ^ 64) ∧ rowsLen = count * rowBytes) ∧
    rowsLen < 2 ^ 63 ∧ 32 * count < 2 ^ 63 ∧
    BufAt m n h 224 ∧ BufAt m n rows rowsLen ∧ BufAt m n out (32 * count) ∧
    Apart out (32 * count) h 224 ∧ Apart out (32 * count) rows rowsLen ∧
    ApartTables out (32 * count) hashManyTables ∧
    GotAt m n [(out, 32 * count)] ["memset", "memcpy"]

/-- `LeafHasher::hash`'s postcondition: `out` holds `leafDigests` of the rows, from the hasher's
state, for every reading of the hasher. -/
def LeafHashPost (S : Nat) (m m' : MachineData) : Prop :=
  let h := reg m .rdi; let rows := reg m .rsi; let rowsLen := (reg m .rdx).toNat
  let out := reg m .rcx; let count := (reg m .r8).toNat
  (∀ staged rowBytes image, LeafHasherAt m.dmem h staged rowBytes image →
    BytesAt m'.dmem out (leafDigests staged rowBytes image
      (lanesOf (bytesOf m.dmem (leafStateAddr h staged) 200)) (bytesOf m.dmem rows rowsLen) count)) ∧
    Frame (leafHashStack S) (InRange out (32 * count)) m m'

end

/-! ## The contracts -/

/-- **`keccak_f`'s contract.** -/
def KeccakFSpec [Host] : Prop := Spec (label keccakFSym) KeccakFPre KeccakFPost

/-- **`first_nonce`'s contract.** -/
def FirstNonceSpec [Host] : Prop := Spec (label firstNonceSym) FirstNoncePre FirstNoncePost

/-- **`hash_many_from_state_uninit`'s contract**, with a scratch stack of `S` bytes for `memcpy`. -/
def HashManySpec [Host] (S : Nat) : Prop := Spec (label hashManySym) (HashManyPre S) (HashManyPost S)

/-- **`linear`'s contract.** -/
def LinearSpec [Host] : Prop := Spec (label linearSym) LinearPre LinearPost

/-- **`LeafHasher::hash`'s contract**, with a scratch stack of `S` bytes for `memset` and
`memcpy`. -/
def LeafHashSpec [Host] (S : Nat) : Prop := Spec (label leafHashSym) (LeafHashPre S) (LeafHashPost S)

/-- The contracts `hash_many_from_state_uninit` calls. -/
def HashManyCallees [Host] (S : Nat) : Prop := KeccakFSpec ∧ MemcpySpec S

/-- The contracts `LeafHasher::hash` calls. -/
def LeafHashCallees [Host] (S : Nat) : Prop := HashManySpec S ∧ MemsetSpec S ∧ MemcpySpec S

end ProverAsm.Statement.Keccak

end
