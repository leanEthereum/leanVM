module

public import ProverAsm.Mle.BitFold
public import ProverAsm.Model.KeccakGkr.Open.Model
public import Bridge.ProverAsm.Statement.Runtime
public import Elf.X64.Frame
public import Bridge.ProverAsm.Statement.Commit.Layout
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64

/-!
# `open::fold_group::<N>`'s contract (x86-64)

`fold_group::<CHUNKS>(fold, committed, n, slots, start, out)` (`keccak_gkr/src/open.rs:105`), for
`CHUNKS = N` one of `8`, `16`, `32`, `64`, ingested as `ProverX64V3Clmul.KeccakGkr.FoldGroup<N>`.
It takes the `N / 8` slots' 64 words from `start` (`committed[slot * n + start..][..64]`), turns
each into eight byte columns (`byte_columns`, a byte transpose), and folds the columns with the
`BitFold` (`fold_columns`, inlined: the nibble tables by `vpshufb`), the 64 rows into `out`.

The callers (`step_sums`' chunk closures) call each instance with the slots' count it is for, and
rustc specialised the arguments to that (`FoldArgs`):

- `N = 8`: RDI the `BitFold`, RSI and RDX `committed` (address, length in words), RCX `n`, R8 the
  one slot, R9 `start`, the stack's first argument `out`;
- `N = 16`, `32`: R8 the slots' address (their count is `N / 8`), R9 `start`, the first stack
  argument `out`;
- `N = 64`: R8 and R9 the slots (address, count `8`), the stack's arguments `start` and `out`.

The `BitFold` is `BitFold::new(ws)`'s for `8 N` weights `ws` (`ProverX64V3Clmul.BitFold.NewPost`'s
layout): its nibble entries' address at `32`, their count `24 N` at `40`, `N` at `48`, and the
`24 N` entries of `bitFoldNew ws` (`FoldBitFoldAt`). Each slot's `slot * n + start` does not wrap
around; the code panics (a stop entry) if one's 64 words are not inside `committed`.

`FoldGroupPost`: `out`'s 64 elements are `foldGroup N (BitFold.new ws) committed n slots start`'s
(`Open/Model.lean`); memory is the same but for them and the stack below RSP; the callee-saved
registers kept. The code calls `memset`, with `S'` bytes of stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit (off UsizeAt KsAt)

@[expose] public section

/-- The instances: the column counts `fold_group` is compiled for. -/
def chunkCounts : List Nat := [8, 16, 32, 64]

/-- The instance's label in the pinned prover. -/
def label : Nat → Label
  | 8 => "_RINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open10fold_groupKj8_EB4_"
  | 16 => "_RINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open10fold_groupKj10_EB4_"
  | 32 => "_RINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open10fold_groupKj20_EB4_"
  | _ => "_RINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open10fold_groupKj40_EB4_"

/-- The instance's broadcast nibble mask, the byte `15` (`.LCPI<f>_1`). -/
def maskLabel : Nat → Label
  | 8 => ".LCPI265_1"
  | 16 => ".LCPI264_1"
  | 32 => ".LCPI263_1"
  | _ => ".LCPI266_1"

/-- The instance's own stack below its entry's RSP, to its callee's RSP: its pushes, its locals
and `memset`'s return address. -/
def frame : Nat → Nat
  | 8 => 4 * 8 + 2200 + 8
  | 16 => 6 * 8 + 2728 + 8
  | 32 => 6 * 8 + 3752 + 8
  | _ => 4 * 8 + 4096 + 1688 + 8

/-- The bytes of `out`: 64 elements of 24. -/
abbrev outBytes : Nat := 64 * 24

/-- **The instance's arguments** at its entry `m`: the slots `slots` (`N / 8` of them), `start`
and `out`, passed as `N` has them, the stack arguments' 16 bytes above the return address not
wrapping; and the bytes of the slots' array, where it is one (`8 · N / 8` bytes at R8 for `N ≥ 16`,
not wrapping around, none for `N = 8`). -/
def FoldArgs (N : Nat) (slots : List Nat) (start : Nat) (out : BitVec 64) (m : MachineData) : Prop :=
  slots.length = N / 8 ∧ (rspOf m).toNat + 24 ≤ 2 ^ 64 ∧
  match N with
  | 8 => (reg m .r8).toNat = slots.getD 0 0 ∧ (reg m .r9).toNat = start ∧
      WordAt m.dmem (rspOf m + 8#64) 8 out.toNat
  | 64 => (reg m .r9).toNat = slots.length ∧ NoWrap (reg m .r8) (8 * slots.length) ∧
      (∀ i < slots.length, UsizeAt m.dmem (off (reg m .r8) (8 * i)) (slots.getD i 0)) ∧
      WordAt m.dmem (rspOf m + 8#64) 8 start ∧ WordAt m.dmem (rspOf m + 16#64) 8 out.toNat
  | _ => NoWrap (reg m .r8) (8 * slots.length) ∧
      (∀ i < slots.length, UsizeAt m.dmem (off (reg m .r8) (8 * i)) (slots.getD i 0)) ∧
      (reg m .r9).toNat = start ∧ WordAt m.dmem (rspOf m + 8#64) 8 out.toNat

/-- The bytes the arguments occupy in memory: the stack arguments and the slots' array. -/
def ArgsFp (N : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (rspOf m + 8#64) 16 p ∨ (N ≠ 8 ∧ InRange (reg m .r8) (8 * (N / 8)) p)

/-- **The `BitFold` at `f`** for the weights `ws`: its nibble entries' address `nib` at `32`, their
count `24 N` at `40`, `N` at `48`; byte `i` of table `h` of entry `e` at `nib + 64 e + 32 h + i`, as
`bitFoldNew ws` has it. -/
def FoldBitFoldAt (d : DataMem) (N : Nat) (f nib : BitVec 64) (ws : List E) : Prop :=
  UsizeAt d (off f 32) nib.toNat ∧ UsizeAt d (off f 40) (24 * N) ∧ UsizeAt d (off f 48) N ∧
    NoWrap f 56 ∧ NoWrap nib (64 * (24 * N)) ∧
    ∀ e < 24 * N, ∀ h < 2, ∀ i < 32,
      d.get? (off nib (64 * e + 32 * h + i)) = some ((ProverAsm.Mle.bitFoldNew ws.toArray).nibbles e h i)

/-- The data `fold_group` reads but its arguments: the `BitFold`'s words, its nibble entries,
`committed`, the mask and `memset`'s GOT slot. -/
def DataFp [Kraken.Labels] (N : Nat) (f nib cp : BitVec 64) (len : Nat) (p : BitVec 64) : Prop :=
  InRange (off f 32) 24 p ∨ InRange nib (64 * (24 * N)) p ∨ InRange cp (8 * len) p ∨
    p = addrOf (maskLabel N) ∨ InRange (gotAddr "memset") 8 p

/-- The bytes `fold_group` reads: its data and its arguments. -/
def ReadFp [Kraken.Labels] (N : Nat) (f nib cp : BitVec 64) (len : Nat) (m : MachineData)
    (p : BitVec 64) : Prop :=
  DataFp N f nib cp len p ∨ ArgsFp N m p

/-- The elements `xs q`, `q < 64`, at `out`, 24 bytes each. -/
def OutAt (d : DataMem) (out : BitVec 64) (xs : Nat → E) : Prop :=
  ∀ q < 64, BytesAt d (off out (24 * q)) (E.toBytes (xs q))

/-- **`fold_group::<N>`'s entry**, with `S` bytes of stack for itself and `memset`: the `BitFold`
at RDI for the weights `ws` (`8 N` of them), `committed` (`cs`) at RSI with its length in RDX, `n`
in RCX, the slots, `start` and `out` (`FoldArgs`), each slot's `slot * n + start` below `2 ^ 64`;
the mask; `memset`'s GOT slot holding its address; the bytes read data memory, apart from the
stack (and the return address) and from `out`'s bytes, the arguments apart from the data, `out`'s
bytes data memory apart from the stack. -/
def FoldGroupPre [Kraken.Labels] (N S : Nat) (ws : List E) (cs : List K) (n : Nat)
    (slots : List Nat) (start : Nat) (out : BitVec 64) (m : MachineData) : Prop :=
  ∃ nib, let f := reg m .rdi; let cp := reg m .rsi
  StackOk m S ∧ m.df = false ∧ ws.length = 8 * N ∧
    FoldBitFoldAt m.dmem N f nib ws ∧ KsAt m.dmem cp cs ∧ (reg m .rdx).toNat = cs.length ∧
    (reg m .rcx).toNat = n ∧ FoldArgs N slots start out m ∧
    (∀ s ∈ slots, s * n + start < 2 ^ 64) ∧
    m.dmem.get? (addrOf (maskLabel N)) = some 15 ∧
    WordAt m.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat ∧
    NoWrap (gotAddr "memset") 8 ∧
    Mapped m.dmem out outBytes ∧ NoWrap out outBytes ∧ Apart out outBytes (rspOf m) 8 ∧
    (∀ p, ReadFp N f nib cp cs.length m p → ¬ scratchRet m S p ∧ ¬ InRange out outBytes p) ∧
    (∀ p, ArgsFp N m p → ¬ DataFp N f nib cp cs.length p) ∧
    ∀ p, InRange out outBytes p → ¬ scratch m S p

/-- **`fold_group::<N>`'s return**: `out` holds the fold of the slots' columns, `foldGroup N` of
`BitFold::new(ws)`; memory is the same outside `out` and the stack; the callee-saved registers and
the mapped bytes kept; the direction flag clear. -/
def FoldGroupPost (N S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m m' : MachineData) : Prop :=
  OutAt m'.dmem out (fun q ↦ (ProverAsm.Model.KeccakGkr.foldGroup N
      (ProverAsm.Model.KeccakGkr.BitFold.new ws.toArray) cs.toArray n slots start).getD q 0) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out outBytes p ∨ scratch m S p) ∧
    Saved m m' ∧ m'.df = false

/-- **`fold_group::<N>`'s contract**: from `FoldGroupPre`, it returns as `FoldGroupPost` or stops
(a slot's words outside `committed`). -/
def FoldGroupSpec [Host] (N S : Nat) : Prop :=
  ∀ ws cs n slots start out, SpecOrStop (Kraken.label! (label N))
    (FoldGroupPre N S ws cs n slots start out) (FoldGroupPost N S ws cs n slots start out)

/-- The instance's code is placed in the host at `k`. -/
def PlacedN [Host] (N k : Nat) : Prop :=
  match N with
  | 8 => Placed ProverX64V3Clmul.KeccakGkr.FoldGroup8.code k
  | 16 => Placed ProverX64V3Clmul.KeccakGkr.FoldGroup16.code k
  | 32 => Placed ProverX64V3Clmul.KeccakGkr.FoldGroup32.code k
  | _ => Placed ProverX64V3Clmul.KeccakGkr.FoldGroup64.code k

/-- **What is to be proved of `fold_group::<N>`**, `N` one of `chunkCounts`: placed in the host at
`k`, in a host whose steps keep the direction flag, with `memset`'s contract on `S'` bytes and
`frame N + S' ≤ S`, it meets its contract. -/
def FoldGroupStatement [Host] (N k S S' : Nat) : Prop :=
  N ∈ chunkCounts → PlacedN N k → DfKept → frame N + S' ≤ S → MemsetSpec S' → FoldGroupSpec N S

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
