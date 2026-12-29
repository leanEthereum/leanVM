module

public import ProverX64V3Clmul.Shim.DecodeHint.NameKit
public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Model

/-!
# `decode_hint`'s arm `AllocArm`: its cuts' facts

Kind `4` checks the count `n` (word `4`) and the sizes left at `arm`, advances `arm`'s slice past
`n` sizes and calls `vec_with::<u32>(tmp, n)`. After it (`vwRet`, `VwP`) the result's words are
the ghosts `42` to `44` (`VwOut`): `ALLOC_FAILED`, or the `Vec` of capacity `n`, length `0`, its
block live and handed out (none for `n = 0`). The walk copies the result to the frame's `Vec` at
`32` (`vecA`) in pieces; past the copy (`vwCp`, `CpP`) the `Vec`'s words are memory facts
(`VecAt`). `AllocArm`'s loop (`szLoop`, `SzP`) at index `i < n` holds the first `i` sizes in the
block, each below `2^32`; `err108` (`E108P`) has the status `BAD_INPUT` to return and the block to
free; after the call of `free`, `freed` (`FreedP`) the block is the runtime's again.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput allocFailed)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)

set_option Elab.async false

@[expose] public section

/-- The frame's `Vec<u32>` (`24` bytes at `32`). -/
abbrev vecA (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize + 32#64

/-- The sizes' pointer at the entry. -/
abbrev szp (m0 : MachineData) : Nat := fieldOf m0.dmem (reg m0 .r8) 0

/-- **The frame's `Vec`** holds the capacity `c`, the pointer `p` and the length `l`. -/
def VecAt (d : DataMem) (m0 : MachineData) (c p l : Nat) : Prop :=
  fieldOf d (vecA m0) 0 = c ∧ fieldOf d (vecA m0) 1 = p ∧ fieldOf d (vecA m0) 2 = l

/-- **`vec_with`'s `Vec`** of capacity `n` in the words `c`, `p`, `l`, the runtime from `σ0` to
`σ1`: length `0`, the dangling pointer `4` and no block for `n = 0`, else a new block of `4 n`
bytes at a pointer not null aligned to `4`, handed out and live. -/
def VwNew (S : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (n c p l : Nat) : Prop :=
  c = n ∧ l = 0 ∧ ((n = 0 ∧ p = 4 ∧ σ1.live = σ0.live) ∨
    (n ≠ 0 ∧ p ≠ 0 ∧ p % 4 = 0 ∧ 4 * n + 4 ≤ 2 ^ 63 ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 d (BitVec.ofNat 64 p) (4 * n) ∧
      σ1.live = (BitVec.ofNat 64 p, 4 * n) :: σ0.live))

/-- **`vec_with`'s result**: `ALLOC_FAILED` (the capacity all ones, the status the pointer's low
`u32`, the live blocks unchanged), or the `Vec` (`VwNew`). -/
def VwOut (S : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (n c p l : Nat) : Prop :=
  (c = 2 ^ 64 - 1 ∧ p % 2 ^ 32 = allocFailed ∧ σ1.live = σ0.live) ∨ VwNew S σ0 σ1 m0 d n c p l

/-- `AllocArm`'s count (word `4`): the kind `4`, below `2^32`, at most the sizes left; `arm` past
it. -/
def CntOk (arms : List Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  w m0 1 = 4 ∧ w m0 4 < 2 ^ 32 ∧ w m0 4 ≤ arms.length ∧ ArmAt m0 arms (arms.drop (w m0 4)) d

/-- **After `vec_with`** (`vwRet`): DF clear, the count, R15 (ghost `45`) the count, ghost `46` the
sizes' pointer, the runtime at some `σ1` given nothing, the hole as at the entry, the result in the
ghosts `42` to `44`. -/
def VwP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (arms : List Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ CntOk arms m0 d.dmem ∧ (g 45).toNat = w m0 4 ∧ (g 46).toNat = szp m0 ∧
    ∃ σ1, RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧
      VwOut S σ0 σ1 m0 d (w m0 4) (g 42).toNat (g 43).toNat (g 44).toNat

/-- **Past the copy** (`vwCp`): as `VwP`, the `Vec` (not `ALLOC_FAILED`) in the frame's words. -/
def CpP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (arms : List Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ CntOk arms m0 d.dmem ∧ (g 45).toNat = w m0 4 ∧ (g 46).toNat = szp m0 ∧
    ∃ σ1 c p l, RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧ VecAt d.dmem m0 c p l ∧
      VwNew S σ0 σ1 m0 d (w m0 4) c p l

/-- **The sizes' loop at index `i`**, the `Vec` `(n, q, i)` in the frame (`n` the count), the
runtime at `σ1`: RBP `8 i` (ghost `47`); the block of `4 n` bytes at `q` live and handed out; the
first `i` sizes below `2^32` and in the block. -/
def SzF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (arms : List Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) (σ1 : RtState) (q i : Nat) : Prop :=
  RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧ VecAt d.dmem m0 (w m0 4) q i ∧
    (g 47).toNat = 8 * i ∧ i < w m0 4 ∧ q ≠ 0 ∧ q % 4 = 0 ∧ 4 * w m0 4 + 4 ≤ 2 ^ 63 ∧
    Handed S σ0 σ1 (fun _ ↦ False) m0 d (BitVec.ofNat 64 q) (4 * w m0 4) ∧
    σ1.live = (BitVec.ofNat 64 q, 4 * w m0 4) :: σ0.live ∧
    ∀ j < i, arms.getD j 0 < 2 ^ 32 ∧ u32At d.dmem (BitVec.ofNat 64 q) (4 * j) = arms.getD j 0

/-- **The sizes' loop** (`szLoop`): DF clear, the count, R15 `8 n` (ghost `45`), ghost `46` the
sizes' pointer, at some index (`SzF`). -/
def SzP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (arms : List Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ CntOk arms m0 d.dmem ∧ (g 45).toNat = 8 * w m0 4 ∧ (g 46).toNat = szp m0 ∧
    ∃ σ1 q i, SzF rt S σ0 arms m0 g d σ1 q i

/-- **`BAD_INPUT` past the allocation** (`err108`): `decodeHint` failing on the answer `true`; the
frame's `Vec`'s capacity `c` and pointer `p`: no block for `c = 0`, else the live block of `4 c`
bytes at `p`, handed out. -/
def E108P [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String)
    (arms : List Nat) (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) [true]
      (.error badInput) ∧
    ∃ σ1, RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧
      ((fieldOf d.dmem (vecA m0) 0 = 0 ∧ σ1.live = σ0.live) ∨
        (fieldOf d.dmem (vecA m0) 0 ≠ 0 ∧ BitVec.ofNat 64 (fieldOf d.dmem (vecA m0) 1) ≠ 0 ∧
          σ1.live = (BitVec.ofNat 64 (fieldOf d.dmem (vecA m0) 1), 4 * fieldOf d.dmem (vecA m0) 0) ::
            σ0.live ∧
          Handed S σ0 σ1 (fun _ ↦ False) m0 d (BitVec.ofNat 64 (fieldOf d.dmem (vecA m0) 1))
            (4 * fieldOf d.dmem (vecA m0) 0)))

/-- **After `free` of the block** (`freed`): `BAD_INPUT` at `out`, `decodeHint` failing on `true`,
the runtime at some `σ2` given nothing, the live blocks the entry's. -/
def FreedP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) [true]
      (.error badInput) ∧ StatusRHintAt d.dmem (reg m0 .rdi) (.error badInput) ∧
    ∃ σ2, RtH rt σ0 m0 σ2 d ∧ NoGift σ0 σ2 m0 ∧ σ2.live = σ0.live

end

end ProverX64V3Clmul.Shim.DecodeHint
