module

public import ProverX64V3Clmul.Field.Powers.Contract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Model.KeccakGkr.Clmul.Basis
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# `PolyEval::new`'s contract on x86-64

`PolyEval::new(s, n_bytes)` (`crates/prover/keccak_gkr/src/basis.rs`) returns the `n_bytes` byte
tables of `s`: `powers(s, 8 n_bytes)` in chunks of eight, each chunk's `byte_sums`, collected in a
`Vec<[F192; 256]>`. On the pinned tier it takes the `Vec`'s 24 bytes `out` (RDI), `&s` (RSI) and
`n_bytes` (RDX). It calls `powers` into a frame slot, allocates `6144 n_bytes` bytes by `malloc`
(none for `n_bytes = 0`: the dangling pointer `8`), fills each table in a frame buffer (`memset`,
then `byte_sums` inlined), copies it out by `memmove`, writes `(capacity, pointer, length) =
(n_bytes, buf, n_bytes)` at `out`, and frees the powers' buffer by a tail call of `free`. Its
internal panic, `handle_error` for a size past `isize::MAX` (`n_bytes ≥ 1501199875790166`), is dead
below `PolyEvalPre`'s `n_bytes < 2^50`. Its other stops, `handle_error` when its `malloc` or
`powers`' fails, are allocation failures, so the contract is a `Shim.SpecOrAlloc`
(`polyEval_spec_placed`).

`PolyEvalPre rt S σ s`: the runtime's precondition with `S` bytes of stack for the runtime's
functions below the function's own `6592` and `powers`' `160` (`RtPre rt (S + 6752) σ`), the
direction flag clear, RSP `8` modulo `16`, `n_bytes < 2^50`, the GOT slots of `malloc`,
`memset`, `memmove` and `free`, and `powers`' inputs: `out`, `s` and its constants as
`Powers.Area`s (with `S + 6592` for `powers`' `S`), `out` apart from the GOT, `s`' limbs at RSI.

`PolyEvalPost rt S σ s`: the callee-saved registers and data memory kept, the direction flag
clear; `out` holds `(cap, buf, n_bytes)`, table `k`'s entry `b` at `buf + 6144 k + 24 b`, an
`F192` that is `PolyEval.new` in `E`; the run's effect a `Frame` from the entry that writes only
the stack below RSP and `out`, gives the runtime nothing, and leaves `buf` live (for
`n_bytes > 0`, else `cap = 0` and `buf = 8`).
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.Field.Powers
  ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- `powers`' symbol in the pinned assembly. -/
def powersSym : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers"

/-- The function's stack: six pushes, `6536` bytes of locals, and the return slot of its calls. -/
def frameBytes : Nat := 6592

/-- The runtime's functions the function calls through their GOT slots. -/
def gotSyms : List Label := ["malloc", "memset", "memmove", "free"]

/-- **`PolyEval::new`'s precondition**: `out` (RDI), `&s` (RSI), `n_bytes` (RDX). -/
structure PolyEvalPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + frameBytes + powersFrame) σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  /-- `6144 n_bytes` fits `isize`, so the size check passes, and `8 n_bytes < 2^58` (`powers`). -/
  n : (reg m .rdx).toNat < 2 ^ 50
  got : GotAt m (S + frameBytes + powersFrame) [] gotSyms
  out : Area (S + frameBytes) σ m (reg m .rdi) 24
  outGot : GotApart (reg m .rdi) 24
  xp : Area (S + frameBytes) σ m (reg m .rsi) 24
  x : F192At m.dmem (reg m .rsi) s
  one : Area (S + frameBytes) σ m (addrOf oneLabel) 4
  oneBytes : BytesAt m.dmem (addrOf oneLabel) [1, 0, 0, 0]
  spill : Area (S + frameBytes) σ m (addrOf spillLabel) 16
  spillBytes : BytesAt m.dmem (addrOf spillLabel) spillBytes
  spill16 : (addrOf spillLabel).toNat % 16 = 0
  outX : Apart (reg m .rdi) 24 (reg m .rsi) 24
  outOne : Apart (reg m .rdi) 24 (addrOf oneLabel) 4
  outSpill : Apart (reg m .rdi) 24 (addrOf spillLabel) 16

/-- **`PolyEval::new`'s postcondition.** -/
def PolyEvalPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m m' : MachineData) : Prop :=
  let n := (reg m .rdx).toNat; let out := reg m .rdi
  SavedOff σ.own m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (cap buf : BitVec 64),
    KeccakF.WordAt m'.dmem out cap ∧ KeccakF.WordAt m'.dmem (out + 8#64) buf ∧
    KeccakF.WordAt m'.dmem (out + 16#64) (reg m .rdx) ∧
    (∀ k < n, ∀ b < 256, ∃ e : F192,
      F192At m'.dmem (buf + BitVec.ofNat 64 (6144 * k + 24 * b)) e ∧
        e.toE = ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE n k b) ∧
    Frame rt σ σ' (fun p ↦ scratch m (S + frameBytes + powersFrame) p ∨ InRange out 24 p)
      (fun _ ↦ False) m m' ∧
    ((n = 0 ∧ cap = 0 ∧ buf = 8#64 ∧ σ'.live = σ.live) ∨
      (0 < n ∧ cap = reg m .rdx ∧ σ'.live = (buf, 6144 * n) :: σ.live))

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
