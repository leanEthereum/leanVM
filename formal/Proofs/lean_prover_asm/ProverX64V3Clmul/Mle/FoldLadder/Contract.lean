module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.Hole
public import ProverAsm.Mle.Eval
public import ProverAsm.Runtime.Sites.MleEvalParSite
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder

/-!
# `fold_ladder`'s contract (x86-64)

`fold_ladder(cur: Vec<F192>, point: &[F192]) -> F192` (`primitives::multilinear`): the result's 24
bytes `out` at RDI; `cur` by reference to its 24-byte header `(capacity, pointer, length)` at RSI
(the caller's copy, which the function only reads); `point` at RDX with its length in RCX. Per
coordinate `p` of `point`, the length halves and `cur[i] = interp(cur[2i], cur[2i + 1], p)` for
`i` below it, in place (`ProverAsm.Mle.foldLadder`); then `cur[0]` is the result, and the buffer
goes back to the allocator by a tail call of `free` through its GOT slot. It never reaches its
panics: `panic_bounds_check` needs an empty `cur` (`lenPos`), and the loop's bounds checks never
fail. So the contract is a `Spec`.

The layout, from the pinned assembly (`.LBB761`): the header's words at `0(%rsi)` (capacity,
`cmpq $0, (%rdx)` at the end), `8(%rsi)` (the buffer) and `16(%rsi)` (the length); `cur[i]` the
three words at `buf + 24 i` (`movq 16(%r9,%r12,2)`, `vmovdqu (%r9,%r12,2)` with `r12 = 24 i`,
stores `vmovdqu %xmm4, (%r9,%r12)`, `movq %r13, 16(%r9,%r12)`); `point`'s coordinates 24 bytes
apart (`addq $24, %rax`); the reduction's table `.LCPI761_0` (`vmovdqa`, 16 bytes, 16-aligned);
the frame six pushes and `subq $24, %rsp`, the header's and the result's pointers spilled at
`8(%rsp)` and `16(%rsp)`.

`FoldPre rt S Sc σ c point buf cap len m`: the runtime's precondition with `S` bytes of stack below
the entry's RSP, `80` of them for the frame and `Sc` for `free`; the header's words; `0 < len`,
`len ≤ cap` and the buffer's block of `24 · cap` bytes live; `cur[i] = c i` for `i < len`; `point`
at RDX; the table; `out`, the header, `point` and the table data memory apart from the stack, the
runtime's memory and its GOT (`Area`), and from the buffer's block; `out` apart from the header;
the buffer's block apart from the stack.

`FoldPost`: the callee-saved registers and mapped memory kept, the direction flag clear; `out`
holds `foldLadder c len point`; the run's effect a `Frame` that writes the stack, `out` and the
buffer, and hands the buffer's block back to the runtime, which no longer has it live; the hole left
alone (`HoleKept`).
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr (Frame)

@[expose] public section

/-- `fold_ladder`'s reduction table. -/
def foldConst : Label := ".LCPI761_0"

/-- The function's frame below the entry's RSP. -/
def frameSize : Nat := 80

/-- `n` bytes at `a` the function reads or writes, from `m`'s call with `S` bytes of stack: data
memory, not wrapping, apart from the stack and the return address, from the runtime's memory and
its GOT. -/
def Area [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart (rspOf m - BitVec.ofNat 64 S) (S + 8) a n ∧
    GotApart a n ∧ ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- **`fold_ladder`'s precondition.** -/
structure FoldPre [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (c : ProverAsm.Mle.Buf E)
    (point : List E) (buf : BitVec 64) (cap len : Nat) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  hS : frameSize ≤ S
  hSc : Sc ≤ S
  capW : WordAt m.dmem (reg m .rsi) 8 cap
  bufW : WordAt m.dmem (reg m .rsi + 8#64) 8 buf.toNat
  lenW : WordAt m.dmem (reg m .rsi + 16#64) 8 len
  lenPos : 0 < len
  lenCap : len ≤ cap
  live : (buf, 24 * cap) ∈ σ.live
  cur : ∀ i < len, EAt m.dmem (buf + BitVec.ofNat 64 (24 * i)) (c i)
  rcx : reg m .rcx = BitVec.ofNat 64 point.length
  pointAt : EsAt m.dmem (reg m .rdx) point
  const : WordAt m.dmem (addrOf foldConst) 16 mleConstWord
  constAl : (addrOf foldConst).toNat % 16 = 0
  outA : Area S σ m (reg m .rdi) 24
  hdrA : Area S σ m (reg m .rsi) 24
  pointA : Area S σ m (reg m .rdx) (24 * point.length)
  constA : Area S σ m (addrOf foldConst) 16
  outBuf : Apart (reg m .rdi) 24 buf (24 * cap)
  hdrBuf : Apart (reg m .rsi) 24 buf (24 * cap)
  pointBuf : Apart (reg m .rdx) (24 * point.length) buf (24 * cap)
  constBuf : Apart (addrOf foldConst) 16 buf (24 * cap)
  bufStk : Apart (rspOf m - BitVec.ofNat 64 S) (S + 8) buf (24 * cap)
  outHdr : Apart (reg m .rdi) 24 (reg m .rsi) 24

/-- **`fold_ladder`'s postcondition.** -/
def FoldPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Mle.Buf E)
    (point : List E) (buf : BitVec 64) (cap len : Nat) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  SavedOff (fun q ↦ σ.own q ∨ InRange buf (24 * cap) q) m m' ∧ m'.df = false ∧ HoleKept m m' ∧
    EAt m'.dmem out (ProverAsm.Mle.foldLadder c len point) ∧
    ∃ σ' : RtState,
      Frame rt σ σ' (fun q ↦ scratch m S q ∨ InRange out 24 q ∨ InRange buf (24 * cap) q)
        (InRange buf (24 * cap)) m m' ∧
      σ'.live = σ.live.erase (buf, 24 * cap)

/-- **`fold_ladder`'s contract** (`FoldLadderSpec`), its callee `free` with `Sc` bytes of stack:
for every runtime state, nonempty `cur`, `point` and header, it returns. -/
def FoldLadderSpec [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ S σ c point buf cap len, Spec (Kraken.label! Field.MultilinearFoldLadder.entryLabel)
    (FoldPre rt S Sc σ c point buf cap len) (FoldPost rt S σ c point buf cap len)

end

end ProverX64V3Clmul.Mle.FoldLadder
