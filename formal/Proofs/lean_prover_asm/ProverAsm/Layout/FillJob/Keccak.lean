module

public import ProverAsm.Layout.FillJob.Kit
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2

/-!
# `KECCAK`'s fill's trampoline

`FillCtx::runs::<137, KeccakTable::fill::{closure#0}>::{closure#2}` (`Closure0Closure2.code`), the job's trampoline
for `KECCAK` (`tableFillVtables`' fifth). Its prologue pushes RBP and five registers, aligns RSP down to `32` and
probes `32 + 49152 + 2304` bytes; the frame below the aligned base, from RSP (`0` modulo `32`):

- `24` `32 t`, `312` `-32 t`, `328` `256 t`, `640` `256 t + 63`, `648` `-256 t`, `656` the windows' array `wo`, `664`
  `32 t` (stored after the padding's copy);
- `944` the closure `clo`, `952` `np`, `960` `pad`, `968` `hp`, `976` the claim's stop;
- `2912` `clmul`'s mask `0x8888888888888888`, four times (32 bytes); `16392` the block's buffer, `137 · 32` words.

Per task: the padding block copied into the buffer (`memcpy` of `35072` bytes); the block closure
(`FillBlockSpec`, directives `keccakHd` to `keccakTl`: the guard `32 t < nRows`, the block's input lanes gathered
and permuted (`keccak_f_many`: four states at a time, then `keccak_f` on the rest), each row written); each window
of the height streamed. RBX (`t`), R12 (the height), R13 (`32`) and R14 (the block's row count) are live across the
piece's end: the guard's branch reaches it with them, the rows' end reloads them.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Witness.Closure0Closure2.code

/-- The block closure's piece: from the guard's `subq %r15, %rcx` after `664(%rsp)` is stored (`82`) to
`.LBB420_229`, the streaming's head (`2481`). -/
def keccakHd : Nat := 82
def keccakTl : Nat := 2481

/-- The frame's size from RSP to the aligned base, and the buffer's offset. -/
def frameSize : Nat := 51488
def bufOff : Nat := 16392

/-- The frame's slots live across the block closure (offset, bytes). -/
def keep : List (Nat × Nat) :=
  [(24, 8), (312, 8), (328, 8), (640, 8), (648, 8), (656, 8), (664, 8), (944, 8), (952, 8), (960, 8), (968, 8),
    (976, 8), (2912, 32)]

/-- The registers live across the piece's end. -/
def regs : List Reg64 := [.rbx, .r12, .r13, .r14]

/-- `clmul`'s mask of the bits `3` modulo `4`. -/
def mask3 : Nat := 0x8888888888888888

/-- **The frame at the block closure's piece**, for task `t`: RSP `0` modulo `32`; RBX `t`, R15 `32 t`, R12 the
height, R13 `32`, R14 the block's row count, RCX and RDX the trace rows' count; `32 t` (`24`, `664`), `-32 t`
(`312`), `256 t` (`328`), the closure (`944`), `clmul`'s mask (`2912`). -/
def FrameAt (y : FillEnv) (a : FillArgs) (t : Nat) (m : MachineData) : Prop :=
  (rspOf m).toNat % 32 = 0 ∧ (reg m .rbx).toNat = t ∧ (reg m .r15).toNat = runRows * t ∧
    (reg m .r12).toNat = a.height ∧ (reg m .r13).toNat = runRows ∧
    (reg m .r14).toNat = min runRows (a.height - runRows * t) ∧ reg m .rdx = reg m .rcx ∧
    (reg m .rcx).toNat = fillRows .keccak a.trace ∧ slotAt m 24 (runRows * t) ∧
    slotAt m 312 ((2 ^ 64 - runRows * t) % 2 ^ 64) ∧ slotAt m 328 (8 * runRows * t) ∧
    slotAt m 664 (runRows * t) ∧ slotAt m 944 y.clo.toNat ∧ ∀ j < 4, slotAt m (2912 + 8 * j) mask3

/-- **`KECCAK`'s block closure's contract** (lane A's to prove): `FillBlockSpec` of the piece. -/
def KeccakBlockSpec [Host] [Kraken.Labels] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed code k → FillBlockSpec rt S .keccak k keccakHd keccakTl frameSize bufOff keep regs FrameAt

end

end ProverAsm.Contract.Layout.FillJobKeccak
