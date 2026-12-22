module

public import ProverAsm.Layout.FillJob.Kit
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure22

/-!
# `SET`'s fill's trampoline

`FillCtx::runs::<8, cols<8, Srow, SetTable::fill::{closure#0}>>::{closure#2}` (`Closure0Closure22.code`), the job's
trampoline for `SET` (`tableFillVtables`' second). Its frame, from RSP after the prologue (six pushes, `2328` bytes):

- `8` the height, `16` `-32 t`, `24` the block's row count `min 32 (height - 32 t)`, `56` the task `t`, `64`
  `32 t`, `72` `256 t + 63`, `80` `-256 t`, `88` `256 t`;
- `96`, `104`, `112`, `120`, `128` the environment's words `wo`, `clo`, `np`, `pad`, `hp`; `136` the claim's stop;
- `168` `32 t` (stored after the padding's copy); `280` the block's buffer, `8 · 32` words.

Per task: the padding block copied into the buffer (`memcpy` of `2048` bytes); the block closure
(`FillBlockSpec`, directives `setHd` to `setTl`: the guard `32 t < nRows` and the rows, `cols`' closure inlined);
each window of the height streamed (`memcpy` of the unaligned head, `vmovntdq` of the aligned middle, `memcpy` of
the tail); `sfence` and the epilogue after the last task.
-/

namespace ProverAsm.Contract.Layout.FillJobSet

open ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Witness.Closure0Closure22.code

/-- The block closure's piece: from the guard's `subq %rbx, %rax` after `168(%rsp)` is stored (`65`) to
`.LBB448_58`, the streaming's head (`434`). -/
def setHd : Nat := 65
def setTl : Nat := 434

/-- The frame's size from RSP, and the buffer's offset. -/
def frameSize : Nat := 2328
def bufOff : Nat := 280

/-- The frame's slots live across the block closure (offset, bytes). -/
def keep : List (Nat × Nat) :=
  [(8, 8), (16, 8), (24, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 8), (96, 8), (104, 8), (112, 8),
    (120, 8), (128, 8), (136, 8), (168, 8)]

/-- **The frame at the block closure's piece**, for task `t`: RBX `32 t`, RAX and RDX the trace rows' count; the
height (`8`), `-32 t` (`16`), the block's row count (`24`), `32 t` (`64`, `168`), the closure (`104`). -/
def FrameAt (y : FillEnv) (a : FillArgs) (t : Nat) (m : MachineData) : Prop :=
  (reg m .rbx).toNat = runRows * t ∧ reg m .rdx = reg m .rax ∧
    (reg m .rax).toNat = fillRows .set a.trace ∧ slotAt m 8 a.height ∧
    slotAt m 16 ((2 ^ 64 - runRows * t) % 2 ^ 64) ∧ slotAt m 24 (min runRows (a.height - runRows * t)) ∧
    slotAt m 64 (runRows * t) ∧ slotAt m 168 (runRows * t) ∧ slotAt m 104 y.clo.toNat

/-- **`SET`'s block closure's contract** (lane A's to prove): `FillBlockSpec` of the piece. -/
def SetBlockSpec [Host] [Kraken.Labels] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed code k → ProverAsm.Contract.Layout.FillBlockSpec rt S .set k setHd setTl frameSize bufOff keep [] FrameAt

end

end ProverAsm.Contract.Layout.FillJobSet
