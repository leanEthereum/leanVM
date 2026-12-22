module

public import ProverAsm.Layout.FillJob.Kit
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2

/-!
# `JUMP`'s fill's trampoline

`FillCtx::runs::<14, JumpTable::fill::{closure#2}>::{closure#2}` (`Closure2Closure2.code`), the job's trampoline for
`JUMP` (`tableFillVtables`' fourth). Its frame, from RSP after the prologue (six pushes, `3928 + 48` bytes, RSP `0`
modulo `16`):

- `16` the height, `24` `-32 t`, `32` the block's row count `min 32 (height - 32 t)`, `80` the task `t`, `104`
  `32 t`, `112` `256 t + 63`, `120` `-256 t`, `128` `256 t`;
- `136` the windows' array `wo` (also in RBX), `152` the closure `clo`, `168` `np`, `176` `pad`, `184` `hp`, `192`
  the claim's stop;
- `208` `32 t` (stored after the padding's copy); `240` the reduction's constant `27` (`vpclmulqdq` operand, 16
  bytes); `344` the block's buffer, `14 · 32` words.

Per task: the padding block copied into the buffer (`memcpy` of `3584` bytes); the block closure
(`FillBlockSpec`, directives `jumpHd` to `jumpTl`: the guard `32 t < nRows`, the rows with the running product of the
conditions in column `W`, `F64::inv` of the product and the backward pass); each window of the height streamed
(`memcpy` of the unaligned head, `vmovntdq` of the aligned middle, `memcpy` of the tail), the windows' array read
through RBX, which the piece keeps.
-/

namespace ProverAsm.Contract.Layout.FillJobJump

open ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Witness.Closure2Closure2.code

/-- The block closure's piece: from the guard's `subq %r14, %rcx` after `208(%rsp)` is stored (`69`) to
`.LBB426_115`, the streaming's head (`804`). -/
def jumpHd : Nat := 69
def jumpTl : Nat := 804

/-- The frame's size from RSP, and the buffer's offset. -/
def frameSize : Nat := 3976
def bufOff : Nat := 344

/-- The frame's slots live across the block closure (offset, bytes). -/
def keep : List (Nat × Nat) :=
  [(16, 8), (24, 8), (32, 8), (80, 8), (104, 8), (112, 8), (120, 8), (128, 8), (136, 8), (152, 8), (168, 8),
    (176, 8), (184, 8), (192, 8), (208, 8), (240, 16)]

/-- The registers live across the piece's end: RBX, the windows' array, which the streaming reads. -/
def regs : List Reg64 := [.rbx]

/-- **The frame at the block closure's piece**, for task `t`: RSP `0` modulo `16`; RBX the windows' array, R14
`32 t`, RCX and RDX the trace rows' count; the height (`16`), `-32 t` (`24`), the block's row count (`32`), `32 t`
(`104`, `208`), the windows' array (`136`), the closure (`152`), the reduction's constant (`240`). -/
def FrameAt (y : FillEnv) (a : FillArgs) (t : Nat) (m : MachineData) : Prop :=
  (rspOf m).toNat % 16 = 0 ∧ reg m .rbx = y.wo ∧ (reg m .r14).toNat = runRows * t ∧ reg m .rdx = reg m .rcx ∧
    (reg m .rcx).toNat = fillRows .jump a.trace ∧ slotAt m 16 a.height ∧
    slotAt m 24 ((2 ^ 64 - runRows * t) % 2 ^ 64) ∧ slotAt m 32 (min runRows (a.height - runRows * t)) ∧
    slotAt m 104 (runRows * t) ∧ slotAt m 208 (runRows * t) ∧ slotAt m 136 y.wo.toNat ∧
    slotAt m 152 y.clo.toNat ∧ slotAt m 240 27 ∧ slotAt m 248 0

/-- **`JUMP`'s block closure's contract** (lane A's to prove): `FillBlockSpec` of the piece. -/
def JumpBlockSpec [Host] [Kraken.Labels] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed code k → FillBlockSpec rt S .jump k jumpHd jumpTl frameSize bufOff keep regs FrameAt

end

end ProverAsm.Contract.Layout.FillJobJump
