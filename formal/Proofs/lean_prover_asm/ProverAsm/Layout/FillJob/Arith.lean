module

public import ProverAsm.Layout.FillJob.Kit
public import ProverAsm.Layout.FillJob.Pieces
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24

/-!
# `Arith`'s fill's trampoline (`XOR`, `MUL`)

`FillCtx::runs::<15, cols<15, Xrow, Arith::fill::{closure#0}>>::{closure#2}` (`Closure0Closure24.code`), the job's
trampoline for both `Arith` tables (`tableFillVtables`' first). Its frame, from RSP after the prologue (six pushes,
`4096 + 88` bytes):

- `24` the height, `32` `-32 t`, `40` the block's row count `min 32 (height - 32 t)`, `88` the task `t`, `96`
  `32 t`, `104` `256 t + 63`, `112` `-256 t`, `120` `256 t`;
- `128`, `136`, `144`, `152`, `160` the environment's words `wo`, `clo`, `np`, `pad`, `hp`; `168` the claim's stop;
- `200` `32 t` (stored after the padding's copy); `344` the block's buffer, `15 · 32` words.

Per task: the padding block copied into the buffer (`memcpy` of `3840` bytes); the block closure
(`FillBlockSpec`, directives `arithHd` to `arithTl`: the guard `32 t < nRows` and the rows, `cols`' closure
inlined); each window of the height streamed (`memcpy` of the unaligned head, `vmovntdq` of the aligned middle,
`memcpy` of the tail); `sfence` and the epilogue after the last task.
-/

namespace ProverAsm.Contract.Layout.FillJobArith

open ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Witness.Closure0Closure24.code

/-- The block closure's piece: from the guard's `subq %rbx, %rax` after `200(%rsp)` is stored to `.LBB454_104`, the
streaming's head. Indices into the ingested `code`, not lines of the `.s` file (`FillPieces`); `arith_pin` checks them. -/
def arithHd : Nat := 67
def arithTl : Nat := 730

/-- The frame's size from RSP, and the buffer's offset. -/
def frameSize : Nat := 4184
def bufOff : Nat := 344

/-- The frame's slots live across the block closure (offset, bytes). -/
def keep : List (Nat × Nat) :=
  [(24, 8), (32, 8), (40, 8), (88, 8), (96, 8), (104, 8), (112, 8), (120, 8), (128, 8), (136, 8), (144, 8),
    (152, 8), (160, 8), (168, 8), (200, 8)]

/-- **The frame at the block closure's piece**, for task `t`: RBX `32 t`, RAX and RDX the trace rows' count; the
height (`24`), `-32 t` (`32`), the block's row count (`40`), `32 t` (`96`, `200`), the closure (`136`). -/
def FrameAt (isXor : Bool) (y : FillEnv) (a : FillArgs) (t : Nat) (m : MachineData) : Prop :=
  (reg m .rbx).toNat = runRows * t ∧ reg m .rdx = reg m .rax ∧
    (reg m .rax).toNat = fillRows (.arith isXor) a.trace ∧ slotAt m 24 a.height ∧
    slotAt m 32 ((2 ^ 64 - runRows * t) % 2 ^ 64) ∧ slotAt m 40 (min runRows (a.height - runRows * t)) ∧
    slotAt m 96 (runRows * t) ∧ slotAt m 200 (runRows * t) ∧ slotAt m 136 y.clo.toNat

/-- **`Arith`'s block closure's contract** (lane A's to prove): `FillBlockSpec` of the piece, for both tables. -/
def ArithBlockSpec [Host] [Kraken.Labels] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed code k → ∀ isXor, ProverAsm.Contract.Layout.FillBlockSpec rt S (.arith isXor) k arithHd arithTl frameSize bufOff keep []
    (FrameAt isXor)

end

open ProverAsm.Contract.Layout.FillPieces in
/-- The directive after `arithHd` is the guard's `jbe` to `.LBB454_104`, at `arithTl`. -/
public theorem arith_pin : (jccTo code (arithHd + 1) ".LClosure0Closure24_104" &&
    labelAt code arithTl ".LClosure0Closure24_104") = true := by decide +kernel

end ProverAsm.Contract.Layout.FillJobArith
