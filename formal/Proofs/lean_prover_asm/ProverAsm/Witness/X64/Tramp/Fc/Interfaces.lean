module

public import ProverAsm.Witness.X64.Tramp.Interfaces
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0

/-!
# `from_committed`'s trampoline: the pieces' contracts

`Witness::from_committed`'s trampoline (`fromCommittedTrampoline`, the ingested
`WitnessWitnessClosure0.code`, `fcCode`) runs, for each task `t` of its claim, `block` on the
inputs it gathers from the committed column, with the extent's slot `t`: `calloc` of the inputs
(`512` instances of `25` lanes), the column's gather, `calloc` of the state and `u`, the input state
sliced, stored into round `0` of the slot (a stream copy) and given to the `lanes` closure, then
`24` rounds, each `linear` into `u`, `u` stored into the slot's round (a stream copy), χ and ι, and
the `lanes` closure where a segment starts; then the three blocks freed.

It is `run`'s `block` compiled again, inlined into another function: its slice, `linear`'s call
and χ with ι are `run`'s code (`SliceSpec`, `RoundSpec`) at other directives, with another frame.
Their contracts here (`FcSliceSpec`, `FcLinearSpec`, `FcChiSpec`) are the hypotheses of
`ProverAsm.Witness.X64.Tramp.Fc.Job`, as `run`'s are of `run`'s trampoline; the rest (the task
loop, the allocations, the gather, the stream copies, the calls) is proved there and in the modules
it imports.

The frame: after `andq $-32, %rsp; subq $1408, %rsp`, RSP is `f`, `32`-aligned, and the 1408 bytes
from `f` are the frame (`FcFrameOk`). Its words (offsets from `f`): `24` `u`, `32` the inputs, `40`
the state (each `calloc`'d, 102400 bytes), `48` the slot's base, `56` a panic's location, `64`
`4096·t + 24`, `72` the environment's closure, `80` the slot's stride (words), `88` `depth`,
`160` the claim's end, `168` `t + 1`; in the rounds `96` the slot's round's address plus `63`, `128`
`u + 32`, `176` and `184` minus and plus the stride in bytes, `192` `u` minus the round's address,
`224` the state plus `32`, `256` the next round. The slice's rows and spills are the bytes from
`96`.

The pieces (directive indices of `fcCode`):

- `FcSliceSpec` (`150 → 653`): the input state sliced from the inputs.
- `FcLinearSpec` (`725 → 730`): `linear` from the state into `u`.
- `FcChiSpec` (`774 → 853`): χ from `u` into the state, and ι.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp
open ProverAsm.Model.KeccakGkr.Witness (sliceIn linearB chi iota)
open ProverAsm.Statement.Keccak (linearStack linearTables rcLabel rcBytes)

@[expose] public section

/-- `from_committed`'s trampoline's code. -/
abbrev fcCode : List Directive := ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code

/-- The frame's bytes from the aligned RSP. -/
def fcFrameBytes : Nat := 1408

/-- **The frame**: RSP `32`-aligned, the frame's bytes data memory that does not wrap around. -/
def FcFrameOk (m : MachineData) : Prop :=
  (rspOf m).toNat % 32 = 0 ∧ Mapped m.dmem (rspOf m) fcFrameBytes ∧ NoWrap (rspOf m) fcFrameBytes

/-- The frame's bytes and the `n` bytes below it. -/
def FcFrameAndBelow (m : MachineData) (n : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 n) (n + fcFrameBytes) p

/-- The frame's word at offset `o`, as an address. -/
def fcPtr (m : MachineData) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (frameWord m o)

/-- The trampoline's constants: the transpose's `vpshufb` mask and its swap masks. -/
def fcTables : List Table :=
  [(".LCPI206_4", [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28,
      29, 22, 23, 30, 31, 22, 23, 30, 31], 32),
    (".LCPI206_1", qwordBytes 1085102592571150095, 8),
    (".LCPI206_2", qwordBytes 3689348814741910323, 8),
    (".LCPI206_3", qwordBytes 6148914691236517205, 8),
    (".LCPI206_5", [255, 0], 2)]

/-- The slice's three frame pointers: R15, R12 and R13 at the frame's offsets `992`, `928` and
`896` (the swap loops' starts). -/
def SwapRegs (m : MachineData) : Prop :=
  reg m .r15 = rspOf m + 992#64 ∧ reg m .r12 = rspOf m + 928#64 ∧ reg m .r13 = rspOf m + 896#64

section
variable [Kraken.Labels]

/-! ## `FcSliceSpec`: the input state sliced (`150 → 653`) -/

/-- **Before the slice** (directive `150`, after the state's and `u`'s allocations): the frame, its
word `32` the inputs (`512` instances of `25` words) and `40` the state (102400 bytes each), apart
from each other and from the frame; the swap loops' frame pointers; the constants, apart from the
state and the frame. -/
def FcSlicePre (m : MachineData) : Prop :=
  let f := rspOf m; let inp := fcPtr m 32; let st := fcPtr m 40
  FcFrameOk m ∧ SwapRegs m ∧
    Mapped m.dmem st stateBytes ∧ NoWrap st stateBytes ∧
    Mapped m.dmem inp stateBytes ∧ NoWrap inp stateBytes ∧
    Apart st stateBytes f fcFrameBytes ∧ Apart inp stateBytes st stateBytes ∧
    Apart inp stateBytes f fcFrameBytes ∧
    TablesIn m.dmem fcTables ∧
    (∀ p, InTables fcTables p → ¬ InRange st stateBytes p ∧ ¬ InRange f fcFrameBytes p)

/-- **After the slice** (directive `653`): the state is the inputs sliced (`sliceIn` of the `512`
instances at the inputs, `decodeInputs`); memory changed only in the state and in the frame's bytes
from `96`; RSP and RBP kept, RBX the state, R10 the task plus one (RBX at the start), the direction
flag kept. -/
def FcSlicePost (m m' : MachineData) : Prop :=
  let f := rspOf m; let st := fcPtr m 40
  rspOf m' = f ∧ reg m' .rbp = reg m .rbp ∧ reg m' .rbx = st ∧ reg m' .r10 = reg m .rbx + 1#64 ∧
    m'.df = m.df ∧
    BufIs m'.dmem st 12800 (sliceIn (decodeInputs (fcPtr m 32) 512 m.dmem)) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange st stateBytes p ∨ InRange (f + 96#64) (fcFrameBytes - 96) p) ∧
    Kept m.dmem m'.dmem

end

/-- **The slice** (`run`'s `SliceSpec`, in `from_committed`'s trampoline). -/
def FcSliceSpec [Host] (k : Nat) : Prop := CodeRange k 150 653 FcSlicePre FcSlicePost

section
variable [Kraken.Labels]

/-! ## `FcLinearSpec`: `linear` into `u` (`725 → 730`) -/

/-- The state and `u` apart, each 102400 bytes of data memory, from each other and from the frame
and the `n` bytes below it. -/
def StU (m : MachineData) (n : Nat) (st u : BitVec 64) : Prop :=
  Mapped m.dmem st stateBytes ∧ NoWrap st stateBytes ∧
    Mapped m.dmem u stateBytes ∧ NoWrap u stateBytes ∧ Apart st stateBytes u stateBytes ∧
    (∀ p, FcFrameAndBelow m n p → ¬ InRange st stateBytes p ∧ ¬ InRange u stateBytes p)

/-- **At a round's start** (directive `725`, `.LBB206_57`): the frame, its word `40` the state and
`24` `u`, RBX the state; the two apart from the frame and `linear`'s stack below it; `linear`'s
tables apart from what is written; the direction flag clear. -/
def FcLinearPre (m : MachineData) : Prop :=
  let st := fcPtr m 40; let u := fcPtr m 24
  let W : BitVec 64 → Prop := fun p ↦
    InRange st stateBytes p ∨ InRange u stateBytes p ∨ FcFrameAndBelow m roundStack p
  FcFrameOk m ∧ BelowOk m roundStack ∧ reg m .rbx = st ∧ StU m roundStack st u ∧
    (∀ t ∈ linearTables, TableOff m.dmem t W) ∧ m.df = false

/-- **After `linear`** (directive `730`): `u` is `linearB` of the state and `u`; memory changed
only in `u` and `linear`'s stack below the frame; RSP and the callee-saved registers kept; the
direction flag clear. -/
def FcLinearPost (m m' : MachineData) : Prop :=
  let f := rspOf m; let st := fcPtr m 40; let u := fcPtr m 24
  rspOf m' = f ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m' r = reg m r) ∧
    m'.df = false ∧
    BufIs m'.dmem u 12800 (linearB (bufOf m.dmem st) (bufOf m.dmem u)) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange u stateBytes p ∨ InRange (f - BitVec.ofNat 64 roundStack) roundStack p) ∧
    Kept m.dmem m'.dmem

end

/-- **`linear` into `u`** (`run`'s `RoundSpec`'s call, in `from_committed`'s trampoline). -/
def FcLinearSpec [Host] (k : Nat) : Prop := CodeRange k 725 730 FcLinearPre FcLinearPost

section
variable [Kraken.Labels]

/-! ## `FcChiSpec`: χ and ι (`774 → 853`) -/

/-- **Before χ** (directive `774`), round `r = R14` (`1 ≤ r ≤ 24`): the frame, its word `40` the
state, `24` `u`, `224` the state plus `32` and `128` `u` plus `32`; the two apart from each other
and the frame; the round constants apart from the state; the direction flag clear. -/
def FcChiPre (m : MachineData) : Prop :=
  let st := fcPtr m 40; let u := fcPtr m 24; let r := (reg m .r14).toNat
  FcFrameOk m ∧ 1 ≤ r ∧ r ≤ 24 ∧
    frameWord m 224 = (st + 32#64).toNat ∧ frameWord m 128 = (u + 32#64).toNat ∧
    StU m 0 st u ∧ TableOff m.dmem (rcLabel, rcBytes) (InRange st stateBytes) ∧ m.df = false

/-- **After ι** (directive `853`, `.LBB206_69`): the state is `iota r` of χ of `u` and the state;
memory changed only in the state; RSP, RBP and R14 kept, RBX the state, the swap loops' frame
pointers; the direction flag clear. -/
def FcChiPost (m m' : MachineData) : Prop :=
  let st := fcPtr m 40; let u := fcPtr m 24; let r := (reg m .r14).toNat
  rspOf m' = rspOf m ∧ reg m' .rbp = reg m .rbp ∧ reg m' .r14 = reg m .r14 ∧ reg m' .rbx = st ∧
    SwapRegs m' ∧ m'.df = false ∧
    BufIs m'.dmem st 12800 (iota r (chi (bufOf m.dmem u) (bufOf m.dmem st))) ∧
    SameOutside m.dmem m'.dmem (InRange st stateBytes) ∧ Kept m.dmem m'.dmem

end

/-- **χ and ι** (`run`'s `RoundSpec`'s, in `from_committed`'s trampoline). -/
def FcChiSpec [Host] (k : Nat) : Prop := CodeRange k 774 853 FcChiPre FcChiPost

end

end ProverAsm.Witness.X64.Tramp.Fc
