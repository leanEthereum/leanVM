module

public import NativeRustcVmX64.Spec.Sumcheck
public import NativeRustcVmX64.Spec.Layout
public import Bridge.Elf.X64.Spec.Got
public import NativeRustcVm.Bus.Rep
public import NativeRustcVm.Bus.Blocks
public import NativeRustcVm.Bus.FitsModel
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BlockForm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BusLayout.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GkrLayers.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GkrStep.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyGkrGrandProducts.Names

/-!
# The contracts of `bus.rs`'s and `gkr.rs`'s functions on x86-64

The AArch64 contracts (`NativeRustcVmArm.Spec.Bus`) with the System V registers: arguments in
RDI, RSI, RDX, RCX, R8, R9, then on the stack above the return address (`stackArg`, mapped by
`ArgsOk`); an `Option<()>` or `bool` result in AL alone (`OkAl`, `boolRet`); an `Option<…>` result
at the `sret` pointer RDI. Each function uses the stack below RSP (`<fn>Stack` bytes: its pushes,
its frame, the stack arguments it pushes, its callees' return addresses and stacks; `StackOk` also
maps its return address at RSP) and returns with the callee-saved registers kept (and RSP 8
above, `Spec`), no byte changed outside its outputs and that stack. Results are the model's
(`NativeVm.Model`, `Bus.lean`, `Gkr.lean`); a `VM` step's `none` is the Rust's `None` (AL = `0`,
or a tag word `0`), and on it a contract says nothing more than the frame.

- `gkr_step(t, step, s)` (RDI, RSI, RDX; `step ∈ {1, 2}`): the `GkrStateW` at `s`
  becomes `gkrStep step`'s. The point's next `step` coordinates fit its 63 slots; AL is the tag.
- `gkr_layers(t, depth, s)` (RDI, RSI, RDX): `gkrLayers depth` (`depth + |point| ≤ 63`), AL the
  `Option<()>`.
- `verify_gkr_grand_products(out, t, depth, s)` (RDI, RSI, RDX, RCX; `depth ≤ 63`): the count
  root as the `Option<EW>` at `out`, the point and the trees' values at `s`.
- `fingerprints(out, weights, memory, memory_index, bytecode_index, share, pc, memory_count,
  bytecode_count)` (RDI through R9, then stack words 0 through 2): the three fingerprints at
  `out`. The field-element arguments are passed by address.
- `bytecode_share(out, t, weights, bytecode_low, point)` (RDI, RSI, RDX, RCX and R8, R9; `weights`
  its `16` elements, `|bytecode_low| ≤ 63`): `bytecodeShare` as the `Option<(EW, usize, EW)>` at
  `out`, the bytecode point at `point`.
- `bus_layout(out, framework_log_rows, blocks, layout)` (RDI, RSI and RDX, RCX and R8, R9; at most
  3 framework sizes, 49 or 56 blocks, every size at most 30): `busLayout` of the sizes and the
  blocks (`blockW`, at the layout's heights) as the `Option<BusLayoutW>` at `out`, never `None`.
- `block_form(tuple, side_weights, side_beta, form)` (RDI, RSI and RDX, RCX, R8; rustc
  passes the block's tuple alone and `side_beta` by address): `blockForm` of the tuple's forms
  (`tupleOf`) at `form` if it fits a `FormBuf`, AL = `1`; else AL = `0`.
- `accumulate_side(out, forms, scratch, side, blocks, layout, side_layout, framework_fingerprints,
  side_weights, side_beta, point, tree_value)` (RDI, RSI, RDX, RCX, R8 and R9, ten stack words):
  `accumulateSide` of the side's blocks (`blockW` at the layout's heights and rows), the forms
  at `forms` (`FormsAt`), the total as the `Option<EW>` at `out`. No initial value of `scratch`
  is needed: the block form overwrites its length and first term before use.
- `verify_bus_balance(t, layout, bus, claims)` (RDI, RSI, RDX, RCX): `verifyBusBalance` of the
  layout (`LayoutWAt`), the result at `bus` (`BusWAt`, the bytecode's point and claimed value
  included), its claims at `claims` (`ClaimsWAt`), AL the `Option<()>`. The blocks are the data's
  (`busBlocks_eq`).
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (ewsOf wordsOf wordOf ewOf EWsAt EWAt WordAt BufEWAt)

@[expose] public section

/-! ## Stacks -/

/-- The largest of a list. -/
def maxOf (ns : List Nat) : Nat := ns.foldr max 0

/-- The stack `gkr_step` uses: 6 pushes, a 2024-byte frame, a callee's return address and stack,
and two words pushed for `sumcheck`. -/
def gkrStepStack : Nat :=
  2080 + max (maxOf [squeezeStack, polyEvalStack, readScalarsStack, prodEStack,
    sampleChallengesStack, mleStack]) (16 + sumcheckGkrStack)
/-- The stack `gkr_layers` uses: 5 pushes and `gkr_step`'s return address and stack. -/
def gkrLayersStack : Nat := 48 + gkrStepStack
/-- The stack `verify_gkr_grand_products` uses: 4 pushes, an 88-byte frame, a callee's return
address and stack. -/
def verifyGkrStack : Nat := 128 + max readScalarStack gkrLayersStack
/-- The stack `fingerprints` uses: 6 pushes, a 312-byte frame, and `dot`'s return address and stack. -/
def fingerprintsStack : Nat := 368 + dotStack
/-- The stack `bytecode_share` uses: 6 pushes, a 600-byte frame and a callee's return address
and stack. -/
def bytecodeShareStack : Nat :=
  656 + maxOf [readScalarStack, sumcheckPlainStack, eqKernelStack, dotStack, ewMulStack]

section
variable [Kraken.Labels]

/-! ## The GKR walk -/

/-- The `GkrStateW` at `p` beside the `TState` at `t` for a function using `N` bytes of stack. -/
def GkrOk (m : MachineData) (t : BitVec 64) (a : NativeRustcVm.Region) (p : BitVec 64) (N : Nat) : Prop :=
  OutOk m t a p gkrStateBytes N

/-- `gkr_step`'s precondition: `step ∈ {1, 2}` (RSI), the point's next `step` coordinates within
its capacity. -/
def GkrStepPre (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m : MachineData) : Prop :=
  let t := reg m .rdi; let p := reg m .rdx
  StackOk m gkrStepStack ∧ RcAt m gkrStepStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a gkrStepStack ∧ ((reg m .rsi).toNat = 1 ∨ (reg m .rsi).toNat = 2) ∧
    g.point.size + (reg m .rsi).toNat ≤ busPointCap ∧
    GkrOk m t a p gkrStepStack ∧ GkrStateWAt m.dmem p g ∧
    GotAt m gkrStepStack [(t, tstateBytes), (a.addr, a.size), (p, gkrStateBytes),
      (rcAddr, 192)] ["memcpy", "memset"]

/-- `gkr_step`'s postcondition: `gkrStep step g`. -/
def GkrStepPost (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let p := reg m .rdx
  let r := (gkrStep (reg m .rsi).toNat g).run s
  OkAl m' r.isSome ∧
    (∀ g' s', r = some (g', s') → TStateAt m'.dmem t a s' ∧ GkrStateWAt m'.dmem p g') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨ InRange p gkrStateBytes q ∨
      InRange (stackBelow m gkrStepStack) gkrStepStack q) ∧ Saved m m'

/-- `gkr_layers`'s precondition: `depth` (RSI) more coordinates within the point's capacity. -/
def GkrLayersPre (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m : MachineData) : Prop :=
  let t := reg m .rdi; let p := reg m .rdx
  StackOk m gkrLayersStack ∧ RcAt m gkrLayersStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a gkrLayersStack ∧ g.point.size + (reg m .rsi).toNat ≤ busPointCap ∧
    GkrOk m t a p gkrLayersStack ∧ GkrStateWAt m.dmem p g ∧
    GotAt m gkrLayersStack [(t, tstateBytes), (a.addr, a.size), (p, gkrStateBytes),
      (rcAddr, 192)] ["memcpy", "memset"]

/-- `gkr_layers`'s postcondition: `gkrLayers depth g`. -/
def GkrLayersPost (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let p := reg m .rdx
  let r := (gkrLayers (reg m .rsi).toNat g).run s
  OkAl m' r.isSome ∧
    (∀ g' s', r = some (g', s') → TStateAt m'.dmem t a s' ∧ GkrStateWAt m'.dmem p g') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨ InRange p gkrStateBytes q ∨
      InRange (stackBelow m gkrLayersStack) gkrLayersStack q) ∧ Saved m m'

/-- `verify_gkr_grand_products`'s precondition: `depth ≤ 63` (RDX); the `Option<EW>` at `out`
(RDI) and the `GkrStateW` at `s` (RCX) outputs, apart. -/
def VerifyGkrPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let o := reg m .rdi; let t := reg m .rsi; let p := reg m .rcx
  StackOk m verifyGkrStack ∧ RcAt m verifyGkrStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a verifyGkrStack ∧ (reg m .rdx).toNat ≤ busPointCap ∧
    OutOk m t a o 32 verifyGkrStack ∧ GkrOk m t a p verifyGkrStack ∧ Apart o 32 p gkrStateBytes ∧
    GotAt m verifyGkrStack [(t, tstateBytes), (a.addr, a.size), (o, 32),
      (p, gkrStateBytes), (rcAddr, 192)] ["memcpy", "memset"]

/-- `verify_gkr_grand_products`'s postcondition: `verifyGkrGrandProducts depth`, the count root
at `out`, the point and the values at `s`. -/
def VerifyGkrPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let t := reg m .rsi; let p := reg m .rcx
  let r := (verifyGkrGrandProducts (reg m .rdx).toNat).run s
  OptEWAt m'.dmem o (r.map (·.1.1)) ∧
    (∀ c pt vs s', r = some ((c, pt, vs), s') →
      TStateAt m'.dmem t a s' ∧ GkrStateWAt m'.dmem p ⟨vs, pt⟩) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange t tstateBytes q ∨
      InRange p gkrStateBytes q ∨ InRange (stackBelow m verifyGkrStack) verifyGkrStack q) ∧
    Saved m m'

end

/-! ## Fingerprints -/

/-- `n` readable elements of `E` at `p`, apart from `s` bytes of stack and the return address. -/
def EWsOk (m : MachineData) (p : BitVec 64) (n s : Nat) : Prop :=
  Readable m p (24 * n) ∧ OffStack m p (24 * n) s

/-- `fingerprints`'s precondition: the six weights actually read, the three memory values,
the evaluated indices, the share, PC and counts, and the 72-byte output. -/
def FingerprintsPre (m : MachineData) : Prop :=
  let o := reg m .rdi; let N := fingerprintsStack
  StackOk m N ∧ ArgsOk m 3 ∧ EWsOk m (reg m .rsi) 6 N ∧ EWsOk m (reg m .rdx) 3 N ∧
    EWArgOk m (reg m .rcx) N ∧ EWArgOk m (reg m .r8) N ∧ EWArgOk m (reg m .r9) N ∧
    (∀ i < 3, EWArgOk m (stackArg m i) N) ∧
    EWsOk m o 3 N ∧ Apart o 72 (reg m .rsi) 144 ∧ Apart o 72 (reg m .rdx) 72 ∧
    Apart o 72 (reg m .rcx) 24 ∧ Apart o 72 (reg m .r8) 24 ∧ Apart o 72 (reg m .r9) 24 ∧
    Apart o 72 (rspOf m + 8#64) 24 ∧ ∀ i < 3, Apart o 72 (stackArg m i) 24

/-- `fingerprints`'s postcondition: the three fingerprints at `out`. -/
def FingerprintsPost (m m' : MachineData) : Prop :=
  let w := (ewsOf m.dmem (reg m .rsi) 6).toArray
  let mem := (ewsOf m.dmem (reg m .rdx) 3).toArray
  let ml := ewOf m.dmem (reg m .rcx); let bl := ewOf m.dmem (reg m .r8)
  let share := ewOf m.dmem (reg m .r9)
  let pc := ewOf m.dmem (stackArg m 0)
  let mc := ewOf m.dmem (stackArg m 1); let bc := ewOf m.dmem (stackArg m 2)
  let r := #[dot (w.extract 0 3) #[sepStateW, pc, gpow 0],
    dot (w.extract 0 6) (#[sepMemW, ml, mc] ++ mem),
    dot (w.extract 0 3) #[sepBytecodeW, bl, bc] + share]
  EWsAt m'.dmem (reg m .rdi) r.toList ∧ Changes m m' fingerprintsStack (reg m .rdi) 72 ∧ Saved m m'

/-! ## The bytecode share -/

/-- The bytecode point's slots (`[EW; BUS_POINT_CAP + BUS_BITS]`). -/
def sharePointSlots : Nat := busPointCap + 4

/-- `Option<(EW, usize, EW)>` at `o` (64 bytes): tag word `0`; or tag word `1`, the share, the
bytecode point's length, the value. -/
def OptShareAt (d : Mem 64) (o : BitVec 64) : Option (EW × Array EW × EW) → Prop
  | none => WordAt d o 0
  | some (share, p, value) => WordAt d o 1 ∧ EWAt d (off o 8) share ∧
      WordAt d (off o 32) p.size.toUInt64 ∧ EWAt d (off o 40) value

section
variable [Kraken.Labels]

/-- `bytecode_share`'s precondition: `weights` (RDX) its 16 elements, `bytecode_low` (RCX, R8) at
most 63, the output (RDI, 64 bytes) and the point's 67 slots (R9) outputs, apart. -/
def BytecodeSharePre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let o := reg m .rdi; let t := reg m .rsi; let p := reg m .r9
  let N := bytecodeShareStack
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    EWsOk m (reg m .rdx) 16 N ∧ (reg m .r8).toNat ≤ busPointCap ∧
    SliceOk m (reg m .rcx) (reg m .r8) N ∧ OutOk m t a o 64 N ∧
    OutOk m t a p (24 * sharePointSlots) N ∧ Apart o 64 p (24 * sharePointSlots) ∧
    Apart p (24 * sharePointSlots) (reg m .rcx) (24 * (reg m .r8).toNat) ∧
    Apart (reg m .rdx) (24 * 16) t tstateBytes ∧
    Apart (reg m .rcx) (24 * (reg m .r8).toNat) t tstateBytes ∧
    GotAt m N [(t, tstateBytes), (a.addr, a.size), (o, 64), (p, 24 * sharePointSlots),
      (reg m .rdx, 24 * 16), (reg m .rcx, 24 * (reg m .r8).toNat), (rcAddr, 192)] ["memcpy", "memset"]

/-- `bytecode_share`'s postcondition: `bytecodeShare weights bytecode_low`, the share, the
point's length and the value at `out`, the bytecode point at `point`. -/
def BytecodeSharePost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let t := reg m .rsi; let p := reg m .r9
  let N := bytecodeShareStack
  let r := (bytecodeShare (ewsOf m.dmem (reg m .rdx) 16).toArray
    (slice m (reg m .rcx) (reg m .r8))).run s
  OptShareAt m'.dmem o (r.map (·.1)) ∧
    (∀ x s', r = some (x, s') → EWsAt m'.dmem p x.2.1.toList ∧ TStateAt m'.dmem t a s') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 64 q ∨ InRange p (24 * sharePointSlots) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m N) N q) ∧ Saved m m'

end

/-! ## The sides' layouts, forms and totals -/


/-- The stack `bus_layout` uses: 6 pushes, its 1912-byte frame, `stack_offsets`'s return address
and stack (`memset`'s and `memcpy`'s only their return address). -/
def busLayoutStack : Nat := 1968 + stackOffsetsStack
/-- The stack `block_form` uses: 6 pushes, a 56-byte frame, and the return address and stack
of its callees. -/
def blockFormStack : Nat := 112 + max formTermsStack formBufAddScaledStack
/-- The stack `accumulate_side` uses: 6 pushes, a 232-byte frame, a callee's return address and
stack. The scratch `FormBuf` is caller-owned. -/
def accumulateSideStack : Nat :=
  288 + maxOf [eqEvalFnStack, ewMulStack, formBufAddScaledStack, blockFormStack,
    paddingWeightStack, evaluateStack]
/-- The stack `verify_bus_balance` uses: 6 pushes, a 7032-byte frame, a callee's return address
and stack; `fingerprints` uses 32 bytes and `accumulate_side` 80 bytes of caller arguments above
their return addresses. -/
def verifyBusBalanceStack : Nat :=
  7088 + maxOf [busLayoutStack, sampleChallengesStack, squeezeStack, verifyGkrStack,
    readScalarsStack, readScalarStack, pushClaimStack, bytecodeShareStack, indexMleFromStack,
    kpowStack, 32 + fingerprintsStack, 80 + accumulateSideStack, bufEWExtendStack]

/-- An `Option<BusLayoutW>`'s bytes. -/
def optBusLayoutBytes : Nat := 8 + busLayoutBytes

/-- The `n` bytes from `a` readable and apart from the `s` bytes of stack and the return
address. -/
def InOk (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop := Readable m a n ∧ OffStack m a n s

section
variable [Kraken.Labels]

/-- `bus_layout`'s precondition: at most 3 framework sizes (RSI, RDX), each at most 30; the
blocks `bl` (RCX, R8), each of a table; the layout at R9 represents `L`; the output (RDI) apart
from them. The push and pull sides have 56 blocks each, and the count side has 49; the compiled
pair loop specializes to these lengths. The loader slots are separate from all caller areas. -/
def BusLayoutPre (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m : MachineData) : Prop :=
  let o := reg m .rdi; let f := reg m .rsi; let b := reg m .rcx
  let lay := reg m .r9; let N := busLayoutStack
  let nf := 8 * (reg m .rdx).toNat; let nb := 16 * bl.length
  StackOk m N ∧ (reg m .rdx).toNat ≤ 3 ∧ (∀ s ∈ natsOf m f (reg m .rdx).toNat, s ≤ 30) ∧
    InOk m f nf N ∧ (bl.length = 49 ∨ bl.length = 56) ∧ bl.length ≤ maxBlocks ∧
    (reg m .r8).toNat = bl.length ∧
    (∀ x ∈ bl, x.owner < nTables) ∧
    NativeRustcVm.BytesAt m.dmem b (bl.flatMap NativeRustcVm.Data.Block.bytes) ∧ InOk m b nb N ∧
    LayoutWAt m.dmem lay L ∧ InOk m lay layoutBytes N ∧ InOk m o optBusLayoutBytes N ∧
    Apart o optBusLayoutBytes f nf ∧ Apart o optBusLayoutBytes b nb ∧
    Apart o optBusLayoutBytes lay layoutBytes ∧
    GotAt m N ([(o, optBusLayoutBytes), (b, nb), (lay, layoutBytes)] ++
      (if nf = 0 then [] else [(f, nf)])) ["memcpy", "memset"]

/-- `bus_layout`'s postcondition: `busLayout` of the sizes and the blocks at the layout's heights
(whatever their rows) at `out`. -/
def BusLayoutPost (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m m' : MachineData) :
    Prop :=
  let o := reg m .rdi
  (∀ rows, OptBusLayoutWAt m'.dmem o (some (busLayout (natsOf m (reg m .rsi) (reg m .rdx).toNat)
    (bl.map (blockW L.tableLogHeights rows)).toArray))) ∧
    Changes m m' busLayoutStack o optBusLayoutBytes ∧ Saved m m'

/-- The weights (RSI, RDX), the constant coefficient (RCX), and the writable form (R8). -/
def BlockFormPre (m : MachineData) : Prop :=
  let f := reg m .r8; let N := blockFormStack
  StackOk m N ∧ RodataAt m N ∧ (reg m .rdi).toNat < NativeRustcVm.Data.tuples.length ∧
    SliceOk m (reg m .rsi) (reg m .rdx) N ∧ EWArgOk m (reg m .rcx) N ∧
    InOk m f formBufBytes N ∧ RodataApart f formBufBytes ∧
    Apart f formBufBytes (reg m .rsi) (24 * (reg m .rdx).toNat)

/-- `block_form`'s postcondition: `blockForm` of the tuple's forms at R8, when it fits. -/
def BlockFormPost (m m' : MachineData) : Prop :=
  let f := reg m .r8
  let g := blockForm ⟨0, 0, tupleOf (reg m .rdi).toNat, 0⟩ (slice m (reg m .rsi) (reg m .rdx))
    (ewOf m.dmem (reg m .rcx))
  (if g.size ≤ formCap then boolRet m' = 1 ∧ FormBufAt m'.dmem f g else boolRet m' = 0) ∧
    Changes m m' blockFormStack f formBufBytes ∧ Saved m m'

/-- The stack arguments following the layout, side layout and fingerprints' pointer. -/
def accArgs (m : MachineData) : Nat × Array EW × EW × Array EW × EW :=
  ((stackArg m 3).toNat, slice m (stackArg m 4) (stackArg m 5), ewOf m.dmem (stackArg m 6),
    slice m (stackArg m 7) (stackArg m 8), ewOf m.dmem (stackArg m 9))

/-- A read-only region that is separate from the writable forms and scratch. -/
def AccInputOk (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  InOk m p n accumulateSideStack ∧ Apart p n (reg m .rsi) formsBytes ∧
    Apart p n (reg m .rdx) formBufBytes

/-- The scratch form (RDX) is writable and disjoint from all inputs and outputs, but need not
represent a form at entry. -/
def AccumulateSidePre (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block)
    (F : Array (Array FormW)) (SL : BusLayoutW) (m : MachineData) : Prop :=
  let o := reg m .rdi; let fs := reg m .rsi; let sc := reg m .rdx; let b := reg m .r8
  let lay := stackArg m 0; let sl := stackArg m 1; let fp := stackArg m 2
  let N := accumulateSideStack; let nb := 16 * bl.length
  let (n, w, beta, point, tree) := accArgs m
  let fps := (ewsOf m.dmem fp n).toArray
  let B := (bl.map (blockW L.tableLogHeights rows)).toArray
  StackOk m N ∧ RodataAt m N ∧ ArgsOk m 10 ∧ (reg m .rcx).toNat < 3 ∧
    FormsAt m.dmem fs F ∧ InOk m fs formsBytes N ∧ RodataApart fs formsBytes ∧
    InOk m sc formBufBytes N ∧ RodataApart sc formBufBytes ∧ Apart fs formsBytes sc formBufBytes ∧
    1 ≤ bl.length ∧ (reg m .r9).toNat = bl.length ∧
    (∀ x ∈ bl, x.owner < nTables ∧ x.tuple < NativeRustcVm.Data.tuples.length) ∧
    NativeRustcVm.BytesAt m.dmem b (bl.flatMap NativeRustcVm.Data.Block.bytes) ∧ AccInputOk m b nb ∧
    LayoutWAt m.dmem lay L ∧ rows.size = nTables ∧
    NativeRustcVm.WordsAt m.dmem (off lay 80) (rows.toList.map Nat.toUInt64) ∧ AccInputOk m lay layoutBytes ∧
    BusLayoutWAt m.dmem sl SL ∧ SL.tables.size = bl.length ∧ AccInputOk m sl busLayoutBytes ∧
    (0 < n → AccInputOk m fp (24 * n)) ∧ AccInputOk m (stackArg m 4) (24 * (stackArg m 5).toNat) ∧
    AccInputOk m (stackArg m 6) 24 ∧ (stackArg m 8).toNat < 64 ∧
    AccInputOk m (stackArg m 7) (24 * (stackArg m 8).toNat) ∧ AccInputOk m (stackArg m 9) 24 ∧
    SideFits F (reg m .rcx).toNat B SL fps w beta point tree ∧
    InOk m o 32 N ∧ RodataApart o 32 ∧ Apart o 32 fs formsBytes ∧ Apart o 32 sc formBufBytes ∧
    Apart fs formsBytes (rspOf m + 8#64) 80 ∧ Apart sc formBufBytes (rspOf m + 8#64) 80

/-- `accumulate_side`'s postcondition: the updated forms and total. Scratch may have changed. -/
def AccumulateSidePost (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block)
    (F : Array (Array FormW)) (SL : BusLayoutW) (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let fs := reg m .rsi; let sc := reg m .rdx
  let (n, w, beta, point, tree) := accArgs m
  let fps := (ewsOf m.dmem (stackArg m 2) n).toArray
  let B := (bl.map (blockW L.tableLogHeights rows)).toArray
  let r := accumulateSide F (reg m .rcx).toNat B SL fps w beta point tree
  OptEWAt m'.dmem o (some r.2) ∧ FormsAt m'.dmem fs r.1 ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange fs formsBytes q ∨
      InRange sc formBufBytes q ∨ InRange (stackBelow m accumulateSideStack) accumulateSideStack q) ∧ Saved m m'

/-! ## Phase 3 -/

/-- `verify_bus_balance`'s precondition: the transcript (RDI) at `s`; the layout at RSI
represents `L`; the result and scratch (RDX) and the claims (RCX) outputs apart from the
layout, the transcript, the data and the stack. -/
def VerifyBusBalancePre (a : NativeRustcVm.Region) (s : TState) (L : LayoutW) (m : MachineData) :
    Prop :=
  let t := reg m .rdi; let lay := reg m .rsi; let bus := reg m .rdx; let cl := reg m .rcx
  let N := verifyBusBalanceStack
  StackOk m N ∧ RcAt m N ∧ RodataAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    LayoutWAt m.dmem lay L ∧ InOk m lay layoutBytes N ∧ Apart lay layoutBytes t tstateBytes ∧
    OutOk m t a bus busBytes N ∧ RodataApart bus busBytes ∧ Apart bus busBytes lay layoutBytes ∧
    OutOk m t a cl claimsBytes N ∧ RodataApart cl claimsBytes ∧
    Apart cl claimsBytes lay layoutBytes ∧ Apart bus busBytes cl claimsBytes ∧
    RodataApart t tstateBytes ∧
    GotAt m N ([(t, tstateBytes), (a.addr, a.size), (lay, layoutBytes),
      (bus, busBytes), (cl, claimsBytes), (rcAddr, 192)] ++
      ([.tuples, .tables, .padding, .pushBlocks, .pullBlocks, .countBlocks, .one] :
        List NativeRustcVm.Data.Item).map (fun i => (rodataAddr i, i.bytes.length)))
      ["memcpy", "memset"]

/-- `verify_bus_balance`'s postcondition: `verifyBusBalance L`; on `some`, the next transcript,
the result at `bus`, its claims at `claims`; AL the `Option<()>`. -/
def VerifyBusBalancePost (a : NativeRustcVm.Region) (s : TState) (L : LayoutW)
    (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let bus := reg m .rdx; let cl := reg m .rcx
  let N := verifyBusBalanceStack
  let r := (verifyBusBalance L).run s
  OkAl m' r.isSome ∧
    (∀ res s', r = some (res, s') → TStateAt m'.dmem t a s' ∧ BusWAt m'.dmem bus res ∧
      ClaimsWAt m'.dmem cl res.claims) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨ InRange bus busBytes q ∨
      InRange cl claimsBytes q ∨ InRange (stackBelow m N) N q) ∧ Saved m m'

end

end

end NativeRustcVmX64
