module

public import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BlockForm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BusLayout.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BytecodeShare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints.Names
public import Bridge.NativeRustcVmArm.Code.Vm.GkrLayers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.GkrStep.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyGkrGrandProducts.Names
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVmArm.Spec.Layout
public import NativeRustcVm.Bus.Rep
public import NativeRustcVm.Bus.Blocks
public import NativeRustcVm.Bus.FitsModel

/-!
# The contracts of `bus.rs`'s and `gkr.rs`'s functions on AArch64

Each function uses the stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its
precondition) and returns with the callee-saved registers and SP kept (`Saved`), no byte changed
outside its outputs and that stack. Results are the model's (`NativeVm.Model`, `Bus.lean`,
`Gkr.lean`); a `VM` step's `none` is the Rust's `None` (X0 = `0`, or a tag word `0`), and on it a
contract says nothing more than the frame.

- `gkr_step(t, step, s)` (X0 to X2; rustc specialised the body to `step ∈ {1, 2}`): the
  `GkrStateW` at `s` (`GkrStateWAt`) becomes `gkrStep step`'s; the point stays within its 63
  slots (`|point| + step ≤ 63`, as `verify_bus_balance`'s `depth < 64` makes it).
- `gkr_layers(t, depth, s)` (X0 to X2): `gkrLayers depth` (`depth + |point| ≤ 63`).
- `verify_gkr_grand_products(out, t, depth, s)` (X0 to X3; `depth ≤ 63`): the count root as the
  `Option<EW>` at `out`, the point and the trees' values at `s`.
- `fingerprints(out, weights, memory, memory_index, bytecode_index, share, pc, memory_count,
  bytecode_count)` (X0 to X7, then the first stack argument): the three fingerprints at `out`.
  The six weights and three memory values are read by pointer, as are all other `EW` arguments.
- `bytecode_share(out, t, weights, bytecode_low, point)` (X0 to X5; `weights` its `16` elements,
  `|bytecode_low| ≤ 63`): `bytecodeShare` as the `Option<(EW, usize, EW)>` at `out`, the bytecode
  point at `point`.
- `bus_layout(out, framework_log_rows, blocks, layout)` (X0 to X5; at most 3 framework sizes, 1 to
  56 blocks, every size at most 30): `busLayout` of the sizes and the blocks (`blockW`, at the
  layout's heights) as the `Option<BusLayoutW>` at `out`, never `None`.
- `block_form(tuple, side_weights, side_beta, form)` (X0 to X4; rustc passes the block's tuple
  alone, and `side_beta` by pointer): `blockForm` at `form` if it fits a `FormBuf`, X0 = `1`;
  else X0 = `0`.
- `accumulate_side(out, forms, scratch, side, blocks, layout, side_layout, framework_fingerprints,
  side_weights, side_beta, point, tree_value)` (X0 to X7 and stack): `accumulateSide` of the
  side's blocks (`blockW` at the layout's heights and rows), the forms at `forms` (`FormsAt`), the
  total as the `Option<EW>` at `out`. The forms fit their `FormBuf`s (`SideFits`).
- `verify_bus_balance(t, layout, bus, claims)` (X0 to X3): `verifyBusBalance` of the layout
  (`LayoutWAt`), the result at `bus` (`BusWAt`, the bytecode's point and claimed value included),
  its claims at `claims` (`ClaimsWAt`), X0 the `Option<()>`. The blocks are the data's
  (`busBlocks_eq`).
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (ewsOf wordsOf wordOf ewOf EWsAt EWAt WordAt BufEWAt)

@[expose] public section

/-! ## Symbols -/


/-! ## Stacks -/

/-- The largest of a list. -/
def maxOf (ns : List Nat) : Nat := ns.foldr max 0

/-- The stack `gkr_step` uses: its 2096-byte frame and its largest callee's stack. -/
def gkrStepStack : Nat :=
  2096 + maxOf [squeezeStack, polyEvalStack, sumcheckGkrStack, readScalarsStack,
    prodEStack, sampleChallengesStack, mleStack]
/-- The stack `gkr_layers` uses. -/
def gkrLayersStack : Nat := 32 + gkrStepStack
/-- The stack `verify_gkr_grand_products` uses. -/
def verifyGkrStack : Nat := 128 + max readScalarStack gkrLayersStack
/-- The stack `fingerprints` uses. -/
def fingerprintsStack : Nat := 400 + dotStack
/-- The stack `bytecode_share` uses. -/
def bytecodeShareStack : Nat :=
  672 + maxOf [readScalarStack, sumcheckPlainStack, eqKernelStack, dotStack, ewMulStack]

section
variable [Kraken.Labels]

/-! ## The GKR walk -/

/-- The `GkrStateW` at `p` beside the `TState` at `t` for a function using `N` bytes of stack. -/
def GkrOk (m : MachineData) (t : BitVec 64) (a : NativeRustcVm.Region) (p : BitVec 64) (N : Nat) : Prop :=
  OutOk m t a p gkrStateBytes N

/-- `gkr_step`'s precondition: `step ∈ {1, 2}` (X1), and the point has room for `step`
more coordinates. -/
def GkrStepPre (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X2.toBitVec
  StackOk m gkrStepStack ∧ RcAt m gkrStepStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a gkrStepStack ∧ (m.regs.X1.toNat = 1 ∨ m.regs.X1.toNat = 2) ∧
    g.point.size + m.regs.X1.toNat ≤ busPointCap ∧
    GkrOk m t a p gkrStepStack ∧ GkrStateWAt m.dmem p g

/-- `gkr_step`'s postcondition: `gkrStep step g`. -/
def GkrStepPost (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X2.toBitVec
  let r := (gkrStep m.regs.X1.toNat g).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ g' s', r = some (g', s') → TStateAt m'.dmem t a s' ∧ GkrStateWAt m'.dmem p g') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨ InRange p gkrStateBytes q ∨
      InRange (stackBelow m gkrStepStack) gkrStepStack q) ∧ Saved m m'

/-- `gkr_layers`'s precondition: `depth` (X1) more coordinates within the point's capacity. -/
def GkrLayersPre (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X2.toBitVec
  StackOk m gkrLayersStack ∧ RcAt m gkrLayersStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a gkrLayersStack ∧ g.point.size + m.regs.X1.toNat ≤ busPointCap ∧
    GkrOk m t a p gkrLayersStack ∧ GkrStateWAt m.dmem p g

/-- `gkr_layers`'s postcondition: `gkrLayers depth g`. -/
def GkrLayersPost (a : NativeRustcVm.Region) (s : TState) (g : GkrStateW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X2.toBitVec
  let r := (gkrLayers m.regs.X1.toNat g).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ g' s', r = some (g', s') → TStateAt m'.dmem t a s' ∧ GkrStateWAt m'.dmem p g') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨ InRange p gkrStateBytes q ∨
      InRange (stackBelow m gkrLayersStack) gkrLayersStack q) ∧ Saved m m'

/-- `verify_gkr_grand_products`'s precondition: `depth ≤ 63` (X2); the `Option<EW>` at `out`
(X0) and the `GkrStateW` at `s` (X3) outputs, apart. -/
def VerifyGkrPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let t := m.regs.X1.toBitVec; let p := m.regs.X3.toBitVec
  StackOk m verifyGkrStack ∧ RcAt m verifyGkrStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a verifyGkrStack ∧ m.regs.X2.toNat ≤ busPointCap ∧
    OutOk m t a o 32 verifyGkrStack ∧ GkrOk m t a p verifyGkrStack ∧ Apart o 32 p gkrStateBytes

/-- `verify_gkr_grand_products`'s postcondition: `verifyGkrGrandProducts depth`, the count root at
`out`, the point and the values at `s`. -/
def VerifyGkrPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let t := m.regs.X1.toBitVec; let p := m.regs.X3.toBitVec
  let r := (verifyGkrGrandProducts m.regs.X2.toNat).run s
  OptEWAt m'.dmem o (r.map (·.1.1)) ∧
    (∀ c pt vs s', r = some ((c, pt, vs), s') →
      TStateAt m'.dmem t a s' ∧ GkrStateWAt m'.dmem p ⟨vs, pt⟩) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange t tstateBytes q ∨
      InRange p gkrStateBytes q ∨ InRange (stackBelow m verifyGkrStack) verifyGkrStack q) ∧
    Saved m m'

end

/-! ## Fingerprints -/

/-- `n` readable elements of `E` at `p`, apart from `s` bytes of stack. -/
def EWsOk (m : MachineData) (p : BitVec 64) (n s : Nat) : Prop :=
  Readable m p (24 * n) ∧ OffStack m p (24 * n) s

/-- The word `k` bytes above SP (a stack argument). -/
def stackArg (m : MachineData) (k : Nat) : UInt64 :=
  wordOf m.dmem (m.regs.SP.toBitVec + BitVec.ofNat 64 k)

/-- `fingerprints`'s precondition: the output and all input elements are readable and off the
stack. The output is disjoint from the inputs, which are read across the three dot products. -/
def FingerprintsPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let sp := m.regs.SP.toBitVec; let N := fingerprintsStack
  StackOk m N ∧ Readable m sp 8 ∧ EWsOk m o 3 N ∧
    ∀ x ∈ [(m.regs.X1.toBitVec, 6), (m.regs.X2.toBitVec, 3), (m.regs.X3.toBitVec, 1),
      (m.regs.X4.toBitVec, 1), (m.regs.X5.toBitVec, 1), (m.regs.X6.toBitVec, 1),
      (m.regs.X7.toBitVec, 1), ((stackArg m 0).toBitVec, 1)],
      EWsOk m x.1 x.2 N ∧ Apart o 72 x.1 (24 * x.2)

/-- `fingerprints`'s postcondition: the three fingerprints at `out`, using the two indices
already evaluated by the caller. -/
def FingerprintsPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  let w n := (ewsOf m.dmem m.regs.X1.toBitVec n).toArray
  let mem := (ewsOf m.dmem m.regs.X2.toBitVec 3).toArray
  let v (p : UInt64) := ewOf m.dmem p.toBitVec
  let fps := [dot (w 3) #[sepStateW, v m.regs.X6, gpow 0],
    dot (w 6) (#[sepMemW, v m.regs.X3, v m.regs.X7] ++ mem),
    dot (w 3) #[sepBytecodeW, v m.regs.X4, v (stackArg m 0)] + v m.regs.X5]
  EWsAt m'.dmem o fps ∧ Changes m m' fingerprintsStack o 72 ∧ Saved m m'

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

/-- `bytecode_share`'s precondition: `weights` (X2) its 16 elements, `bytecode_low` (X3, X4) at
most 63, the output (X0, 64 bytes) and the point's 67 slots (X5) outputs, apart. -/
def BytecodeSharePre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let t := m.regs.X1.toBitVec; let p := m.regs.X5.toBitVec
  let N := bytecodeShareStack
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    EWsOk m m.regs.X2.toBitVec 16 N ∧ m.regs.X4.toNat ≤ busPointCap ∧
    SliceOk m m.regs.X3 m.regs.X4 N ∧ OutOk m t a o 64 N ∧ OutOk m t a p (24 * sharePointSlots) N ∧
    Apart o 64 p (24 * sharePointSlots) ∧
    Apart p (24 * sharePointSlots) m.regs.X3.toBitVec (24 * m.regs.X4.toNat) ∧
    Apart m.regs.X2.toBitVec (24 * 16) t tstateBytes ∧
    Apart m.regs.X3.toBitVec (24 * m.regs.X4.toNat) t tstateBytes

/-- `bytecode_share`'s postcondition: `bytecodeShare weights bytecode_low`, the share, the point's
length and the value at `out`, the bytecode point at `point`. -/
def BytecodeSharePost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let t := m.regs.X1.toBitVec; let p := m.regs.X5.toBitVec
  let N := bytecodeShareStack
  let r := (bytecodeShare (ewsOf m.dmem m.regs.X2.toBitVec 16).toArray
    (slice m m.regs.X3 m.regs.X4)).run s
  OptShareAt m'.dmem o (r.map (·.1)) ∧
    (∀ x s', r = some (x, s') → EWsAt m'.dmem p x.2.1.toList ∧ TStateAt m'.dmem t a s') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 64 q ∨ InRange p (24 * sharePointSlots) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m N) N q) ∧ Saved m m'

end

/-! ## The sides' layouts, forms and totals -/


/-- The stack `bus_layout` uses: its 2000-byte frame and `stack_offsets`'s (`memset`'s and
`memcpy`'s none). -/
def busLayoutStack : Nat := 2000 + stackOffsetsStack
/-- The stack `block_form` uses. -/
def blockFormStack : Nat := 96 + max formTermsStack formBufAddScaledStack
/-- The stack `accumulate_side` uses: its 368-byte frame and its callees' largest. -/
def accumulateSideStack : Nat :=
  368 + maxOf [eqEvalFnStack, ewMulStack, formBufAddScaledStack, blockFormStack,
    paddingWeightStack, evaluateStack]
/-- The `verify_bus_balance` frame and the largest of its callees' stack requirements. -/
def verifyBusBalanceStack : Nat :=
  7168 + maxOf [busLayoutStack, sampleChallengesStack, squeezeStack, verifyGkrStack,
    readScalarsStack, readScalarStack, pushClaimStack, bytecodeShareStack, bufExtendStack,
    indexMleFromStack, kpowStack, fingerprintsStack, accumulateSideStack]

/-- An `Option<BusLayoutW>`'s bytes. -/
def optBusLayoutBytes : Nat := 8 + busLayoutBytes

/-- The `n` bytes from `a` readable and apart from the `s` bytes of stack. -/
def InOk (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop := Readable m a n ∧ OffStack m a n s

section
variable [Kraken.Labels]

/-- `bus_layout`'s precondition: at most 3 framework sizes (X1, X2), each at most 30; the blocks
`bl` (X3, X4), 1 to 55 of them, each of a table; the layout at X5 represents `L`; the output (X0)
apart from them. -/
def BusLayoutPre (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let f := m.regs.X1.toBitVec; let b := m.regs.X3.toBitVec
  let lay := m.regs.X5.toBitVec; let N := busLayoutStack
  let nf := 8 * m.regs.X2.toNat; let nb := 16 * bl.length
  StackOk m N ∧ m.regs.X2.toNat ≤ 3 ∧ (∀ s ∈ natsOf m m.regs.X1 m.regs.X2.toNat, s ≤ 30) ∧
    InOk m f nf N ∧ 1 ≤ bl.length ∧ bl.length ≤ maxBlocks ∧ m.regs.X4.toNat = bl.length ∧
    (∀ x ∈ bl, x.owner < nTables) ∧
    NativeRustcVm.BytesAt m.dmem b (bl.flatMap NativeRustcVm.Data.Block.bytes) ∧ InOk m b nb N ∧
    LayoutWAt m.dmem lay L ∧ InOk m lay layoutBytes N ∧ InOk m o optBusLayoutBytes N ∧
    Apart o optBusLayoutBytes f nf ∧ Apart o optBusLayoutBytes b nb ∧
    Apart o optBusLayoutBytes lay layoutBytes

/-- `bus_layout`'s postcondition: `busLayout` of the sizes and the blocks at the layout's heights
(whatever their rows) at `out`. -/
def BusLayoutPost (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m m' : MachineData) :
    Prop :=
  let o := m.regs.X0.toBitVec
  (∀ rows, OptBusLayoutWAt m'.dmem o (some (busLayout (natsOf m m.regs.X1 m.regs.X2.toNat)
    (bl.map (blockW L.tableLogHeights rows)).toArray))) ∧
    Changes m m' busLayoutStack o optBusLayoutBytes ∧ Saved m m'

/-- `block_form`'s precondition: a tuple of `TUPLES` (X0), the weights (X1, X2), the `FormBuf` at
X4 an output apart from the stack, the data and the weights, and the side beta at X3. -/
def BlockFormPre (m : MachineData) : Prop :=
  let f := m.regs.X4.toBitVec; let N := blockFormStack
  StackOk m N ∧ RodataAt m N ∧ m.regs.X0.toNat < NativeRustcVm.Data.tuples.length ∧
    SliceOk m m.regs.X1 m.regs.X2 N ∧ InOk m f formBufBytes N ∧ RodataApart f formBufBytes ∧
    Apart f formBufBytes m.regs.X1.toBitVec (24 * m.regs.X2.toNat) ∧
    EWsOk m m.regs.X3.toBitVec 1 N

/-- `block_form`'s postcondition: `blockForm` of the tuple's forms at X4, when it fits. -/
def BlockFormPost (m m' : MachineData) : Prop :=
  let f := m.regs.X4.toBitVec
  let g := blockForm ⟨0, 0, tupleOf m.regs.X0.toNat, 0⟩ (slice m m.regs.X1 m.regs.X2)
    (ewOf m.dmem m.regs.X3.toBitVec)
  (if g.size ≤ formCap then m'.regs.X0 = 1 ∧ FormBufAt m'.dmem f g else m'.regs.X0 = 0) ∧
    Changes m m' blockFormStack f formBufBytes ∧ Saved m m'

/-- `accumulate_side`'s stack arguments: the fingerprints, the weights, `side_beta`,
the point and the tree's value. -/
def accArgs (m : MachineData) : Array EW × Array EW × EW × Array EW × EW :=
  (slice m (stackArg m 0) (stackArg m 8), slice m (stackArg m 16) (stackArg m 24),
    ewOf m.dmem (stackArg m 32).toBitVec, slice m (stackArg m 40) (stackArg m 48),
    ewOf m.dmem (stackArg m 56).toBitVec)

/-- `accumulate_side`'s precondition: the forms at X1 represent `F`, the scratch `FormBuf`
is at X2, and the side (X3) is below `3`. Its blocks (X4, X5) and layout (X6) give the model's
blocks, with placements at X7. The stack arguments and inputs are readable and disjoint from
the regions the function writes. -/
def AccumulateSidePre (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block)
    (F : Array (Array FormW)) (SL : BusLayoutW) (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let fs := m.regs.X1.toBitVec; let scratch := m.regs.X2.toBitVec
  let b := m.regs.X4.toBitVec; let lay := m.regs.X6.toBitVec; let sl := m.regs.X7.toBitVec
  let N := accumulateSideStack; let nb := 16 * bl.length
  let (fps, w, beta, point, tree) := accArgs m
  let B := (bl.map (blockW L.tableLogHeights rows)).toArray
  let written := [(o, 32), (fs, formsBytes), (scratch, formBufBytes)]
  let inputs := [(b, nb), (lay, layoutBytes), (sl, busLayoutBytes), (m.regs.SP.toBitVec, 64),
    -- Add the fingerprint slice only when the machine can read an element.
    ((stackArg m 16).toBitVec, 24 * (stackArg m 24).toNat), ((stackArg m 32).toBitVec, 24),
    ((stackArg m 40).toBitVec, 24 * (stackArg m 48).toNat), ((stackArg m 56).toBitVec, 24)] ++
    (if (stackArg m 8).toNat = 0 then [] else [((stackArg m 0).toBitVec, 24 * (stackArg m 8).toNat)])
  StackOk m N ∧ RodataAt m N ∧ m.regs.X3.toNat < 3 ∧ FormsAt m.dmem fs F ∧
    1 ≤ bl.length ∧ m.regs.X5.toNat = bl.length ∧
    (∀ x ∈ bl, x.owner < nTables ∧ x.tuple < NativeRustcVm.Data.tuples.length) ∧
    NativeRustcVm.BytesAt m.dmem b (bl.flatMap NativeRustcVm.Data.Block.bytes) ∧
    LayoutWAt m.dmem lay L ∧ rows.size = nTables ∧
    NativeRustcVm.WordsAt m.dmem (off lay 80) (rows.toList.map Nat.toUInt64) ∧
    BusLayoutWAt m.dmem sl SL ∧ SL.tables.size = bl.length ∧ (stackArg m 48).toNat < 64 ∧
    SideFits F m.regs.X3.toNat B SL fps w beta point tree ∧
    written.Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2) ∧
    (∀ x ∈ written, InOk m x.1 x.2 N ∧ RodataApart x.1 x.2) ∧
    ∀ x ∈ inputs, InOk m x.1 x.2 N ∧ ∀ y ∈ written, Apart x.1 x.2 y.1 y.2

/-- `accumulate_side`'s postcondition: `accumulateSide`, its forms at X1, its total at X0, with
the temporary form in the caller's scratch region at X2. -/
def AccumulateSidePost (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block)
    (F : Array (Array FormW)) (SL : BusLayoutW) (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let fs := m.regs.X1.toBitVec; let scratch := m.regs.X2.toBitVec
  let (fps, w, beta, point, tree) := accArgs m
  let B := (bl.map (blockW L.tableLogHeights rows)).toArray
  let r := accumulateSide F m.regs.X3.toNat B SL fps w beta point tree
  OptEWAt m'.dmem o (some r.2) ∧ FormsAt m'.dmem fs r.1 ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange fs formsBytes q ∨
      InRange scratch formBufBytes q ∨
      InRange (stackBelow m accumulateSideStack) accumulateSideStack q) ∧ Saved m m'

/-! ## Phase 3 -/

/-- `verify_bus_balance`'s precondition: the transcript (X0) at `s`; the layout at X1 represents
`L`; the bus's result (X2) and the claims (X3) outputs apart from the layout, the
transcript, the data and the stack. -/
def VerifyBusBalancePre (a : NativeRustcVm.Region) (s : TState) (L : LayoutW) (m : MachineData) :
    Prop :=
  let t := m.regs.X0.toBitVec; let lay := m.regs.X1.toBitVec; let bus := m.regs.X2.toBitVec
  let cl := m.regs.X3.toBitVec
  let N := verifyBusBalanceStack
  StackOk m N ∧ RcAt m N ∧ RodataAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    LayoutWAt m.dmem lay L ∧ InOk m lay layoutBytes N ∧ Apart lay layoutBytes t tstateBytes ∧
    OutOk m t a bus busBytes N ∧ RodataApart bus busBytes ∧ Apart bus busBytes lay layoutBytes ∧
    OutOk m t a cl claimsBytes N ∧ RodataApart cl claimsBytes ∧
    Apart cl claimsBytes lay layoutBytes ∧ Apart bus busBytes cl claimsBytes ∧
    RodataApart t tstateBytes

/-- `verify_bus_balance`'s postcondition: `verifyBusBalance L`; on `some`, the next transcript,
the result at `bus`, its claims at `claims`. -/
def VerifyBusBalancePost (a : NativeRustcVm.Region) (s : TState) (L : LayoutW)
    (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let bus := m.regs.X2.toBitVec; let cl := m.regs.X3.toBitVec
  let N := verifyBusBalanceStack
  let r := (verifyBusBalance L).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ res s', r = some (res, s') → TStateAt m'.dmem t a s' ∧ BusWAt m'.dmem bus res ∧
      ClaimsWAt m'.dmem cl res.claims) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨ InRange bus busBytes q ∨
      InRange cl claimsBytes q ∨ InRange (stackBelow m N) N q) ∧ Saved m m'

end

end

end NativeRustcVmArm
