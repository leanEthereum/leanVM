module

public import NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings.Names
public import NativeRustcVmArm.Code.Vm.RowsLeaf.Names
public import NativeRustcVmArm.Code.Vm.SumcheckOfGkrStep.Names
public import NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmArm.Code.Vm.SumcheckOfVerifyLayer.Names
public import NativeRustcVmArm.Code.Vm.TStateClimbLevel.Names
public import NativeRustcVmArm.Code.Vm.TStateQueryOpenings.Names
public import NativeRustcVmArm.Code.Vm.TStateSumcheckRoundPoly.Names
public import NativeRustcVmArm.Code.Vm.TranscriptInsD.Names
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Spec.Arrays
public import NativeRustcVm.Transcript.Merkle
public import NativeRustcVm.Sumcheck.Model

/-!
# The contracts of `transcript.rs`'s openings and sumcheck functions on AArch64

Each function uses the stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its
precondition) and returns with the callee-saved registers and SP kept, no byte changed outside its
outputs and that stack (`stackBelow`). Those that hash or touch the transcript read the round
constants (`RcAt`). A digest and a slice of `u64` are their words end to end
(`NativeRustcVm.WordsAt`), a slice of `E` its elements (`NativeRustcVm.EWsAt`). The transcript's
functions take the `TState` at `t` representing the model's `s`, its cursors in the proof area `a`
(`TStateAt`) and leave it representing the next state (`NextAt`); on the model's `none` they say
nothing more of it than the frame. Results are the model's (`NativeVm.Model`):

- `ins_d(sorted, n, x)` (X0, X1, X2; `n < QUERY_CAP`): the `n` words at `sorted`, in its
  `QUERY_CAP` words, become `insD` of them and `x`, their count in X0.
- `TState::climb_level(t, nodes, n, next)` (X0 to X3; `n ≤ QUERY_CAP`): `climbLevel` of the `n`
  nodes at `nodes` (`NodesAt`); on `Some`, X0 = `1`, the parents at `next` (`QUERY_CAP` nodes) and
  their count in X1; on `None`, X0 = `0`.
- `keccak256_words::<query_openings's closure>(out, count, len, rows, k)` (X0 to X4; rustc passed
  the closure's `&Rows` and `k`, `count` the leaf's width, `len` its bytes): the 4 words at `out`
  become `hashWords` of leaf `k` of the `Rows` at `rows` (`RowsW.leafAt`).
- `Rows::leaf(rows, position, out)` (X0, X1, X2): `RowsW.leaf position` of the `Rows` at `rows`;
  on `Some`, X0 = `1`, the leaf's words at `out` (`MAX_LEAF_WORDS` words) and their count in X1;
  on `None`, X0 = `0`.
- `TState::query_openings(out, t, i, queries, n, merkle)` (X0 to X5; at most `QUERY_CAP` queries,
  root `i`'s leaves at most `MAX_LEAF_WORDS` words): `queryOpenings i queries`, the `Option<Rows>`
  at `out` (`OptRowsAt`), its rows' bytes in the proof area and its positions at the start of the
  `MerkleW` at `merkle`.
- `TState::sumcheck_round_poly(t, count, claim, eq, msg)` (X0, X1, `claim` X2, X3, `&eq` X4,
  `msg` X5; `2 ≤ count ≤ 5`, rustc dropped the Rust's test for its callers' counts):
  `sumcheckRoundPoly count claim eq`, the round polynomial's `count` coefficients at `msg`.
- `TState::sumcheck(out, t, claim, count, equality, slots)` with `sumcheck_plain`'s closure
  (X0, X1, `claim` X2, X3, `count` X4, slots X5, X6): `sumcheckPlain claim count n`, the
  challenges in the `n` slots, the final claim the `Option<EW>` at `out`.
- the same with `gkr_step`'s closure `|i| point.get(i)` (`point` X5, X6, slots X7 and the stack
  argument at SP): `sumcheckFn claim count (point[·]?) n` (`sumcheck claim count (point.map
  some)` when `n = |point|`, `sumcheckFn_getElem?`).
- the same with `verify_layer`'s closure `|i| old.get(i)` and `count = 3` (rustc dropped the
  argument; `old` X4, X5, slots X6, X7).
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm NativeVm.Model LeanVM.Protocol.Compile NativeRustcVm.Transcript
open NativeRustcVm.Sumcheck

@[expose] public section

/-! ## Stacks -/

/-- `ins_d` uses no stack. -/
def insDStack : Nat := 0
/-- The stack `climb_level` uses: its 208-byte frame and the larger of `back_digest`'s and
`hash_pair`'s. -/
def climbLevelStack : Nat := 208 + max backDigestStack hashPairStack
/-- The stack `keccak256_words::<query_openings's closure>` uses: its 352-byte frame and
`keccak_f`'s (`memset` uses none). -/
def keccak256WordsLeafStack : Nat := 352 + keccakFStack
/-- `Rows::leaf` uses no stack. -/
def rowsLeafStack : Nat := 0
/-- The stack `query_openings` uses: its 208-byte frame and the largest of `ins_d`'s,
`keccak256_words`'s and `climb_level`'s (`memcpy` uses none). -/
def queryOpeningsStack : Nat :=
  208 + max insDStack (max keccak256WordsLeafStack climbLevelStack)
/-- The stack `sumcheck_round_poly` uses: its 112-byte frame and the largest of its callees'. -/
def roundPolyStack : Nat :=
  112 + max (max readScalarStack readScalarsStack)
    (max (max sumEStack bitLengthStack) (max grindStack ewMulStack))
/-- The largest stack of the sumcheck loop's callees. -/
def sumcheckCallStack : Nat := max roundPolyStack (max squeezeStack polyEvalStack)
/-- The stack `sumcheck` with `sumcheck_plain`'s closure uses: its 160-byte frame and its
callees'. -/
def sumcheckPlainStack : Nat := 160 + sumcheckCallStack
/-- The stack `sumcheck` with `gkr_step`'s closure uses: its 192-byte frame and its callees'. -/
def sumcheckGkrStack : Nat := 192 + sumcheckCallStack
/-- The stack `sumcheck` with `verify_layer`'s closure uses: its 176-byte frame and its
callees'. -/
def sumcheckLayerStack : Nat := 176 + sumcheckCallStack

/-! ## Values -/

/-- The round polynomial's largest count (`MAX_COUNT`). -/
def maxCount : Nat := 5

section
variable [Labels]

/-! ## `ins_d` -/

/-- `ins_d`'s precondition: the `n < QUERY_CAP` words `ps` (X1 = `n`) at the start of the
`QUERY_CAP` words at X0. -/
def InsDPre (ps : List UInt64) (m : MachineData) : Prop :=
  let p := m.regs.X0.toBitVec
  StackOk m insDStack ∧ ps.length = m.regs.X1.toNat ∧ ps.length < queryCap ∧
    NativeRustcVm.WordsAt m.dmem p ps ∧ Mapped m.dmem p (8 * queryCap) ∧ NoWrap p (8 * queryCap)

/-- `ins_d`'s postcondition: `insD ps x` (`x` X2) at X0, its length in X0. -/
def InsDPost (ps : List UInt64) (m m' : MachineData) : Prop :=
  let p := m.regs.X0.toBitVec
  let ps' := NativeVm.Transcript.insD ps m.regs.X2
  m'.regs.X0.toNat = ps'.length ∧ NativeRustcVm.WordsAt m'.dmem p ps' ∧
    SameOutside m.dmem m'.dmem (InRange p (8 * queryCap)) ∧ Saved m m'

/-! ## `climb_level` -/

/-- `climb_level`'s precondition: the `n ≤ QUERY_CAP` nodes `ns` at X1 (X2 = `n`) apart from the
stack and the `TState`, the next level's array (X3, `QUERY_CAP` nodes) an output apart from
them. -/
def ClimbLevelPre (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) (m : MachineData) :
    Prop :=
  let t := m.regs.X0.toBitVec; let nodes := m.regs.X1.toBitVec; let next := m.regs.X3.toBitVec
  let N := climbLevelStack
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    ns.length = m.regs.X2.toNat ∧ ns.length ≤ queryCap ∧ NodesAt m.dmem nodes ns ∧
    NoWrap nodes (nodeBytes * ns.length) ∧
    Apart nodes (nodeBytes * ns.length) (stackBelow m N) N ∧
    Apart nodes (nodeBytes * ns.length) t tstateBytes ∧
    OutOk m t a next (nodeBytes * queryCap) N ∧
    Apart next (nodeBytes * queryCap) nodes (nodeBytes * ns.length)

/-- `climb_level`'s postcondition: `climbLevel ns`, X0 its tag; on `Some`, the parents at X3 and
their count in X1. -/
def ClimbLevelPost (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) (m m' : MachineData) :
    Prop :=
  let t := m.regs.X0.toBitVec; let next := m.regs.X3.toBitVec
  let r := (climbLevel ns).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ ps s', r = some (ps, s') → m'.regs.X1.toNat = ps.length ∧ NodesAt m'.dmem next ps) ∧
    NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange next (nodeBytes * queryCap) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m climbLevelStack) climbLevelStack q) ∧
    Saved m m'

/-! ## `keccak256_words::<query_openings's closure>` -/

/-- The precondition of `keccak256_words::<query_openings's closure>`: the `Rows` `rows` at X3
(its bytes in the proof area `a`, its positions at `q`), apart from the stack; X1 the leaf's
width, X2 its bytes, X4 = `k` a position's index; the output (X0) apart from the stack. -/
def Keccak256WordsLeafPre (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW)
    (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let r := m.regs.X3.toBitVec
  let N := keccak256WordsLeafStack
  StackOk m N ∧ RcAt m N ∧ RowsAt m.dmem r a q rows ∧ NoWrap r rowsBytes ∧
    m.regs.X1.toNat = rows.zeros + rows.row ∧ m.regs.X2.toNat = 8 * (rows.zeros + rows.row) ∧
    m.regs.X4.toNat < rows.positions.size ∧
    Apart r rowsBytes (stackBelow m N) N ∧ Apart a.addr a.size (stackBelow m N) N ∧
    NoWrap a.addr a.size ∧ Mapped m.dmem out 32 ∧ NoWrap out 32 ∧ Apart out 32 (stackBelow m N) N ∧
    Apart out 32 rcAddr 192

/-- The postcondition of `keccak256_words::<query_openings's closure>`: the 4 words at X0 are
`hashWords` of leaf `k` (X4). -/
def Keccak256WordsLeafPost (rows : RowsW) (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  NativeRustcVm.WordsAt m'.dmem out (hashWords (rows.leafAt m.regs.X4.toNat)).toList ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 32 p ∨
      InRange (stackBelow m keccak256WordsLeafStack) keccak256WordsLeafStack p) ∧ Saved m m'

/-! ## `Rows::leaf` -/

/-- `Rows::leaf`'s precondition: the `Rows` `rows` at X0 (its bytes in the proof area `a`, its
positions at `q`, among `QUERY_CAP` words); the output (X2, `MAX_LEAF_WORDS` words) apart from
them. -/
def RowsLeafPre (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m : MachineData) :
    Prop :=
  let r := m.regs.X0.toBitVec; let out := m.regs.X2.toBitVec
  StackOk m rowsLeafStack ∧ RowsAt m.dmem r a q rows ∧ NoWrap r rowsBytes ∧
    NoWrap q (8 * queryCap) ∧ NoWrap a.addr a.size ∧
    Mapped m.dmem out (8 * maxLeafWords) ∧ NoWrap out (8 * maxLeafWords) ∧
    Apart out (8 * maxLeafWords) r rowsBytes ∧ Apart out (8 * maxLeafWords) a.addr a.size ∧
    Apart out (8 * maxLeafWords) q (8 * queryCap)

/-- `Rows::leaf`'s postcondition: `rows.leaf position` (X1), X0 its tag; on `Some`, the leaf at
X2 and its word count in X1. -/
def RowsLeafPost (rows : RowsW) (m m' : MachineData) : Prop :=
  let out := m.regs.X2.toBitVec
  let r := rows.leaf m.regs.X1
  m'.regs.X0 = okWord r.isSome ∧
    (∀ ws, r = some ws → m'.regs.X1.toNat = ws.size ∧ NativeRustcVm.WordsAt m'.dmem out ws.toList) ∧
    SameOutside m.dmem m'.dmem (InRange out (8 * maxLeafWords)) ∧ Saved m m'

/-! ## `query_openings` -/

/-- `query_openings`'s precondition: at most `QUERY_CAP` positions `Q` (X3, X4 = `|Q|`) apart from
the stack and the `MerkleW` (X5); root `i`'s (X2) leaves at most `MAX_LEAF_WORDS` words; the
output (X0, `rowsBytes`) and the `MerkleW` outputs, apart. -/
def QueryOpeningsPre (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64)
    (m : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let out := m.regs.X0.toBitVec; let pos := m.regs.X3.toBitVec
  let n := m.regs.X4.toNat; let mw := m.regs.X5.toBitVec
  let N := queryOpeningsStack
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    (∀ root, s.roots[m.regs.X2.toNat]? = some root → root.width ≤ maxLeafWords) ∧
    Q.size = n ∧ Q.size ≤ queryCap ∧ NativeRustcVm.WordsAt m.dmem pos Q.toList ∧
    NoWrap pos (8 * n) ∧ Apart pos (8 * n) (stackBelow m N) N ∧
    Apart pos (8 * n) mw merkleBytes ∧
    OutOk m t a out rowsBytes N ∧ OutOk m t a mw merkleBytes N ∧
    Apart out rowsBytes mw merkleBytes

/-- `query_openings`'s postcondition: `queryOpenings i Q`'s rows (`i` X2) at X0, read in the
proof area, their positions at X5. -/
def QueryOpeningsPost (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64)
    (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let out := m.regs.X0.toBitVec; let mw := m.regs.X5.toBitVec
  let r := (queryOpenings m.regs.X2.toNat Q).run s
  OptRowsAt m'.dmem out a mw (r.map (·.1)) ∧ NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out rowsBytes q ∨ InRange t tstateBytes q ∨
      InRange mw merkleBytes q ∨
      InRange (stackBelow m queryOpeningsStack) queryOpeningsStack q) ∧ Saved m m'

/-! ## `sumcheck_round_poly` -/

/-- `sumcheck_round_poly`'s precondition: `2 ≤ count ≤ 5` (X1), the `Option<EW>` `e` at X4
apart from the stack, the message buffer (X5, `maxCount` elements) an output. -/
def RoundPolyPre (a : NativeRustcVm.Region) (s : TState) (e : Option EW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let ep := m.regs.X4.toBitVec
  StackOk m roundPolyStack ∧ RcAt m roundPolyStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a roundPolyStack ∧ 2 ≤ m.regs.X1.toNat ∧ m.regs.X1.toNat ≤ maxCount ∧
    OptEWAt m.dmem ep e ∧ NoWrap ep 24 ∧ Apart ep 24 (stackBelow m roundPolyStack) roundPolyStack ∧
    OutOk m t a m.regs.X5.toBitVec (16 * maxCount) roundPolyStack

/-- `sumcheck_round_poly`'s postcondition: `sumcheckRoundPoly count claim e`, the polynomial at
X5. -/
def RoundPolyPost (a : NativeRustcVm.Region) (s : TState) (e : Option EW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let msg := m.regs.X5.toBitVec
  let r := (sumcheckRoundPoly m.regs.X1.toNat ⟨m.regs.X2, m.regs.X3⟩ e).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ xs s', r = some (xs, s') → NativeRustcVm.EWsAt m'.dmem msg xs.toList) ∧
    NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange msg (16 * maxCount) q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m roundPolyStack) roundPolyStack q) ∧ Saved m m'

/-! ## `sumcheck` -/

/-- What a sumcheck leaves: the final claim as the `Option<EW>` at `out`, the challenges in the
slots at `slots`, the `TState` at `t` the next state. -/
def SumcheckOut (d : Mem 64) (t : BitVec 64) (a : NativeRustcVm.Region) (out slots : BitVec 64)
    (r : Option ((Array EW × EW) × TState)) : Prop :=
  OptEWAt d out (r.map (·.1.2)) ∧
    (∀ xs c s', r = some ((xs, c), s') → NativeRustcVm.EWsAt d slots xs.toList) ∧ NextAt d t a r

/-- A sumcheck's precondition, `N` bytes of stack: `2 ≤ count ≤ 5`, the output (`Option<EW>`,
24 bytes, at `out`) and the `n` slots at `slots` outputs, apart from each other. -/
def SumcheckOk (a : NativeRustcVm.Region) (s : TState) (m : MachineData) (t out slots : BitVec 64)
    (count n N : Nat) : Prop :=
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    2 ≤ count ∧ count ≤ maxCount ∧ OutOk m t a out 24 N ∧ OutOk m t a slots (16 * n) N ∧
    Apart out 24 slots (16 * n)

/-- `sumcheck::<sumcheck_plain's closure>`'s precondition. -/
def SumcheckPlainPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  SumcheckOk a s m m.regs.X1.toBitVec m.regs.X0.toBitVec m.regs.X5.toBitVec m.regs.X4.toNat
    m.regs.X6.toNat sumcheckPlainStack

/-- `sumcheck::<sumcheck_plain's closure>`'s postcondition: `sumcheckPlain claim count n`. -/
def SumcheckPlainPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let out := m.regs.X0.toBitVec; let slots := m.regs.X5.toBitVec
  let n := m.regs.X6.toNat
  SumcheckOut m'.dmem t a out slots
      ((sumcheckPlain ⟨m.regs.X2, m.regs.X3⟩ m.regs.X4.toNat n).run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out 24 q ∨ InRange slots (16 * n) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m sumcheckPlainStack) sumcheckPlainStack q) ∧
    Saved m m'

/-- `sumcheck::<gkr_step's closure>`'s precondition: the point `pt` (X5, X6 = `|pt|`) apart from
the stack, the `TState` and the slots; the slots' count `n` the word at SP. -/
def SumcheckGkrPre (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (n : Nat) (m : MachineData) :
    Prop :=
  let t := m.regs.X1.toBitVec; let p := m.regs.X5.toBitVec; let slots := m.regs.X7.toBitVec
  let sp := m.regs.SP.toBitVec
  SumcheckOk a s m t m.regs.X0.toBitVec slots m.regs.X4.toNat n sumcheckGkrStack ∧
    pt.size = m.regs.X6.toNat ∧ NativeRustcVm.EWsAt m.dmem p pt.toList ∧ NoWrap p (16 * pt.size) ∧
    Apart p (16 * pt.size) (stackBelow m sumcheckGkrStack) sumcheckGkrStack ∧
    Apart p (16 * pt.size) t tstateBytes ∧ Apart p (16 * pt.size) slots (16 * n) ∧
    n < 2 ^ 64 ∧ NativeRustcVm.WordAt m.dmem sp n.toUInt64 ∧ NoWrap sp 8

/-- `sumcheck::<gkr_step's closure>`'s postcondition: `n` rounds, round `i`'s equality factor
`pt[i]?`. -/
def SumcheckGkrPost (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (n : Nat) (m m' : MachineData) :
    Prop :=
  let t := m.regs.X1.toBitVec; let out := m.regs.X0.toBitVec; let slots := m.regs.X7.toBitVec
  SumcheckOut m'.dmem t a out slots
      ((sumcheckFn ⟨m.regs.X2, m.regs.X3⟩ m.regs.X4.toNat (pt[·]?) n).run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out 24 q ∨ InRange slots (16 * n) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m sumcheckGkrStack) sumcheckGkrStack q) ∧
    Saved m m'

/-- `sumcheck::<verify_layer's closure>`'s precondition: count `3`; the point `pt` (X4, X5 =
`|pt|`) apart from the stack, the `TState` and the `n` slots (X6, X7). -/
def SumcheckLayerPre (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (m : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let p := m.regs.X4.toBitVec; let slots := m.regs.X6.toBitVec
  let n := m.regs.X7.toNat
  SumcheckOk a s m t m.regs.X0.toBitVec slots 3 n sumcheckLayerStack ∧
    pt.size = m.regs.X5.toNat ∧ NativeRustcVm.EWsAt m.dmem p pt.toList ∧ NoWrap p (16 * pt.size) ∧
    Apart p (16 * pt.size) (stackBelow m sumcheckLayerStack) sumcheckLayerStack ∧
    Apart p (16 * pt.size) t tstateBytes ∧ Apart p (16 * pt.size) slots (16 * n)

/-- `sumcheck::<verify_layer's closure>`'s postcondition: `n` rounds of count `3`, round `i`'s
equality factor `pt[i]?`. -/
def SumcheckLayerPost (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let out := m.regs.X0.toBitVec; let slots := m.regs.X6.toBitVec
  let n := m.regs.X7.toNat
  SumcheckOut m'.dmem t a out slots ((sumcheckFn ⟨m.regs.X2, m.regs.X3⟩ 3 (pt[·]?) n).run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out 24 q ∨ InRange slots (16 * n) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m sumcheckLayerStack) sumcheckLayerStack q) ∧
    Saved m m'

end

end

end NativeRustcVmArm
