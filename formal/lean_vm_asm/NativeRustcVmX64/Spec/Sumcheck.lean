module

public import NativeRustcVmX64.Spec.Transcript
public import NativeRustcVmX64.Spec.Arrays
public import Elf.X64.Spec.Got
public import NativeRustcVm.Transcript.Merkle
public import NativeRustcVm.Sumcheck.Model
public import NativeRustcVmX64.Code.Vm.Keccak256WordsOfQueryOpenings.Names
public import NativeRustcVmX64.Code.Vm.RowsLeaf.Names
public import NativeRustcVmX64.Code.Vm.SumcheckOfGkrStep.Names
public import NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmX64.Code.Vm.SumcheckOfVerifyLayer.Names
public import NativeRustcVmX64.Code.Vm.TStateClimbLevel.Names
public import NativeRustcVmX64.Code.Vm.TStateQueryOpenings.Names
public import NativeRustcVmX64.Code.Vm.TStateSumcheckRoundPoly.Names
public import NativeRustcVmX64.Code.Vm.TranscriptInsD.Names

/-!
# The contracts of `transcript.rs`'s openings and sumcheck functions on x86-64

The AArch64 contracts (`NativeRustcVmArm.Spec.Sumcheck`) with the System V registers: arguments in
RDI, RSI, RDX, RCX, R8, R9, then on the stack above the return address (`stackArg`, mapped by
`ArgsOk`); a slice result in RAX, RDX; an `Option<()>` in AL (`OkAl`). Each function uses the
stack below RSP (`<fn>Stack` bytes: its pushes, its frame, its callees' return addresses and
stacks; `StackOk` also maps its return address at RSP) and returns with the callee-saved registers
kept (and RSP 8 above, `Spec`), no byte changed outside its outputs and that stack. Those that hash
or touch the transcript read the round constants (`RcAt`) and ordinary-memory GOT slots
(`GotAt`), disjoint from their stack and protected areas. Results are the model's
(`NativeVm.Model`):

- `ins_d(sorted, n, x)` (RDI, RSI, RDX; `n < QUERY_CAP`): the `n` words at `sorted`, in its
  `QUERY_CAP` words, become `insD` of them and `x`, their count in RAX.
- `TState::climb_level(t, nodes, n, next)` (RDI to RCX; `n ≤ QUERY_CAP`): `climbLevel` of the
  `n` nodes at `nodes` (`NodesAt`); on `Some`, RAX = `1`, the parents at `next` (`QUERY_CAP` nodes)
  and their count in RDX; on `None`, RAX = `0`.
- `keccak256_words::<query_openings's closure>(out, count, len, rows, k)` (RDI to R8; rustc passed
  the closure's `&Rows` and `k`, `count` the leaf's width, `len` its bytes): the 4 words at `out`
  become `hashWords` of leaf `k` of the `Rows` at `rows` (`RowsW.leafAt`).
- `Rows::leaf(rows, position, out)` (RDI, RSI, RDX): `RowsW.leaf position` of the `Rows` at `rows`;
  on `Some`, RAX = `1`, the leaf's words at `out` (`MAX_LEAF_WORDS` words) and their count in RDX;
  on `None`, RAX = `0`.
- `TState::query_openings(out, t, i, queries, n, merkle)` (RDI to R9; at most `QUERY_CAP`
  queries, root `i`'s leaves at most `MAX_LEAF_WORDS` words):
  `queryOpenings i queries`, the `Option<Rows>` at `out` (`OptRowsAt`), its rows' bytes in the proof
  area and its positions at the start of the `MerkleW` at `merkle`.
- `TState::sumcheck_round_poly(t, count, claim, eq, msg)` (RDI, RSI, `claim` RDX, RCX, `&eq` R8,
  `msg` R9; `2 ≤ count ≤ 5`, rustc dropped the Rust's test for its callers' counts):
  `sumcheckRoundPoly count claim eq`, the round polynomial's `count` coefficients at `msg`; its
  `sum_e` calls take at most `count - 1 ≤ 4` elements (`SumEPre`'s `len ≤ 16`).
- `TState::sumcheck(out, t, claim, count, equality, slots)` with `sumcheck_plain`'s closure
  (RDI, RSI, `claim` RDX, RCX, `count` R8, slots R9 and the stack argument `n`):
  `sumcheckPlain claim count n`, the challenges in the `n` slots, the final claim the
  `Option<EW>` at `out`.
- the same with `gkr_step`'s closure `|i| point.get(i)` (`point` R9 and the stack argument
  `|point|`, then the stack arguments slots, `n`): `sumcheckFn claim count (point[·]?) n`
  (`sumcheck claim count (point.map some)` when `n = |point|`, `sumcheckFn_getElem?`). It reads
  the slots' address and `|point|` from the stack in every round: the `TState` and the slots are
  apart from the arguments.
- the same with `verify_layer`'s closure `|i| old.get(i)` and `count = 3` (rustc dropped the
  argument; `old` R8, R9, then the stack arguments slots, `n`; the slots' address read in every
  round).
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm NativeVm.Model LeanVM.Protocol.Compile NativeRustcVm.Transcript
open NativeRustcVm.Sumcheck

@[expose] public section

/-! ## Stacks -/

/-- The stack `ins_d` uses: its 6 pushes. -/
def insDStack : Nat := 48
/-- The stack `climb_level` uses: 6 pushes, its 136-byte frame, then the return address and the
larger stack of `back_digest`'s (none) and `hash_pair`'s. -/
def climbLevelStack : Nat := 48 + 136 + 8 + hashPairStack
/-- The stack `keccak256_words::<query_openings's closure>` uses: 6 pushes, its 280-byte frame,
then the return address and the larger stack of `memset`'s (none) and `keccak_f`'s. -/
def keccak256WordsLeafStack : Nat := 48 + 280 + 8 + keccakFStack
/-- The stack `Rows::leaf` uses: its 5 pushes. -/
def rowsLeafStack : Nat := 40
/-- The stack `query_openings` uses: 6 pushes, its 152-byte frame, then the return address and the
largest stack of `ins_d`'s, `keccak256_words`'s and `climb_level`'s. -/
def queryOpeningsStack : Nat :=
  48 + 152 + 8 + max insDStack (max keccak256WordsLeafStack climbLevelStack)
/-- The stack `sumcheck_round_poly` uses: 6 pushes, its 56-byte frame, then the return address and
the largest stack of its callees'. -/
def roundPolyStack : Nat :=
  48 + 56 + 8 + max (max readScalarStack readScalarsStack)
    (max (max sumEStack bitLengthStack) (max grindStack ewMulStack))
/-- The largest stack of the sumcheck loop's callees. -/
def sumcheckCallStack : Nat := max roundPolyStack (max squeezeStack polyEvalStack)
/-- The stack `sumcheck` with `sumcheck_plain`'s closure uses: 6 pushes, its 120-byte frame,
then a callee's return address and stack. -/
def sumcheckPlainStack : Nat := 48 + 120 + 8 + sumcheckCallStack
/-- The stack `sumcheck` with `gkr_step`'s closure uses: 6 pushes, its 136-byte frame, then a
callee's return address and stack. -/
def sumcheckGkrStack : Nat := 48 + 136 + 8 + sumcheckCallStack
/-- The stack `sumcheck` with `verify_layer`'s closure uses: 6 pushes, its 136-byte frame, then a
callee's return address and stack. -/
def sumcheckLayerStack : Nat := 48 + 136 + 8 + sumcheckCallStack

/-! ## Values -/

/-- The round polynomial's largest count (`MAX_COUNT`). -/
def maxCount : Nat := 5

section
variable [Labels]

/-! ## `ins_d` -/

/-- `ins_d`'s precondition: the `n < QUERY_CAP` words `ps` (RSI = `n`) at the start of the
`QUERY_CAP` words at RDI, apart from the stack. -/
def InsDPre (ps : List UInt64) (m : MachineData) : Prop :=
  let p := reg m .rdi
  StackOk m insDStack ∧ ps.length = (reg m .rsi).toNat ∧ ps.length < queryCap ∧
    NativeRustcVm.WordsAt m.dmem p ps ∧ Mapped m.dmem p (8 * queryCap) ∧ NoWrap p (8 * queryCap) ∧
    Apart p (8 * queryCap) (stackBelow m insDStack) (insDStack + 8)

/-- `ins_d`'s postcondition: `insD ps x` (`x` RDX) at RDI, its length in RAX. -/
def InsDPost (ps : List UInt64) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  let ps' := NativeVm.Transcript.insD ps (.ofBitVec (reg m .rdx))
  (reg m' .rax).toNat = ps'.length ∧ NativeRustcVm.WordsAt m'.dmem p ps' ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p (8 * queryCap) q ∨
      InRange (stackBelow m insDStack) insDStack q) ∧ Saved m m'

/-! ## `climb_level` -/

/-- `climb_level`'s precondition: the `n ≤ QUERY_CAP` nodes `ns` at RSI (RDX = `n`) apart from
the stack, the `TState` and the next level's array (RCX, `QUERY_CAP` nodes), an output. -/
def ClimbLevelPre (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) (m : MachineData) :
    Prop :=
  let t := reg m .rdi; let nodes := reg m .rsi; let next := reg m .rcx
  let N := climbLevelStack
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    ns.length = (reg m .rdx).toNat ∧ ns.length ≤ queryCap ∧ NodesAt m.dmem nodes ns ∧
    NoWrap nodes (nodeBytes * ns.length) ∧
    Apart nodes (nodeBytes * ns.length) (stackBelow m N) (N + 8) ∧
    Apart nodes (nodeBytes * ns.length) t tstateBytes ∧
    OutOk m t a next (nodeBytes * queryCap) N ∧
    Apart next (nodeBytes * queryCap) nodes (nodeBytes * ns.length) ∧
    GotAt m N [(t, tstateBytes), (a.addr, a.size), (next, nodeBytes * queryCap), (rcAddr, 192)]
      ["memcpy"]

/-- `climb_level`'s postcondition: `climbLevel ns`, RAX its tag; on `Some`, the parents at RCX and
their count in RDX. -/
def ClimbLevelPost (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) (m m' : MachineData) :
    Prop :=
  let t := reg m .rdi; let next := reg m .rcx
  let r := (climbLevel ns).run s
  reg m' .rax = (okWord r.isSome).toBitVec ∧
    (∀ ps s', r = some (ps, s') →
      (reg m' .rdx).toNat = ps.length ∧ NodesAt m'.dmem next ps) ∧
    NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange next (nodeBytes * queryCap) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m climbLevelStack) climbLevelStack q) ∧
    Saved m m'

/-! ## `keccak256_words::<query_openings's closure>` -/

/-- The precondition of `keccak256_words::<query_openings's closure>`: the `Rows` `rows` at RCX
(its bytes in the proof area `a`, its positions at `q`), apart from the stack; RSI the leaf's
width, RDX its bytes, R8 = `k` a position's index; the output (RDI) apart from the stack. -/
def Keccak256WordsLeafPre (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW)
    (m : MachineData) : Prop :=
  let out := reg m .rdi; let r := reg m .rcx
  let N := keccak256WordsLeafStack
  StackOk m N ∧ RcAt m N ∧ RowsAt m.dmem r a q rows ∧ NoWrap r rowsBytes ∧
    (reg m .rsi).toNat = rows.zeros + rows.row ∧
    (reg m .rdx).toNat = 8 * (rows.zeros + rows.row) ∧
    (reg m .r8).toNat < rows.positions.size ∧
    Apart r rowsBytes (stackBelow m N) (N + 8) ∧ Apart a.addr a.size (stackBelow m N) (N + 8) ∧
    NoWrap a.addr a.size ∧
    Mapped m.dmem out 32 ∧ NoWrap out 32 ∧ Apart out 32 (stackBelow m N) (N + 8) ∧
    Apart out 32 rcAddr 192 ∧
    GotAt m N [(out, 32), (rcAddr, 192)] ["memcpy", "memset"]

/-- The postcondition of `keccak256_words::<query_openings's closure>`: the 4 words at RDI are
`hashWords` of leaf `k` (R8). -/
def Keccak256WordsLeafPost (rows : RowsW) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  NativeRustcVm.WordsAt m'.dmem out (hashWords (rows.leafAt (reg m .r8).toNat)).toList ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 32 p ∨
      InRange (stackBelow m keccak256WordsLeafStack) keccak256WordsLeafStack p) ∧ Saved m m'

/-! ## `Rows::leaf` -/

/-- `Rows::leaf`'s precondition: the `Rows` `rows` at RDI (its bytes in the proof area `a`, its
positions at `q`, among `QUERY_CAP` words), apart from the stack; the output (RDX,
`MAX_LEAF_WORDS` words) apart from them and from the stack. -/
def RowsLeafPre (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m : MachineData) :
    Prop :=
  let r := reg m .rdi; let out := reg m .rdx
  let N := rowsLeafStack
  StackOk m N ∧ RowsAt m.dmem r a q rows ∧ NoWrap r rowsBytes ∧ NoWrap q (8 * queryCap) ∧
    Apart r rowsBytes (stackBelow m N) (N + 8) ∧ Apart a.addr a.size (stackBelow m N) (N + 8) ∧
    NoWrap a.addr a.size ∧
    Apart q (8 * queryCap) (stackBelow m N) (N + 8) ∧
    Mapped m.dmem out (8 * maxLeafWords) ∧ NoWrap out (8 * maxLeafWords) ∧
    Apart out (8 * maxLeafWords) (stackBelow m N) (N + 8) ∧
    Apart out (8 * maxLeafWords) r rowsBytes ∧ Apart out (8 * maxLeafWords) a.addr a.size ∧
    Apart out (8 * maxLeafWords) q (8 * queryCap)

/-- `Rows::leaf`'s postcondition: `rows.leaf position` (RSI), RAX its tag; on `Some`, the leaf at
RDX and its word count in RDX. -/
def RowsLeafPost (rows : RowsW) (m m' : MachineData) : Prop :=
  let out := reg m .rdx
  let r := rows.leaf (.ofBitVec (reg m .rsi))
  reg m' .rax = (okWord r.isSome).toBitVec ∧
    (∀ ws, r = some ws →
      (reg m' .rdx).toNat = ws.size ∧ NativeRustcVm.WordsAt m'.dmem out ws.toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out (8 * maxLeafWords) p ∨
      InRange (stackBelow m rowsLeafStack) rowsLeafStack p) ∧ Saved m m'

/-! ## `query_openings` -/

/-- `query_openings`'s precondition: at most `QUERY_CAP` positions `Q` (RCX, R8 = `|Q|`) apart
from the stack and the `MerkleW` (R9); root `i`'s (RDX) leaves at most `MAX_LEAF_WORDS` words; the
output (RDI, `rowsBytes`) and the `MerkleW` outputs, apart. -/
def QueryOpeningsPre (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64)
    (m : MachineData) : Prop :=
  let t := reg m .rsi; let out := reg m .rdi; let pos := reg m .rcx
  let n := (reg m .r8).toNat; let mw := reg m .r9
  let N := queryOpeningsStack
  StackOk m N ∧ RcAt m N ∧ TStateAt m.dmem t a s ∧ TStateOk m t a N ∧
    (∀ root, s.roots[(reg m .rdx).toNat]? = some root → root.width ≤ maxLeafWords) ∧
    Q.size = n ∧ Q.size ≤ queryCap ∧ NativeRustcVm.WordsAt m.dmem pos Q.toList ∧
    NoWrap pos (8 * n) ∧ Apart pos (8 * n) (stackBelow m N) (N + 8) ∧
    Apart pos (8 * n) mw merkleBytes ∧
    OutOk m t a out rowsBytes N ∧ OutOk m t a mw merkleBytes N ∧
    Apart out rowsBytes mw merkleBytes ∧
    GotAt m N [(t, tstateBytes), (a.addr, a.size), (out, rowsBytes), (mw, merkleBytes),
      (rcAddr, 192)] ["memcpy", "memset"]

/-- `query_openings`'s postcondition: `queryOpenings i Q`'s rows (`i` RDX) at RDI, read in the
proof area, their positions at R9. -/
def QueryOpeningsPost (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64)
    (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let out := reg m .rdi; let mw := reg m .r9
  let r := (queryOpenings (reg m .rdx).toNat Q).run s
  OptRowsAt m'.dmem out a mw (r.map (·.1)) ∧ NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out rowsBytes q ∨ InRange t tstateBytes q ∨
      InRange mw merkleBytes q ∨
      InRange (stackBelow m queryOpeningsStack) queryOpeningsStack q) ∧ Saved m m'

/-! ## `sumcheck_round_poly` -/

/-- `sumcheck_round_poly`'s precondition: `2 ≤ count ≤ 5` (RSI), the `Option<EW>` `e` at R8
apart from the stack, the message buffer (R9, `maxCount` elements) an output. -/
def RoundPolyPre (a : NativeRustcVm.Region) (s : TState) (e : Option EW) (m : MachineData) : Prop :=
  let t := reg m .rdi; let ep := reg m .r8
  StackOk m roundPolyStack ∧ RcAt m roundPolyStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a roundPolyStack ∧ 2 ≤ (reg m .rsi).toNat ∧ (reg m .rsi).toNat ≤ maxCount ∧
    OptEWAt m.dmem ep e ∧ NoWrap ep 24 ∧
    Apart ep 24 (stackBelow m roundPolyStack) (roundPolyStack + 8) ∧
    OutOk m t a (reg m .r9) (16 * maxCount) roundPolyStack ∧
    GotAt m roundPolyStack
      [(t, tstateBytes), (a.addr, a.size), (ep, 24), (reg m .r9, 16 * maxCount),
        (rcAddr, 192)] ["memcpy"]

/-- `sumcheck_round_poly`'s postcondition: `sumcheckRoundPoly count claim e` (`claim` RDX, RCX),
AL its `Option<()>`, the polynomial at R9. -/
def RoundPolyPost (a : NativeRustcVm.Region) (s : TState) (e : Option EW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let msg := reg m .r9
  let r := (sumcheckRoundPoly (reg m .rsi).toNat ⟨.ofBitVec (reg m .rdx), .ofBitVec (reg m .rcx)⟩
    e).run s
  OkAl m' r.isSome ∧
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
    Apart out 24 slots (16 * n) ∧
    GotAt m N [(t, tstateBytes), (a.addr, a.size), (out, 24), (slots, 16 * n),
      (rcAddr, 192)] ["memcpy"]

/-- The claim a sumcheck starts from: RDX, RCX. -/
def claimArg (m : MachineData) : EW := ⟨.ofBitVec (reg m .rdx), .ofBitVec (reg m .rcx)⟩

/-- `sumcheck::<sumcheck_plain's closure>`'s precondition: the slots' count `n` the stack
argument. -/
def SumcheckPlainPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  ArgsOk m 1 ∧
    SumcheckOk a s m (reg m .rsi) (reg m .rdi) (reg m .r9) (reg m .r8).toNat
      (stackArg m 0).toNat sumcheckPlainStack

/-- `sumcheck::<sumcheck_plain's closure>`'s postcondition: `sumcheckPlain claim count n`. -/
def SumcheckPlainPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let out := reg m .rdi; let slots := reg m .r9
  let n := (stackArg m 0).toNat
  SumcheckOut m'.dmem t a out slots ((sumcheckPlain (claimArg m) (reg m .r8).toNat n).run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out 24 q ∨ InRange slots (16 * n) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m sumcheckPlainStack) sumcheckPlainStack q) ∧
    Saved m m'

/-- `sumcheck::<gkr_step's closure>`'s precondition: the point `pt` (R9, `|pt|` the stack argument
`0`) apart from the stack, the `TState` and the slots (the stack argument `1`); the slots' count
`n` the stack argument `2`; the `TState` and the slots apart from the arguments. -/
def SumcheckGkrPre (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (n : Nat) (m : MachineData) :
    Prop :=
  let t := reg m .rsi; let p := reg m .r9; let slots := stackArg m 1
  ArgsOk m 3 ∧
    SumcheckOk a s m t (reg m .rdi) slots (reg m .r8).toNat n sumcheckGkrStack ∧
    pt.size = (stackArg m 0).toNat ∧ NativeRustcVm.EWsAt m.dmem p pt.toList ∧
    NoWrap p (16 * pt.size) ∧
    Apart p (16 * pt.size) (stackBelow m sumcheckGkrStack) (sumcheckGkrStack + 8) ∧
    Apart p (16 * pt.size) t tstateBytes ∧ Apart p (16 * pt.size) slots (16 * n) ∧
    (stackArg m 2).toNat = n ∧ Apart t tstateBytes (rspOf m + 8#64) 24 ∧
    Apart slots (16 * n) (rspOf m + 8#64) 24

/-- `sumcheck::<gkr_step's closure>`'s postcondition: `n` rounds, round `i`'s equality factor
`pt[i]?`. -/
def SumcheckGkrPost (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (n : Nat) (m m' : MachineData) :
    Prop :=
  let t := reg m .rsi; let out := reg m .rdi; let slots := stackArg m 1
  SumcheckOut m'.dmem t a out slots
      ((sumcheckFn (claimArg m) (reg m .r8).toNat (pt[·]?) n).run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out 24 q ∨ InRange slots (16 * n) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m sumcheckGkrStack) sumcheckGkrStack q) ∧
    Saved m m'

/-- `sumcheck::<verify_layer's closure>`'s precondition: count `3`; the point `pt` (R8, R9 =
`|pt|`) apart from the stack, the `TState` and the `n` slots (the stack arguments `0`, `1`); the
`TState` and the slots apart from the arguments. -/
def SumcheckLayerPre (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (m : MachineData) : Prop :=
  let t := reg m .rsi; let p := reg m .r8; let slots := stackArg m 0
  let n := (stackArg m 1).toNat
  ArgsOk m 2 ∧ SumcheckOk a s m t (reg m .rdi) slots 3 n sumcheckLayerStack ∧
    pt.size = (reg m .r9).toNat ∧ NativeRustcVm.EWsAt m.dmem p pt.toList ∧
    NoWrap p (16 * pt.size) ∧
    Apart p (16 * pt.size) (stackBelow m sumcheckLayerStack) (sumcheckLayerStack + 8) ∧
    Apart p (16 * pt.size) t tstateBytes ∧ Apart p (16 * pt.size) slots (16 * n) ∧
    Apart t tstateBytes (rspOf m + 8#64) 16 ∧ Apart slots (16 * n) (rspOf m + 8#64) 16

/-- `sumcheck::<verify_layer's closure>`'s postcondition: `n` rounds of count `3`, round `i`'s
equality factor `pt[i]?`. -/
def SumcheckLayerPost (a : NativeRustcVm.Region) (s : TState) (pt : Array EW) (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let out := reg m .rdi; let slots := stackArg m 0
  let n := (stackArg m 1).toNat
  SumcheckOut m'.dmem t a out slots ((sumcheckFn (claimArg m) 3 (pt[·]?) n).run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange out 24 q ∨ InRange slots (16 * n) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m sumcheckLayerStack) sumcheckLayerStack q) ∧
    Saved m m'

end

end

end NativeRustcVmX64
