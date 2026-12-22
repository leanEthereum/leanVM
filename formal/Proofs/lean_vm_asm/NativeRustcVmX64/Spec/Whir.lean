module

public import NativeRustcVmX64.Spec.Arrays
public import NativeRustcVmX64.Spec.Transcript
public import NativeRustcVmX64.Spec.Sumcheck
public import NativeRustcVmX64.Spec.Ring
public import NativeRustcVmX64.Rodata
public import NativeRustcVm.Whir.Model
public import NativeRustcVm.Whir.Basis
public import Bridge.NativeRustcVmX64.Code.Vm.BasisWEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfNextLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FinalLevel.Names
public import NativeRustcVmX64.Whir.QueryBits.Spec
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRounds.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRow.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GlueLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GluedEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.InducedWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.LanesOf.Names
public import Bridge.NativeRustcVmX64.Code.Vm.NextLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.NovelEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SampleQueries.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceAtTable.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmX64.Code.Vm.WhirLevels.Names

/-!
# The contracts of `whir.rs`'s functions on x86-64

The x86-64 System V arguments are in RDI, RSI, RDX, RCX, R8, R9, then at `stackArg`.
An `EW` input is passed by reference; `EW` and `Option<EW>` results are returned in
caller-owned slots, at RDI. An `Option<()>` is returned in AL.

The contracts use the common v8 working-area representations (`NativeRustcVm.Whir`).
Memory writes are confined to the stated outputs and the frame below the entry RSP.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm NativeVm.Model LeanVM.Parameters NativeRustcVm.Transcript
open NativeRustcVm.Whir NativeRustcVm.Sumcheck
open NativeRustcVm (ewsOf wordsOf wordOf BufEWAt BufWordsAt EWAt Region)

@[expose] public section

/-! ## Stacks -/

/-- The six saved registers, 88-byte frame, and the deepest call. -/
def sampleQueriesStack : Nat := 144 + squeezeStack
/-- `lanes_of` saves RBX while packing rows. -/
def lanesOfStack : Nat := 8
/-- The stack `subspace_table` uses: 6 pushes, its 792-byte frame, the return address and stack of
`kinv` (above `kmul`'s, `memcpy`'s, `memset`'s). -/
def subspaceTableStack : Nat := 848 + kinvStack
/-- The stack `subspace_at_table` uses: 6 pushes, its 280-byte frame, the return address and stack
of `kmul` (above `memcpy`'s, `memset`'s). -/
def subspaceAtTableStack : Nat := 336 + kmulStack
/-- The six saved registers, 376-byte frame, and the deepest call. -/
def novelEvalStack : Nat := 432 + kmulStack
/-- The six saved registers, 88-byte frame, and the multiplication call. -/
def foldRowStack : Nat := 144 + ewMulStack
/-- The six saved registers, 1224-byte frame, and the deepest call. -/
def inducedWeightStack : Nat :=
  1280 + max subspaceTableStack (max subspaceAtTableStack ewMulStack)
/-- The six saved registers, 152-byte frame, and the deepest call. -/
def gluedEvalStack : Nat := 208 + max eqEvalStack (max inducedWeightStack (max ewMulStack ewSquareStack))
/-- The six saved registers, 56-byte frame, and the deepest call. -/
def glueLevelStack : Nat := 112 + max ewMulStack ewSquareStack
/-- RBX, the 80-byte frame, and the plain sumcheck's call. -/
def foldRoundsStack : Nat := 96 + sumcheckPlainStack
/-- The final row worker's frame and the deepest call. -/
def eachRowFinalStack : Nat :=
  2496 + max foldRowStack (max subspaceAtTableStack
    (max novelEvalStack (max lanesOfStack rowsLeafStack)))
/-- The next row worker's frame and the deepest call. -/
def eachRowNextStack : Nat :=
  2224 + max foldRowStack (max lanesOfStack (max rowsLeafStack ewMulStack))
/-- `BasisW::eval`'s frame and the deepest call. -/
def basisWEvalStack : Nat :=
  336 + max ewMulStack (max ringClaimWeightStack (max columnWeightStack eqEvalStack))
/-- The final level's frame and the deepest call. -/
def finalLevelStack : Nat :=
  2256 + max readScalarsStack (max grindStack (max sampleQueriesStack (max queryOpeningsStack
    (max subspaceTableStack (max eachRowFinalStack (max sumcheckPlainStack (max basisWEvalStack
      (max gluedEvalStack (max ewMulStack mleStack)))))))))
/-- The next level's frame and the deepest call. -/
def nextLevelStack : Nat :=
  256 + max readCommitmentStack (max grindStack (max sampleChallengesStack (max readScalarStack
    (max sampleQueriesStack (max squeezeStack (max queryOpeningsStack (max eachRowNextStack glueLevelStack)))))))
/-- The level loop's frame, its outgoing arguments, and the deepest call. -/
def whirLevelsStack : Nat := 144 + max foldRoundsStack (max nextLevelStack finalLevelStack)
/-- The stack `ladder` uses: 6 pushes and its 24-byte frame (a leaf; its contract is the
layout's). -/
def vsoLadderStack : Nat := 72
/-- The six saved registers, 504-byte frame, and the deepest call. -/
def verifyStackedOpeningStack : Nat :=
  560 + max squeezeStack (max ewMulStack (max powersStack (max whirLevelsStack vsoLadderStack)))

/-! ## Arguments -/

/-- An input of `n` bytes at `a`: data memory, not wrapping, apart from the `N` bytes below RSP
and the return address. -/
def WhirIn (m : MachineData) (a : BitVec 64) (n N : Nat) : Prop :=
  Readable m a n ∧ OffStack m a n N

/-- The `n` words from `a`, as an array. -/
def wordSlice (m : MachineData) (a : BitVec 64) (n : Nat) : Array UInt64 :=
  (wordsOf m.dmem a n).toArray

/-- The `n` elements of `E` from `a`, as an array. -/
def ewSlice (m : MachineData) (a : BitVec 64) (n : Nat) : Array EW := (ewsOf m.dmem a n).toArray

/-- Memory changes only in the `s` bytes below RSP and the regions `rs`. -/
def ChangesIn (m m' : MachineData) (s : Nat) (rs : List NativeRustcVm.Region) : Prop :=
  SameOutside m.dmem m'.dmem (fun p ↦ NativeRustcVm.InAny rs p ∨ InRange (stackBelow m s) s p)

/-! ## `lanes_of` -/

/-- `lanes_of`'s precondition: the row (RSI, RDX ≤ 64 words) and the 64 lanes at RCX, apart. -/
def LanesOfPre (m : MachineData) : Prop :=
  StackOk m lanesOfStack ∧ (reg m .rdx).toNat ≤ laneCap ∧
    WhirIn m (reg m .rsi) (8 * (reg m .rdx).toNat) lanesOfStack ∧
    WhirIn m (reg m .rcx) lanesBytes lanesOfStack ∧
    Apart (reg m .rcx) lanesBytes (reg m .rsi) (8 * (reg m .rdx).toNat)

/-- `lanes_of`'s postcondition. -/
def LanesOfPost (m m' : MachineData) : Prop :=
  let lanes := NativeVm.Model.lanesOf (reg m .rdi).toNat (wordSlice m (reg m .rsi) (reg m .rdx).toNat)
  (reg m' .rax).toNat = lanes.size ∧ NativeRustcVm.EWsAt m'.dmem (reg m .rcx) lanes.toList ∧
    ChangesIn m m' lanesOfStack [⟨reg m .rcx, lanesBytes⟩] ∧ Saved m m'

/-! ## The subspace polynomials -/

/-- `subspace_table`'s precondition: the `Option<Buf<(u64, u64), 31>>` at RDI. -/
def SubspaceTablePre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m subspaceTableStack ∧ WhirIn m (reg m .rdi) (8 + tableBytes) subspaceTableStack ∧
    GotAt m subspaceTableStack [(reg m .rdi, 8 + tableBytes)] ["memcpy", "memset"]

/-- `subspace_table`'s postcondition: tag word `1` and the table for `μ ≤ 30` (RSI), else `0`. -/
def SubspaceTablePost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  (if (reg m .rsi).toNat ≤ stackCap then
      NativeRustcVm.WordAt m'.dmem o 1 ∧
        BufPairsAt m'.dmem (off o 8) rootCap (subspaceTable (reg m .rsi).toNat).toList
    else NativeRustcVm.WordAt m'.dmem o 0) ∧
    ChangesIn m m' subspaceTableStack [⟨o, 8 + tableBytes⟩] ∧ Saved m m'

/-- `subspace_at_table`'s precondition: at most `31` pairs at RSI (RDX), the `Buf<u64, 31>` at
RDI apart from them. -/
def SubspaceAtTablePre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m subspaceAtTableStack ∧ (reg m .rdx).toNat ≤ rootCap ∧
    WhirIn m (reg m .rsi) (16 * (reg m .rdx).toNat) subspaceAtTableStack ∧
    WhirIn m (reg m .rdi) whatBytes subspaceAtTableStack ∧
    Apart (reg m .rdi) whatBytes (reg m .rsi) (16 * (reg m .rdx).toNat) ∧
    GotAt m subspaceAtTableStack
      [(reg m .rsi, 16 * (reg m .rdx).toNat), (reg m .rdi, whatBytes)] ["memcpy", "memset"]

/-- `subspace_at_table`'s postcondition (`x` RCX). -/
def SubspaceAtTablePost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  BufWordsAt m'.dmem o rootCap (subspaceAtTable
      (pairsOf m.dmem (reg m .rsi) (reg m .rdx).toNat).toArray (.ofBitVec (reg m .rcx))).toList ∧
    ChangesIn m m' subspaceAtTableStack [⟨o, whatBytes⟩] ∧ Saved m m'

/-- `novel_eval`'s precondition: the coefficients (RSI, RDX), the `What`s (RCX, R8 words), the
`Option<EW>` at RDI. -/
def NovelEvalPre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m novelEvalStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) novelEvalStack ∧
    WhirIn m (reg m .rcx) (8 * (reg m .r8).toNat) novelEvalStack ∧
    WhirIn m (reg m .rdi) 32 novelEvalStack ∧
    GotAt m novelEvalStack [(reg m .rsi, 24 * (reg m .rdx).toNat),
      (reg m .rcx, 8 * (reg m .r8).toNat), (reg m .rdi, 32)] ["memset"]

/-- `novel_eval`'s postcondition. -/
def NovelEvalPost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  OptEWAt m'.dmem o (if (reg m .rdx).toNat ≤ foldedCap then
      some (novelEval (slice m (reg m .rsi) (reg m .rdx))
        (wordSlice m (reg m .rcx) (reg m .r8).toNat))
    else none) ∧
    ChangesIn m m' novelEvalStack [⟨o, 32⟩] ∧ Saved m m'

/-! ## Folding -/

/-- The `EW` result (RDI), the 64 lanes (RSI), the active lane count (RDX), and
the slice of plain challenges (RCX, R8). -/
def FoldRowPre (m : MachineData) : Prop :=
  let N := foldRowStack; let o := reg m .rdi; let v := reg m .rsi; let p := reg m .rcx
  let n := 24 * (reg m .r8).toNat
  StackOk m N ∧ WhirIn m o 24 N ∧ WhirIn m v lanesBytes N ∧ WhirIn m p n N ∧
    Apart v lanesBytes p n ∧ Apart o 24 v lanesBytes ∧ Apart o 24 p n ∧
    (reg m .r8).toNat ≤ roundCap ∧ (reg m .rdx).toNat ≤ laneCap

/-- RDI receives the plain fold, with the input lanes overwritten. -/
def FoldRowPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi)
    (foldRow (ewSlice m (reg m .rsi) (reg m .rdx).toNat) (slice m (reg m .rcx) (reg m .r8))) ∧
    ChangesIn m m' foldRowStack [⟨reg m .rdi, 24⟩, ⟨reg m .rsi, lanesBytes⟩] ∧ Saved m m'

/-! ## Glued claims -/

/-- The queries (RDX, RCX), λ at R8, and point (R9, stack argument 0). -/
def InducedWeightPre [Kraken.Labels] (m : MachineData) : Prop :=
  let N := inducedWeightStack; let o := reg m .rdi; let p := reg m .r9
  let pn := (stackArg m 0).toNat
  StackOk m N ∧ ArgsOk m 1 ∧ WhirIn m (reg m .rdx) (8 * (reg m .rcx).toNat) N ∧
    WhirIn m (reg m .r8) 24 N ∧ SliceOk m p (stackArg m 0) N ∧
    WhirIn m o 32 N ∧ Apart o 32 (rspOf m + 8#64) 8 ∧
    GotAt m N ([(reg m .rdx, 8 * (reg m .rcx).toNat),
      (reg m .r8, 24), (o, 32), (rspOf m + 8#64, 8)] ++
      if 0 < pn then [(p, 24 * pn)] else []) ["memcpy", "memset"]

/-- The induced term uses consecutive powers of λ; no power array is read. -/
def InducedWeightPost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  OptEWAt m'.dmem o (if (reg m .rsi).toNat ≤ stackCap then
      some (inducedWeight (reg m .rsi).toNat (wordSlice m (reg m .rdx) (reg m .rcx).toNat)
        (NativeRustcVm.ewOf m.dmem (reg m .r8)) (slice m (reg m .r9) (stackArg m 0)))
    else none) ∧
    ChangesIn m m' inducedWeightStack [⟨o, 32⟩] ∧ Saved m m'

/-- The glued record at RSI, terminal point (RDX, RCX), and `Option<EW>` slot at RDI. -/
def GluedEvalPre [Kraken.Labels] (g : GluedClaimW) (m : MachineData) : Prop :=
  StackOk m gluedEvalStack ∧ GluedAt m.dmem (reg m .rsi) g ∧
    WhirIn m (reg m .rsi) gluedBytes gluedEvalStack ∧
    SliceOk m (reg m .rdx) (reg m .rcx) gluedEvalStack ∧ WhirIn m (reg m .rdi) 32 gluedEvalStack ∧
    GotAt m gluedEvalStack ([(reg m .rsi, gluedBytes), (reg m .rdi, 32)] ++
      if 0 < (reg m .rcx).toNat then [(reg m .rdx, 24 * (reg m .rcx).toNat)] else [])
      ["memcpy", "memset"]

/-- Return the sum of the equality and induced terms. -/
def GluedEvalPost (g : GluedClaimW) (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  OptEWAt m'.dmem o (some (g.eval (slice m (reg m .rdx) (reg m .rcx)))) ∧
    ChangesIn m m' gluedEvalStack [⟨o, 32⟩] ∧ Saved m m'

/-- The next glued slot already contains the sampled point and queried positions. -/
def glueSlot (s : WhirStateW) (m : MachineData) : BitVec 64 :=
  off (reg m .rdi) (gluedOff + 8 + gluedBytes * s.glued.size)

/-- `glue_level` updates the claim and commits the one pending slot. Its scalar
inputs (RSI, RDX, RCX) are λ, the out-of-domain value, and the row batch. -/
def GlueLevelPre (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m : MachineData) : Prop :=
  let N := glueLevelStack; let sA := reg m .rdi
  StackOk m N ∧ WhirStateAt m.dmem sA s ∧ s.glued.size < gluedCap ∧
    BufEWAt m.dmem (off (glueSlot s m) 32) stackCap p.toList ∧
    BufWordsAt m.dmem (off (glueSlot s m) 760) queryCap qs.toList ∧
    WhirIn m sA stateBytes N ∧
    (∀ a ∈ [reg m .rsi, reg m .rdx, reg m .rcx],
      WhirIn m a 24 N ∧ Apart a 24 sA stateBytes)

/-- The new record holds λ and the shared suffix position. -/
def GlueLevelPost (s : WhirStateW) (p : Array EW) (qs : Array UInt64)
    (m m' : MachineData) : Prop :=
  let sA := reg m .rdi
  let ew (r : Reg64) := NativeRustcVm.ewOf m.dmem (reg m r)
  OkAl m' true ∧ WhirStateAt m'.dmem sA (glueLevel s (ew .rsi) p (ew .rdx) qs (ew .rcx)) ∧
    ChangesIn m m' glueLevelStack [⟨sA, stateBytes⟩] ∧ Saved m m'

section
variable [Kraken.Labels]

/-! ## The transcript's areas -/

/-- An area of `n` bytes at `o` the function writes beside the `TState` at `t`: `OutOk`, and apart
from the read-only data. -/
def WhirOut (m : MachineData) (t : BitVec 64) (a : Region) (o : BitVec 64) (n N : Nat) : Prop :=
  OutOk m t a o n N ∧ RodataApart o n

/-- The `TState` at `t` reading the area `a`, for a function using `N` bytes of stack: `TStateOk`,
the `TState` apart from the read-only data, the data at their labels. -/
def WhirT (m : MachineData) (t : BitVec 64) (a : Region) (N : Nat) : Prop :=
  StackOk m N ∧ RcAt m N ∧ RodataAt m N ∧ TStateOk m t a N ∧ RodataApart t tstateBytes

/-- What `query_openings` needs of the transcript beyond its state: the roots read at most
`MAX_LEAF_WORDS` wide, the proof area ending below `2^64`. -/
def OpenOk (a : Region) (s : TState) : Prop :=
  (∀ r ∈ s.roots, r.width ≤ maxLeafWords) ∧ a.addr.toNat + a.size < 2 ^ 64

/-! ## `sample_queries` -/

/-- The transcript at RDI, query count RDX, and `Buf<u64, 226>` at RCX. -/
def SampleQueriesPre (a : Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi
  WhirT m t a sampleQueriesStack ∧ TStateAt m.dmem t a s ∧ (reg m .rdx).toNat ≤ queryCap ∧
    WhirOut m t a (reg m .rcx) queryBufBytes sampleQueriesStack ∧
    GotAt m sampleQueriesStack
      ([(t, tstateBytes), (a.addr, a.size), (reg m .rcx, queryBufBytes)] ++ rodataAreas)
      ["memcpy"]

/-- `sample_queries`'s postcondition (`depth` RSI). -/
def SampleQueriesPost (a : Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let o := reg m .rcx
  OkAl m' true ∧
    (∃ qs s', (sampleQueries (reg m .rsi).toNat (reg m .rdx).toNat).run s = some (qs, s') ∧
      BufWordsAt m'.dmem o queryCap qs.toList ∧ TStateAt m'.dmem t a s') ∧
    ChangesIn m m' sampleQueriesStack [⟨o, queryBufBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-! ## Fold rounds -/

/-- The TState at RDI, fold count in RSI, and state with room for its challenges at RDX. -/
def FoldRoundsPre (a : Region) (s : TState) (w : WhirStateW) (m : MachineData) : Prop :=
  let t := reg m .rdi; let p := reg m .rdx
  WhirT m t a foldRoundsStack ∧ TStateAt m.dmem t a s ∧ WhirStateAt m.dmem p w ∧
    (reg m .rsi).toNat ≤ roundCap ∧ w.alphas.size + (reg m .rsi).toNat ≤ stackCap ∧
    WhirOut m t a p stateBytes foldRoundsStack ∧
    GotAt m foldRoundsStack ([(t, tstateBytes), (a.addr, a.size), (p, stateBytes)] ++ rodataAreas)
      ["memcpy"]

/-- On success, the plain challenges have been appended and the claim advanced. -/
def FoldRoundsPost (a : Region) (s : TState) (w : WhirStateW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let p := reg m .rdx
  let res := (foldRounds (reg m .rsi).toNat w).run s
  OkAl m' res.isSome ∧
    (∀ w' xs s', res = some ((w', xs), s') → WhirStateAt m'.dmem p w' ∧ TStateAt m'.dmem t a s') ∧
    ChangesIn m m' foldRoundsStack [⟨p, stateBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

end

/-! ## `each_row` -/

/-- Inputs shared by the two row workers: query slice, authenticated rows, and
plain challenges. The one stack argument points to the closure environment. -/
def EachRowIn (a : Region) (q : BitVec 64) (rows : RowsW) (N : Nat) (m : MachineData) : Prop :=
  StackOk m N ∧ ArgsOk m 1 ∧ RowsAt m.dmem (reg m .rcx) a q rows ∧
    WhirIn m (reg m .rcx) rowsBytes N ∧ WhirIn m a.addr a.size N ∧ WhirIn m q (8 * queryCap) N ∧
    WhirIn m (reg m .rsi) (8 * (reg m .rdx).toNat) N ∧
    (reg m .r9).toNat ≤ roundCap ∧ SliceOk m (reg m .r8) (reg m .r9) N ∧
    WhirIn m (stackArg m 0) 24 N

/-- The memory ranges read by both row workers. -/
def eachRowInputs (a : Region) (q : BitVec 64) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rcx, rowsBytes), (a.addr, a.size), (q, 8 * queryCap),
    (reg m .rsi, 8 * (reg m .rdx).toNat), (reg m .r8, 24 * (reg m .r9).toNat),
    (rspOf m + 8#64, 8), (stackArg m 0, 24)]

/-- The queried positions and plain challenges in the two slices. -/
def eachRowArgs (m : MachineData) : Array UInt64 × Array EW :=
  (wordSlice m (reg m .rsi) (reg m .rdx).toNat, slice m (reg m .r8) (reg m .r9))

/-- A word from a row worker's three-word closure environment. -/
def rowEnv (m : MachineData) (i : Nat) : BitVec 64 :=
  (wordOf m.dmem (off (stackArg m 0) (8 * i))).toBitVec

/-- Check every authenticated row, or reject if any query has no leaf. -/
def eachRowFinal (index mu : Nat) (alphas folded : Array EW)
    (queries : Array UInt64) (rows : RowsW) : Bool :=
  match queries.mapM rows.leaf with
  | some words => NativeVm.Model.finalOk index mu alphas folded queries words
  | none => false

/-- The final closure holds the precomputed subspace table and the folded scalar slice. -/
def EachRowFinalPre [Kraken.Labels] (a : Region) (q : BitVec 64) (rows : RowsW) (mu : Nat)
    (m : MachineData) : Prop :=
  let N := eachRowFinalStack
  EachRowIn a q rows N m ∧ mu ≤ stackCap ∧
    BufPairsAt m.dmem (rowEnv m 0) rootCap (subspaceTable mu).toList ∧
    WhirIn m (rowEnv m 0) tableBytes N ∧
    (rowEnv m 2).toNat ≤ foldedCap ∧ SliceOk m (rowEnv m 1) (rowEnv m 2) N ∧
    GotAt m N (eachRowInputs a q m ++
      [(rowEnv m 0, tableBytes), (rowEnv m 1, 24 * (rowEnv m 2).toNat)]) ["memcpy", "memset"]

/-- AL says whether the authenticated rows all agree with the residual polynomial. -/
def EachRowFinalPost (rows : RowsW) (mu : Nat) (m m' : MachineData) : Prop :=
  OkAl m' (eachRowFinal (reg m .rdi).toNat mu (eachRowArgs m).2
      (slice m (rowEnv m 1) (rowEnv m 2)) (eachRowArgs m).1 rows) ∧
    ChangesIn m m' eachRowFinalStack [] ∧ Saved m m'

/-- The next closure holds the addresses of the batch, running power, and λ.
The batch and power start at zero and one and are the only non-stack writes. -/
def EachRowNextPre [Kraken.Labels] (a : Region) (q : BitVec 64) (rows : RowsW) (m : MachineData) :
    Prop :=
  let N := eachRowNextStack; let b := rowEnv m 0; let v := rowEnv m 1; let l := rowEnv m 2
  let ins := eachRowInputs a q m ++ [(l, 24)]
  EachRowIn a q rows N m ∧ WhirIn m l 24 N ∧ WhirIn m b 24 N ∧ WhirIn m v 24 N ∧
    EWAt m.dmem b 0 ∧ EWAt m.dmem v 1 ∧ Apart b 24 v 24 ∧
    (∀ r ∈ ins, Apart b 24 r.1 r.2 ∧ Apart v 24 r.1 r.2) ∧
    GotAt m N (ins ++ [(b, 24), (v, 24)]) ["memcpy", "memset"]

/-- The non-final batch of folded rows, in the order of the authenticated queries. -/
def EachRowNextPost (rows : RowsW) (m m' : MachineData) : Prop :=
  let b := rowEnv m 0; let v := rowEnv m 1
  let leaves := (eachRowArgs m).1.mapM rows.leaf
  OkAl m' leaves.isSome ∧
    (∀ words, leaves = some words →
      EWAt m'.dmem b (NativeVm.Model.batchedOf (reg m .rdi).toNat (eachRowArgs m).2
        words (NativeRustcVm.ewOf m.dmem (rowEnv m 2)))) ∧
    ChangesIn m m' eachRowNextStack [⟨b, 24⟩, ⟨v, 24⟩] ∧ Saved m m'

/-! ## `BasisW::eval` -/

/-- The basis's areas, readable and apart from the `N` bytes of stack, and apart from `o`'s `n`
bytes. -/
def BasisIn (m : MachineData) (p : BitVec 64) (ba : BasisAddrs) (N : Nat) (o : BitVec 64)
    (n : Nat) : Prop :=
  WhirIn m p basisBytes N ∧ Apart p basisBytes o n ∧
    ∀ r ∈ ba.regions, WhirIn m r.addr r.size N ∧ Apart r.addr r.size o n

/-- The `BasisW` at `p` and its areas pairwise apart. -/
def BasisApart (p : BitVec 64) (ba : BasisAddrs) : Prop :=
  (⟨p, basisBytes⟩ :: ba.regions).Pairwise fun r r' ↦ Apart r.addr r.size r'.addr r'.size

/-- The two externally backed inputs to the ring weight's `memset`-using call. -/
def basisRingAreas (ba : BasisAddrs) : List (BitVec 64 × Nat) :=
  [(ba.ring, NativeRustcVm.Ring.ringWBytes), (ba.keccak, NativeRustcVm.KeccakGkr.outBytes)]

/-- `BasisW::eval`'s precondition: the basis `b` at RSI (its areas apart), the point (RDX, RCX, at
most 64), the `Option<EW>` at RDI. -/
def BasisWEvalPre [Kraken.Labels] (ba : BasisAddrs) (b : BasisW) (m : MachineData) : Prop :=
  let o := reg m .rdi
  StackOk m basisWEvalStack ∧ BasisWAt m.dmem (reg m .rsi) ba b ∧
    BasisIn m (reg m .rsi) ba basisWEvalStack o 32 ∧ (reg m .rcx).toNat ≤ 64 ∧
    SliceOk m (reg m .rdx) (reg m .rcx) basisWEvalStack ∧ WhirIn m o 32 basisWEvalStack ∧
    BasisApart (reg m .rsi) ba ∧
    GotAt m basisWEvalStack ((reg m .rdx, 24 * (reg m .rcx).toNat) :: basisRingAreas ba) ["memset"]

/-- `BasisW::eval`'s postcondition. -/
def BasisWEvalPost (b : BasisW) (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  OptEWAt m'.dmem o (some (b.eval (slice m (reg m .rdx) (reg m .rcx)))) ∧
    ChangesIn m m' basisWEvalStack [⟨o, 32⟩] ∧ Saved m m'

section
variable [Kraken.Labels]

/-! ## The levels -/

/-- The final level receives rate and query count in RDX and RCX, the old alpha
length and residual log-size in R8 and R9, then lane-fold count, basis, and work. -/
def FinalLevelPre (a : Region) (s : TState) (level : Whir.Level) (ba : BasisAddrs) (b : BasisW)
    (w : WhirStateW) (alphas : Array EW) (m : MachineData) : Prop :=
  let N := finalLevelStack; let t := reg m .rdi; let p := stackArg m 2; let bp := stackArg m 1
  let mu := (reg m .r9).toNat; let start := (reg m .r8).toNat; let sa := rspOf m + 8#64
  WhirT m t a N ∧ ArgsOk m 3 ∧ TStateAt m.dmem t a s ∧ OpenOk a s ∧ WhirAt m.dmem p w ∧
    (reg m .rdx).toNat = level.logInvRate ∧ (reg m .rcx).toNat = level.queries ∧
    start + level.fold = w.alphas.size ∧ alphas = w.alphas.extract start w.alphas.size ∧
    level.fold ≤ roundCap ∧ 2 ^ mu ≤ foldedCap ∧ w.alphas.size + mu ≤ stackCap ∧
    (stackArg m 0).toNat ≤ w.alphas.size + mu ∧ level.logInvRate < 64 ∧ level.queries ≤ queryCap ∧
    (∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size) ∧
    BasisWAt m.dmem bp ba b ∧ WhirOut m t a p whirBytes N ∧
    BasisIn m bp ba N p whirBytes ∧ BasisIn m bp ba N t tstateBytes ∧ BasisApart bp ba ∧
    Apart sa 24 t tstateBytes ∧ Apart sa 24 p whirBytes ∧
    GotAt m N ([(t, tstateBytes), (a.addr, a.size), (p, whirBytes), (sa, 24)] ++ rodataAreas)
      ["memcpy", "memset"] ∧ GotAt m N (basisRingAreas ba) ["memset"]

/-- The row checks, remaining sumcheck, and final evaluation agree with `finalLevelM`. -/
def FinalLevelPost (a : Region) (s : TState) (level : Whir.Level) (b : BasisW) (w : WhirStateW)
    (alphas : Array EW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let p := stackArg m 2
  let r := (finalLevelM (reg m .rsi).toNat level (reg m .r9).toNat (stackArg m 0).toNat b w
    alphas).run s
  OkAl m' r.isSome ∧ NextAt m'.dmem t a r ∧
    ChangesIn m m' finalLevelStack [⟨p, whirBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-- The non-final level takes rate/count and next fold/rate in RDX/RCX and
R8/R9. Its stack arguments are the old α count, residual log-size, and work. -/
def NextLevelPre (a : Region) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (alphas : Array EW) (m : MachineData) : Prop :=
  let N := nextLevelStack; let t := reg m .rdi; let p := stackArg m 2
  let start := (stackArg m 0).toNat; let mu := (stackArg m 1).toNat; let sa := rspOf m + 8#64
  WhirT m t a N ∧ ArgsOk m 3 ∧ TStateAt m.dmem t a s ∧ s.roots.size < maxRoots ∧ OpenOk a s ∧
    WhirAt m.dmem p w ∧ (reg m .rdx).toNat = level.logInvRate ∧ (reg m .rcx).toNat = level.queries ∧
    start + level.fold = w.alphas.size ∧ alphas = w.alphas.extract start w.alphas.size ∧
    level.fold ≤ roundCap ∧ level.logInvRate < 64 ∧ level.queries ≤ queryCap ∧
    3 * 2 ^ (reg m .r8).toNat ≤ maxLeafWords ∧ (reg m .r9).toNat < 64 ∧
    mu ≤ stackCap ∧ w.glued.size < gluedCap ∧ WhirOut m t a p whirBytes N ∧
    Apart sa 24 t tstateBytes ∧ Apart sa 24 p whirBytes ∧
    GotAt m N ([(t, tstateBytes), (a.addr, a.size), (p, whirBytes), (sa, 24)] ++ rodataAreas)
      ["memcpy", "memset"]

/-- An accepted next level installs the new root and the glue record. -/
def NextLevelPost (a : Region) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (alphas : Array EW) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let p := stackArg m 2
  let r := (nextLevelM (reg m .rsi).toNat level ⟨(reg m .r8).toNat, (reg m .r9).toNat, 0⟩
    (stackArg m 1).toNat w alphas).run s
  OkAl m' r.isSome ∧ NextAt m'.dmem t a r ∧
    (∀ w' s', r = some (w', s') → WhirAt m'.dmem p w') ∧
    ChangesIn m m' nextLevelStack [⟨p, whirBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-- `whir_levels`'s precondition: the `TState` at RDI (room for a root per level but the last,
`OpenOk`),
`logN` (RSI) with the levels (R8, R9) its ladder at some rate, the basis `b` at RCX, a fresh state
of claim `claim` at the stack argument `0`; the inputs are apart from the outputs. -/
def WhirLevelsPre (a : Region) (s : TState) (levels : List Whir.Level) (ba : BasisAddrs)
    (b : BasisW) (claim : EW) (m : MachineData) : Prop :=
  let N := whirLevelsStack; let t := reg m .rdi; let p := stackArg m 0
  let lv := reg m .r8
  WhirT m t a N ∧ ArgsOk m 1 ∧ TStateAt m.dmem t a s ∧ s.roots.size + levels.length ≤ maxRoots + 1 ∧
    OpenOk a s ∧ (∃ rate, Whir.ladder (reg m .rsi).toNat rate = some levels) ∧
    levels.length = (reg m .r9).toNat ∧ LevelsAt m.dmem lv levels ∧
    BasisWAt m.dmem (reg m .rcx) ba b ∧
    WhirStateAt m.dmem p ⟨claim, #[], #[]⟩ ∧ WhirOut m t a p whirBytes N ∧
    WhirIn m lv (levelBytes * levels.length) N ∧ Apart lv (levelBytes * levels.length) p whirBytes ∧
    Apart lv (levelBytes * levels.length) t tstateBytes ∧
    BasisIn m (reg m .rcx) ba N p whirBytes ∧ BasisIn m (reg m .rcx) ba N t tstateBytes ∧
    BasisApart (reg m .rcx) ba ∧
    Apart (rspOf m + 8#64) 8 t tstateBytes ∧ Apart (rspOf m + 8#64) 8 p whirBytes ∧
    GotAt m N ([(t, tstateBytes), (a.addr, a.size), (p, whirBytes),
      (lv, levelBytes * levels.length), (rspOf m + 8#64, 8)] ++ rodataAreas) ["memcpy", "memset"] ∧
    (reg m .rdx).toNat ≤ (reg m .rsi).toNat ∧ GotAt m N (basisRingAreas ba) ["memset"]

/-- `whir_levels`'s postcondition: `whirLevels logN laneFolds b 0 levels` (`laneFolds` RDX). -/
def WhirLevelsPost (a : Region) (s : TState) (levels : List Whir.Level) (b : BasisW) (claim : EW)
    (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let p := stackArg m 0
  let r := (whirLevels (reg m .rsi).toNat (reg m .rdx).toNat b 0 levels ⟨claim, #[], #[]⟩).run s
  OkAl m' r.isSome ∧ NextAt m'.dmem t a r ∧
    ChangesIn m m' whirLevelsStack [⟨p, whirBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-! ## `verify_stacked_opening` -/

/-- `verify_stacked_opening`'s inputs (`layout`, `ring`, `keccak`, `claims`, `ood`: RSI, RCX, R8,
R9, the stack argument `0`) as a `BasisAddrs` without scales. -/
def vsoInputs (m : MachineData) : List NativeRustcVm.Region :=
  (BasisAddrs.regions ⟨0, 0, reg m .rsi, reg m .rcx, reg m .r8, reg m .r9, stackArg m 0⟩).tail

/-- `verify_stacked_opening`'s precondition: the `TState` at RDI (at most one root read, the
stack's;
`OpenOk`), the layout at RSI, the ring switch's output at RCX, the Keccak output at R8, the column
claims at R9, the out-of-domain claim `⟨.eq z, value⟩` at the stack argument `0`, the scales'
`Buf<EW, 162>` at the stack argument `1`, the `WhirW` at the stack argument `2`; the inputs apart
from the outputs and from each other, the outputs apart, the argument words apart from the
`TState`, the scales and the `WhirW` (re-read after writes). -/
def VerifyStackedOpeningPre (a : Region) (s : TState) (layout : LayoutW) (target : EW)
    (coefficients point slices : Array EW) (cs : Array ColumnClaimW) (z : Array EW) (value : EW)
    (m : MachineData) : Prop :=
  let N := verifyStackedOpeningStack; let t := reg m .rdi
  let sc := stackArg m 1; let p := stackArg m 2
  WhirT m t a N ∧ ArgsOk m 3 ∧ TStateAt m.dmem t a s ∧ s.roots.size ≤ 1 ∧ OpenOk a s ∧
    NativeRustcVm.Layout.LayoutWAt m.dmem (reg m .rsi) layout ∧
    NativeRustcVm.Ring.RingWAt m.dmem (reg m .rcx) target coefficients ∧
    NativeRustcVm.KeccakGkr.KeccakOutAt m.dmem (reg m .r8) point slices ∧
    NativeRustcVm.Layout.ClaimsWAt m.dmem (reg m .r9) cs ∧
    NativeRustcVm.Layout.EqClaimAt m.dmem (stackArg m 0) z value ∧
    Apart (rspOf m + 8#64) 24 t tstateBytes ∧ Apart (rspOf m + 8#64) 24 sc scalesBytes ∧
    Apart (rspOf m + 8#64) 24 p whirBytes ∧ WhirOut m t a p whirBytes N ∧
    WhirOut m t a sc scalesBytes N ∧ Apart p whirBytes sc scalesBytes ∧
    (∀ r ∈ vsoInputs m, WhirIn m r.addr r.size N ∧ Apart r.addr r.size t tstateBytes ∧
      Apart r.addr r.size p whirBytes ∧ Apart r.addr r.size sc scalesBytes) ∧
    ((vsoInputs m).Pairwise fun r r' ↦ Apart r.addr r.size r'.addr r'.size) ∧
    GotAt m N ([(t, tstateBytes), (a.addr, a.size), (sc, scalesBytes), (p, whirBytes)] ++
      (vsoInputs m).map (fun r => (r.addr, r.size)) ++ rodataAreas) ["memcpy", "memset"]

/-- `verify_stacked_opening`'s postcondition: `verifyStackedOpening` of the stack's log-size, the
rate exponent (RDX) and the stack claims. -/
def VerifyStackedOpeningPost (a : Region) (s : TState) (layout : LayoutW) (target : EW)
    (coefficients point : Array EW) (cs : Array ColumnClaimW) (z : Array EW) (value : EW)
    (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let sc := stackArg m 1; let p := stackArg m 2
  let r := (verifyStackedOpening layout.stackLog (reg m .rdx).toNat
    (stackClaims layout target point coefficients cs z value)).run s
  OkAl m' r.isSome ∧ NextAt m'.dmem t a r ∧
    ChangesIn m m' verifyStackedOpeningStack
      [⟨p, whirBytes⟩, ⟨sc, scalesBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

end

end

end NativeRustcVmX64
