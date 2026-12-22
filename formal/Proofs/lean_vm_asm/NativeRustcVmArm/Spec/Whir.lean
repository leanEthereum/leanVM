module

public import Bridge.NativeRustcVmArm.Code.Vm.BasisWEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfNextLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FinalLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRounds.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRow.Names
public import Bridge.NativeRustcVmArm.Code.Vm.GlueLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.GluedEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.InducedWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.LanesOf.Names
public import Bridge.NativeRustcVmArm.Code.Vm.NextLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.NovelEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SampleQueries.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceAtTable.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceTable.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmArm.Code.Vm.WhirLevels.Names
public import NativeRustcVmArm.Spec.Arrays
public import NativeRustcVmArm.Spec.Layout
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVmArm.Spec.Ring
public import NativeRustcVmArm.Rodata
public import NativeRustcVmArm.Whir.QueryBits
public import NativeRustcVm.Whir.Model
public import NativeRustcVm.Whir.Basis

/-!
# Plain WHIR contracts on AArch64

Large values are passed by pointer. For the functions here, the compiler lowered the result
pointer as an ordinary first argument in X0. The buffers and field layout are shared with the
other architecture; these contracts specify the register and stack argument locations.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm NativeVm.Model LeanVM.Parameters NativeRustcVm.Transcript
open NativeRustcVm.Whir NativeRustcVm.Sumcheck
open NativeRustcVm (ewsOf wordsOf wordOf ewOf BufEWAt BufWordsAt EWAt Region)

@[expose] public section

/-! ## Stacks -/

def sampleQueriesStack : Nat := 128 + squeezeStack
def lanesOfStack : Nat := 0
def subspaceTableStack : Nat := 864 + max ksquareStack (max kinvStack kmulStack)
def subspaceAtTableStack : Nat := 336 + max kmulStack ksquareStack
def novelEvalStack : Nat := 432 + kmulStack
def foldRowStack : Nat := 144 + ewMulStack
def inducedWeightStack : Nat :=
  1296 + max subspaceTableStack (max subspaceAtTableStack (max ewMulStack kmulStack))
def gluedEvalStack : Nat := 192 + max inducedWeightStack (max eqEvalStack (max ewMulStack ewSquareStack))
def glueLevelStack : Nat := 112 + max ewMulStack ewSquareStack
def foldRoundsStack : Nat := 96 + sumcheckPlainStack
def eachRowFinalStack : Nat :=
  2496 + max rowsLeafStack (max foldRowStack (max subspaceAtTableStack novelEvalStack))
def eachRowNextStack : Nat := 2240 + max rowsLeafStack (max foldRowStack ewMulStack)
def basisWEvalStack : Nat :=
  320 + max ewMulStack (max ringClaimWeightStack (max columnWeightStack eqEvalStack))
def finalLevelStack : Nat :=
  2256 + max readScalarsStack (max grindStack (max sampleQueriesStack (max queryOpeningsStack
    (max subspaceTableStack (max eachRowFinalStack (max sumcheckPlainStack (max basisWEvalStack
      (max gluedEvalStack (max ewMulStack mleStack)))))))))
def nextLevelStack : Nat :=
  272 + max readCommitmentStack (max grindStack (max sampleChallengesStack (max readScalarStack
    (max sampleQueriesStack (max squeezeStack (max queryOpeningsStack
      (max eachRowNextStack glueLevelStack)))))))
def whirLevelsStack : Nat := 112 + max foldRoundsStack (max nextLevelStack finalLevelStack)
def verifyStackedOpeningStack : Nat :=
  560 + max squeezeStack (max ewMulStack (max powersStack (max ladderStack whirLevelsStack)))

/-! ## Arguments and footprint -/

/-- An input is mapped, non-wrapping and disjoint from the function's stack. -/
def WhirIn (m : MachineData) (a : BitVec 64) (n N : Nat) : Prop :=
  Readable m a n ∧ OffStack m a n N

/-- Word `i` of the stack arguments. -/
def whirStackArg (m : MachineData) (i : Nat) : UInt64 :=
  wordOf m.dmem (m.regs.SP.toBitVec + BitVec.ofNat 64 (8 * i))

/-- A slice of words. -/
def wordSlice (m : MachineData) (a : BitVec 64) (n : Nat) : Array UInt64 :=
  (wordsOf m.dmem a n).toArray

/-- A slice of extension-field elements. -/
def ewSlice (m : MachineData) (a : BitVec 64) (n : Nat) : Array EW := (ewsOf m.dmem a n).toArray

/-- Memory changes only in the stated outputs and the function's stack. -/
def ChangesIn (m m' : MachineData) (s : Nat) (rs : List Region) : Prop :=
  SameOutside m.dmem m'.dmem (fun p ↦ NativeRustcVm.InAny rs p ∨ InRange (stackBelow m s) s p)

/-! ## Field operations on rows -/

def LanesOfPre (m : MachineData) : Prop :=
  m.regs.X2.toNat ≤ maxLeafWords ∧ WhirIn m m.regs.X1.toBitVec (8 * m.regs.X2.toNat) 0 ∧
    WhirIn m m.regs.X3.toBitVec lanesBytes 0 ∧
    Apart m.regs.X3.toBitVec lanesBytes m.regs.X1.toBitVec (8 * m.regs.X2.toNat)

def LanesOfPost (m m' : MachineData) : Prop :=
  let lanes := NativeVm.Model.lanesOf m.regs.X0.toNat (wordSlice m m.regs.X1.toBitVec m.regs.X2.toNat)
  m'.regs.X0.toNat = lanes.size ∧ NativeRustcVm.EWsAt m'.dmem m.regs.X3.toBitVec lanes.toList ∧
    ChangesIn m m' lanesOfStack [⟨m.regs.X3.toBitVec, lanesBytes⟩] ∧ Saved m m'

/-- The compiler specialized the table builder to calls with `μ ≤ 30`. -/
def SubspaceTablePre (m : MachineData) : Prop :=
  StackOk m subspaceTableStack ∧ WhirIn m m.regs.X0.toBitVec (8 + tableBytes) subspaceTableStack ∧
    m.regs.X1.toNat ≤ stackCap

def SubspaceTablePost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  (NativeRustcVm.WordAt m'.dmem o 1 ∧
    BufPairsAt m'.dmem (off o 8) rootCap (subspaceTable m.regs.X1.toNat).toList) ∧
    ChangesIn m m' subspaceTableStack [⟨o, 8 + tableBytes⟩] ∧ Saved m m'

def SubspaceAtTablePre (m : MachineData) : Prop :=
  StackOk m subspaceAtTableStack ∧ m.regs.X2.toNat ≤ rootCap ∧
    WhirIn m m.regs.X1.toBitVec (16 * m.regs.X2.toNat) subspaceAtTableStack ∧
    WhirIn m m.regs.X0.toBitVec whatBytes subspaceAtTableStack ∧
    Apart m.regs.X0.toBitVec whatBytes m.regs.X1.toBitVec (16 * m.regs.X2.toNat)

def SubspaceAtTablePost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  BufWordsAt m'.dmem o rootCap (subspaceAtTable
      (pairsOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat).toArray m.regs.X3).toList ∧
    ChangesIn m m' subspaceAtTableStack [⟨o, whatBytes⟩] ∧ Saved m m'

def NovelEvalPre (m : MachineData) : Prop :=
  StackOk m novelEvalStack ∧ SliceOk m m.regs.X1 m.regs.X2 novelEvalStack ∧
    WhirIn m m.regs.X3.toBitVec (8 * m.regs.X4.toNat) novelEvalStack ∧
    WhirIn m m.regs.X0.toBitVec 32 novelEvalStack

def NovelEvalPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o (if m.regs.X2.toNat ≤ foldedCap then
      some (novelEval (slice m m.regs.X1 m.regs.X2) (wordSlice m m.regs.X3.toBitVec m.regs.X4.toNat))
    else none) ∧ ChangesIn m m' novelEvalStack [⟨o, 32⟩] ∧ Saved m m'

/-- `fold_row(out, lanes, count, alphas.ptr, alphas.len)`. The count comes from `lanes_of`. -/
def FoldRowPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let v := m.regs.X1.toBitVec
  let p := m.regs.X3.toBitVec; let n := 24 * m.regs.X4.toNat
  StackOk m foldRowStack ∧ WhirIn m o 24 foldRowStack ∧ WhirIn m v lanesBytes foldRowStack ∧
    WhirIn m p n foldRowStack ∧ Apart v lanesBytes p n ∧ m.regs.X2.toNat ≤ laneCap

def FoldRowPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let v := m.regs.X1.toBitVec
  EWAt m'.dmem o (foldRow (ewSlice m v m.regs.X2.toNat) (slice m m.regs.X3 m.regs.X4)) ∧
    ChangesIn m m' foldRowStack [⟨o, 24⟩, ⟨v, lanesBytes⟩] ∧ Saved m m'

/-! ## Glued claims -/

/-- `induced_weight(out, μ, queries.ptr, queries.len, &lambda, point.ptr, point.len)`. -/
def InducedWeightPre (m : MachineData) : Prop :=
  StackOk m inducedWeightStack ∧ m.regs.X1.toNat ≤ stackCap ∧
    WhirIn m m.regs.X2.toBitVec (8 * m.regs.X3.toNat) inducedWeightStack ∧
    WhirIn m m.regs.X4.toBitVec 24 inducedWeightStack ∧
    SliceOk m m.regs.X5 m.regs.X6 inducedWeightStack ∧
    WhirIn m m.regs.X0.toBitVec 32 inducedWeightStack

def InducedWeightPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o (some (inducedWeight m.regs.X1.toNat
    (wordSlice m m.regs.X2.toBitVec m.regs.X3.toNat) (ewOf m.dmem m.regs.X4.toBitVec)
    (slice m m.regs.X5 m.regs.X6))) ∧ ChangesIn m m' inducedWeightStack [⟨o, 32⟩] ∧ Saved m m'

def GluedEvalPre (g : GluedClaimW) (m : MachineData) : Prop :=
  StackOk m gluedEvalStack ∧ GluedAt m.dmem m.regs.X1.toBitVec g ∧
    WhirIn m m.regs.X1.toBitVec gluedBytes gluedEvalStack ∧
    SliceOk m m.regs.X2 m.regs.X3 gluedEvalStack ∧ WhirIn m m.regs.X0.toBitVec 32 gluedEvalStack

def GluedEvalPost (g : GluedClaimW) (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o (some (g.eval (slice m m.regs.X2 m.regs.X3))) ∧
    ChangesIn m m' gluedEvalStack [⟨o, 32⟩] ∧ Saved m m'

/-- `glue_level` completes the new slot whose point and queries were already read into it. -/
def GlueLevelPre (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m : MachineData) : Prop :=
  let w := m.regs.X0.toBitVec
  let g := off w (gluedOff + 8 + gluedBytes * s.glued.size)
  StackOk m glueLevelStack ∧ WhirStateAt m.dmem w s ∧ s.glued.size < gluedCap ∧
    BufEWAt m.dmem (off g 32) stackCap p.toList ∧ BufWordsAt m.dmem (off g 760) queryCap qs.toList ∧
    WhirIn m w stateBytes glueLevelStack ∧
    ∀ x ∈ [m.regs.X1, m.regs.X2, m.regs.X3],
      WhirIn m x.toBitVec 24 glueLevelStack ∧ Apart w stateBytes x.toBitVec 24

def GlueLevelPost (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m m' : MachineData) : Prop :=
  let w := m.regs.X0.toBitVec
  let lam := ewOf m.dmem m.regs.X1.toBitVec
  let ood := ewOf m.dmem m.regs.X2.toBitVec
  let batched := ewOf m.dmem m.regs.X3.toBitVec
  m'.regs.X0 = 1 ∧ WhirStateAt m'.dmem w (glueLevel s lam p ood qs batched) ∧
    ChangesIn m m' glueLevelStack [⟨w, stateBytes⟩] ∧ Saved m m'

section
variable [Kraken.Labels]

/-! ## Transcript operations -/

/-- A mutable output beside the transcript, apart from code constants. -/
def WhirOut (m : MachineData) (t : BitVec 64) (a : Region) (o : BitVec 64) (n N : Nat) : Prop :=
  OutOk m t a o n N ∧ NativeRustcVm.RodataApart rodataAddr o n

/-- Transcript and read-only areas available to WHIR. -/
def WhirT (m : MachineData) (t : BitVec 64) (a : Region) (N : Nat) : Prop :=
  StackOk m N ∧ RcAt m N ∧ RodataAt m N ∧ TStateOk m t a N ∧
    NativeRustcVm.RodataApart rodataAddr t tstateBytes

/-- `query_openings` needs bounded row width and a representable endpoint for the proof. -/
def OpenOk (a : Region) (s : TState) : Prop :=
  (∀ r ∈ s.roots, r.width ≤ maxLeafWords) ∧ a.addr.toNat + a.size < 2 ^ 64

def SampleQueriesPre (a : Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  WhirT m t a sampleQueriesStack ∧ TStateAt m.dmem t a s ∧ m.regs.X2.toNat ≤ queryCap ∧
    WhirOut m t a m.regs.X3.toBitVec queryBufBytes sampleQueriesStack

def SampleQueriesPost (a : Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let o := m.regs.X3.toBitVec
  m'.regs.X0 = 1 ∧
    (∃ qs s', (sampleQueries m.regs.X1.toNat m.regs.X2.toNat).run s = some (qs, s') ∧
      BufWordsAt m'.dmem o queryCap qs.toList ∧ TStateAt m'.dmem t a s') ∧
    ChangesIn m m' sampleQueriesStack [⟨o, queryBufBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-- `fold_rounds(t, n, w)`: append the plain sumcheck's `n` challenges to `w.alphas`. -/
def FoldRoundsPre (a : Region) (s : TState) (w : WhirStateW) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X2.toBitVec
  WhirT m t a foldRoundsStack ∧ TStateAt m.dmem t a s ∧ WhirStateAt m.dmem p w ∧
    w.alphas.size + m.regs.X1.toNat ≤ stackCap ∧ WhirOut m t a p stateBytes foldRoundsStack

def FoldRoundsPost (a : Region) (s : TState) (w : WhirStateW) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X2.toBitVec
  let res := (foldRounds m.regs.X1.toNat w).run s
  m'.regs.X0 = okWord res.isSome ∧
    (∀ w' xs s', res = some ((w', xs), s') → WhirStateAt m'.dmem p w' ∧ TStateAt m'.dmem t a s') ∧
    ChangesIn m m' foldRoundsStack [⟨p, stateBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

end

/-! ## Opened rows -/

/-- The two row iterators share arguments X0 (index), X1/X2 (queries), X3 (`Rows`),
X4/X5 (this level's fold challenges) and X6 (the closure environment). -/
def EachRowIn (a : Region) (q : BitVec 64) (rows : RowsW) (N : Nat) (m : MachineData) : Prop :=
  StackOk m N ∧ RowsAt m.dmem m.regs.X3.toBitVec a q rows ∧
    WhirIn m m.regs.X3.toBitVec rowsBytes N ∧ WhirIn m a.addr a.size N ∧
    WhirIn m q (8 * queryCap) N ∧ WhirIn m m.regs.X1.toBitVec (8 * m.regs.X2.toNat) N ∧
    SliceOk m m.regs.X4 m.regs.X5 N ∧ WhirIn m m.regs.X6.toBitVec 24 N

/-- The closure environment has three pointer/length words. -/
def eachRowEnv (m : MachineData) (i : Nat) : UInt64 :=
  wordOf m.dmem (off m.regs.X6.toBitVec (8 * i))

/-- The final-level iterator receives the precomputed table and the residual polynomial. -/
def EachRowFinalPre (a : Region) (q : BitVec 64) (rows : RowsW) (mu : Nat) (m : MachineData) : Prop :=
  let b := (eachRowEnv m 0).toBitVec
  EachRowIn a q rows eachRowFinalStack m ∧ mu ≤ stackCap ∧
    BufPairsAt m.dmem b rootCap (subspaceTable mu).toList ∧ WhirIn m b tableBytes eachRowFinalStack ∧
    (eachRowEnv m 2).toNat ≤ foldedCap ∧ SliceOk m (eachRowEnv m 1) (eachRowEnv m 2) eachRowFinalStack

def EachRowFinalPost (rows : RowsW) (mu : Nat) (m m' : MachineData) : Prop :=
  let queries := wordSlice m m.regs.X1.toBitVec m.regs.X2.toNat
  let alphas := slice m m.regs.X4 m.regs.X5
  let folded := slice m (eachRowEnv m 1) (eachRowEnv m 2)
  let ok := match queries.mapM rows.leaf with
    | some words => finalOk m.regs.X0.toNat mu alphas folded queries words
    | none => false
  m'.regs.X0 = okWord ok ∧ ChangesIn m m' eachRowFinalStack [] ∧ Saved m m'

/-- The next-level closure carries pointers to its batched sum, running power, and λ. -/
def EachRowNextPre (a : Region) (q : BitVec 64) (rows : RowsW) (m : MachineData) : Prop :=
  let N := eachRowNextStack
  let b := (eachRowEnv m 0).toBitVec; let w := (eachRowEnv m 1).toBitVec
  let l := (eachRowEnv m 2).toBitVec
  EachRowIn a q rows N m ∧ WhirIn m b 24 N ∧ WhirIn m w 24 N ∧ WhirIn m l 24 N ∧
    Apart b 24 w 24 ∧ EWAt m.dmem b 0 ∧ EWAt m.dmem w 1 ∧
    ∀ o ∈ [b, w], ∀ r ∈ ([⟨l, 24⟩, ⟨m.regs.X6.toBitVec, 24⟩, ⟨m.regs.X3.toBitVec, rowsBytes⟩,
      a, ⟨q, 8 * queryCap⟩, ⟨m.regs.X1.toBitVec, 8 * m.regs.X2.toNat⟩,
      ⟨m.regs.X4.toBitVec, 24 * m.regs.X5.toNat⟩] : List Region), Apart o 24 r.addr r.size

def EachRowNextPost (rows : RowsW) (m m' : MachineData) : Prop :=
  let b := (eachRowEnv m 0).toBitVec; let w := (eachRowEnv m 1).toBitVec
  let lam := ewOf m.dmem (eachRowEnv m 2).toBitVec
  let leaves := (wordSlice m m.regs.X1.toBitVec m.regs.X2.toNat).mapM rows.leaf
  m'.regs.X0 = okWord leaves.isSome ∧
    (∀ words, leaves = some words →
      EWAt m'.dmem b (batchedOf m.regs.X0.toNat (slice m m.regs.X4 m.regs.X5) words lam)) ∧
    ChangesIn m m' eachRowNextStack [⟨b, 24⟩, ⟨w, 24⟩] ∧ Saved m m'

/-! ## Basis evaluation -/

/-- The basis's inputs, apart from one writable area. -/
def BasisIn (m : MachineData) (p : BitVec 64) (ba : BasisAddrs) (N : Nat) (o : BitVec 64)
    (n : Nat) : Prop :=
  WhirIn m p basisBytes N ∧ Apart p basisBytes o n ∧
    ∀ r ∈ ba.regions, WhirIn m r.addr r.size N ∧ Apart r.addr r.size o n

/-- The `BasisW` and its data areas are pairwise apart. -/
def BasisApart (p : BitVec 64) (ba : BasisAddrs) : Prop :=
  (⟨p, basisBytes⟩ :: ba.regions).Pairwise fun r r' ↦ Apart r.addr r.size r'.addr r'.size

def BasisWEvalPre (ba : BasisAddrs) (b : BasisW) (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  StackOk m basisWEvalStack ∧ BasisWAt m.dmem m.regs.X1.toBitVec ba b ∧
    BasisIn m m.regs.X1.toBitVec ba basisWEvalStack o 32 ∧ m.regs.X3.toNat ≤ stackCap ∧
    SliceOk m m.regs.X2 m.regs.X3 basisWEvalStack ∧ WhirIn m o 32 basisWEvalStack ∧
    BasisApart m.regs.X1.toBitVec ba

def BasisWEvalPost (b : BasisW) (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o (some (b.eval (slice m m.regs.X2 m.regs.X3))) ∧
    ChangesIn m m' basisWEvalStack [⟨o, 32⟩] ∧ Saved m m'

section
variable [Kraken.Labels]

/-! ## Level dispatch -/

/-- The final level receives rate, query count, fold start, residual log-size, lane folds,
and basis in X2–X7, and the workspace pointer on the stack. -/
def FinalLevelPre (a : Region) (s : TState) (level : Whir.Level) (ba : BasisAddrs) (b : BasisW)
    (w : WhirStateW) (m : MachineData) : Prop :=
  let N := finalLevelStack; let t := m.regs.X0.toBitVec; let p := (whirStackArg m 0).toBitVec
  let mu := m.regs.X5.toNat; let basis := m.regs.X7.toBitVec
  WhirT m t a N ∧ TStateAt m.dmem t a s ∧ OpenOk a s ∧ WhirAt m.dmem p w ∧
    level.logInvRate = m.regs.X2.toNat ∧ level.queries = m.regs.X3.toNat ∧
    BasisWAt m.dmem basis ba b ∧ m.regs.X4.toNat ≤ w.alphas.size ∧
    mu ≤ Whir.residualMaxLog ∧ w.alphas.size + mu ≤ stackCap ∧
    m.regs.X6.toNat ≤ w.alphas.size + mu ∧ (∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size + mu) ∧
    level.logInvRate < 64 ∧ level.queries ≤ queryCap ∧
    Readable m m.regs.SP.toBitVec 8 ∧ Apart m.regs.SP.toBitVec 8 t tstateBytes ∧
    WhirOut m t a p whirBytes N ∧ BasisIn m basis ba N p whirBytes ∧
    BasisIn m basis ba N t tstateBytes ∧ BasisApart basis ba

def FinalLevelPost (a : Region) (s : TState) (level : Whir.Level) (b : BasisW) (w : WhirStateW)
    (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := (whirStackArg m 0).toBitVec
  let alphas := w.alphas.extract m.regs.X4.toNat w.alphas.size
  let r := (finalLevelM m.regs.X1.toNat level m.regs.X5.toNat m.regs.X6.toNat b w alphas).run s
  m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r ∧
    ChangesIn m m' finalLevelStack [⟨p, whirBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-- The next level receives rate, query count, next fold, next rate, fold start and
residual log-size in X2–X7, and the workspace pointer on the stack. -/
def NextLevelPre (a : Region) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (m : MachineData) : Prop :=
  let N := nextLevelStack; let t := m.regs.X0.toBitVec; let p := (whirStackArg m 0).toBitVec
  WhirT m t a N ∧ TStateAt m.dmem t a s ∧ s.roots.size < maxRoots ∧ OpenOk a s ∧
    WhirAt m.dmem p w ∧ level.logInvRate = m.regs.X2.toNat ∧ level.queries = m.regs.X3.toNat ∧
    level.logInvRate < 64 ∧ level.queries ≤ queryCap ∧ 3 * 2 ^ m.regs.X4.toNat ≤ maxLeafWords ∧
    m.regs.X5.toNat < 64 ∧ m.regs.X6.toNat ≤ w.alphas.size ∧ m.regs.X7.toNat ≤ stackCap ∧
    w.glued.size < gluedCap ∧ Readable m m.regs.SP.toBitVec 8 ∧
    Apart m.regs.SP.toBitVec 8 t tstateBytes ∧ WhirOut m t a p whirBytes N

def NextLevelPost (a : Region) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := (whirStackArg m 0).toBitVec
  let alphas := w.alphas.extract m.regs.X6.toNat w.alphas.size
  let r := (nextLevelM m.regs.X1.toNat level ⟨m.regs.X4.toNat, m.regs.X5.toNat, 0⟩
    m.regs.X7.toNat w alphas).run s
  m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r ∧
    (∀ w' s', r = some (w', s') → WhirAt m'.dmem p w') ∧
    ChangesIn m m' nextLevelStack [⟨p, whirBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

def WhirLevelsPre (a : Region) (s : TState) (levels : List Whir.Level) (ba : BasisAddrs)
    (b : BasisW) (claim : EW) (m : MachineData) : Prop :=
  let N := whirLevelsStack; let t := m.regs.X0.toBitVec; let p := m.regs.X6.toBitVec
  let lv := m.regs.X4.toBitVec
  WhirT m t a N ∧ TStateAt m.dmem t a s ∧ s.roots.size + levels.length ≤ maxRoots + 1 ∧
    OpenOk a s ∧ (∃ rate, Whir.ladder m.regs.X1.toNat rate = some levels) ∧
    m.regs.X2.toNat = (levels.head?.map (·.fold)).getD 0 ∧
    levels.length = m.regs.X5.toNat ∧ LevelsAt m.dmem lv levels ∧
    BasisWAt m.dmem m.regs.X3.toBitVec ba b ∧
    WhirStateAt m.dmem p ⟨claim, #[], #[]⟩ ∧ WhirOut m t a p whirBytes N ∧
    WhirIn m lv (levelBytes * levels.length) N ∧ Apart lv (levelBytes * levels.length) p whirBytes ∧
    Apart lv (levelBytes * levels.length) t tstateBytes ∧
    BasisIn m m.regs.X3.toBitVec ba N p whirBytes ∧ BasisIn m m.regs.X3.toBitVec ba N t tstateBytes ∧
    BasisApart m.regs.X3.toBitVec ba

def WhirLevelsPost (a : Region) (s : TState) (levels : List Whir.Level) (b : BasisW) (claim : EW)
    (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let p := m.regs.X6.toBitVec
  let r := (whirLevels m.regs.X1.toNat m.regs.X2.toNat b 0 levels ⟨claim, #[], #[]⟩).run s
  m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r ∧
    ChangesIn m m' whirLevelsStack [⟨p, whirBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

/-! ## The stacked opening -/

/-- The layout, ring output, Keccak output, column claims and OOD claim. -/
def vsoInputs (m : MachineData) : List Region :=
  (BasisAddrs.regions ⟨0, 0, m.regs.X1.toBitVec, m.regs.X3.toBitVec, m.regs.X4.toBitVec,
    m.regs.X5.toBitVec, m.regs.X6.toBitVec⟩).tail

def VerifyStackedOpeningPre (a : Region) (s : TState) (layout : LayoutW) (target : EW)
    (coefficients point slices : Array EW) (cs : Array ColumnClaimW) (z : Array EW) (value : EW)
    (m : MachineData) : Prop :=
  let N := verifyStackedOpeningStack; let t := m.regs.X0.toBitVec
  let sc := m.regs.X7.toBitVec; let p := (whirStackArg m 0).toBitVec
  WhirT m t a N ∧ TStateAt m.dmem t a s ∧ s.roots.size ≤ 1 ∧ OpenOk a s ∧
    NativeRustcVm.Layout.LayoutWAt m.dmem m.regs.X1.toBitVec layout ∧
    NativeRustcVm.Ring.RingWAt m.dmem m.regs.X3.toBitVec target coefficients ∧
    NativeRustcVm.KeccakGkr.KeccakOutAt m.dmem m.regs.X4.toBitVec point slices ∧
    NativeRustcVm.Layout.ClaimsWAt m.dmem m.regs.X5.toBitVec cs ∧
    NativeRustcVm.Layout.EqClaimAt m.dmem m.regs.X6.toBitVec z value ∧
    Readable m m.regs.SP.toBitVec 8 ∧ Apart m.regs.SP.toBitVec 8 t tstateBytes ∧
    Apart m.regs.SP.toBitVec 8 sc scalesBytes ∧ WhirOut m t a p whirBytes N ∧
    WhirOut m t a sc scalesBytes N ∧ Apart p whirBytes sc scalesBytes ∧
    (∀ r ∈ vsoInputs m, WhirIn m r.addr r.size N ∧ Apart r.addr r.size t tstateBytes ∧
      Apart r.addr r.size p whirBytes ∧ Apart r.addr r.size sc scalesBytes) ∧
    (vsoInputs m).Pairwise fun r r' ↦ Apart r.addr r.size r'.addr r'.size

/-- The verdict is the model's exact stacked-opening verdict, including rejection. -/
def VerifyStackedOpeningPost (a : Region) (s : TState) (layout : LayoutW) (target : EW)
    (coefficients point : Array EW) (cs : Array ColumnClaimW) (z : Array EW) (value : EW)
    (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let sc := m.regs.X7.toBitVec; let p := (whirStackArg m 0).toBitVec
  let r := (verifyStackedOpening layout.stackLog m.regs.X2.toNat
    (stackClaims layout target point coefficients cs z value)).run s
  m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r ∧
    ChangesIn m m' verifyStackedOpeningStack
      [⟨p, whirBytes⟩, ⟨sc, scalesBytes⟩, ⟨t, tstateBytes⟩] ∧ Saved m m'

end

end

end NativeRustcVmArm
