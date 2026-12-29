module

public import ProverAsm.Bus.X64.Sort.QsP.Shape
public import ProverAsm.Bus.X64.Sort.QsP.Walks
public import ProverAsm.Bus.X64.Sort.QsL.Code
public import ProverAsm.Contract.Sort.Unstable
import all ProverAsm.Bus.X64.Sort.QsP.Walks

/-!
# The checks of `quicksort<(usize, Placement)>`'s walks as a Lomuto `quicksort`'s

`walk_of`: a walk of `QsP.Walks` is one from the same cut of `QsL`, at the shape `sP`. The other theorems are the checks
of `QsL.Code` on the walks' leaves, each decided by the kernel. `import all`: the walks' states are definitions that a
plain import does not unfold.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Contract.Sort (heapsortLabel median3Label quicksortLabel smallSortLabel)

set_option Elab.async false

@[expose] public section

/-- The cuts' directives are the shape's. -/
theorem cuts_eq : QsL.cuts sP = cuts := rfl

/-- A walk from the cut `A` is one from the shape's cut `B`, the same cut. -/
theorem walk_of {A B : Cut2} {lv : List Leaf} (e : B = A) (h : run code (jumpTable code) cuts A.i A.S = some lv) :
    run code (jumpTable code) (QsL.cuts sP) B.i B.S = some lv := by
  rw [cuts_eq, e]
  exact h

theorem chkELp : edgeOk2 (QsL.σE sP) (QsL.entry sP) (QsL.lp sP) 1 wEntry.S0 QsL.limF = true := by decide +kernel

theorem chkESmall : tailOk 96 (QsL.entry sP).toCut wEntry.S1 QsL.limF = true := by decide +kernel

theorem chkLp : ∀ lv, run code (jumpTable code) cuts lp.i lp.S = some lv →
    lv.all (QsL.lpOk sP heapsortLabel median3Label) = true := by
  intro lv h; rw [wLp] at h; cases h; decide +kernel

theorem chkM3 : ∀ lv, run code (jumpTable code) cuts m3.i m3.S = some lv → lv.all (QsL.m3Ok sP) = true := by
  intro lv h; rw [wM3] at h; cases h; decide +kernel

theorem chkAn : ∀ lv, run code (jumpTable code) cuts an.i an.S = some lv →
    lv.all (QsL.anOk sP (QsL.anC sP false)) = true := by
  intro lv h; rw [wAn] at h; cases h; decide +kernel

theorem chkAnB : ∀ lv, run code (jumpTable code) cuts anB.i anB.S = some lv →
    lv.all (QsL.anOk sP (QsL.anC sP true)) = true := by
  intro lv h; rw [wAnB] at h; cases h; decide +kernel

theorem chkMlS : ∀ lv, run code (jumpTable code) cuts mlS.i mlS.S = some lv → lv.all (QsL.tOk sP false false true) =
    true := by
  intro lv h; rw [wMlS] at h; cases h; decide +kernel

theorem chkMlA : ∀ lv, run code (jumpTable code) cuts mlA.i mlA.S = some lv → lv.all (QsL.tOk sP false false false) =
    true := by
  intro lv h; rw [wMlA] at h; cases h; decide +kernel

theorem chkMeS : ∀ lv, run code (jumpTable code) cuts meS.i meS.S = some lv → lv.all (QsL.tOk sP true false true) =
    true := by
  intro lv h; rw [wMeS] at h; cases h; decide +kernel

theorem chkMeA : ∀ lv, run code (jumpTable code) cuts meA.i meA.S = some lv → lv.all (QsL.tOk sP true false false) =
    true := by
  intro lv h; rw [wMeA] at h; cases h; decide +kernel

theorem chkTlS : ∀ lv, run code (jumpTable code) cuts tlS.i tlS.S = some lv → lv.all (QsL.tOk sP false true true) =
    true := by
  intro lv h; rw [wTlS] at h; cases h; decide +kernel

theorem chkTlA : ∀ lv, run code (jumpTable code) cuts tlA.i tlA.S = some lv → lv.all (QsL.tOk sP false true false) =
    true := by
  intro lv h; rw [wTlA] at h; cases h; decide +kernel

theorem chkTeS : ∀ lv, run code (jumpTable code) cuts teS.i teS.S = some lv → lv.all (QsL.tOk sP true true true) =
    true := by
  intro lv h; rw [wTeS] at h; cases h; decide +kernel

theorem chkTeA : ∀ lv, run code (jumpTable code) cuts teA.i teA.S = some lv → lv.all (QsL.tOk sP true true false) =
    true := by
  intro lv h; rw [wTeA] at h; cases h; decide +kernel

theorem chkPl0 : ∀ lv, run code (jumpTable code) cuts pl0.i pl0.S = some lv → lv.all (QsL.pcOk sP false 1 0) =
    true := by
  intro lv h; rw [wPl0] at h; cases h; decide +kernel

theorem chkPl1 : ∀ lv, run code (jumpTable code) cuts pl1.i pl1.S = some lv → lv.all (QsL.pcOk sP false 1 24) =
    true := by
  intro lv h; rw [wPl1] at h; cases h; decide +kernel

theorem chkPlA : ∀ lv, run code (jumpTable code) cuts plA.i plA.S = some lv → lv.all (QsL.pcOk sP false 2 0) =
    true := by
  intro lv h; rw [wPlA] at h; cases h; decide +kernel

theorem chkPe0 : ∀ lv, run code (jumpTable code) cuts pe0.i pe0.S = some lv → lv.all (QsL.pcOk sP true 1 0) = true := by
  intro lv h; rw [wPe0] at h; cases h; decide +kernel

theorem chkPe1 : ∀ lv, run code (jumpTable code) cuts pe1.i pe1.S = some lv → lv.all (QsL.pcOk sP true 1 24) =
    true := by
  intro lv h; rw [wPe1] at h; cases h; decide +kernel

theorem chkPeA : ∀ lv, run code (jumpTable code) cuts peA.i peA.S = some lv → lv.all (QsL.pcOk sP true 2 0) = true := by
  intro lv h; rw [wPeA] at h; cases h; decide +kernel

theorem chkFs0 : ∀ lv, run code (jumpTable code) cuts fs0.i fs0.S = some lv → lv.all (QsL.fsOk sP quicksortLabel true) =
    true := by
  intro lv h; rw [wFs0] at h; cases h; decide +kernel

theorem chkFsA : ∀ lv, run code (jumpTable code) cuts fsA.i fsA.S = some lv → lv.all (QsL.fsOk sP quicksortLabel false)
    = true := by
  intro lv h; rw [wFsA] at h; cases h; decide +kernel

theorem chkFe0 : ∀ lv, run code (jumpTable code) cuts fe0.i fe0.S = some lv → lv.all (QsL.feOk sP smallSortLabel true) =
    true := by
  intro lv h; rw [wFe0] at h; cases h; decide +kernel

theorem chkFeA : ∀ lv, run code (jumpTable code) cuts feA.i feA.S = some lv → lv.all (QsL.feOk sP smallSortLabel false)
    = true := by
  intro lv h; rw [wFeA] at h; cases h; decide +kernel

theorem chkRq : ∀ lv, run code (jumpTable code) cuts rq.i rq.S = some lv → lv.all (QsL.rqOk sP smallSortLabel) =
    true := by
  intro lv h; rw [wRq] at h; cases h; decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsP
