/-
  LeanVM.Guest.CoreMode.Fam.RefHintsK

  The guest's hints write no frame cell of their function's kinds: one kernel walk of the advice's functions beside
  the compiled functions and their kinds tables (`hints_walk`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCodeDefs
public import LeanVM.Guest.Glob
public import Statement.Data.AdviceHints
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints

/-!
# The hints' frame destinations, by the kernel

A hint's frame destinations are an offset or a run of offsets (`hintOff`); a run `[a, a + n)` is off the kinds
`kindsOf T B` when it ends by `B` and `T` has no bit in it (`runOff`, one mask). `hintsW` walks the advice's functions
(`Data.adviceFns`: entry, length, hints by pc) beside the compiled functions and the kinds tables: each function's
advice at its entry and of its length, every hint of it off its kinds. `__jump_tables` holds no hint
(`adviceFn0_nil`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest
open LeanVM.Prover.Exec (Hint BitsDest)

@[expose] public section

/-- The frame offsets `[a, a + n)` off the kinds `kindsOf T B`: below `B`, no bit of `T` among them. -/
def runOff (T B a n : ℕ) : Bool :=
  Nat.beq n 0 || Nat.ble (Nat.add a n) B && Nat.beq (Nat.land (Nat.shiftRight T a) (Nat.sub (Nat.pow 2 n) 1)) 0

/-- A destination's `n` cells from cell `off` off the kinds, when on the stack. -/
def destOff (T B : ℕ) : BitsDest → ℕ → ℕ → Bool
  | .stack base, off, n => runOff T B (Nat.add base off) n
  | .heap _, _, _ => true

/-- **A hint's frame destinations off the kinds `kindsOf T B`.** -/
def hintOff (T B : ℕ) : Hint → Bool
  | .alloc ptr _ | .allocDyn ptr _ | .allocArm ptr _ _ | .allocFrames ptr _ _ _ _ | .cellAddress ptr _
  | .log2Ceil _ ptr _ _ | .inverse _ ptr => !kindsOf T B ptr
  | .witnessStack _ base len | .fieldLimbs _ base len => runOff T B base len
  | .bitDecompose _ bits nbits | .bitDecomposeExp _ bits nbits => destOff T B bits 0 nbits
  | .windowsExp _ dest pos _ _ count => destOff T B dest pos count
  | .digitDecomposeExp _ dst _ ndigits _ _ _ => destOff T B dst 0 ndigits
  | _ => true

/-- Every hint of a function's entries off the kinds. -/
noncomputable def entsOff (T B : ℕ) (l : List (ℕ × List Hint)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e _ r => ListK.allK e.2 (hintOff T B) && r) l

/-- **The walk**: each function's advice at its compiled function's entry and of its length, every hint of it off
the function's kinds (tables `T`, `F`, `X` in order). -/
noncomputable def hintsW : List (ℕ × ℕ × List (ℕ × List Hint)) → List CompiledFunction → List ℕ → List ℕ →
    List ℕ → Bool :=
  List.rec (motive := fun _ => List CompiledFunction → List ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ => true)
    (fun d _ r fs Ts Fs Xs => uncons fs fun f fs => uncons Ts fun T Ts => uncons Fs fun F Fs =>
      uncons Xs fun X Xs => Nat.beq d.1 f.entryPc && Nat.beq d.2.1 f.instructionCount &&
        nseq (Nat.add F X) (fun B => entsOff T B d.2.2) && r fs Ts Fs Xs)

/-- **The guest's check.** -/
theorem hints_walk : hintsW Data.adviceFns Data.functions CoreMode.ckT CoreMode.ckF CoreMode.ckX = true := by
  decide +kernel

theorem adviceFns_length : Data.adviceFns.length = nFns := by decide +kernel

/-- `__jump_tables` holds no hint. -/
theorem adviceFn0_nil : Data.adviceFns.head?.all (fun d => d.2.2.isEmpty) = true := by decide +kernel

end

end LeanVM.Guest.EndExec
