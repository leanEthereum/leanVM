/-
  LeanVM.Guest.Memory.LoopsFast

  A function's loop facts as the kernel evaluates them in fewer steps, equal to `Res.loopFactsF`.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LoopFast
meta import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.Memory.Family

/-!
# The loop facts, for the kernel

`Memory/GuestLoops` (`scripts/count/gen.py`) checks every function's loop facts against `Data.loopsJ`. `loopFactsK`
is `Res.loopFactsF` with the loop's tail found over the body's defining atoms, listed once (`Res.loopTailK`), where
`Res.endOfFnF` walks the body for each definition it reads (`Res.loopTailB`); the ranges decide its copy
(`kernel_copy`), the matchers, `&&` and `||` as recursors (`loops_rangeK`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core LeanVM.Guest

@[expose] public section

/-- `Res.endOfFnF` on `Res.loopTailK`. -/
noncomputable def endOfFnK (fn : Fn) : Option (Option ℕ) :=
  bif Res.loopTailK fn none then some none
  else ((List.range 256).find? fun e => Res.loopTailK fn (some e)).map some

/-- **`Res.loopFactsF` on `Res.loopTailK`** (`loopFactsK_eq`). -/
noncomputable def loopFactsK (fn : Fn) : Bool × Option (Option ℕ) :=
  bif Res.loopF fn then (true, endOfFnK fn) else (false, none)

theorem loopFactsK_eq : @loopFactsK = @Res.loopFactsF := by
  funext fn
  simp only [loopFactsK, Res.loopFactsF, endOfFnK, Res.endOfFnF, Res.loopTailK_eq, Res.loopTailB_eq]

kernel_copy loopFactsK within LeanVM.Guest.Memory LeanVM.Core.Memory LeanVM.Guest.Res keep constOk
  unfold Option.getD List.isEmpty HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul instMulNat

/-- **Ranges of loop facts** against the table `L`, from `loopFactsK`. -/
theorem loops_rangeK {L : ℕ → Bool × Option (Option ℕ)} {a n : ℕ}
    (h : RangeOk (fun j fn => loopFactsK fn == L j) a n) : RangeOk (fun j fn => Res.loopFactsF fn == L j) a n := by
  rwa [loopFactsK_eq] at h

end

end LeanVM.Guest.Memory
