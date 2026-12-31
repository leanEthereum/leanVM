/-
  LeanVM.Guest.B1.Main.Loops

  B1 for `main`'s loop helpers: the vocabulary of their checks by evaluation; the children's statements' loop (`main_loop7`) in `KidStatements`, their proofs' (`main_loop8`) in
  `KidProofs`, the raw signatures' (`main_loop3`, `main_loop4`) in `Loops2`.
-/

module

public import LeanVM.Guest.B1.Digest.LoopsDefs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Digest.Lists
public import LeanVM.Guest.B1.Main.LoopsShared

/-!
# `main`'s loops

Each helper's body (`loopPre`) is checked by evaluation (`kidStOk` in `KidStatements`; the raw signatures'
`rawXOk`, `rawSOk` in `Loops2`), and its run at `x` gives one iteration's facts (`LoopsC`: `RawXStepC`, `RawSStepC`,
`KidStepC`) and the run at `x·g` (`loop_stepF`).

-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-- **A loop helper's `n` parameters** are its cells `0` to `n - 1`, in order. -/
theorem loopShapeF_params {fn : Fn} {f : FnId} (hs : loopShapeF fn f = true) {n : ℕ}
    (hn : fn.params.length = n) : fn.params = (List.range n).map V.n := by
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
  subst hn
  exact hs.1.2

/-! ## `main_loop7`: the children -/

def isLoad (atoms : List Atom) (x p : V) (o : ℕ) : Bool := atoms.any (isLoadAt x p o)

/-- `x` is a touch cell loaded through `p` (`assert_gpow`). -/
def isTouch (atoms : List Atom) (x p : V) : Bool := atoms.any fun a => decide (a = .touch x p)

theorem touch_sound {rd : Reader} {σ : Val} {atoms : List Atom} {x p : V}
    (h : isTouch atoms x p = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) : LoadHolds rd (σ p) 0 (σ x) := by
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp h
  rw [decide_eq_true_eq] at he
  subst he
  exact hat _ ha

end
end LeanVM.Guest.B1.Main
