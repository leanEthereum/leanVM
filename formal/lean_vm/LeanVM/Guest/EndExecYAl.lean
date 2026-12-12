/-
  LeanVM.Guest.EndExecYAl

  The deployed alignment reads the executor's hints: `AdvAl alignA`.
-/

module

public import LeanVM.Guest.EndExecY
import LeanVM.Guest.Bridge.ProgAl
import LeanVM.Guest.Mode.HintsData
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints
import LeanVM.Guest.Bridge.PairChk.All
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.B2C.FnIdx
import LeanVM.Guest.Bytecode
import Clean.Circuit.Expression

/-!
# The deployed alignment's advice

`advAl_alignA`: at each offset of a function's code, the hints the alignment check reads are the
advice's at that pc, since the check's advice is the advice's own for the function (`adviceOf_fns`),
whose entries lie in its pcs (`Mode.hintsAt_fns`).
-/

/-!
## The alignment's advice

`adviceOf_fns`: compiled function `j`'s advice in the alignment check (`Bridge.adviceOf j`) is the
`j`-th of the advice's functions, of its code's length: the data check's (`Bridge.PairJ`) for every
function but `__jump_tables`, which `adviceOf_zero` decides.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest

public section

/-- `__jump_tables`' advice, which the data check leaves out. -/
theorem adviceOf_zero :
    Data.adviceFns[0]? = some (Bridge.adviceOf 0) ∧ (Bridge.adviceOf 0).2.1 = (fnOf 0).instructionCount := by
  decide +kernel

theorem adviceOf_fns {j : ℕ} (hj : j < nFns) :
    Data.adviceFns[j]? = some (Bridge.adviceOf j) ∧ (Bridge.adviceOf j).2.1 = (fnOf j).code.length := by
  rw [CompiledFunction.length_code (CompiledFunction.wellChunked_of_mem (B2C.fnOf_memC hj))]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · exact adviceOf_zero
  · exact (Bridge.PairChk.pairJ_all j h1 (by have : nFns = fn_count% := rfl; omega)).2

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Bridge
open LeanVM.Prover.Exec (Hint)

public section

theorem lookup_getD (x : ℕ) : ∀ l : List (ℕ × List Hint), (l.lookup x).getD [] = Mode.hintsAt l x
  | [] => rfl
  | (k, v) :: l => by
    unfold Mode.hintsAt
    rw [List.lookup_cons, List.find?_cons]
    by_cases h : x = k
    · subst h; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      exact lookup_getD x l

/-- **The deployed alignment reads the executor's hints.** -/
theorem advAl_alignA : AdvAl alignA := by
  intro f fn hf off ins hins
  obtain ⟨j, hj⟩ := B2C.idxOf_of_find hf
  obtain ⟨-, -, -, -, -, -, -, -, -, h2⟩ := B2C.fn_of_idx hj
  have hok := (progAl.ok f fn hf).1
  rw [alignA_of hj] at hins hok ⊢
  simp only [alignPre, Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨hd, hlen⟩ := adviceOf_fns h2
  have hoff : off < (fnOf j).code.length := (List.getElem?_eq_some_iff.mp hins).1
  show ((adviceOf j).2.2.lookup ((ctxOf j).entry + off)).getD [] = _
  have he : (adviceOf j).1 = (ctxOf j).entry := hok.1.1.2
  rw [lookup_getD]
  exact (Mode.hintsAt_fns (d := adviceOf j) Mode.adviceFns_ok (List.mem_of_getElem? hd) (by omega)
    (by omega)).symm

end

end LeanVM.Guest.EndExec
