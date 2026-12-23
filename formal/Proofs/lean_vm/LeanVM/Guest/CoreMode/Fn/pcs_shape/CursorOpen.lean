/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorOpen

  `pcs_open` hints its whole stream before it enters a function that reads it, and no level enters
  one.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorChain
public import LeanVM.Guest.CoreMode.Defs
import LeanVM.Guest.CoreMode.HeapSound
import LeanVM.Guest.Memory.SizeTotal
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_open
import LeanVM.Guest.Data.Source

/-!
# The stream written before its readers

The level functions of a leanPCS opening and the levels' loop need the stream's run written at their
entry (their linked stream). What their callers owe:

* `open_hint_pre`: on a returning path of `pcs_open`, the events before a call of a linked function
  hold the hint of the run `stream[0, PCS_STREAM_CAP)` (`hintFirstB`, decided on the body by the
  kernel);
* `open_hint_writes`: that hint writes the cell `stream · g^j`, `j < PCS_STREAM_CAP`;
* `level_callees`: a level function and the final level call no linked function.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs

@[expose] public section

/-- The functions whose contract has the stream's run: the levels' loop, the levels and the final
level. -/
def linkedFns : List FnId :=
  [fn_idx% «pcs_open_loop0», fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_level__L0_L5»,
      fn_idx% «pcs_final»]

end

public section

/-- `pcs_open` hints its stream before any call of a linked function. -/
theorem open_hint :
    hintFirstB linkedFns.contains openStream pcsStreamCap (fn% «pcs_open»).body = true := by
  decide +kernel

/-- **The events of `pcs_open` before a call of a linked function hold the stream's hint.** -/
theorem open_hint_pre {σ : Val} {pre es : List Ev} {vs : List V} {f : FnId} {args rets : List V}
    (hw : walk σ (fn% «pcs_open»).body = .ret (pre ++ Ev.call f args rets :: es) vs)
    (hf : f ∈ linkedFns) :
    ∃ S, Ev.atom (.hint (.witness S (.heap openStream 0 pcsStreamCap))) ∈ pre := by
  obtain ⟨S, es1, es2, he, hc⟩ := hintFirst_sound open_hint hw
  refine ⟨S, mem_front_of_split he (fun hm ↦ ?_) (fun h ↦ by cases h)⟩
  have h1 : linkedFns.contains f = false := hc _ (mem_calls_of_call hm)
  rw [List.contains_iff_mem.mpr hf] at h1
  cases h1

/-- **The stream's hint writes its cells.** -/
theorem open_hint_writes (σ : Val) (S : String) {j : ℕ} (hj : j < pcsStreamCap) :
    CoreMode.Writes σ (.hint (.witness S (.heap openStream 0 pcsStreamCap)))
      ((σ openStream * ofK (addressOfIndex j)).limb 0) :=
  ⟨openStream, 0, pcsStreamCap, rfl, j, hj, by rw [CoreMode.limb0_mul_ofK, Nat.zero_add]; rfl⟩

/-- **A level calls no linked function**, nor does the final level. -/
theorem level_callees : (∀ f ∈ Stmt.blockCallees (fn% «pcs_level__L1_L6»).body, f ∉ linkedFns) ∧
    (∀ f ∈ Stmt.blockCallees (fn% «pcs_level__L0_L5»).body, f ∉ linkedFns) ∧
    ∀ f ∈ Stmt.blockCallees (fn% «pcs_final»).body, f ∉ linkedFns := by
  decide +kernel

end

end LeanVM.Guest.EndExec
