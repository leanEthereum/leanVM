/-
  LeanVM.Guest.CoreMode.Fam.ResA

  The table reads of linked callees at the honest frames: each callee's entries and bound
  parameters at its caller's frame, carried down the honest tree, and the reads' residuals from
  them.
-/

module

public import LeanVM.Guest.CoreMode.Fam.ResS
public import LeanVM.Guest.CoreMode.Fam.ResT
public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Guest.CoreMode.Fam.LinkDefs
public import LeanVM.Guest.B1.Digest.Range
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Core.Value.Bits

/-!
# Linked callees' table reads

-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec

@[expose] public section

/-! ## The read -/

theorem ofK_gpow (n : ℕ) : ofK (Parameters.g ^ n) = gen ^ n := by
  rw [Value.gen_pow_eq_ofK]

/-! ## Down the honest tree -/

section

variable {r : PRef}

/-- A word the memory holds at a cell below `2^62`, as `refMem`. -/
theorem ref_read (hr : r.Ok) {c : ℕ} {v : E} (hc : c < 2 ^ 62) (h : r.img.read (addressOfIndex c) = some v) :
    c < maxCells ∧ refMem r.img c = v :=
  (refRd_img (hr.log28) r.img) c v hc h

/-- **A node's parameter `k` is its frame's word `Compiler.argBase + k`.** -/
theorem param_mem (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : FnId} {σ : Core.Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {k : ℕ} (hk : k < fn.params.length) :
    I.fp + (Compiler.argBase + k) < maxCells ∧ refMem r.img (I.fp + (Compiler.argBase + k)) = σ fn.params[k] := by
  obtain ⟨rd, hH⟩ := hr.honest
  have hq := hr.params I hI f σ bufs kids ht fn hf k hk
  have hlt := (hH.cells.off I hI _ hq).2
  have hfs : I.t.fsz r.fs = r.fs f := by rw [fsz_of_node ht, ht]; rfl
  have hfb := hr.frame_le28 hI ht
  have hrd := hr.param_read hI ht hf hk
  rw [addressOfIndex, addressOfIndex, ← pow_add] at hrd
  exact ref_read hr (by omega) hrd

/-- The reference memory is a memory image of at most `2^32` words. -/
theorem ref_memOk (hr : r.Ok) : B1.Digest.MemOk r.img.read :=
  ⟨r.κ, le_trans (by decide) hr.log23, le_trans (hr.log28) (by decide), r.img, rfl⟩

/-- **A word read through a pointer of the reference memory** is at a power of `g` below `2^28`. -/
theorem ref_load28 (hr : r.Ok) {x t : E} (h : LoadHolds r.img.read x 0 t) :
    ∃ e < 2 ^ 28, x = Protocol.Verifier.gen ^ e := by
  obtain ⟨hx, hrd⟩ := h
  rw [Parameters.addressOfIndex, pow_zero, mul_one] at hrd
  obtain ⟨i, hi, -⟩ := (read_some_iff (by have := hr.log28; omega) r.img _ _).mp hrd
  refine ⟨i, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) hr.log28), ?_⟩
  rw [Core.eq_ofK_limb hx, hi, Value.gen_pow_eq_ofK]

end

end

end LeanVM.Guest.EndExec
