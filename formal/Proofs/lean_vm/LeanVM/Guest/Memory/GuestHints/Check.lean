/-
  LeanVM.Guest.Memory.GuestHints.Check

  The guest's heap hint check by function, decided by the kernel on ranges of the core IR
  (`GuestHints/Part*`).
-/

module

public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
meta import LeanVM.Guest.KernelCopy

/-!
# The guest's heap hint check

`hintsX`: the four loop helpers whose heap hints write through a pointer their caller computes,
`main`'s three claim tables' duplicate slots and its children's carried claims, into `main`'s buffers.
`chkH j fn`: unless `fn` is one of them, it has no heap hint (`quickR`) or its heap hints rest on
its path (`hintsOkL`); it does not call `main`, and unless it is `main`, none of them but itself
(`calleeOk`); no `log2Ceil` of it reads heap bits (`calleesR`, `quickR`). The parts decide it on its copy (`kernel_copy`), `chkH.kc`, equal to it (`chkH.kc_eq`), which reads the kernel forms of
`HintsCheck.lean` and `calleeOkK`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- The loop helpers writing into `main`'s buffers through a computed pointer. -/
def hintsX : List FnId :=
  [fn_idx% «main_loop0», fn_idx% «main_loop1», fn_idx% «main_loop2», fn_idx% «main_loop7»]

/-- What `chkH` asks of a callee of `fn`. -/
def calleeOk (fn : Fn) (g : FnId) : Bool :=
  g != fn_idx% «main» && (fn.id == fn_idx% «main» || g == fn.id || !hintsX.contains g)

/-- `calleeOk` on `Nat.beq` (`calleeOkK_eq`). -/
def calleeOkK (fn : Fn) (g : FnId) : Bool :=
  !Nat.beq g fn_idx% «main» && (Nat.beq fn.id fn_idx% «main» || Nat.beq g fn.id || !hintsX.contains g)

theorem calleeOkK_eq : @calleeOkK = @calleeOk := rfl

/-- **The check of function `j`.** -/
noncomputable def chkH (_ : ℕ) (fn : Fn) : Bool :=
  if hintsX.contains fn.id then calleesR (calleeOk fn) fn.body
  else quickR (calleeOk fn) fn.body || (hintsOkL [] fn.body && calleesR (calleeOk fn) fn.body)

kernel_copy chkH within LeanVM.Guest.Memory LeanVM.Core.Memory
  unfold Option.getD List.isEmpty HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul instMulNat
  replace vEqK_eq keepAfterK_eq runAtomsK_eq loadsSeqK_eq calleeOkK_eq

end
end LeanVM.Guest.Memory
