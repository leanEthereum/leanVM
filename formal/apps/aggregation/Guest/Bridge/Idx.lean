/-
  Guest.Bridge.Idx

  The program's lists read by index from tries: each compiled function's code, core IR, certificate, plumbing
  and frame size in a few steps, not a walk from the list's start.
-/

module

public import Guest.Bridge.ListTrie
public import Guest.Bridge.IdxData
public import Guest.BytecodeLevel.Defs
public meta import Guest.KernelLit
import all Guest.Data.Functions

/-!
# The program's lists by index

`fnOf j`, `coreOf j`, `certOf j`, `BytecodeLevel.plumbOf j` and `BytecodeLevel.fsN j` each read entry `j` of a
list of the program's functions, which the kernel walks from its start, about 30 µs a step. The generated tries
of `IdxData` hold the same lists by index (`buildT`), which the kernel checks once (`idxFns_eq`, …), and
`idxSizes` the frame sizes, so the kernel reads an entry in eleven steps. `fnOf_of_idx` and its siblings
state each from its trie: a link `kernel_rfl codeN : fnOf N = f using Bridge.fnOf_of_idx` is checked by
reading the trie (`Guest/Checked/Link*`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF)

kernel_rfl idxFns_eq : buildT 11 Data.functions = idxFns

kernel_rfl idxCores_eq : buildT 11 (default :: coreProgram) = idxCores

kernel_rfl idxCerts_eq : buildT 11 Data.certs = idxCerts

kernel_rfl idxPlumbs_eq : buildT 11 Data.plumbs = idxPlumbs

@[expose] public section

/-- The frame sizes as a trie by compiled index. -/
kernel_lit idxSizes : Trie ℕ := buildT 11 Data.frameSizes

/-- `BytecodeLevel.fsN c`, read from `idxSizes`. -/
noncomputable def fsNAt (c : ℕ) : ℕ := bif Nat.beq c 1 then BytecodeLevel.mainFrame else max 2 ((getF idxSizes c).getD 0)

end

public section

theorem listElementOrDefault_eq {α : Type} : ∀ (l : List α) (n : ℕ) (d : α),
    listElementOrDefault l n d = l.getD n d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, d => listElementOrDefault_eq l n d

/-- Entry `n` of a list shorter than `2^11`, read from its trie. -/
theorem listElementOrDefault_of_trie {α : Type} {L : List α} {t : Trie α} (ht : buildT 11 L = t)
    (hL : L.length < 2 ^ 11) (n : ℕ) (d : α) : listElementOrDefault L n d = (getF t n).getD d := by
  rw [listElementOrDefault_eq, ← ht, getF_buildT_of_length hL, List.getD_eq_getElem?_getD]

/-- **`fsNAt` is `BytecodeLevel.fsN`.** -/
theorem fsNAt_eq (c : ℕ) : fsNAt c = BytecodeLevel.fsN c := by
  have h := getF_buildT_of_length (d := 11) (L := Data.frameSizes) (by decide +kernel) c
  rw [fsNAt, BytecodeLevel.fsN, fsAt, ← idxSizes_eq, h, List.getD_eq_getElem?_getD]

/-- `fnOf j` from its entry in `idxFns`. -/
theorem fnOf_of_idx {j : ℕ} {f : CompiledFunction} (h : (getF idxFns j).getD default = f) : fnOf j = f :=
  (listElementOrDefault_of_trie idxFns_eq (by decide +kernel) j default).trans h

/-- `coreOf (j + 1)` from its entry in `idxCores` (whose root, `__jump_tables`', is no function's). -/
theorem coreOf_of_idx {j : ℕ} {cf : Core.Fn} (h : (getF idxCores (j + 1)).getD default = cf) :
    coreOf (j + 1) = cf := by
  rw [← h, ← listElementOrDefault_of_trie idxCores_eq (by decide +kernel), coreOf, Nat.add_sub_cancel]
  rfl

/-- `certOf j` from its entry in `idxCerts`. -/
theorem certOf_of_idx {j : ℕ} {C : Check.Cert} (h : (getF idxCerts j).getD default = C) :
    certOf j = C.withPows Data.powTree := by
  rw [← h, ← listElementOrDefault_of_trie idxCerts_eq (by decide +kernel)]
  rfl

/-- `BytecodeLevel.plumbOf j` from its entry in `idxPlumbs`. -/
theorem plumbOf_of_idx {j : ℕ} {p : BytecodeLevel.Plumb} (h : (getF idxPlumbs j).getD {} = p) : BytecodeLevel.plumbOf j = p :=
  (listElementOrDefault_of_trie idxPlumbs_eq (by decide +kernel) j {}).trans h

/-- `BytecodeLevel.fsN j` from `fsNAt j`. -/
theorem fsN_of_idx {j n : ℕ} (h : fsNAt j = n) : BytecodeLevel.fsN j = n :=
  (fsNAt_eq j).symm.trans h

end

end LeanVM.Guest.Bridge
