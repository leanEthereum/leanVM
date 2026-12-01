/-
  LeanVM.Guest.ExecHeapCheck.Check

  The check of a function of the guest's core IR that the executor's hypotheses read: every heap hint
  writes at least one word, within `2^20` words of its pointer, no more words than its destination
  holds, through a pointer its function's spine pins or as a witness entry; and no atom is a `log2Ceil`
  over heap bits. Decided by the kernel on ranges of the core IR (`ExecHeapCheck/Part*`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.Spine
public import LeanVM.Guest.Memory.Family
public import LeanVM.Compiler.Complete.ExecExt
public import LeanVM.Compiler.Moded
public import LeanVM.Guest.CoreRef

/-!
# The guest's heap hint runs

`heapRunB sp a`: an atom with a heap destination `(p, off, len)` has `0 < len`, `off + len ≤ 2^20`,
the words it writes (`heapRunLe`) at most `len`, and its pointer pinned by the spine `sp`
(`Res.ptrOk`) or is a witness entry. `chkX j fn`: every atom of `fn`, at any depth, passes
`heapRunB` at `fn`'s spine and is no `log2Ceil` over heap bits, walked by the recursor
(`Res.blockAll`); `Res.blockAll_atoms` reads it at the atoms `Compiler.atomsOfL` lists.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete LeanVM.Core.Memory

@[expose] public section

/-- A witness hint. -/
def isWitnessA : Atom → Bool
  | .hint (.witness ..) => true
  | _ => false

/-- The words a hint writes on the heap are at most `len`. -/
def heapRunLe : Atom → ℕ → Bool
  | .hint h, len =>
    match LeanVM.Core.Memory.Hint.heapDest h with
    | some (_, _, n) => Nat.ble n len
    | none => true
  | _, _ => true

/-- **A heap hint's run**: at least one word, within `2^20` words of its pointer, no more words
than its destination holds, its pointer pinned by the spine `sp` or the hint a witness entry. -/
noncomputable def heapRunB (sp : List Atom) (a : Atom) : Bool :=
  match atomHeapDest? a with
  | some (p, off, len) =>
    Nat.blt 0 len && Nat.ble (off + len) (2 ^ 20) && heapRunLe a len && (Res.ptrOk sp p || isWitnessA a)
  | none => true

/-- **The check of function `j`**: every atom is no `log2Ceil` over heap bits and passes `heapRunB` at the
function's spine. -/
noncomputable def chkX (_ : ℕ) (fn : Fn) : Bool :=
  Res.blockAll (fun a ↦ !heapLog2 a && heapRunB (Res.spine fn.body) a) fn.body

end
end LeanVM.Guest

namespace LeanVM.Guest.Res

open LeanVM.Core

@[expose] public section

mutual
/-- **Every atom of a block passes `p`** when `blockAll p` accepts it. -/
theorem blockAll_atoms (p : Atom → Bool) : ∀ (ss : List Stmt), Res.blockAll p ss = true →
    ∀ a ∈ Compiler.atomsOfL ss, p a = true
  | [], _, a, ha => by simp [Compiler.atomsOfL] at ha
  | .atom b :: ss, h, a, ha => by
    have h' : (p b && Res.blockAll p ss) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · exact h'.1
    · exact blockAll_atoms p ss h'.2 a ha
  | .ite _ z n :: ss, h, a, ha => by
    have h' : ((Res.blockAll p z && Res.blockAll p n) && Res.blockAll p ss) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact blockAll_atoms p z h'.1.1 a ha
    · exact blockAll_atoms p n h'.1.2 a ha
    · exact blockAll_atoms p ss h'.2 a ha
  | .match_ _ arms :: ss, h, a, ha => by
    have h' : (Res.armsAll p arms && Res.blockAll p ss) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.mem_append] at ha
    rcases ha with ha | ha
    · exact armsAll_atoms p arms h'.1 a ha
    · exact blockAll_atoms p ss h'.2 a ha
  | .call .. :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha
  | .callIf .. :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha
  | .dispatch .. :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha
  | .ret _ :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha

/-- **Every atom of arms passes `p`** when `armsAll p` accepts them. -/
theorem armsAll_atoms (p : Atom → Bool) : ∀ (arms : List (List Stmt)), Res.armsAll p arms = true →
    ∀ a ∈ Compiler.atomsOfA arms, p a = true
  | [], _, a, ha => by simp [Compiler.atomsOfA] at ha
  | b :: as, h, a, ha => by
    have h' : (Res.blockAll p b && Res.armsAll p as) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfA, List.mem_append] at ha
    rcases ha with ha | ha
    · exact blockAll_atoms p b h'.1 a ha
    · exact armsAll_atoms p as h'.2 a ha
end

end
end LeanVM.Guest.Res
