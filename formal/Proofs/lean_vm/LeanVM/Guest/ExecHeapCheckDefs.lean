/-
  LeanVM.Guest.ExecHeapCheckDefs

  The kernel forms of the checks over every atom of the guest's core IR (`ExecHeapCheck`,
  `ExecExtCheck`): the atoms walked by the recursor, a function's pinned pointers read from maps
  built once, the functions taken by ranges.
-/

module

public import LeanVM.Guest.Bridge.PairDefs
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Compiler.Moded
public import LeanVM.Core.Memory.Atoms
meta import LeanVM.Guest.CoreRef

/-!
# The checks over every atom, for the kernel

`blockAtoms` builds a body's atoms with `++` through structural recursion, which the kernel evaluates
in time and memory growing with the atom's offset. `Bridge.blockAll` walks the atoms by the recursor
(`blockAll_atoms`).

`heapRunB sp a`: an atom with a heap destination `(p, off, len)` has `0 < len`, `off + len ≤ 2^20`,
the words it writes (`heapRunLe`) at most `len`, and its pointer pinned by the spine `sp`
(`Bridge.ptrOk` with no branches) or is a witness entry. `heapRunsFn`: its kernel form for a
function, the spine's pointers in two maps built once (`pinSet`) instead of `ptrOk`'s scans of the
spine at each atom (`heapRunsFn_sound`).

`range_checks`: a check of every function by ranges, one theorem each: the functions before `main_loop3` (the
largest), it alone, then a hundred at a time, so that each kernel check stays small wherever a guest edit moves the
functions. A guest that outgrows the hundreds fails at `past_end`.
-/

namespace LeanVM.Guest

open LeanVM.Core.Memory (armsAtoms blockAtoms stmtAtoms)
open LeanVM.Core LeanVM.Compiler LeanVM.Guest.Memory

@[expose] public section

/-! ## The atoms by the recursor -/

mutual
private theorem blockAll1_atoms (p : Atom → Bool) : ∀ s : Stmt, Bridge.blockAll p [s] = (stmtAtoms s).all p
  | .atom a => by
    show (p a && true) = [a].all p
    simp
  | .ite _ z n => by
    show ((Bridge.blockAll p z && Bridge.blockAll p n) && true) = (blockAtoms z ++ blockAtoms n).all p
    rw [List.all_append, blockAll_atoms p z, blockAll_atoms p n, Bool.and_true]
  | .match_ _ arms => by
    show (Bridge.armsAll p arms && true) = (armsAtoms arms).all p
    rw [armsAll_atoms p arms, Bool.and_true]
  | .call .. | .callIf .. | .dispatch .. | .ret _ => rfl

/-- **The recursor's walk is the atoms' check.** -/
theorem blockAll_atoms (p : Atom → Bool) : ∀ ss : List Stmt, Bridge.blockAll p ss = (blockAtoms ss).all p
  | [] => rfl
  | s :: ss => by
    rw [Bridge.blockAll_cons, blockAll1_atoms p s, blockAll_atoms p ss]
    show _ = (stmtAtoms s ++ blockAtoms ss).all p
    rw [List.all_append]

theorem armsAll_atoms (p : Atom → Bool) : ∀ as : List (List Stmt), Bridge.armsAll p as = (armsAtoms as).all p
  | [] => rfl
  | b :: as => by
    show (Bridge.blockAll p b && Bridge.armsAll p as) = (blockAtoms b ++ armsAtoms as).all p
    rw [List.all_append, blockAll_atoms p b, armsAll_atoms p as]
end

/-! ## By ranges -/

/-- A list's check by its first `n` elements, then the rest. -/
theorem all_take_drop {α : Type} {P : α → Bool} {l : List α} (n : ℕ)
    (h₁ : (l.take n).all P = true) (h₂ : (l.drop n).all P = true) : l.all P = true := by
  rw [← List.take_append_drop n l, List.all_append, h₁, h₂]
  rfl

/-- The position of `main_loop3`, the largest function, in `coreProgram`. -/
def bigAt : ℕ := idx% «main_loop3»

/-- The functions from the `100 k`-th past `main_loop3` on. -/
noncomputable def past (k : ℕ) : List Fn := coreProgram.drop (bigAt + 1 + 100 * k)

/-- A check of the functions past `main_loop3` from the `100 k`-th on: a hundred, then the rest. -/
theorem all_past {P : Fn → Bool} (k : ℕ) (h₁ : ((past k).take 100).all P = true)
    (h₂ : (past (k + 1)).all P = true) : (past k).all P = true := by
  refine all_take_drop 100 h₁ ?_
  rw [past, List.drop_drop, show bigAt + 1 + 100 * k + 100 = bigAt + 1 + 100 * (k + 1) by omega]
  exact h₂

/-- Fifteen hundreds past `main_loop3` reach the end of `coreProgram`. -/
theorem past_end {P : Fn → Bool} : (past 15).all P = true := by
  rw [List.isEmpty_iff.mp (show (past 15).isEmpty = true by decide +kernel), List.all_nil]

/-- **A check of every function by ranges**: those before `main_loop3`, it alone, those past it. -/
theorem all_core {P : Fn → Bool} (h₀ : (coreProgram.take bigAt).all P = true)
    (h₁ : ((coreProgram.drop bigAt).take 1).all P = true) (h₂ : (past 0).all P = true) :
    coreProgram.all P = true :=
  all_take_drop bigAt h₀ (all_take_drop 1 h₁ (by rw [List.drop_drop]; exact h₂))

/-- `range_checks x : P` proves `x : coreProgram.all P = true` by ranges (`all_core`), each range's kernel check a
theorem of its own: `x_head`, `x_big`, and `x_0` to `x_14` for the hundreds past `main_loop3`. -/
macro "range_checks " x:ident " : " P:term : command => do
  let thm (s : String) := Lean.mkIdent (x.getId.appendAfter s)
  let mut cmds := #[
    ← `(theorem $(thm "_head") : (coreProgram.take bigAt).all $P = true := by decide +kernel),
    ← `(theorem $(thm "_big") : ((coreProgram.drop bigAt).take 1).all $P = true := by decide +kernel)]
  let mut rest ← `(past_end)
  for k in (List.range 15).reverse do
    let w := thm s!"_{k}"
    cmds := cmds.push (← `(theorem $w : ((past $(Lean.quote k)).take 100).all $P = true := by decide +kernel))
    rest ← `(all_past $(Lean.quote k) $w $rest)
  cmds := cmds.push (← `(theorem $x : coreProgram.all $P = true := all_core $(thm "_head") $(thm "_big") $rest))
  return ⟨Lean.mkNullNode cmds⟩

/-! ## The heap runs -/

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
    Nat.blt 0 len && Nat.ble (off + len) (2 ^ 20) && heapRunLe a len && (Bridge.ptrOk sp [] p || isWitnessA a)
  | none => true

/-- The pointer an atom pins in `K`: its allocation's, or a load's. -/
def pinK (a : Atom) : Option V :=
  match Bridge.allocOf a with
  | some p => some p
  | none => Bridge.loadPtr a

/-- The pointer an atom pins a word of: a load's at offset `0`, or a heap hint's writing from offset `0`. -/
def pin0 (a : Atom) : Option V :=
  match Bridge.loadPtr0 a with
  | some p => some p
  | none => Bridge.heapPtr0 a

/-- The pointers the atoms `sp` pin by `f`, in a map. -/
def pinSet (f : Atom → Option V) (sp : List Atom) : VMap Unit :=
  sp.foldl (fun m a ↦ match f a with
    | some p => m.insert p ()
    | none => m) {}

/-- `k m`, `m`'s trie evaluated first. -/
def kSeq {β : Type} (m : VMap Unit) (k : VMap Unit → β) : β := m.t.seq fun t ↦ k ⟨t⟩

theorem kSeq_eq {β : Type} (m : VMap Unit) (k : VMap Unit → β) : kSeq m k = k m := by
  rw [kSeq, Trie.seq_eq]

/-- `k` of the pointers the atoms `sp` pin by `f`, added to a map: by the recursor, the map evaluated at each pointer, so
that the kernel's recursion does not deepen with the atoms. -/
noncomputable def pinSeq {β : Type} (f : Atom → Option V) (k : VMap Unit → β) (sp : List Atom) : VMap Unit → β :=
  List.rec (motive := fun _ ↦ VMap Unit → β) k (fun a _ ih m ↦ match f a with
    | some p => kSeq (m.insert p ()) ih
    | none => ih m) sp

theorem pinSeq_eq {β : Type} (f : Atom → Option V) (k : VMap Unit → β) (sp : List Atom) :
    pinSeq f k sp {} = k (pinSet f sp) := by
  rw [pinSet]
  generalize ({} : VMap Unit) = m
  induction sp generalizing m with
  | nil => rfl
  | cons a sp ih =>
    rw [List.foldl_cons, ← ih]
    show (match f a with
      | some p => kSeq (m.insert p ()) (pinSeq f k sp)
      | none => pinSeq f k sp m) = _
    cases f a with
    | none => rfl
    | some p => exact kSeq_eq _ _

theorem pinSet_mem {f : Atom → Option V} {p : V} : ∀ (sp : List Atom) (m : VMap Unit),
    (sp.foldl (fun m a ↦ match f a with
      | some p => m.insert p ()
      | none => m) m).contains p = true → m.contains p = true ∨ ∃ a ∈ sp, f a = some p
  | [], _, h => .inl h
  | a :: sp, m, h => by
    rcases pinSet_mem sp _ h with h | ⟨b, hb, hfb⟩
    · cases hf : f a with
      | none => simp only [hf] at h; exact .inl h
      | some q =>
        simp only [hf, KMap.contains, KMap.get?_insert] at h
        by_cases e : p = q
        · exact .inr ⟨a, List.mem_cons_self .., e ▸ hf⟩
        · simp only [e, ite_false] at h
          exact .inl h
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hfb⟩

theorem pinSet_contains {f : Atom → Option V} {sp : List Atom} {p : V} (h : (pinSet f sp).contains p = true) :
    ∃ a ∈ sp, f a = some p := by
  rcases pinSet_mem sp {} h with h | h
  · simp [KMap.contains] at h
  · exact h

/-- **The spine pins the pointers of both maps.** -/
theorem ptrOk_of_pins {sp : List Atom} {p : V} (hk : (pinSet pinK sp).contains p = true)
    (h0 : (pinSet pin0 sp).contains p = true) : Bridge.ptrOk sp [] p = true := by
  obtain ⟨a, ha, hfa⟩ := pinSet_contains hk
  obtain ⟨b, hb, hfb⟩ := pinSet_contains h0
  simp only [Bridge.ptrOk, Bridge.pins, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · cases hA : Bridge.allocOf a with
    | some q =>
      simp only [pinK, hA, Option.some.injEq] at hfa
      exact .inl ⟨a, ha, hfa ▸ hA⟩
    | none =>
      simp only [pinK, hA] at hfa
      exact .inr ⟨a, ha, hfa⟩
  · cases hL : Bridge.loadPtr0 b with
    | some q =>
      simp only [pin0, hL, Option.some.injEq] at hfb
      exact .inl ⟨b, hb, hfb ▸ hL⟩
    | none =>
      simp only [pin0, hL] at hfb
      exact .inr ⟨b, hb, hfb⟩

/-- `heapRunB` with the spine's pinned pointers in the maps `pk` (`pinK`) and `p0` (`pin0`). -/
def heapRunS (pk p0 : VMap Unit) (a : Atom) : Bool :=
  match atomHeapDest? a with
  | some (p, off, len) =>
    Nat.blt 0 len && Nat.ble (off + len) (2 ^ 20) && heapRunLe a len &&
      (pk.contains p && p0.contains p || isWitnessA a)
  | none => true

theorem heapRunB_of_S {sp : List Atom} {a : Atom}
    (h : heapRunS (pinSet pinK sp) (pinSet pin0 sp) a = true) : heapRunB sp a = true := by
  unfold heapRunS at h
  unfold heapRunB
  cases hd : atomHeapDest? a with
  | none => rfl
  | some x =>
    obtain ⟨p, off, len⟩ := x
    simp only [hd, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, h.2.imp_left fun hp ↦ ptrOk_of_pins hp.1 hp.2⟩

/-- **A function's heap runs, for the kernel**: its spine's pinned pointers in two maps built once, its atoms walked by
the recursor. -/
noncomputable def heapRunsFn (fn : Fn) : Bool :=
  pinSeq pinK (fun pk ↦ pinSeq pin0 (fun p0 ↦ Bridge.blockAll (heapRunS pk p0) fn.body) (Bridge.spine fn.body) {})
    (Bridge.spine fn.body) {}

theorem heapRunsFn_sound {fn : Fn} (h : heapRunsFn fn = true) :
    (blockAtoms fn.body).all (heapRunB (Bridge.spine fn.body)) = true := by
  rw [heapRunsFn, pinSeq_eq, pinSeq_eq, blockAll_atoms] at h
  exact List.all_eq_true.mpr fun a ha ↦ heapRunB_of_S (List.all_eq_true.mp h a ha)

end
end LeanVM.Guest
