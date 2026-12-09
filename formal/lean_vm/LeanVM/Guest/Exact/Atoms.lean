/-
  LeanVM.Guest.Exact.Atoms

  Every atom of a block passing a test (`Stmt.atomsAll`), split over appended blocks, and a block with no computed
  hint passing the pinned-hint check (`blockNextOk_of_atomsAll`).
-/

module

public import LeanVM.Guest.Exact.Defs
public import LeanVM.Guest.Memory.SizeTotal
public import LeanVM.Guest.B2C.KernelList

/-!
# Every atom

`Stmt.atomsAll p ss`: every atom of `ss`, in nested blocks too, satisfies `p`. It distributes over `++`
(`atomsAll_append`), as `Stmt.blockCallees` does (`blockCallees_append`), so a large body is checked by pieces, each in
a kernel evaluation of its own. A block none of whose atoms satisfies `p` passes `Stmt.blockNextOk p q`
(`blockNextOk_of_atomsAll`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

/-- A computed hint: a hint the executor computes from what it reads. -/
def isComputed : Atom → Bool
  | .hint (.witness ..) => false
  | .hint (.alloc ..) => false
  | .hint (.allocDyn ..) => false
  | .hint (.keccakFree ..) => false
  | .hint _ => true
  | _ => false

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.Core

@[expose] public section

-- Structural recursion, one function per type of the nest, as `Stmt.blockNextOk`'s.
mutual
/-- Every atom of the statement satisfies `p`, in the blocks nested in it too. -/
def Stmt.atomOk (p : Atom → Bool) : Stmt → Bool
  | .atom a => p a
  | .ite _ z n => Stmt.atomsAll p z && Stmt.atomsAll p n
  | .match_ _ arms => Stmt.armsAtomsAll p arms
  | .call .. => true
  | .callIf .. => true
  | .dispatch .. => true
  | .ret _ => true

/-- **Every atom of the block satisfies `p`**, in the blocks nested in it too. -/
def Stmt.atomsAll (p : Atom → Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => Stmt.atomOk p s && Stmt.atomsAll p rest

/-- `Stmt.atomsAll` of every arm. -/
def Stmt.armsAtomsAll (p : Atom → Bool) : List (List Stmt) → Bool
  | [] => true
  | a :: as => Stmt.atomsAll p a && Stmt.armsAtomsAll p as
end

variable {p : Atom → Bool} {q : Atom → Atom → Bool}

theorem Stmt.atomsAll_append : ∀ (l l' : List Stmt),
    Stmt.atomsAll p (l ++ l') = (Stmt.atomsAll p l && Stmt.atomsAll p l')
  | [], _ => by simp [Stmt.atomsAll]
  | _ :: l, l' => by simp only [List.cons_append, Stmt.atomsAll, Stmt.atomsAll_append l l', Bool.and_assoc]

mutual
/-- **A block none of whose atoms satisfies `p` passes `Stmt.blockNextOk p q`.** -/
theorem blockNextOk_of_atomsAll : ∀ (ss : List Stmt), Stmt.atomsAll (fun a => !p a) ss = true →
    Stmt.blockNextOk p q ss = true
  | [], _ => by rw [Stmt.blockNextOk]
  | .atom a :: rest, h => by
      rw [Stmt.atomsAll, Stmt.atomOk, Bool.and_eq_true] at h
      have hp : p a = false := by simpa using h.1
      have hh : Stmt.headOk p q a rest = true := by
        unfold Stmt.headOk; split <;> simp [hp]
      rw [Stmt.blockNextOk, Stmt.nextOk, hh, blockNextOk_of_atomsAll rest h.2]; rfl
  | .ite _ z n :: rest, h => by
      simp only [Stmt.atomsAll, Stmt.atomOk, Bool.and_eq_true] at h
      rw [Stmt.blockNextOk, Stmt.nextOk, blockNextOk_of_atomsAll z h.1.1, blockNextOk_of_atomsAll n h.1.2,
        blockNextOk_of_atomsAll rest h.2]; rfl
  | .match_ _ arms :: rest, h => by
      simp only [Stmt.atomsAll, Stmt.atomOk, Bool.and_eq_true] at h
      rw [Stmt.blockNextOk, Stmt.nextOk, armsNextOk_of_atomsAll arms h.1, blockNextOk_of_atomsAll rest h.2]; rfl
  | .call .. :: rest, h | .callIf .. :: rest, h | .dispatch .. :: rest, h | .ret _ :: rest, h => by
      rw [Stmt.atomsAll, Stmt.atomOk, Bool.true_and] at h
      rw [Stmt.blockNextOk, Stmt.nextOk, Bool.true_and]; exact blockNextOk_of_atomsAll rest h

/-- `blockNextOk_of_atomsAll` for arms. -/
theorem armsNextOk_of_atomsAll : ∀ (as : List (List Stmt)), Stmt.armsAtomsAll (fun a => !p a) as = true →
    Stmt.armsNextOk p q as = true
  | [], _ => by rw [Stmt.armsNextOk]
  | a :: as, h => by
      rw [Stmt.armsAtomsAll, Bool.and_eq_true] at h
      rw [Stmt.armsNextOk, blockNextOk_of_atomsAll a h.1, armsNextOk_of_atomsAll as h.2]; rfl
end

end
end LeanVM.Guest.Core

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

theorem Stmt.blockCallees_append : ∀ (l l' : List Stmt),
    Stmt.blockCallees (l ++ l') = Stmt.blockCallees l ++ Stmt.blockCallees l'
  | [], _ => by simp [Stmt.blockCallees]
  | s :: l, l' => by
      rw [List.cons_append, Stmt.blockCallees, Stmt.blockCallees, Stmt.blockCallees_append l l', List.append_assoc]


/-! ## Both, in one walk

`Stmt.atomsCalleesR p q ss`: every atom of `ss` satisfies `p` and every callee is `f`, by `Stmt`'s
recursor and `Nat.beq`, for one kernel walk of a long body (`Stmt.atomsCalleesR_spec`). -/

/-- `Stmt.atomsCalleesR` of a statement. -/
noncomputable def Stmt.atomCalleeR (p : Atom → Bool) (q : FnId → Bool) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun g _ _ ↦ q g)
    (fun _ g _ ↦ q g) (fun _ gs _ _ ↦ ListK.allK gs q) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has) s

/-- Every atom of the block satisfies `p` and every callee `q`, by the recursor. -/
noncomputable def Stmt.atomsCalleesR (p : Atom → Bool) (q : FnId → Bool) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun g _ _ ↦ q g)
    (fun _ g _ ↦ q g) (fun _ gs _ _ ↦ ListK.allK gs q) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has) ss

/-- `Stmt.atomsCalleesR` of every arm. -/
noncomputable def Stmt.armsCalleesR (p : Atom → Bool) (q : FnId → Bool) (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun g _ _ ↦ q g)
    (fun _ g _ ↦ q g) (fun _ gs _ _ ↦ ListK.allK gs q) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has) as

/-- **The walk's meaning**: every atom satisfies `p`, and every callee `q`. -/
theorem Stmt.atomsCalleesR_spec {p : Atom → Bool} {q : FnId → Bool} (ss : List Stmt)
    (h : Stmt.atomsCalleesR p q ss = true) :
    Stmt.atomsAll p ss = true ∧ (Stmt.blockCallees ss).all q = true :=
  Stmt.rec_1 (motive_1 := fun s ↦ Stmt.atomCalleeR p q s = true →
      Stmt.atomOk p s = true ∧ (Stmt.callees s).all q = true)
    (motive_2 := fun ss ↦ Stmt.atomsCalleesR p q ss = true →
      Stmt.atomsAll p ss = true ∧ (Stmt.blockCallees ss).all q = true)
    (motive_3 := fun as ↦ Stmt.armsCalleesR p q as = true →
      Stmt.armsAtomsAll p as = true ∧ (Stmt.armsCallees as).all q = true)
    (fun _ h ↦ ⟨h, rfl⟩)
    (fun _ z n hz hn h ↦ by
      have h' : (Stmt.atomsCalleesR p q z && Stmt.atomsCalleesR p q n) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨hz1, hz2⟩ := hz h'.1
      obtain ⟨hn1, hn2⟩ := hn h'.2
      simp only [Stmt.atomOk, Stmt.callees, List.all_append, hz1, hz2, hn1, hn2, Bool.and_self, and_self])
    (fun _ arms ha h ↦ by
      obtain ⟨h1, h2⟩ := ha h
      exact ⟨by rw [Stmt.atomOk]; exact h1, by rw [Stmt.callees]; exact h2⟩)
    (fun g _ _ h ↦ ⟨rfl, by have h' : q g = true := h; simpa [Stmt.callees] using h'⟩)
    (fun _ g _ h ↦ ⟨rfl, by have h' : q g = true := h; simpa [Stmt.callees] using h'⟩)
    (fun _ gs _ _ h ↦ ⟨rfl, by rw [Stmt.callees, ← ListK.allK_eq]; exact h⟩)
    (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl⟩)
    (fun s ss hs hss h ↦ by
      have h' : (Stmt.atomCalleeR p q s && Stmt.atomsCalleesR p q ss) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨hs1, hs2⟩ := hs h'.1
      obtain ⟨hss1, hss2⟩ := hss h'.2
      simp only [Stmt.atomsAll, Stmt.blockCallees, List.all_append, hs1, hs2, hss1, hss2, Bool.and_self,
        and_self])
    (fun _ ↦ ⟨rfl, rfl⟩)
    (fun a as ha has h ↦ by
      have h' : (Stmt.atomsCalleesR p q a && Stmt.armsCalleesR p q as) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨ha1, ha2⟩ := ha h'.1
      obtain ⟨has1, has2⟩ := has h'.2
      simp only [Stmt.armsAtomsAll, Stmt.armsCallees, List.all_append, ha1, ha2, has1, has2, Bool.and_self,
        and_self])
    ss h

end
end LeanVM.Guest.Memory
