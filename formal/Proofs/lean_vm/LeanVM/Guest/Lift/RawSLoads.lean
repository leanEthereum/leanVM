/-
  LeanVM.Guest.Lift.RawSLoads

  `main_loop4`'s loads, by the kernel over the core data: the cover word, the claim's
  `CLAIM_CELLS` words and four words of the window table.
-/

module

public import LeanVM.Guest.Data.Names
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop4»
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# `main_loop4`'s loads, on the data

`lokListT t ss`: every atom of `ss`, in every branch and arm, passes `t`; calls are allowed.
`walk_lok`: a walk of such statements has only atoms passing `t`. `rawSLoad`: a load of the cover
word (`s2#1`), of the claim's cells (`s3#3`, below `CLAIM_CELLS`), or of the window table at one of
the four pointers of the leanSPHINCS check's digest bytes; `rawS_lok`: `main_loop4`'s body
passes it.
A module of its own: it imports only the data.
-/

namespace LeanVM.Guest.Lift

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- Every atom of a statement passes `t`, on `Stmt`'s recursor. -/
noncomputable def lokT (t : Atom → Bool) : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    t (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- Every atom of a block passes `t`. -/
noncomputable def lokListT (t : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    t (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- Every atom of the arms passes `t`. -/
noncomputable def lokArmsT (t : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    t (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- An event whose atom, if any, passes `t`. -/
def EvLok (t : Atom → Bool) : Ev → Prop
  | .atom a => t a = true
  | _ => True

section Walk

variable {t : Atom → Bool} {σ : Val}

theorem pick_lok {x : V} {args rets : List V} :
    ∀ (gs : List FnId) (j : ℕ), (pick σ x args rets j gs).All (EvLok t)
  | [], _ => trivial
  | g :: gs, j => by
      unfold pick
      split_ifs
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        trivial
      · exact pick_lok gs (j + 1)

/-- **A walk of statements passing `lokListT t` has only atoms passing `t`.** -/
theorem walk_lok (t : Atom → Bool) (σ : Val) (ss : List Stmt) :
    lokListT t ss = true → (walk σ ss).All (EvLok t) :=
  Stmt.rec_1 (motive_1 := fun s ↦ lokT t s = true → (walk1 σ s).All (EvLok t))
    (motive_2 := fun ss ↦ lokListT t ss = true → (walk σ ss).All (EvLok t))
    (motive_3 := fun arms ↦ lokArmsT t arms = true → ∀ x j, (walkArms σ x j arms).All (EvLok t))
    (fun a h ↦ by
      rw [walk1]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      exact h)
    (fun c z n hz hn h ↦ by
      have h' : (lokListT t z && lokListT t n) = true := h
      rw [Bool.and_eq_true] at h'
      rw [walk1]
      refine Out.all_pre (fun e he => by rw [List.mem_singleton] at he; subst he; trivial) ?_
      split_ifs
      · exact hz h'.1
      · exact hn h'.2)
    (fun x arms ha h ↦ by rw [walk1]; exact ha h x 0)
    (fun _ _ _ _ ↦ by
      rw [walk1]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      trivial)
    (fun c f args _ ↦ by
      rw [walk1]
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · split_ifs <;> trivial)
    (fun x fs args rets _ ↦ by rw [walk1]; exact pick_lok fs 0)
    (fun _ _ ↦ by rw [walk1]; exact fun _ he => (List.not_mem_nil he).elim)
    (fun _ ↦ by rw [walk]; exact fun _ he => (List.not_mem_nil he).elim)
    (fun s ss hs hss h ↦ by
      have h' : (lokT t s && lokListT t ss) = true := h
      rw [Bool.and_eq_true] at h'
      rw [walk]
      exact Out.all_seq (hss h'.2) (hs h'.1))
    (fun _ _ _ ↦ by rw [walkArms]; trivial)
    (fun a as ha has h x j ↦ by
      have h' : (lokListT t a && lokArmsT t as) = true := h
      rw [Bool.and_eq_true] at h'
      rw [walkArms]
      split_ifs
      · exact ha h'.1
      · exact has h'.2 x (j + 1))
    ss

end Walk

/-- The window table's four pointers in `main_loop4`, `tabs · junk[j]` of the digest's four hinted bytes. -/
def rawSTabPtrs : List ℕ :=
  [val% «main_loop4» "s3.i4:verify_lean_sphincs.s90#0", val% «main_loop4» "s3.i4:verify_lean_sphincs.s90#5",
    val% «main_loop4» "s3.i4:verify_lean_sphincs.s90#11", val% «main_loop4» "s3.i4:verify_lean_sphincs.s90#18"]

/-- **`main_loop4`'s loads**: the cover word at `s2#1`, the claim's cells at `s3#3`, the window table at
its four pointers; the pointer's fields compared by `Nat.beq`. -/
def rawSLoad : Atom → Bool
  | .load _ ⟨path, tag, idx⟩ off =>
    path.isEmpty && Nat.beq tag 0 &&
      ((Nat.beq idx (val% «main_loop4» "s2#1") && Nat.beq off 0) ||
        (Nat.beq idx (val% «main_loop4» "s3#3") && Nat.blt off (guest_const% CLAIM_CELLS)) ||
        (rawSTabPtrs.any (Nat.beq idx) && Nat.beq off 0))
  | _ => true

/-- What `rawSLoad` admits. -/
theorem rawSLoad_load {d p : V} {off : ℕ} (h : rawSLoad (.load d p off) = true) :
    (p = .n (val% «main_loop4» "s2#1") ∧ off = 0) ∨
      (p = .n (val% «main_loop4» "s3#3") ∧ off < guest_const% CLAIM_CELLS) ∨
      (∃ k ∈ rawSTabPtrs, p = .n k ∧ off = 0) := by
  obtain ⟨path, tag, idx⟩ := p
  have hb (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.mpr (by simp)
  have hl (a b : ℕ) : Nat.blt a b = decide (a < b) := Bool.eq_iff_iff.mpr (by simp)
  simp only [rawSLoad, hb, hl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.any_eq_true] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, h⟩) | ⟨⟨k, hk, rfl⟩, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inr ⟨_, hk, rfl, rfl⟩)

/-- **`main_loop4`'s body loads only `rawSLoad`'s words**, by the kernel. -/
theorem rawS_lok : lokListT rawSLoad (fn% «main_loop4»).body = true := by
  decide +kernel

end
end LeanVM.Guest.Lift
