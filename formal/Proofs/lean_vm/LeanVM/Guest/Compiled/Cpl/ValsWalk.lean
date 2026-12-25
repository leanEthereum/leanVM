/-
  LeanVM.Guest.Compiled.Cpl.ValsWalk

  The core's values are numbered below a bound, by one walk of the core.
-/

module

public import LeanVM.Guest.Compiled.Cpl.At

/-!
# The bound on a core function's values

`valsBelow f n` in the form the kernel evaluates: `valsL` walks the statements with their recursor, and builds no
list of the values. `valsBelow_of_vals` gives `valsBelow`; `valsL_cut` cuts the walk between two statements, for a large
body.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core

@[expose] public section

/-- The test of `valsBelow`. -/
abbrev valT (n : ℕ) (v : V) : Bool := v.path.isEmpty && v.tag == 0 && Nat.blt v.idx n

/-- `v` is `⟨[], 0, k⟩` for some `k` below `n`. -/
noncomputable def valB (n : ℕ) (v : V) : Bool :=
  V.casesOn (motive := fun _ => Bool) v fun path tag k =>
    List.casesOn (motive := fun _ => Bool) path
      (Nat.casesOn (motive := fun _ => Bool) tag (Nat.blt k n) fun _ => false) fun _ _ => false

/-- `valB` of a list. -/
noncomputable def valsAll (n : ℕ) (vs : List V) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun v _ r => valB n v && r) vs

theorem valB_ok {n : ℕ} : ∀ {v : V}, valB n v = true → valT n v = true
  | ⟨[], 0, _⟩, h => h

theorem valsAll_ok {n : ℕ} : ∀ {vs : List V}, valsAll n vs = true →
    vs.all (valT n) = true
  | [], _ => rfl
  | v :: vs, h => by
      have h' : (valB n v && valsAll n vs) = true := h
      rw [Bool.and_eq_true] at h'
      rw [List.all_cons, valB_ok h'.1, valsAll_ok h'.2]; rfl

/-- The values of a statement are below `n`. -/
noncomputable def valsS (n : ℕ) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun a => valsAll n a.vals) (fun c _ _ rz rn => valB n c && (rz && rn)) (fun x _ ra => valB n x && ra)
    (fun _ a r => valsAll n a && valsAll n r) (fun c _ a => valB n c && valsAll n a)
    (fun x _ a r => valB n x && (valsAll n a && valsAll n r)) (fun vs => valsAll n vs)
    true (fun _ _ r rs => r && rs) true (fun _ _ rb rbs => rb && rbs) s

/-- `valsL` of a block. -/
noncomputable def valsL (n : ℕ) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun a => valsAll n a.vals) (fun c _ _ rz rn => valB n c && (rz && rn)) (fun x _ ra => valB n x && ra)
    (fun _ a r => valsAll n a && valsAll n r) (fun c _ a => valB n c && valsAll n a)
    (fun x _ a r => valB n x && (valsAll n a && valsAll n r)) (fun vs => valsAll n vs)
    true (fun _ _ r rs => r && rs) true (fun _ _ rb rbs => rb && rbs) ss

/-- `valsA` of arms. -/
noncomputable def valsA (n : ℕ) (bs : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun a => valsAll n a.vals) (fun c _ _ rz rn => valB n c && (rz && rn)) (fun x _ ra => valB n x && ra)
    (fun _ a r => valsAll n a && valsAll n r) (fun c _ a => valB n c && valsAll n a)
    (fun x _ a r => valB n x && (valsAll n a && valsAll n r)) (fun vs => valsAll n vs)
    true (fun _ _ r rs => r && rs) true (fun _ _ rb rbs => rb && rbs) bs

mutual
theorem valsS_ok {n : ℕ} : ∀ s : Stmt, valsS n s = true → (s.vals.all (valT n)) = true
  | .atom a, h => valsAll_ok (vs := a.vals) h
  | .ite c z nn, h => by
      have h' : (valB n c && (valsL n z && valsL n nn)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.vals, List.cons_append, List.all_cons, List.all_append, valB_ok h'.1, valsL_ok z h'.2.1,
        valsL_ok nn h'.2.2]; rfl
  | .match_ x arms, h => by
      have h' : (valB n x && valsA n arms) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.vals, List.all_cons, valB_ok h'.1, valsA_ok arms h'.2]; rfl
  | .call _ a r, h => by
      have h' : (valsAll n a && valsAll n r) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.vals, List.all_append, valsAll_ok h'.1, valsAll_ok h'.2]; rfl
  | .callIf c _ a, h => by
      have h' : (valB n c && valsAll n a) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.vals, List.all_cons, valB_ok h'.1, valsAll_ok h'.2]; rfl
  | .dispatch x _ a r, h => by
      have h' : (valB n x && (valsAll n a && valsAll n r)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.vals, List.cons_append, List.all_cons, List.all_append, valB_ok h'.1, valsAll_ok h'.2.1,
        valsAll_ok h'.2.2]; rfl
  | .ret vs, h => valsAll_ok (vs := vs) h

theorem valsL_ok {n : ℕ} : ∀ ss : List Stmt, valsL n ss = true → ((Stmt.valsList ss).all (valT n)) = true
  | [], _ => by rw [Stmt.valsList]; rfl
  | s :: ss, h => by
      have h' : (valsS n s && valsL n ss) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.valsList, List.all_append, valsS_ok s h'.1, valsL_ok ss h'.2]; rfl

theorem valsA_ok {n : ℕ} : ∀ bs : List (List Stmt), valsA n bs = true → ((Stmt.valsArms bs).all (valT n)) = true
  | [], _ => by rw [Stmt.valsArms]; rfl
  | b :: bs, h => by
      have h' : (valsL n b && valsA n bs) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [Stmt.valsArms, List.all_append, valsL_ok b h'.1, valsA_ok bs h'.2]; rfl
end

/-- **The values are below `n`**, by one walk. -/
theorem valsBelow_of_vals {f : Fn} {n : ℕ} (h : (valsAll n f.params && valsL n f.body) = true) :
    valsBelow f n = true := by
  rw [Bool.and_eq_true] at h
  show (f.params ++ Stmt.valsList f.body).all (valT n) = true
  rw [List.all_append, valsAll_ok h.1, valsL_ok f.body h.2]; rfl

theorem valsL_append (n : ℕ) (b : List Stmt) : ∀ a : List Stmt, valsL n (a ++ b) = (valsL n a && valsL n b)
  | [] => rfl
  | s :: a => by
      show (valsS n s && valsL n (a ++ b)) = ((valsS n s && valsL n a) && valsL n b)
      rw [valsL_append n b a, Bool.and_assoc]

/-- The walk of a block from its statement `a`, the next `m` checked apart. -/
theorem valsL_cut {n a : ℕ} {ss : List Stmt} (m : ℕ) (h : valsL n ((ss.drop a).take m) = true)
    (h' : valsL n (ss.drop (a + m)) = true) : valsL n (ss.drop a) = true := by
  rw [← List.take_append_drop m (ss.drop a), valsL_append, h, List.drop_drop, h']; rfl

/-- `valsBelow_of_vals`, the walk in parts. -/
theorem valsBelow_of_cuts {f : Fn} {n : ℕ} (h : valsAll n f.params = true) (h' : valsL n (f.body.drop 0) = true) :
    valsBelow f n = true :=
  valsBelow_of_vals (by rw [h, show f.body = f.body.drop 0 from rfl, h']; rfl)

end
end LeanVM.Guest.Compiled.Cpl
