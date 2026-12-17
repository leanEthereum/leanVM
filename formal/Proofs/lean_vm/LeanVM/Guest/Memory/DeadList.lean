/-
  LeanVM.Guest.Memory.DeadList

  The guest's dead values, `main_loop2`'s and `main_loop3`'s unread second output cells of their range rows, and
  what a re-choice of temporaries does to them.
-/

module

public import LeanVM.Guest.Memory.Canon
public import LeanVM.Core.Memory.Retemp
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3
meta import LeanVM.Guest.KernelCopy

/-!
# The guest's dead values

`xDeadIdx` and `lDeadIdx` are the second cells (`spare[1]`) of the range rows' unused outputs. `deadOk_guest`
(`DeadGuest.lean`) checks that no statement of the guest names them but as such a `KECCAK`'s second output (`ProgDeadOk`),
by one walk of the kernel per function (`deadB`, `listDeadB_sound`).
A dead value is no temporary (`dead_retemp`), so a re-choice of temporaries keeps a canonical dead value
(`every_deadSlot_retemp`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Core.Value.Keccak (SlotTail)

@[expose] public section

/-- `main_loop2`'s dead values' indices: the four range rows' second spare cells. -/
def xDeadIdx : List ℕ :=
  [val% «main_loop2» "spare[1]@1", val% «main_loop2» "spare[1]@2", val% «main_loop2» "spare[1]@3",
    val% «main_loop2» "spare[1]@4"]

/-- `main_loop3`'s dead values' indices: the four range rows' second spare cells. -/
def lDeadIdx : List ℕ :=
  [val% «main_loop3» "verify_lean_sphincs.spare[1]", val% «main_loop3» "spare[1]@2",
    val% «main_loop3» "spare[1]@3", val% «main_loop3» "spare[1]@4"]

/-- **The dead values of each function.** -/
def deadList (f : FnId) : List V :=
  if f = fn_idx% «main_loop2» then xDeadIdx.map V.n
  else if f = fn_idx% «main_loop3» then lDeadIdx.map V.n
  else []

mutual
theorem stmtDeadOk_nil : ∀ s : Stmt, stmtDeadOk [] s = true
  | .atom a => by cases a <;> simp [stmtDeadOk, atomDeadOk]
  | .ite _ z n => by simp [stmtDeadOk, listDeadOk_nil z, listDeadOk_nil n]
  | .match_ _ arms => by simp [stmtDeadOk, armsDeadOk_nil arms]
  | .call .. => by simp [stmtDeadOk]
  | .callIf .. => by simp [stmtDeadOk]
  | .dispatch .. => by simp [stmtDeadOk]
  | .ret _ => by simp [stmtDeadOk]

theorem listDeadOk_nil : ∀ ss : List Stmt, listDeadOk [] ss = true
  | [] => rfl
  | s :: ss => by simp [listDeadOk, stmtDeadOk_nil s, listDeadOk_nil ss]

theorem armsDeadOk_nil : ∀ as : List (List Stmt), armsDeadOk [] as = true
  | [] => rfl
  | a :: as => by simp [armsDeadOk, listDeadOk_nil a, armsDeadOk_nil as]
end

/-! ## The kernel's check

`deadB m` walks a block once, by the recursors, and asks of every value a statement names that its index be outside
the bit mask `m`, but of a placed write at byte `0` with two outputs, whose second output may be inside it. With
every dead value's index in `m` (`DeadIn`), it gives `listDeadOk` (`listDeadB_sound`). -/

/-- The bit mask of the indices `l`. -/
def deadMask (l : List ℕ) : ℕ := l.foldr (fun i a ↦ Nat.lor a (Nat.shiftLeft 1 i)) 0

/-- A value whose index is outside the bit mask `m`, on the kernel's native operations. -/
def deadAvoid (m : ℕ) (v : V) : Bool := Nat.beq (Nat.land (Nat.shiftRight m v.idx) 1) 0

/-- Each value of the list is outside `m`, by the recursor. -/
noncomputable def deadAvoidAll (m : ℕ) (l : List V) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun v _ b ↦ deadAvoid m v && b) l

/-- A placed write at byte `0`. -/
noncomputable def deadPlace0 (fl : KeccakFlags) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun c ↦ Nat.beq c.val 0) fl.place

/-- Two outputs, the first outside `m`. -/
def deadPair (m : ℕ) : List V → Bool
  | [o, _] => deadAvoid m o
  | _ => false

/-- An atom's check: every value it names outside `m`, but a placed write's second output at byte `0`. -/
noncomputable def atomDeadB (m : ℕ) (a : Atom) : Bool :=
  Atom.rec (motive := fun _ ↦ Bool) (fun d _ ↦ deadAvoid m d)
    (fun d a b ↦ deadAvoid m d && deadAvoid m a && deadAvoid m b)
    (fun d a b ↦ deadAvoid m d && deadAvoid m a && deadAvoid m b)
    (fun d s ↦ deadAvoid m d && deadAvoid m s) (fun d p _ ↦ deadAvoid m d && deadAvoid m p)
    (fun a b ↦ deadAvoid m a && deadAvoid m b) (fun x i p ↦ deadAvoid m x && deadAvoid m i && deadAvoid m p)
    (fun x y t1 t2 k ↦ deadAvoid m x && deadAvoid m y && deadAvoid m t1 && deadAvoid m t2 && deadAvoid m k)
    (fun a b ↦ deadAvoid m a && deadAvoid m b)
    (fun ins outs fl ↦ deadAvoidAll m ins && (deadAvoidAll m outs || (deadPlace0 fl && deadPair m outs)))
    (fun p run ↦ deadAvoid m p && deadAvoidAll m run) (fun h ↦ deadAvoidAll m (hintUses h))
    (fun t p ↦ deadAvoid m t && deadAvoid m p) a

/-- A statement's check (`deadB`). -/
noncomputable def deadS (m : ℕ) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (atomDeadB m) (fun c _ _ bz bn ↦ deadAvoid m c && bz && bn) (fun x _ ba ↦ deadAvoid m x && ba)
    (fun _ args rets ↦ deadAvoidAll m args && deadAvoidAll m rets)
    (fun c _ args ↦ deadAvoid m c && deadAvoidAll m args)
    (fun x _ args rets ↦ deadAvoid m x && deadAvoidAll m args && deadAvoidAll m rets)
    (fun vs ↦ deadAvoidAll m vs) true (fun _ _ b bs ↦ b && bs) true (fun _ _ b bs ↦ b && bs) s

/-- **A block's check** (`listDeadB_sound`), in one walk by the recursors. -/
noncomputable def deadB (m : ℕ) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (atomDeadB m) (fun c _ _ bz bn ↦ deadAvoid m c && bz && bn) (fun x _ ba ↦ deadAvoid m x && ba)
    (fun _ args rets ↦ deadAvoidAll m args && deadAvoidAll m rets)
    (fun c _ args ↦ deadAvoid m c && deadAvoidAll m args)
    (fun x _ args rets ↦ deadAvoid m x && deadAvoidAll m args && deadAvoidAll m rets)
    (fun vs ↦ deadAvoidAll m vs) true (fun _ _ b bs ↦ b && bs) true (fun _ _ b bs ↦ b && bs) ss

/-- Arms' check (`deadB`). -/
noncomputable def deadArms (m : ℕ) (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (atomDeadB m) (fun c _ _ bz bn ↦ deadAvoid m c && bz && bn) (fun x _ ba ↦ deadAvoid m x && ba)
    (fun _ args rets ↦ deadAvoidAll m args && deadAvoidAll m rets)
    (fun c _ args ↦ deadAvoid m c && deadAvoidAll m args)
    (fun x _ args rets ↦ deadAvoid m x && deadAvoidAll m args && deadAvoidAll m rets)
    (fun vs ↦ deadAvoidAll m vs) true (fun _ _ b bs ↦ b && bs) true (fun _ _ b bs ↦ b && bs) as

theorem deadB_cons (m : ℕ) (s : Stmt) (ss : List Stmt) : deadB m (s :: ss) = (deadS m s && deadB m ss) := rfl

theorem deadArms_cons (m : ℕ) (a : List Stmt) (as : List (List Stmt)) :
    deadArms m (a :: as) = (deadB m a && deadArms m as) := rfl

theorem avoidAll_mem {m : ℕ} {l : List V} (h : deadAvoidAll m l = true) : ∀ w ∈ l, deadAvoid m w = true := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have h' : (deadAvoid m w && deadAvoidAll m l) = true := h
    rw [Bool.and_eq_true] at h'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact ih h'.2 x hx

/-- Every value of `D` has its index in `m`. -/
abbrev DeadIn (m : ℕ) (D : List V) : Prop := D.all (fun v ↦ !deadAvoid m v) = true

section Sound

variable {m : ℕ} {D : List V}

theorem contains_false {l : List V} {v : V} (h : v ∉ l) : l.contains v = false := by simp [h]

theorem not_dead_of_avoid (hD : DeadIn m D) {v : V} (hv : deadAvoid m v = true) : v ∉ D := fun h ↦ by
  have := List.all_eq_true.mp hD v h
  rw [hv] at this
  cases this

theorem contains_of_avoidAll (hD : DeadIn m D) {l : List V} (h : deadAvoidAll m l = true) {v : V} (hv : v ∈ D) :
    l.contains v = false := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have h' : (deadAvoid m w && deadAvoidAll m l) = true := h
    rw [Bool.and_eq_true] at h'
    rw [List.contains_cons, ih h'.2, Bool.or_false, beq_eq_false_iff_ne]
    rintro rfl
    exact not_dead_of_avoid hD h'.1 hv

/-- A list whose every value is outside `m` names no dead value. -/
theorem dead_not_named (hD : DeadIn m D) {l : List V} (h : ∀ w ∈ l, deadAvoid m w = true) :
    D.all (fun v ↦ !l.contains v) = true :=
  List.all_eq_true.mpr fun v hv ↦ by
    rw [Bool.not_eq_true']
    exact contains_false fun hl ↦ not_dead_of_avoid hD (h v hl) hv

theorem atomDeadB_sound (hD : DeadIn m D) (a : Atom) (h : atomDeadB m a = true) : atomDeadOk D a = true := by
  cases a with
  | keccak ins outs fl =>
    have h' : (deadAvoidAll m ins && (deadAvoidAll m outs || (deadPlace0 fl && deadPair m outs))) = true := h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h'
    refine List.all_eq_true.mpr fun v hv ↦ ?_
    rw [contains_of_avoidAll hD h'.1 hv, Bool.not_false, Bool.true_and]
    rcases h'.2 with ho | ⟨hp, hpr⟩
    · rw [contains_of_avoidAll hD ho hv]; rfl
    · cases hc : outs.contains v
      · rfl
      obtain ⟨c, hpc, hc0⟩ : ∃ c, fl.place = some c ∧ c.val = 0 := by
        unfold deadPlace0 at hp
        cases hfl : fl.place with
        | none => rw [hfl] at hp; cases hp
        | some c => rw [hfl] at hp; exact ⟨c, rfl, Nat.eq_of_beq_eq_true hp⟩
      match outs, hpr, hc with
      | [o, w], hpr, hc =>
        have ho : o ≠ v := fun e ↦ not_dead_of_avoid hD (e ▸ hpr) hv
        have hw : w = v := by
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with e | e
          · exact absurd e.symm ho
          · exact e.symm
        have hc8 : c = 0 := Fin.ext hc0
        simp [hpc, hc8, ho, hw]
  | hint hh =>
    exact dead_not_named hD fun w hw ↦ avoidAll_mem (h := h) w (by simpa [atomUses, atomTmps] using hw)
  | frameAddr p run =>
    have h' : (deadAvoid m p && deadAvoidAll m run) = true := h
    rw [Bool.and_eq_true] at h'
    refine dead_not_named hD fun w hw ↦ ?_
    simp only [atomUses, atomTmps, List.append_nil, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact h'.1
    · exact avoidAll_mem h'.2 w hw
  | _ =>
    simp only [atomDeadB, Bool.and_eq_true] at h
    refine dead_not_named hD fun w hw ↦ ?_
    simp only [atomUses, atomTmps, List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp_all

mutual
theorem stmtDeadB_sound (hD : DeadIn m D) : ∀ s : Stmt, deadS m s = true → stmtDeadOk D s = true
  | .atom a, h => by
    exact atomDeadB_sound hD a h
  | .ite c z n, h => by
    have h' : (deadAvoid m c && deadB m z && deadB m n) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [stmtDeadOk, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨contains_false (not_dead_of_avoid hD h'.1.1), listDeadB_sound hD z h'.1.2⟩,
      listDeadB_sound hD n h'.2⟩
  | .match_ x arms, h => by
    have h' : (deadAvoid m x && deadArms m arms) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [stmtDeadOk, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨contains_false (not_dead_of_avoid hD h'.1), armsDeadB_sound hD arms h'.2⟩
  | .call f args rets, h => by
    have h' : (deadAvoidAll m args && deadAvoidAll m rets) = true := h
    simp only [Bool.and_eq_true] at h'
    refine List.all_eq_true.mpr fun v hv ↦ ?_
    rw [contains_of_avoidAll hD h'.1 hv, contains_of_avoidAll hD h'.2 hv]; rfl
  | .callIf c f args, h => by
    have h' : (deadAvoid m c && deadAvoidAll m args) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [stmtDeadOk, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨contains_false (not_dead_of_avoid hD h'.1), List.all_eq_true.mpr fun v hv ↦ ?_⟩
    rw [contains_of_avoidAll hD h'.2 hv]; rfl
  | .dispatch x fs args rets, h => by
    have h' : (deadAvoid m x && deadAvoidAll m args && deadAvoidAll m rets) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [stmtDeadOk, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨contains_false (not_dead_of_avoid hD h'.1.1), List.all_eq_true.mpr fun v hv ↦ ?_⟩
    rw [contains_of_avoidAll hD h'.1.2 hv, contains_of_avoidAll hD h'.2 hv]; rfl
  | .ret vs, h => by
    have h' : deadAvoidAll m vs = true := h
    exact List.all_eq_true.mpr fun v hv ↦ by rw [contains_of_avoidAll hD h' hv]; rfl

/-- **`deadB` gives `listDeadOk`**, every dead value's index in `m`. -/
theorem listDeadB_sound (hD : DeadIn m D) : ∀ ss : List Stmt, deadB m ss = true → listDeadOk D ss = true
  | [], _ => rfl
  | s :: ss, h => by
    rw [deadB_cons, Bool.and_eq_true] at h
    show (stmtDeadOk D s && listDeadOk D ss) = true
    rw [stmtDeadB_sound hD s h.1, listDeadB_sound hD ss h.2]; rfl

theorem armsDeadB_sound (hD : DeadIn m D) : ∀ as : List (List Stmt), deadArms m as = true → armsDeadOk D as = true
  | [], _ => rfl
  | a :: as, h => by
    rw [deadArms_cons, Bool.and_eq_true] at h
    show (listDeadOk D a && armsDeadOk D as) = true
    rw [listDeadB_sound hD a h.1, armsDeadB_sound hD as h.2]; rfl
end

end Sound

/-! The kernel decides `deadB` on its copy (`kernel_copy`), `&&` and the matchers as recursors; `hintUses`, which
`MemCheck`'s copy reaches too, kept. -/
kernel_copy deadB within LeanVM.Guest.Memory LeanVM.Core.Memory keep hintUses destUses

/-! ## A dead value is no temporary -/

/-- **A node's dead values are canonical slot tails.** -/
def DeadSlot (D : FnId → List V) (f : FnId) (σ : Val) : Prop := ∀ v ∈ D f, SlotTail (σ v)

section Canon

variable {D : FnId → List V}

mutual
/-- **The canonical tree's every node has canonical dead values.** -/
theorem every_deadSlot_canon : ∀ t : Tree, (t.canon D).Every (DeadSlot D)
  | .node f σ bufs kids => by
      rw [canon_node, Tree.every_node]
      refine ⟨fun v hv ↦ ?_, everyKids_deadSlot_canon kids⟩
      simpa [canonVal, hv] using slotTail_canonE (σ v)
  | .phantom .. => by rw [canon_phantom]; exact trivial

theorem everyKids_deadSlot_canon : ∀ ks : List Tree, Tree.EveryKids (DeadSlot D) (Tree.canonKids D ks)
  | [] => by rw [canonKids_nil]; exact trivial
  | k :: ks => by rw [canonKids_cons]; exact ⟨every_deadSlot_canon k, everyKids_deadSlot_canon ks⟩
end

end Canon

/-- **A dead value's index is below `2^30`.** -/
theorem deadList_idx (f : FnId) : ∀ v ∈ deadList f, v.idx < 2 ^ 30 := by
  unfold deadList xDeadIdx lDeadIdx
  split_ifs <;> simp

section Retemp

variable {D : FnId → List V}

mutual
theorem stmtDeadOk_tmps {d : List V} : ∀ s : Stmt, stmtDeadOk d s = true → ∀ v ∈ d, v ∉ Stmt.tmps s
  | .atom a, h, v, hv => by
      cases a with
      | keccak => simp [Stmt.tmps, atomTmps]
      | _ =>
        have := List.all_eq_true.mp h v hv
        simp only [Stmt.tmps, atomUses, atomTmps, Bool.not_eq_true'] at this ⊢
        simp_all
  | .ite _ z n, h, v, hv => by
      simp only [stmtDeadOk, Bool.and_eq_true] at h
      simp only [Stmt.tmps, List.mem_append, not_or]
      exact ⟨stmtDeadOk_tmpsList z h.1.2 v hv, stmtDeadOk_tmpsList n h.2 v hv⟩
  | .match_ _ arms, h, v, hv => by
      simp only [stmtDeadOk, Bool.and_eq_true] at h
      exact stmtDeadOk_tmpsArms arms h.2 v hv
  | .call .., _, _, _ => by simp [Stmt.tmps]
  | .callIf .., _, _, _ => by simp [Stmt.tmps]
  | .dispatch .., _, _, _ => by simp [Stmt.tmps]
  | .ret _, _, _, _ => by simp [Stmt.tmps]

theorem stmtDeadOk_tmpsList {d : List V} :
    ∀ ss : List Stmt, listDeadOk d ss = true → ∀ v ∈ d, v ∉ Stmt.tmpsList ss
  | [], _, _, _ => by simp [Stmt.tmpsList]
  | s :: ss, h, v, hv => by
      simp only [listDeadOk, Bool.and_eq_true] at h
      simp only [Stmt.tmpsList, List.mem_append, not_or]
      exact ⟨stmtDeadOk_tmps s h.1 v hv, stmtDeadOk_tmpsList ss h.2 v hv⟩

theorem stmtDeadOk_tmpsArms {d : List V} :
    ∀ as : List (List Stmt), armsDeadOk d as = true → ∀ v ∈ d, v ∉ Stmt.tmpsArms as
  | [], _, _, _ => by simp [Stmt.tmpsArms]
  | a :: as, h, v, hv => by
      simp only [armsDeadOk, Bool.and_eq_true] at h
      simp only [Stmt.tmpsArms, List.mem_append, not_or]
      exact ⟨stmtDeadOk_tmpsList a h.1 v hv, stmtDeadOk_tmpsArms as h.2 v hv⟩
end

variable {P : Core.Program}

/-- **A dead value is no temporary.** -/
theorem dead_not_temp (hD : ProgDeadOk P D) {f : FnId} {v : V} (hv : v ∈ D f) : v ∉ P.temps f := by
  unfold Program.temps
  cases hfind : P.find? f with
  | none => simp
  | some fn =>
    have hid : fn.id = f := by simpa using List.find?_some hfind
    have h := hD fn (List.mem_of_find?_eq_some hfind)
    rw [hid] at h
    simp only [fnDeadOk, Bool.and_eq_true] at h
    exact stmtDeadOk_tmpsList fn.body h.1 v hv

/-- **A dead value is kept by a re-choice of temporaries.** -/
theorem dead_retemp (hD : ProgDeadOk P D) {ν : ℕ → FnId → Val → V → E} {fp : ℕ} {f : FnId} {σ : Val} {v : V} (hv : v ∈ D f) :
    retempVal P ν fp f σ v = σ v := by
  simp [retempVal, dead_not_temp hD hv]

variable {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E}

mutual
theorem every_deadSlot_retemp (hD : ProgDeadOk P D) : ∀ (t : Tree) (pos : ℕ × ℕ), t.Every (DeadSlot D) →
    (t.retemp P fs ν pos).Every (DeadSlot D)
  | .node f σ bufs kids, pos, h => by
      rw [Tree.every_node] at h
      rw [retemp_node, Tree.every_node]
      refine ⟨fun v hv ↦ ?_, everyKids_deadSlot_retemp hD kids _ h.2⟩
      rw [dead_retemp hD hv]
      exact h.1 v hv
  | .phantom .., _, _ => by rw [retemp_phantom]; exact trivial

theorem everyKids_deadSlot_retemp (hD : ProgDeadOk P D) : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)), Tree.EveryKids (DeadSlot D) ks →
    Tree.EveryKids (DeadSlot D) (Tree.retempKids P fs ν ps ks)
  | [], _, _ => by rw [retempKids_nil]; exact trivial
  | k :: ks, [], h => by rw [Tree.retempKids]; exact h
  | k :: ks, p :: ps, h => by
      rw [retempKids_cons]
      exact ⟨every_deadSlot_retemp hD k p h.1, everyKids_deadSlot_retemp hD ks ps h.2⟩
end

end Retemp

end

end LeanVM.Guest.Memory
