/-
  LeanVM.Guest.Memory.DeadList

  The guest's dead values, `main_loop2`'s and `main_loop3`'s unread second output cells of their range rows, and
  what a re-choice of temporaries does to them.
-/

module

public import LeanVM.Guest.Memory.Canon
public import LeanVM.Guest.Memory.Retemp
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# The guest's dead values

`xDeadIdx` and `lDeadIdx` are the second cells (`spare[1]`) of the range rows' unused outputs. `deadOk_guest`
(`DeadGuest.lean`) checks that no statement of the guest names them but as such a `KECCAK`'s second output (`ProgDeadOk`).
A dead value is no temporary (`dead_retemp`), so a re-choice of temporaries keeps a canonical dead value
(`every_deadSlot_retemp`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Guest.Value.Keccak (SlotTail)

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

theorem listDeadOk_append (D : List V) : ∀ a b : List Stmt, listDeadOk D (a ++ b) = (listDeadOk D a && listDeadOk D b)
  | [], b => by simp [listDeadOk]
  | s :: a, b => by simp [listDeadOk, listDeadOk_append D a b, Bool.and_assoc]

/-- **A block checked in chunks of `n` statements**, `k` of them: the checks of the whole block's guest functions
are cut so that each kernel check stays small. -/
theorem listDeadOk_of_drops (D : List V) (n : ℕ) :
    ∀ (k : ℕ) (l : List Stmt), l.length ≤ n * k → (∀ i < k, listDeadOk D ((l.drop (i * n)).take n) = true) →
      listDeadOk D l = true
  | 0, l, hl, _ => by
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      rfl
  | k + 1, l, hl, h => by
      rw [← List.take_append_drop n l, listDeadOk_append, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega), listDeadOk_of_drops D n k (l.drop n) ?_ fun i hi ↦ ?_⟩
      · rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega
      · have := h (i + 1) (by omega)
        rwa [List.drop_drop, show n + i * n = (i + 1) * n by rw [Nat.add_mul, Nat.one_mul]; omega]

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
