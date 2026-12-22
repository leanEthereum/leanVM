/-
  LeanVM.Compiler.Check.Complete.Frame.Addr

  What an accepted function says of its cells.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Final
public import LeanVM.Compiler.Complete.CoreHonest

/-!
# What an accepted function says of its cells

What the users of a frame ask of the placement beside the frame family, from `checkC`: a run whose address the
function takes is in consecutive cells, and its pointer, if kept shifted, is by the run's first cell from a cell of the
frame (`addrPl_of_check`); the temporaries' cells are in the frame (`tmp_of_check`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- **The places of a frame address**: the run in consecutive cells of the frame from `b` on, the pointer, if shifted,
shifted by `b` from a cell of the frame. -/
def AddrPl (locs : VMap Loc) (size : ℕ) (p : V) (run : List V) : Prop :=
  ∃ b, 2 ≤ b ∧ run ≠ [] ∧ (∀ k (hk : k < run.length), locs[run[k]]? = some (.cell (b + k)) ∧ b + k < size) ∧
    ∃ l, locs[p]? = some l ∧ ∀ n s, l = .shifted n s → s = b ∧ 2 ≤ n ∧ n < size

section

variable {e : Env} {locs : VMap Loc} (hP : ∀ v l, e.P v = some l → locs[v]? = some l)

include hP

theorem cellV_at {v : V} {n : ℕ} (h : cellV e v = some n) : locs[v]? = some (.cell n) := by
  unfold cellV at h
  split at h
  · next hm => cases h; exact hP _ _ hm
  · cases h

theorem runPl_ok : ∀ (vs : List V) (c : ℕ), runPl e vs c = true →
    ∀ k (hk : k < vs.length), locs[vs[k]]? = some (.cell (c + k)) ∧ c + k < e.size
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | v :: vs, c, h, k, hk => by
    unfold runPl at h
    split at h
    · next n hn =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨rfl, hs, h⟩ := h
      cases k with
      | zero => exact ⟨cellV_at hP hn, hs⟩
      | succ k =>
        have := runPl_ok vs (Nat.succ n) h k (Nat.lt_of_succ_lt_succ hk)
        rwa [show Nat.succ n + k = n + (k + 1) by omega] at this
    · cases h

theorem addrB_ok {p : V} : ∀ {run : List V}, addrB e p run = true → AddrPl locs e.size p run
  | [], h => by cases h
  | r :: rs, h => by
    rw [addrB.eq_def] at h
    dsimp only at h
    split at h
    · next b hb =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨h2, hr, hp⟩ := h
      refine ⟨b, Nat.le_of_ble_eq_true h2, by simp, runPl_ok hP _ _ hr, ?_⟩
      split at hp
      · next hq => exact ⟨_, hP _ _ hq, fun _ _ h => by cases h⟩
      · next hq =>
        refine ⟨_, hP _ _ hq, fun _ _ h => ?_⟩
        cases h
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hp
        exact ⟨hp.1, Nat.le_of_ble_eq_true hp.2.1, hp.2.2⟩
      · cases hp
    · cases h

omit hP

mutual
theorem addrS_ok (hP : ∀ v l, e.P v = some l → locs[v]? = some l) {p : V} {run : List V} : ∀ s : Stmt,
    addrS e s = true → Atom.frameAddr p run ∈ atomsOfS s →
    AddrPl locs e.size p run
  | .atom a, h, ha => by
    simp only [atomsOfS, List.mem_singleton] at ha
    subst ha
    simp only [addrS] at h
    exact addrB_ok hP h
  | .ite _ z n, h, ha => by
    simp only [addrS, Bool.and_eq_true] at h
    simp only [atomsOfS, List.mem_append] at ha
    exact ha.elim (addrL_ok hP z h.1) (addrL_ok hP n h.2)
  | .match_ _ arms, h, ha => by
    simp only [addrS] at h
    simp only [atomsOfS] at ha
    exact addrA_ok hP arms h ha
  | .call _ _ _, _, ha | .callIf _ _ _, _, ha | .dispatch _ _ _ _, _, ha | .ret _, _, ha => by simp [atomsOfS] at ha

theorem addrL_ok (hP : ∀ v l, e.P v = some l → locs[v]? = some l) {p : V} {run : List V} : ∀ ss : List Stmt,
    addrL e ss = true → Atom.frameAddr p run ∈ atomsOfL ss →
    AddrPl locs e.size p run
  | [], _, ha => by simp [atomsOfL] at ha
  | s :: ss, h, ha => by
    simp only [addrL, Bool.and_eq_true] at h
    simp only [atomsOfL, List.mem_append] at ha
    exact ha.elim (addrS_ok hP s h.1) (addrL_ok hP ss h.2)

theorem addrA_ok (hP : ∀ v l, e.P v = some l → locs[v]? = some l) {p : V} {run : List V} : ∀ as : List (List Stmt),
    addrA e as = true →
    Atom.frameAddr p run ∈ atomsOfA as → AddrPl locs e.size p run
  | [], _, ha => by simp [atomsOfA] at ha
  | a :: as, h, ha => by
    simp only [addrA, Bool.and_eq_true] at h
    simp only [atomsOfA, List.mem_append] at ha
    exact ha.elim (addrL_ok hP a h.1) (addrA_ok hP as h.2)
end

end

section

variable {tf : TracedFn} {pf : Placed} {G : Given}
  (hck : checkC G tf.core pf.fn = true) (hP : ∀ v l, G.P v = some l → pf.locs[v]? = some l)

include hck hP

/-- **The places of every frame address of an accepted function.** -/
theorem addrPl_of_check {p : V} {run : List V} (ha : Atom.frameAddr p run ∈ atomsOfL tf.core.body) :
    AddrPl pf.locs pf.fn.frameSize p run := by
  unfold checkC at hck
  dsimp only at hck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hck
  exact addrL_ok (e := envOf G tf.core pf.fn) hP _ hck.2.2.1 ha

/-- **A temporary's cell is past the header and in the frame.** -/
theorem tmp_of_check {t : V} (ht : t ∈ Stmt.tmpsList tf.core.body) {n : ℕ} (hn : cellP pf.locs t = some n) :
    2 ≤ n ∧ n < pf.fn.frameSize := by
  obtain ⟨-, -, T, -, -, hT, -⟩ := checkC_parts hck
  obtain ⟨c, h1, h2, h3, -⟩ := (tmpSet_ok _ _ _ hT).1 t ht
  have hc := cellV_at (e := envOf G tf.core pf.fn) hP h1
  rw [cellP_loc hn] at hc
  cases hc
  exact ⟨h2, h3⟩

end

end
end LeanVM.Compiler.CheckC
