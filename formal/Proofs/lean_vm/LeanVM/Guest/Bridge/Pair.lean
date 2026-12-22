/-
  LeanVM.Guest.Bridge.Pair

  The hint bridge's pairing at a pc: a flow hint the executor runs at a frame of the tree track compiles a hint atom on the frame's path; and what the computed hints' data check gives on a path.
-/

module

public import LeanVM.Guest.Bridge.PairDefs
public import LeanVM.Guest.Bridge.Track
public import LeanVM.Guest.B2C.KernelList
import LeanVM.ToMathlib.List

/-!
# The pairing at a pc

The alignment at that offset (`AlignSpec.step`) puts the hints' atoms at the head of the frame's position, which its path walks first.

-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B2C

public section

variable {σ : Val}

/-! ## The data check on a path -/

theorem pick_ne_ret {x : V} {args rets : List V} {es : List Ev} {vs : List V} :
    ∀ (fs : List FnId) (j : ℕ), pick σ x args rets j fs ≠ .ret es vs
  | [], _ => by simp [pick]
  | f :: fs, j => by
    unfold pick
    split
    · simp
    · exact pick_ne_ret fs (j + 1)

theorem noRet_cons (s : Stmt) (ss : List Stmt) : noRet (s :: ss) = (noRet [s] && noRet ss) := by
  show (_ && _) = ((_ && true) && _)
  rw [Bool.and_true]
  rfl

mutual
/-- **A statement without `ret` does not return.** -/
theorem walk1_noRet : ∀ (s : Stmt), noRet [s] = true → ∀ es vs, walk1 σ s ≠ .ret es vs
  | .atom _, _, _, _ => by simp [walk1]
  | .ite c z n, h, es, vs => by
    have h' : ((noRet z && noRet n) && true) = true := h
    simp only [Bool.and_true, Bool.and_eq_true] at h'
    intro he
    rw [walk1] at he
    obtain ⟨es', he', -⟩ := pre_eq_ret he
    split at he'
    · exact walk_noRet z h'.1 es' vs he'
    · exact walk_noRet n h'.2 es' vs he'
  | .match_ x arms, h, es, vs => by
    have h' : (noRetArms arms && true) = true := h
    simp only [Bool.and_true] at h'
    rw [walk1]
    exact walkArms_noRet x arms 0 h' es vs
  | .call .., _, _, _ => by simp [walk1]
  | .callIf .., _, _, _ => by simp [walk1]
  | .dispatch x fs args rets, _, es, vs => by rw [walk1]; exact pick_ne_ret fs 0
  | .ret _, h, _, _ => absurd (show (false && true) = true from h) (by decide)

theorem walk_noRet : ∀ (ss : List Stmt), noRet ss = true → ∀ es vs, walk σ ss ≠ .ret es vs
  | [], _, _, _ => by simp [walk]
  | s :: ss, h, es, vs => by
    rw [noRet_cons, Bool.and_eq_true] at h
    intro he
    rw [walk] at he
    rcases seq_eq_ret he with ⟨es1, es2, -, h2, -⟩ | h1
    · exact walk_noRet ss h.2 es2 vs h2
    · exact walk1_noRet s h.1 es vs h1

theorem walkArms_noRet (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), noRetArms arms = true →
    ∀ es vs, walkArms σ x j arms ≠ .ret es vs
  | [], _, _, _, _ => by simp [walkArms]
  | a :: as, j, h, es, vs => by
    have h' : (noRet a && noRetArms as) = true := h
    rw [Bool.and_eq_true] at h'
    rw [walkArms]
    split
    · exact walk_noRet a h'.1 es vs
    · exact walkArms_noRet x as (j + 1) h'.2 es vs
end

/-- **The spine is on every path that returns.** -/
theorem spine_on_path : ∀ (ss : List Stmt) {es : List Ev} {vs : List V}, walk σ ss = .ret es vs →
    ∀ a ∈ spine ss, Ev.atom a ∈ es
  | [], _, _, _, a, ha => by simp [spine] at ha
  | .atom b :: ss, es, vs, h, a, ha => by
    rw [walk_atom_cons] at h
    obtain ⟨es', h', rfl⟩ := pre_eq_ret h
    simp only [spine, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (spine_on_path ss h' a ha)
  | .call f args rets :: ss, es, vs, h, a, ha => by
    rw [walk_call_cons] at h
    obtain ⟨es', h', rfl⟩ := pre_eq_ret h
    exact List.mem_append_right _ (spine_on_path ss h' a ha)
  | .callIf c f args :: ss, es, vs, h, a, ha => by
    rw [walk_callIf_cons] at h
    obtain ⟨es', h', rfl⟩ := pre_eq_ret h
    exact List.mem_append_right _ (spine_on_path ss h' a ha)
  | .dispatch x fs args rets :: ss, es, vs, h, a, ha => by
    rw [walk_dispatch_cons] at h
    rcases seq_eq_ret h with ⟨es1, es2, -, h2, rfl⟩ | h1
    · exact List.mem_append_right _ (spine_on_path ss h2 a ha)
    · exact absurd h1 (pick_ne_ret fs 0)
  | .ite c z n :: ss, es, vs, h, a, ha => by
    simp only [spine, Bool.cond_eq_ite, Bool.and_eq_true] at ha
    split at ha
    · rename_i hn
      rw [walk] at h
      rcases seq_eq_ret h with ⟨es1, es2, -, h2, rfl⟩ | h1
      · exact List.mem_append_right _ (spine_on_path ss h2 a ha)
      · exact absurd h1 (walk1_noRet (.ite c z n) (show ((noRet z && noRet n) && true) = true by
          simp [hn.1, hn.2]) es vs)
    · simp at ha
  | .match_ x arms :: ss, es, vs, h, a, ha => by
    simp only [spine, Bool.cond_eq_ite] at ha
    split at ha
    · rename_i hn
      rw [walk] at h
      rcases seq_eq_ret h with ⟨es1, es2, -, h2, rfl⟩ | h1
      · exact List.mem_append_right _ (spine_on_path ss h2 a ha)
      · exact absurd h1 (walk1_noRet (.match_ x arms) (show (noRetArms arms && true) = true by
          simp [hn]) es vs)
    · simp at ha
  | .ret _ :: _, _, _, _, a, ha => by simp [spine] at ha

/-- **The spine of a block that falls through is on its path.** -/
theorem spine_on_fall : ∀ (ss : List Stmt) {es : List Ev}, walk σ ss = .fall es → ∀ a ∈ spine ss, Ev.atom a ∈ es
  | [], _, _, a, ha => by simp [spine] at ha
  | s :: ss, es, h, a, ha => by
    rw [walk] at h
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    have ih := spine_on_fall ss h2 a
    cases s with
    | atom b =>
      simp only [walk1, Out.fall.injEq] at h1
      subst h1
      simp only [spine, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_append_right _ (ih ha)
    | ret _ => simp [walk1] at h1
    | ite c z n =>
      simp only [spine, Bool.cond_eq_ite] at ha
      split at ha
      · exact List.mem_append_right _ (ih ha)
      · simp at ha
    | match_ x arms =>
      simp only [spine, Bool.cond_eq_ite] at ha
      split at ha
      · exact List.mem_append_right _ (ih ha)
      · simp at ha
    | call => exact List.mem_append_right _ (ih (by simpa [spine] using ha))
    | callIf => exact List.mem_append_right _ (ih (by simpa [spine] using ha))
    | dispatch => exact List.mem_append_right _ (ih (by simpa [spine] using ha))

/-- A `match` that falls through ran one of its arms. -/
theorem walkArms_fall {x : V} : ∀ (arms : List (List Stmt)) (j : ℕ) {es : List Ev},
    walkArms σ x j arms = .fall es → ∃ a ∈ arms, walk σ a = .fall es
  | [], _, _, h => by simp [walkArms] at h
  | a :: as, j, es, h => by
    rw [walkArms] at h
    split at h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h'⟩ := walkArms_fall as (j + 1) h
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- **Every returning path runs, of each top-level branch `armSpines` lists, one arm whose spine is on it.** -/
theorem armSpines_on_path : ∀ (ss : List Stmt) {es : List Ev} {vs : List V}, walk σ ss = .ret es vs →
    ∀ g ∈ armSpines ss, ∃ sp ∈ g, ∀ a ∈ sp, Ev.atom a ∈ es
  | [], _, _, _, g, hg => by simp [armSpines] at hg
  | s :: ss, es, vs, h, g, hg => by
    rw [walk] at h
    rcases seq_eq_ret h with ⟨es1, es2, h1, h2, rfl⟩ | h1
    · have ih : g ∈ armSpines ss → ∃ sp ∈ g, ∀ a ∈ sp, Ev.atom a ∈ es1 ++ es2 := fun hg ↦ by
        obtain ⟨sp, hsp, hin⟩ := armSpines_on_path ss h2 g hg
        exact ⟨sp, hsp, fun a ha ↦ List.mem_append_right _ (hin a ha)⟩
      cases s with
      | ite c z n =>
        simp only [armSpines, Bool.cond_eq_ite] at hg
        split at hg
        · rcases List.mem_cons.mp hg with rfl | hg
          · rw [walk1] at h1
            by_cases hc : σ c = 0
            · simp only [hc, ↓reduceIte] at h1
              cases hz : walk σ z <;> rw [hz] at h1 <;> simp only [Out.pre, Out.fall.injEq, reduceCtorEq] at h1
              subst h1
              exact ⟨spine z, List.mem_cons_self, fun a ha ↦
                List.mem_append_left _ (List.mem_append_right _ (spine_on_fall z hz a ha))⟩
            · simp only [hc, ↓reduceIte] at h1
              cases hn : walk σ n <;> rw [hn] at h1 <;> simp only [Out.pre, Out.fall.injEq, reduceCtorEq] at h1
              subst h1
              exact ⟨spine n, List.mem_cons_of_mem _ List.mem_cons_self, fun a ha ↦
                List.mem_append_left _ (List.mem_append_right _ (spine_on_fall n hn a ha))⟩
          · exact ih hg
        · simp at hg
      | match_ x arms =>
        simp only [armSpines, Bool.cond_eq_ite] at hg
        split at hg
        · rcases List.mem_cons.mp hg with rfl | hg
          · rw [walk1] at h1
            obtain ⟨b, hb, hw⟩ := walkArms_fall arms 0 h1
            exact ⟨spine b, List.mem_map_of_mem hb, fun a ha ↦
              List.mem_append_left _ (spine_on_fall b hw a ha)⟩
          · exact ih hg
        · simp at hg
      | ret _ => simp [armSpines] at hg
      | atom => exact ih (by simpa [armSpines] using hg)
      | call => exact ih (by simpa [armSpines] using hg)
      | callIf => exact ih (by simpa [armSpines] using hg)
      | dispatch => exact ih (by simpa [armSpines] using hg)
    · cases s with
      | ite c z n =>
        simp only [armSpines, Bool.cond_eq_ite, Bool.and_eq_true] at hg
        split at hg
        · rename_i hn
          exact absurd h1 (walk1_noRet (.ite c z n) (show ((noRet z && noRet n) && true) = true by
            simp [hn.1, hn.2]) es vs)
        · simp at hg
      | match_ x arms =>
        simp only [armSpines, Bool.cond_eq_ite] at hg
        split at hg
        · rename_i hn
          exact absurd h1 (walk1_noRet (.match_ x arms) (show (noRetArms arms && true) = true by
            simp [hn]) es vs)
        · simp at hg
      | ret _ => simp [armSpines] at hg
      | atom => simp [walk1] at h1
      | call => simp [walk1] at h1
      | callIf => simp [walk1] at h1
      | dispatch x fs args rets => rw [walk1] at h1; exact absurd h1 (pick_ne_ret fs 0)

/-- An allocation atom on a path allocates its pointer. -/
theorem allocDsts_of_mem {es : List Ev} {a : Atom} {p : V} (ha : Ev.atom a ∈ es) (hp : allocOf a = some p) :
    p ∈ allocDsts es := by
  refine List.mem_filterMap.mpr ⟨.atom a, ha, ?_⟩
  cases a with
  | hint h => cases h <;> simp_all [allocOf, Ev.allocDst?]
  | _ => simp [allocOf] at hp

/-- An atom `pins` names is on every returning path. -/
theorem pins_sound {body : List Stmt} {t : Atom → Bool} (h : pins (spine body) (armSpines body) t = true)
    {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs) : ∃ a, t a = true ∧ Ev.atom a ∈ es := by
  simp only [pins, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h
  rcases h with ⟨a, ha, ht⟩ | ⟨g, hg, hall⟩
  · exact ⟨a, ht, spine_on_path body hw a ha⟩
  · obtain ⟨arm, harm, hin⟩ := armSpines_on_path body hw g hg
    obtain ⟨a, ha, ht⟩ := hall arm harm
    exact ⟨a, ht, hin a ha⟩

/-- **A pinned heap pointer on a path**: allocated on it or loaded through by it, and loaded
through at offset `0` or written through from offset `0` by a heap hint on it. -/
theorem ptrOk_sound {body : List Stmt} {p : V} (hp : ptrOk (spine body) (armSpines body) p = true) {es : List Ev}
    {vs : List V} (hw : walk σ body = .ret es vs) :
    (p ∈ allocDsts es ∨ ∃ d off, Ev.atom (.load d p off) ∈ es) ∧
      ((∃ d, Ev.atom (.load d p 0) ∈ es) ∨ ∃ a len, Ev.atom a ∈ es ∧ atomHeapDest? a = some (p, 0, len + 1)) := by
  simp only [ptrOk, Bool.and_eq_true, Bool.or_eq_true] at hp
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h
    · obtain ⟨a, ha, hal⟩ := List.any_eq_true.mp h
      exact Or.inl (allocDsts_of_mem (spine_on_path body hw a ha) (beq_iff_eq.mp hal))
    · obtain ⟨a, hl, ha⟩ := pins_sound h hw
      cases a with
      | load d q off =>
        simp only [loadPtr, beq_iff_eq, Option.some.injEq] at hl
        subst hl
        exact Or.inr ⟨d, off, ha⟩
      | _ => simp [loadPtr] at hl
  · rcases h2 with h | h
    · obtain ⟨a, hl, ha⟩ := pins_sound h hw
      cases a with
      | load d q off =>
        cases off with
        | zero =>
          simp only [loadPtr0, beq_iff_eq, Option.some.injEq] at hl
          subst hl
          exact Or.inl ⟨d, ha⟩
        | succ _ => simp [loadPtr0] at hl
      | _ => simp [loadPtr0] at hl
    · obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp h
      rw [beq_iff_eq] at hh
      unfold heapPtr0 at hh
      split at hh
      · rename_i q len hq
        cases hh
        exact Or.inr ⟨a, len, spine_on_path body hw a ha, hq⟩
      · cases hh

end

end LeanVM.Guest.Bridge
