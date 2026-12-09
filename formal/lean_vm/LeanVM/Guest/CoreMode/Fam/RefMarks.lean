/-
  LeanVM.Guest.CoreMode.Fam.RefMarks

  A tree's marks against its `KECCAK` occurrences (`marks_kecF`), the place of a flagged entry among the marks, and
  the hint of an occurrence's hinted value (`KfAt`).
-/

module

public import LeanVM.Guest.Bridge.Marks
public import LeanVM.Guest.B2C.B2

/-!
# The marks and the occurrences

The marks' `KECCAK` flags are the occurrences' (`marks_kecF`, by the same events and callees as `B2C.treeOccs`).
An entry's mark splits the marks after the entries before it (`split_popF`); two marks of entries each followed by
a `KECCAK`'s have their `KECCAK`s in the order of the entries (`kec_lt_of_pop_lt`), so the entry followed by the
`j`-th `KECCAK` is one (`kfAt_unique`).

`KfAt T rd j S i`: the `j`-th `KECCAK` mark of `T` is preceded at once by an entry of stream `S` with no words, the
`i`-th of `S`: the pop of the hint of occurrence `j`'s hinted value.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **The hint of occurrence `j`'s hinted value**: the `j`-th `KECCAK` mark of `T`, a hinted value's, is preceded
at once by an entry of stream `S` with no words, the `i`-th of `S`. -/
def KfAt (T : Tree) (rd : Reader) (j : ℕ) (S : String) (i : ℕ) : Prop :=
  ∃ M1 M2 fl, T.marks coreProgram rd = M1 ++ .pop (S, []) fl :: .kec true :: M2 ∧
    (M1.filterMap Mark.kecF).length = j ∧ (((M1.filterMap Mark.popF).map Prod.fst).filter (·.1 == S)).length = i

end

public section

variable {rd : Reader}

/-! ## The marks' `KECCAK`s are the occurrences -/

theorem kecF_atom (rd : Reader) (j fp : ℕ) (σ : Val) (Dk : ℕ → List B2C.KOcc) (n : ℕ) (a : Atom) (fl : Bool) :
    ((a.pops rd σ).map (fun p ↦ Mark.pop p fl) ++ kecM a).filterMap Mark.kecF =
      (B2C.evOcc j fp σ Dk n (.atom a)).map (·.flags.free) := by
  rw [List.filterMap_append]
  have h1 : ((a.pops rd σ).map (fun p ↦ Mark.pop p fl)).filterMap Mark.kecF = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun _ _ ↦ rfl
  rw [h1, List.nil_append]
  cases a <;> rfl

theorem evML_kecF {j fp : ℕ} {σ : Val} {DkM : ℕ → List Mark} {DkO : ℕ → List B2C.KOcc}
    (h : ∀ i, (DkM i).filterMap Mark.kecF = (DkO i).map (·.flags.free)) :
    ∀ (n : ℕ) (es : List Ev),
      (evML rd σ DkM n es).filterMap Mark.kecF = (B2C.evOccs j fp σ DkO n es).map (·.flags.free)
  | _, [] => rfl
  | n, e :: es => by
    rw [evML, B2C.evOccs, List.filterMap_append, List.map_append, evML_kecF h _ es]
    congr 1
    cases e with
    | atom a => exact kecF_atom rd j fp σ DkO n a _
    | call => exact h n
    | inK | skip => rfl

mutual
/-- **The marks' `KECCAK` flags are the occurrences' flags.** -/
theorem marks_kecF : ∀ (p : ℕ × ℕ) (t : Tree),
    (t.marks coreProgram rd).filterMap Mark.kecF = (B2C.treeOccs p t).map (·.flags.free)
  | p, .node f σ bufs kids => by
    rw [Tree.marks, B2C.treeOccs]
    exact evML_kecF (fun i ↦ marksKids_kecF _ kids (by rw [length_kidPos, List.length_map]) i) 0 _
  | _, .phantom .. => by rw [Tree.marks, B2C.treeOccs]; rfl

theorem marksKids_kecF : ∀ (ps : List (ℕ × ℕ)) (ks : List Tree), ps.length = ks.length → ∀ i,
    ((Tree.marksKids coreProgram rd ks).getD i []).filterMap Mark.kecF =
      ((B2C.kidsOccs ps ks).getD i []).map (·.flags.free)
  | [], [], _, _ => by simp [Tree.marksKids, B2C.kidsOccs]
  | p :: ps, k :: ks, _, 0 => by
    simp only [Tree.marksKids, B2C.kidsOccs, List.getD_cons_zero]; exact marks_kecF p k
  | p :: ps, k :: ks, hl, i + 1 => by
    simp only [Tree.marksKids, B2C.kidsOccs, List.getD_cons_succ]
    exact marksKids_kecF ps ks (by simpa using hl) i
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl
end

/-! ## Places among the marks -/

/-- **An entry's mark**, after the marks of the entries before it. -/
theorem split_popF : ∀ {M : List Mark} {x : ℕ} {q : Pop × Bool}, (M.filterMap Mark.popF)[x]? = some q →
    ∃ M1 M2, M = M1 ++ .pop q.1 q.2 :: M2 ∧ (M1.filterMap Mark.popF).length = x
  | [], _, _, h => by simp at h
  | .kec b :: M, x, q, h => by
    rw [List.filterMap_cons_none rfl] at h
    obtain ⟨M1, M2, rfl, hl⟩ := split_popF h
    exact ⟨.kec b :: M1, M2, rfl, by rw [List.filterMap_cons_none rfl]; exact hl⟩
  | .pop p fl :: M, 0, q, h => by
    simp only [List.filterMap_cons, Mark.popF, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], M, rfl, rfl⟩
  | .pop p fl :: M, x + 1, q, h => by
    change ((p, fl) :: M.filterMap Mark.popF)[x + 1]? = some q at h
    rw [List.getElem?_cons_succ] at h
    obtain ⟨M1, M2, rfl, hl⟩ := split_popF h
    refine ⟨.pop p fl :: M1, M2, rfl, ?_⟩
    change ((p, fl) :: M1.filterMap Mark.popF).length = x + 1
    rw [List.length_cons, hl]

/-- Two splits of the marks: the one with fewer entries before it is the shorter. -/
theorem len_lt_of_pop_lt {M A B A' B' : List Mark} {x y : Mark} (hA : M = A ++ x :: A') (hB : M = B ++ y :: B')
    (h : (A.filterMap Mark.popF).length < (B.filterMap Mark.popF).length) : A.length < B.length := by
  by_contra hle
  have hpre : B <+: A := by
    have h1 : A <+: M := ⟨_, hA.symm⟩
    have h2 : B <+: M := ⟨_, hB.symm⟩
    exact List.prefix_of_prefix_length_le h2 h1 (by omega)
  obtain ⟨C, rfl⟩ := hpre
  simp [List.filterMap_append] at h

/-- **Two entries each followed by a `KECCAK`'s mark**: the shorter split's `KECCAK` comes first. -/
theorem kec_lt_of_len_lt {M A B A' B' : List Mark} {p q : Pop} {fl fl' b b' : Bool}
    (hA : M = A ++ .pop p fl :: .kec b :: A') (hB : M = B ++ .pop q fl' :: .kec b' :: B') (h : A.length < B.length) :
    (A.filterMap Mark.kecF).length < (B.filterMap Mark.kecF).length := by
  have h1 : A <+: M := ⟨_, hA.symm⟩
  have h2 : B <+: M := ⟨_, hB.symm⟩
  obtain ⟨C, rfl⟩ := List.prefix_of_prefix_length_le h1 h2 h.le
  rw [List.append_assoc] at hB
  have hAB := hA.symm.trans hB
  rw [List.append_cancel_left_eq] at hAB
  -- `C` begins with the entry and the `KECCAK` that follow `A`
  match C, hAB with
  | [], _ => simp at h
  | [c], hAB =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hAB
    obtain ⟨rfl, hk, -⟩ := hAB
    cases hk
  | c :: c' :: C', hAB =>
    simp only [List.cons_append, List.cons.injEq] at hAB
    obtain ⟨rfl, rfl, -⟩ := hAB
    simp [List.filterMap_append, Mark.kecF]

/-- **The entry before the `j`-th `KECCAK` mark is one**: two splits before an entry followed by a `KECCAK`'s mark,
with as many `KECCAK`s before them, are the same. -/
theorem kfAt_unique {M A B A' B' : List Mark} {p q : Pop} {fl fl' b b' : Bool}
    (hA : M = A ++ .pop p fl :: .kec b :: A') (hB : M = B ++ .pop q fl' :: .kec b' :: B')
    (h : (A.filterMap Mark.kecF).length = (B.filterMap Mark.kecF).length) : A = B ∧ p = q ∧ fl = fl' := by
  rcases Nat.lt_trichotomy A.length B.length with hl | hl | hl
  · exact absurd h (Nat.ne_of_lt (kec_lt_of_len_lt hA hB hl))
  · have h1 : A <+: M := ⟨_, hA.symm⟩
    have h2 : B <+: M := ⟨_, hB.symm⟩
    obtain rfl := List.prefix_of_prefix_length_le h1 h2 hl.le |>.eq_of_length hl
    have := hA.symm.trans hB
    simp only [List.append_cancel_left_eq, List.cons.injEq, Mark.pop.injEq] at this
    exact ⟨rfl, this.1.1, this.1.2⟩
  · exact absurd h.symm (Nat.ne_of_lt (kec_lt_of_len_lt hB hA hl))

end

end LeanVM.Guest.EndExec
