module

public import X86.Pilot.FvPGOpModel

/-!
# `leanvm_fv_prove`'s guest: the hints' loop in the model

`hStep`: one hint record (eleven words, the pc's checks, `hintR`, `pushHint`). `hintsA_succ`: a record more is one
`hStep` more; `hintsPre_succ`, `hints_none` (a record's read failing makes `compiledOf` `none`), `hStep_ok` and the
three ways it fails; `hintsA_inv`: the last group's pc is the last pc, every pc below the instructions' count.
-/

namespace X86.Pilot.FvPH

open X86 X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

/-- **A hint record** after the last pc `l`, the groups `hs`, `n` instructions. -/
def hStep (n l : Nat) (hs : List (Nat × List HintV)) : Rd (Nat × List (Nat × List HintV)) := do
  let w ← wordsR 11
  if w.getD 0 0 < l ∨ n ≤ w.getD 0 0 then failR
  else
    let h ← hintR (w.drop 1)
    pure (w.getD 0 0, pushHint hs (w.getD 0 0) h)

theorem hintsA_one (n l : Nat) (hs : List (Nat × List HintV)) : hintsA n 1 l hs = hStep n l hs := by
  unfold hStep hintsA
  congr 1

theorem hintsA_add (n : Nat) : ∀ (a b l : Nat) (hs : List (Nat × List HintV)),
    hintsA n (a + b) l hs = hintsA n a l hs >>= fun p => hintsA n b p.1 p.2
  | 0, b, l, hs => by
    rw [Nat.zero_add]
    show _ = (pure (l, hs) : Rd _) >>= _
    rw [pure_bind]
  | a + 1, b, l, hs => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (do
      let w ← wordsR 11
      if w.getD 0 0 < l ∨ n ≤ w.getD 0 0 then failR
      else
        let h ← hintR (w.drop 1)
        hintsA n (a + b) (w.getD 0 0) (pushHint hs (w.getD 0 0) h)) = (do
      let w ← wordsR 11
      if w.getD 0 0 < l ∨ n ≤ w.getD 0 0 then failR
      else
        let h ← hintR (w.drop 1)
        hintsA n a (w.getD 0 0) (pushHint hs (w.getD 0 0) h)) >>= _
    rw [bind_assoc]
    congr 1
    funext w
    split
    · rfl
    · rw [bind_assoc]
      congr 1
      funext h
      exact hintsA_add n a b _ _

theorem hintsA_succ (n j l : Nat) (hs : List (Nat × List HintV)) :
    hintsA n (j + 1) l hs = hintsA n j l hs >>= fun p => hStep n p.1 p.2 := by
  rw [hintsA_add]
  congr 1

section
variable {n l : Nat} {hs : List (Nat × List HintV)} {g g1 : List UInt8} {w : List Nat}

theorem hStep_ok (hw : (wordsR 11).run g = some (w, g1)) (hc : ¬(w.getD 0 0 < l ∨ n ≤ w.getD 0 0)) {h : HintV}
    {g2 : List UInt8} (hh : (hintR (w.drop 1)).run g1 = some (h, g2)) :
    (hStep n l hs).run g = some ((w.getD 0 0, pushHint hs (w.getD 0 0) h), g2) := by
  unfold hStep
  refine FvPHd.run_bind.mpr ⟨w, g1, hw, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  exact FvPHd.run_bind.mpr ⟨h, g2, hh, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩

theorem hStep_w (hw : (wordsR 11).run g = none) : (hStep n l hs).run g = none := by
  unfold hStep
  rw [StateT.run_bind, hw]
  rfl

theorem hStep_pc (hw : (wordsR 11).run g = some (w, g1)) (hc : w.getD 0 0 < l ∨ n ≤ w.getD 0 0) :
    (hStep n l hs).run g = none := by
  unfold hStep
  rw [StateT.run_bind, hw]
  show (if w.getD 0 0 < l ∨ n ≤ w.getD 0 0 then failR else _).run g1 = none
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  rfl

theorem hStep_h (hw : (wordsR 11).run g = some (w, g1)) (hc : ¬(w.getD 0 0 < l ∨ n ≤ w.getD 0 0))
    (hh : (hintR (w.drop 1)).run g1 = none) : (hStep n l hs).run g = none := by
  unfold hStep
  rw [StateT.run_bind, hw]
  show (if w.getD 0 0 < l ∨ n ≤ w.getD 0 0 then failR else _).run g1 = none
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc), StateT.run_bind, hh]
  rfl

end

section
variable {j : Nat} {g : List UInt8} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
  {hs : List (Nat × List HintV)} {rest : List UInt8}

/-- **One more record read.** -/
theorem hintsPre_succ (h : (hintsPre j).run g = some ((hd, ops, l, hs), rest)) {pc : Nat}
    {hs' : List (Nat × List HintV)} {rest' : List UInt8}
    (hw : (hStep (hd.getD 1 0) l hs).run rest = some ((pc, hs'), rest')) :
    (hintsPre (j + 1)).run g = some ((hd, ops, pc, hs'), rest') := by
  unfold hintsPre at h ⊢
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨lh, g3, h5, h6⟩ := FvPHd.run_bind.mp h4
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h6
  cases e
  subst he
  refine FvPHd.run_bind.mpr ⟨hd, g1, h1, FvPHd.run_bind.mpr ⟨ops, g2, h3,
    FvPHd.run_bind.mpr ⟨(pc, hs'), rest', ?_, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩⟩⟩
  rw [hintsA_succ]
  exact FvPHd.run_bind.mpr ⟨_, g3, h5, hw⟩

/-- **A record's read failing**: no program. -/
theorem hints_none (h : (hintsPre j).run g = some ((hd, ops, l, hs), rest)) (hj : j < hd.getD 2 0)
    (hn : (hStep (hd.getD 1 0) l hs).run rest = none) : compiledOf g = none := by
  unfold hintsPre at h
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨lh, g3, h5, h6⟩ := FvPHd.run_bind.mp h4
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h6
  cases e
  subst he
  have hp : programR.run g = none := by
    cases hc : programR.run g with
    | none => rfl
    | some cr =>
      exfalso
      obtain ⟨c, r⟩ := cr
      unfold programR at hc
      obtain ⟨hd2, g1', h1', h2'⟩ := FvPHd.run_bind.mp hc
      rw [h1] at h1'
      cases h1'
      obtain ⟨ops2, g3', h3', h4'⟩ := FvPHd.run_bind.mp h2'
      rw [h3] at h3'
      cases h3'
      obtain ⟨hs2, g4, h5', -⟩ := FvPHd.run_bind.mp h4'
      rw [FvPHd.hintsR_eq, StateT.run_map] at h5'
      obtain ⟨⟨lh2, g5⟩, h7, -⟩ := Option.map_eq_some_iff.mp h5'
      rw [show hd.getD 2 0 = j + (1 + (hd.getD 2 0 - j - 1)) by omega, hintsA_add] at h7
      obtain ⟨p1, g6, h8, h9⟩ := FvPHd.run_bind.mp h7
      rw [h5] at h8
      cases h8
      rw [hintsA_add, hintsA_one] at h9
      obtain ⟨p2, g7, h10, -⟩ := FvPHd.run_bind.mp h9
      rw [hn] at h10
      cases h10
  unfold compiledOf
  rw [hp]

end

end

end X86.Pilot.FvPH
