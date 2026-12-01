module

public import X86.Auto.ViewPieces
public import X86.Auto.HintsV

/-!
# A callee's hints views as pieces of the caller's cells

Meant for X86/Auto: `HintsV.pieces` takes a callee's owned and read-only cells as pieces `(i, o, l)` (`l` bytes at
offset `o` of cell `i` of the caller's owned cells, the hints' cells and the read-only cells, in that order), several
of them in one cell, by one decision (`piecesOk`) in which the hints' cells are pieces of themselves (`hcP`): the same
hints, the cells separated as the callee needs. `HintsV.sub` matches each callee cell into a distinct caller cell.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot
open X86.Pilot.ADCallees (Strm)

@[expose] public section

/-- The hints' cells (`hc`, after `n` owned cells) as pieces of themselves. -/
def hcP (n : Nat) (hc : List Rng) : List (Nat × Nat × Nat) :=
  (List.range hc.length).map fun j => (n + j, 0, (hc.getD j (0, 0)).2)

theorem pc_hc (own hc ro : List Rng) : (hcP own.length hc).map (pc (own ++ hc ++ ro)) = hc := by
  refine List.ext_getElem (by simp [hcP]) fun j h1 h2 => ?_
  have h3 : j < hc.length := h2
  simp only [hcP, List.getElem_map, List.getElem_range, pc]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem h3]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]

theorem pwB_append {α : Type} (f : α → α → Bool) (l1 l2 : List α) :
    pwB f (l1 ++ l2) = (pwB f l1 && l1.all (fun a => l2.all (f a)) && pwB f l2) := by
  induction l1 with
  | nil => simp [pwB]
  | cons a l ih =>
    simp only [List.cons_append, pwB, List.all_append, ih, List.all_cons]
    cases h1 : l.all (f a) <;> cases h2 : l2.all (f a) <;> simp

theorem pwB_of_pairwise {α : Type} {f : α → α → Bool} :
    ∀ {l : List α}, l.Pairwise (fun a b => f a b = true) →
    pwB f l = true
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [pwB, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun b hb => h1 b hb, pwB_of_pairwise h2⟩

theorem mem_hcP {n : Nat} {hc : List Rng} {p : Nat × Nat × Nat} (h : p ∈ hcP n hc) :
    ∃ j < hc.length, p = (n + j, 0, (hc.getD j (0, 0)).2) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem pwB_hcP (n : Nat) (hc : List Rng) : pwB pcAp (hcP n hc) = true := by
  refine pwB_of_pairwise ?_
  unfold hcP
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {i j} (h : i ≠ j) => ?_) (List.nodup_range (n := hc.length))
  simp only [pcAp, Bool.or_eq_true, bne_iff_ne, ne_eq]
  exact .inl (.inl fun e => h (Nat.add_left_cancel e))

/-- **The hints' cells as extra pieces** keep a decided list of pieces of the other cells decided: the owned pieces
`P` in the first `n` cells, the read-only pieces `Q` in those or past the hints' cells (`hc`), `ns` the cells' sizes. -/
theorem piecesOk_hc {ns : List Nat} {n : Nat} {hc : List Rng} (hns : ∀ j < hc.length,
  ns.getD (n + j) 0 = (hc.getD j (0, 0)).2)
    (hlen : n + hc.length ≤ ns.length) (hpos : ∀ r ∈ hc, 0 < r.2) {P Q : List (Nat × Nat × Nat)}
    (hP : ∀ p ∈ P, p.1 < n) (hQ : ∀ q ∈ Q, q.1 < n ∨ n + hc.length ≤ q.1)
    (h : piecesOk ns n P Q = true) : piecesOk ns (n + hc.length) (P ++ hcP n hc) Q = true := by
  simp only [piecesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append, pwB_append, pwB_hcP]
    at h ⊢
  obtain ⟨⟨⟨hin, hown⟩, hpw⟩, hro⟩ := h
  have hpP : ∀ p ∈ P, ∀ q ∈ hcP n hc, pcAp p q = true := fun p hp q hq => by
    obtain ⟨j, hj, rfl⟩ := mem_hcP hq
    have := hP p hp
    simp only [pcAp, Bool.or_eq_true, bne_iff_ne, ne_eq]
    exact .inl (.inl fun e => by omega)
  have hpQ : ∀ q ∈ hcP n hc, ∀ r ∈ Q, pcAp q r = true := fun q hq r hr => by
    obtain ⟨j, hj, rfl⟩ := mem_hcP hq
    have := hQ r hr
    simp only [pcAp, Bool.or_eq_true, bne_iff_ne, ne_eq]
    exact .inl (.inl fun e => by omega)
  refine ⟨⟨⟨fun p hp => ?_, fun p hp => ?_⟩, ?_⟩, fun p hp r hr => ?_⟩
  · rcases hp with (hp | hp) | hp
    · exact hin p (Or.inl hp)
    · obtain ⟨j, hj, rfl⟩ := mem_hcP hp
      have := hns j hj
      refine ⟨⟨by omega, by dsimp only; omega⟩, hpos _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact List.getElem_mem hj)⟩
    · exact hin p (Or.inr hp)
  · rcases hp with hp | hp
    · have := hown p hp
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_hcP hp
      show n + j < n + hc.length
      omega
  · exact ⟨⟨hpw, fun a ha b hb => hpP a ha b hb⟩, trivial⟩
  · rcases hp with hp | hp
    · exact hro p hp r hr
    · exact hpQ p hp r hr

section
variable [AllocModel] {d : DataMem} {own ro : List Rng} {v : BitVec 64} {hs : List Strm}

/-- **A callee's hints views as pieces of the caller's cells**: owned pieces `P` and read-only pieces `Q`, decided
(`piecesOk`) with the hints' cells kept as they are. -/
theorem HintsV.pieces (hV : HintsV d own ro v hs) {P Q : List (Nat × Nat × Nat)}
    (hok : piecesOk ((own ++ hintsCells d v hs ++ ro).map (·.2)) (own.length + (hintsCells d v hs).length)
      (P ++ hcP own.length (hintsCells d v hs)) Q = true) :
    HintsV d (P.map (pc (own ++ hintsCells d v hs ++ ro))) (Q.map (pc (own ++ hintsCells d v hs ++ ro))) v hs := by
  have h := hV.sep.pieces (ns := (own ++ hintsCells d v hs ++ ro).map (·.2)) rfl (by simp) hok
  rw [List.map_append, pc_hc] at h
  exact ⟨h, hV.hat⟩

/-- **The pieces with the hints' cells handled**: the owned pieces `P` in the owned cells, the read-only pieces `Q` in
them or past the hints' cells; only `piecesOk` over the other cells is left. -/
theorem HintsV.pieces' (hV : HintsV d own ro v hs) {P Q : List (Nat × Nat × Nat)}
    (hP : ∀ p ∈ P, p.1 < own.length)
    (hQ : ∀ q ∈ Q, q.1 < own.length ∨ own.length + (hintsCells d v hs).length ≤ q.1)
    (hok : piecesOk ((own ++ hintsCells d v hs ++ ro).map (·.2)) own.length P Q = true) :
    HintsV d (P.map (pc (own ++ hintsCells d v hs ++ ro))) (Q.map (pc (own ++ hintsCells d v hs ++ ro))) v hs := by
  refine hV.pieces (piecesOk_hc ?_ (by simp) (fun r hr => ?_) hP hQ hok)
  · intro j hj
    have e : (own ++ hintsCells d v hs ++ ro).map (·.2) =
        own.map (·.2) ++ (hintsCells d v hs).map (·.2) ++ ro.map (·.2) := by simp
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp), List.getElem?_map, List.getElem?_eq_getElem hj]
    simp [List.getElem?_eq_getElem hj]
  · exact Nat.pos_of_ne_zero (mem_hintsCells.mp hr).2

omit [AllocModel] in
theorem piecesOk_mono {ns : List Nat} {n n' : Nat} {P Q : List (Nat × Nat × Nat)} (h : piecesOk ns n P Q = true)
    (hn : n ≤ n') : piecesOk ns n' P Q = true := by
  simp only [piecesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨h1, fun p hp => by have := h2 p hp; omega⟩, h3⟩, h4⟩

/-- **A callee's cells with no hints** as pieces of the caller's cells (the hints' cells among them, if needed). -/
theorem HintsV.sepPieces (hV : HintsV d own ro v hs) {P Q : List (Nat × Nat × Nat)}
    (hok : piecesOk ((own ++ hintsCells d v hs ++ ro).map (·.2)) own.length P Q = true) :
    Sep d (P.map (pc (own ++ hintsCells d v hs ++ ro))) (Q.map (pc (own ++ hintsCells d v hs ++ ro))) :=
  hV.sep.pieces (ns := (own ++ hintsCells d v hs ++ ro).map (·.2)) (no := own.length + (hintsCells d v
    hs).length) rfl (by simp)
    (piecesOk_mono hok (by omega))

end

end

end X86.Auto.V
