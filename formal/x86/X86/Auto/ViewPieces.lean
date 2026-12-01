module

public import X86.Auto.ViewAt

/-!
# A callee's cells as pieces of the caller's, by a decision

`Sep.sub` matches each callee cell into its own caller cell (owned ones injectively). A callee whose cells are pieces
of one caller cell (`find_first`'s window, captures and words all in its caller's frame; a `memcpy` from one part of
the frame to another) takes `Sep.pieces`: each callee cell `(i, o, l)` is `l` bytes at offset `o` of caller cell `i`
(`pc`), the owned ones from owned cells, and every two that share a cell apart by their offsets: one decision
(`piecesOk`) over the indices, offsets and the caller cells' sizes. `Sep.congr` then rewrites the cells into the
callee's terms.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- Piece `(i, o, l)` of cells `L`: `l` bytes at offset `o` of cell `i`. -/
def pc (L : List Rng) (p : Nat × Nat × Nat) : Rng := (((L[p.1]?).map (·.1)).getD 0 + BitVec.ofNat 64 p.2.1, p.2.2)

/-- Two pieces apart by their places: other cells, or disjoint offsets of one. -/
def pcAp (p q : Nat × Nat × Nat) : Bool :=
  p.1 != q.1 || decide (p.2.1 + p.2.2 ≤ q.2.1) || decide (q.2.1 + q.2.2 ≤ p.2.1)

/-- Every pair of a list. -/
def pwB {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (f a) && pwB f l

/-- Owned pieces `P` (from the first `no` cells) and read-only pieces `Q` of cells of sizes `ns`: inside their cells,
nonempty, apart (`pcAp`) pairwise among `P` and from every piece of `Q`. -/
def piecesOk (ns : List Nat) (no : Nat) (P Q : List (Nat × Nat × Nat)) : Bool :=
  (P ++ Q).all (fun p => decide (p.1 < ns.length) && decide (p.2.1 + p.2.2 ≤ ns.getD p.1 0) && decide (0 < p.2.2)) &&
    P.all (fun p => decide (p.1 < no)) && pwB pcAp P && P.all fun p => Q.all (pcAp p)

theorem pwB_pairwise {α : Type} {f : α → α → Bool} {R : α → α → Prop} (hR : ∀ a b, f a b = true → R a b) :
    ∀ {l : List α}, pwB f l = true → l.Pairwise R
  | [], _ => .nil
  | a :: l, h => by
    simp only [pwB, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons (fun b hb => hR a b (h.1 b hb)) (pwB_pairwise hR h.2)

/-- Two pieces of one non-wrapping cell at disjoint offsets: apart. -/
theorem ap_offs {x : BitVec 64} {n a b l1 l2 : Nat} (hnw : NoWrap x n) (h1 : a + l1 ≤ n) (h2 : b + l2 ≤ n)
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hd : a + l1 ≤ b ∨ b + l2 ≤ a) :
    Ap (x + BitVec.ofNat 64 a, l1) (x + BitVec.ofNat 64 b, l2) := by
  unfold NoWrap at hnw
  refine .inr (.inr ?_)
  show (x + BitVec.ofNat 64 a).toNat + l1 ≤ (x + BitVec.ofNat 64 b).toNat ∨
    (x + BitVec.ofNat 64 b).toNat + l2 ≤ (x + BitVec.ofNat 64 a).toNat
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [AllocModel] {d : DataMem} {own ro : List Rng}

/-- A piece inside its cell. -/
theorem Sep.pcIn (h : Sep d own ro) {p : Nat × Nat × Nat} (hp : p.1 < (own ++ ro).length)
    (ho : p.2.1 + p.2.2 ≤ ((own ++ ro).map (·.2)).getD p.1 0) (hl : 0 < p.2.2) :
    WIn (own ++ ro) p.1 (pc (own ++ ro) p) := by
  refine ⟨(own ++ ro)[p.1], List.getElem?_eq_getElem hp, ?_⟩
  have hn := h.nw _ (List.getElem_mem hp)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp] at ho
  unfold pc
  rw [List.getElem?_eq_getElem hp]
  exact wi_off hn ho hl

/-- Two pieces apart (`pcAp`), the first from an owned cell. -/
theorem Sep.apPc (h : Sep d own ro) {p q : Nat × Nat × Nat} (hp : p.1 < own.length) (hq : q.1 < (own ++ ro).length)
    (hpo : p.2.1 + p.2.2 ≤ ((own ++ ro).map (·.2)).getD p.1 0)
    (hqo : q.2.1 + q.2.2 ≤ ((own ++ ro).map (·.2)).getD q.1 0)
    (hpl : 0 < p.2.2) (hql : 0 < q.2.2) (hpq : pcAp p q = true) : Ap (pc (own ++ ro) p) (pc (own ++ ro) q) := by
  have hp' : p.1 < (own ++ ro).length := by rw [List.length_append]; omega
  obtain ⟨X, hX, hwx⟩ := h.pcIn hp' hpo hpl
  obtain ⟨Y, hY, hwy⟩ := h.pcIn hq hqo hql
  simp only [pcAp, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpq
  by_cases he : p.1 = q.1
  · have hd : p.2.1 + p.2.2 ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ p.2.1 := by
      rcases hpq with (h' | h') | h'
      · exact absurd he h'
      · exact .inl h'
      · exact .inr h'
    obtain ⟨i, a, l1⟩ := p
    obtain ⟨j, b, l2⟩ := q
    dsimp only at he hd hpo hqo hp' hpl hql ⊢
    subst he
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp'] at hpo hqo
    unfold pc
    rw [List.getElem?_eq_getElem hp']
    exact ap_offs (h.nw _ (List.getElem_mem hp')) hpo hqo hpl hql hd
  · have hX' : own[p.1]? = some X := by rwa [List.getElem?_append_left hp] at hX
    exact ap_wi hwx hwy (h.ap_idx hX' hY he)

/-- **A callee's cells as pieces of the caller's** (`piecesOk`, decided). -/
theorem Sep.pieces (h : Sep d own ro) {ns : List Nat} {no : Nat} (hns : (own ++ ro).map (·.2) = ns)
    (hno : own.length = no) {P Q : List (Nat × Nat × Nat)} (hok : piecesOk ns no P Q = true) :
    Sep d (P.map (pc (own ++ ro))) (Q.map (pc (own ++ ro))) := by
  subst hns hno
  simp only [piecesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_map] at hok
  obtain ⟨⟨⟨hin, hown⟩, hpw⟩, hro⟩ := hok
  have hw : ∀ c ∈ P.map (pc (own ++ ro)) ++ Q.map (pc (own ++ ro)), ∃ j, WIn (own ++ ro) j c := fun c hc => by
    rw [← List.map_append, List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hin p hp
    exact ⟨p.1, h.pcIn h1 h2 h3⟩
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hw c hc
    exact (h.wIn hj).1
  · obtain ⟨j, hj⟩ := hw c hc
    exact (h.wIn hj).2.1
  · obtain ⟨j, hj⟩ := hw c hc
    exact (h.wIn hj).2.2
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (pwB_pairwise (R := fun p q => pcAp p q = true) (fun _ _ h => h) hpw)
    intro p q hp hq hpq
    obtain ⟨⟨_, h2⟩, h3⟩ := hin p (List.mem_append_left _ hp)
    obtain ⟨⟨h1', h2'⟩, h3'⟩ := hin q (List.mem_append_left _ hq)
    exact h.apPc (hown p hp) h1' h2 h2' h3 h3' hpq
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨_, h2⟩, h3⟩ := hin p (List.mem_append_left _ hp)
    obtain ⟨⟨h1', h2'⟩, h3'⟩ := hin q (List.mem_append_right _ hq)
    exact h.apPc (hown p hp) h1' h2 h2' h3 h3' (hro p hp q hq)

theorem Sep.congr {own' ro' : List Rng} (h : Sep d own ro) (ho : own = own') (hr : ro = ro') : Sep d own' ro' :=
  ho ▸ hr ▸ h

end

end

end X86.Auto.V
