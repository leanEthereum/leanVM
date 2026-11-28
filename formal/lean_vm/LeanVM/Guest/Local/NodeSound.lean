/-
  LeanVM.Guest.Local.NodeSound

  The local check's justification nodes: each node's known cell holds once the offsets its point
  dominates have run.
-/

module

public import LeanVM.Guest.Local.CodeSound

/-!
# Known cells from justification nodes

A justification node (`NodeRec`) names a cell's known word (`CellIs o sym`) and how it was made:
a `SET` that ran, the entry environment, a bounce, a product of a known frame address by a known
power of `g` (a frame address stepped by `MUL`s), `main`'s power of `g` as its frame. `nodeOk`
checks each against the code's lanes and its children, which come first. Its fact holds once its
point `pt` has run: `RanBy D Hd p`, every offset `w ≤ p` whose block's range holds `p` holds
(`domBy w p`). Dominance is transitive (`ranBy_of_domBy`: a child's point dominated by the node's,
the offsets dominating the child's point dominate the node's), so by induction on the node index
every node whose point ran holds its fact (`node_cellIs`), and every node the block `[cs, ce)` may
read (`nodeAt`) holds under `BlockHolds` (`nodeAt_cellIs`, the hypothesis `hN` of
`baseAt_cellIs`), so an atom of a block the walk passed holds (`atomOk_holds_block`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- Every offset that ran by the time the run passed `p` satisfies `Hd`: `w ≤ p`, `w`'s block's
range holding `p`. -/
def RanBy (D : LCert) (Hd : ℕ → Prop) (p : ℕ) : Prop :=
  ∀ w, w < D.lay.n → w ≤ p → p < laneCe (D.lane w) → Hd w

end

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry : ℕ}

theorem node_def (k : ℕ) : NodeRec.ofNat (Packed.RTree.get nodeW nodeC D.hn D.nodes k) = D.node k := rfl

theorem domBy_spec {w p : ℕ} (h : D.domBy w p = true) : w < D.lay.n ∧ w ≤ p ∧ p < laneCe (D.lane w) := by
  simp only [LCert.domBy, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- An offset whose block's range holds `y`'s holds the range of `y`'s block. -/
theorem lane_sub (hY : D.lay.ok = true) (hD : D.LanesSpec code) {w y : ℕ} (hw : w < D.lay.n) (hy : y < D.lay.n)
    (hwy : w ≤ y) (hyw : y < laneCe (D.lane w)) :
    laneCs (D.lane w) ≤ laneCs (D.lane y) ∧ laneCe (D.lane y) ≤ laneCe (D.lane w) := by
  obtain ⟨rw, hrw, -, hcsw, hcew⟩ := lane_run hD (by rw [← hD.1]; exact hw)
  obtain ⟨ry, hry, -, hcsy, hcey⟩ := lane_run hD (by rw [← hD.1]; exact hy)
  have hin : D.lay.InRange (D.lay.run rw).b y :=
    ⟨(Layout.run_range hY hrw).1.trans hwy, hcew ▸ hyw⟩
  have := Layout.run_sub hY hry hin (Layout.run_facts hY hrw.1).2.2.1
  rw [hcsw, hcew, hcsy, hcey]
  exact this

/-- **Dominance is transitive.** -/
theorem ranBy_of_domBy (hY : D.lay.ok = true) (hD : D.LanesSpec code) {Hd : ℕ → Prop} {p a : ℕ}
    (hR : RanBy D Hd p) (h : D.domBy a p = true) : RanBy D Hd a := by
  obtain ⟨ha, hap, hpa⟩ := domBy_spec h
  intro w hw hwa hace
  have := lane_sub hY hD hw ha hwa hace
  exact hR w hw (by omega) (by omega)

theorem sym_two {r : NodeRec} (h : r.st = 2) : r.sym = .fpg r.e := by
  simp [NodeRec.sym, symOfNat, h]

theorem sym_one {r : NodeRec} (h : r.st = 1) : r.sym = .gp r.e := by
  simp [NodeRec.sym, symOfNat, h]

/-- **A known cell's node whose point ran holds its fact**, the nodes checked. -/
theorem node_cellIs (hY : D.lay.ok = true) (hD : D.LanesSpec code) {F : Exec.Facts} (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true) :
    ∀ k, k < D.nn → (D.node k).tag < tagIns →
      ((D.node k).tag = tagEntry ∨ RanBy D (OffHolds L fp entry code) (D.node k).pt) →
      CellIs L fp (D.node k).o (D.node k).sym := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk htag hpt
  have h := Layout.allBelow_iff.1 hn k hk
  have child : ∀ j, j < k → D.childAt (D.node j) (D.node k).pt = true → (D.node k).tag = tagEntry ∨
      RanBy D (OffHolds L fp entry code) (D.node k).pt → (D.node k).tag ≠ tagEntry →
      CellIs L fp (D.node j).o (D.node j).sym := by
    intro j hj hc hpt' hne
    simp only [LCert.childAt, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
    obtain ⟨htj, hc⟩ := hc
    refine ih j hj (by omega) htj ?_
    rcases hc with hc | hc
    · exact .inl hc
    · exact .inr (ranBy_of_domBy hY hD (hpt'.resolve_left hne) hc)
  have ran : (D.node k).tag ≠ tagEntry → ∀ w, D.domBy w (D.node k).pt = true → OffHolds L fp entry code w := by
    intro hne w hw
    obtain ⟨h1, h2, h3⟩ := domBy_spec hw
    exact hpt.resolve_left hne w h1 h2 h3
  have code_at : ∀ w, D.domBy w (D.node k).pt = true → code[w]? = some (insOf (D.lane w)) := by
    intro w hw
    exact lane_code hD (by rw [← hD.1]; exact (domBy_spec hw).1)
  unfold LCert.nodeOk at h
  simp only [seqN_eq, node_def, Bool.cond_eq_ite, Nat.beq_eq] at h
  obtain ⟨r, hr⟩ : ∃ r, D.node k = r := ⟨_, rfl⟩
  simp only [hr] at h hpt ran code_at child htag ⊢
  split_ifs at h with h0 h1 h2 h3 h4
  rotate_left 5
  all_goals try (exfalso; unfold tagSet tagEntry tagBounce tagMulFpg tagMain tagIns at *; omega)
  · -- a `SET`
    have hne : r.tag ≠ tagEntry := by rw [h0]; decide
    rw [Bool.and_eq_true] at h
    obtain ⟨hd, hm⟩ := h
    have hO := ran hne _ hd
    have hc := code_at _ hd
    split at hm
    · rename_i o k0 k1 hins
      rw [Bool.and_eq_true, Nat.beq_eq] at hm
      obtain ⟨rfl, hm⟩ := hm
      split at hm
      · rename_i s hs
        rw [← Sym.beq_eq hm]
        exact cellIs_of_off hF hO (hins ▸ hc) hs
      · exact absurd hm Bool.false_ne_true
    · exact absurd hm Bool.false_ne_true
  · -- an entry fact
    split at h
    · rename_i s hs
      rw [← Sym.beq_eq h]
      exact henv _ _ hs
    · exact absurd h Bool.false_ne_true
  · -- a bounce
    have hne : r.tag ≠ tagEntry := by rw [h2]; decide
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hst, he⟩, hd1⟩, hd2⟩, hm⟩ := h
    have hO1 := ran hne _ hd1
    have hO2 := ran hne _ hd2
    have hc1 := code_at _ hd1
    have hc2 := code_at _ hd2
    split at hm
    · rename_i hh x hh' f hi1 hi2
      simp only [Bool.and_eq_true, Nat.beq_eq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rw [hi1] at hc1
      rw [hi2] at hc2
      rw [sym_two hst, he]
      exact cellIs_bounce (hO1 _ hc1) (hO2 _ hc2)
    · exact absurd hm Bool.false_ne_true
  · -- a product of a frame address by a power of `g`
    have hne : r.tag ≠ tagEntry := by rw [h3]; decide
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hst⟩, hast⟩, hbst⟩, he⟩, hd⟩, hca⟩, hcb⟩, hm⟩ := h
    have hO := ran hne _ hd
    have hc := code_at _ hd
    have ha := child _ hn1 hca hpt hne
    have hb := child _ hn2 hcb hpt hne
    rw [sym_two hast] at ha
    rw [sym_one hbst] at hb
    split at hm
    · rename_i x y z hins
      simp only [Bool.and_eq_true, Nat.beq_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
      rw [hins] at hc
      rw [sym_two hst, he]
      exact cellIs_mulFpg (pc := entry + r.w1) (hO _ hc) ha hb
    · exact absurd hm Bool.false_ne_true
  · -- `main`'s power of `g`
    have hne : r.tag ≠ tagEntry := by rw [h4]; decide
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hf1, hn1⟩, hst⟩, hast⟩, he⟩, ho⟩, hca⟩ := h
    have ha := child _ hn1 hca hpt hne
    rw [sym_one hast, he, ho] at ha
    rw [sym_two hst]
    exact cellIs_main (hfp hf1) ha

/-- **An atom node whose point ran holds its atom** (`atomOf`): an instruction that ran, a copy, an
equality, a range check, the nodes checked. -/
theorem node_atom (hY : D.lay.ok = true) (hD : D.LanesSpec code) {F : Exec.Facts} (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    (hκ : κ ≤ 32) (he : D.entry = entry) {k : ℕ} (hk : k < D.nn) {a : Exec.Atom}
    (ha : D.atomOf (D.node k) = some a) (hpt : RanBy D (OffHolds L fp entry code) (D.node k).pt) : a.Holds L fp := by
  have h := Layout.allBelow_iff.1 hn k hk
  have ran : ∀ w, D.domBy w (D.node k).pt = true → OffHolds L fp entry code w := fun w hw ↦ by
    obtain ⟨h1, h2, h3⟩ := domBy_spec hw
    exact hpt w h1 h2 h3
  have code_at : ∀ w, D.domBy w (D.node k).pt = true → code[w]? = some (insOf (D.lane w)) := fun w hw ↦
    lane_code hD (by rw [← hD.1]; exact (domBy_spec hw).1)
  have child : ∀ j, j < k → D.childAt (D.node j) (D.node k).pt = true → CellIs L fp (D.node j).o (D.node j).sym := by
    intro j hj hc
    simp only [LCert.childAt, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
    exact node_cellIs hY hD hF henv hfp hn j (by omega) hc.1 (hc.2.imp_right (ranBy_of_domBy hY hD hpt))
  unfold LCert.nodeOk at h
  unfold LCert.atomOf at ha
  simp only [seqN_eq, node_def, Bool.cond_eq_ite, Nat.beq_eq] at h ha
  obtain ⟨r, hr⟩ : ∃ r, D.node k = r := ⟨_, rfl⟩
  simp only [hr] at h ha ran code_at child ⊢
  split_ifs at ha with h5 h6 h7 h8
  · -- an instruction that ran
    obtain rfl := Option.some.inj ha
    simp (config := { decide := true }) only [h5, tagSet, tagEntry, tagBounce, tagMulFpg, tagMain, tagIns, ↓reduceIte] at h
    rw [he]
    exact witAtom_holds (ran _ h _ (code_at _ h))
  · -- a copy: `MUL` by a cell known `1`
    obtain rfl := Option.some.inj ha
    simp (config := { decide := true }) only [h6, tagSet, tagEntry, tagBounce, tagMulFpg, tagMain, tagIns, tagCopy, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨hn1, hd⟩, hca⟩, ⟨hst, he0⟩, hm⟩ := h
    have hc := child _ hn1 hca
    rw [sym_one hst, he0] at hc
    have hO := ran _ hd _ (code_at _ hd)
    split at hm
    · rename_i x y z hins
      rw [hins] at hO
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hm
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hm
      · obtain ⟨vX, vY, hX, hY, hZ⟩ := hO
        unfold CellIs at hc
        obtain rfl := Option.some.inj (hY.symm.trans hc)
        refine ⟨vX, hX, ?_⟩
        rw [hZ]
        simp [Sym.val, addressOfIndex]
      · obtain ⟨vX, vY, hX, hY, hZ⟩ := hO
        unfold CellIs at hc
        obtain rfl := Option.some.inj (hX.symm.trans hc)
        refine ⟨vY, hY, ?_⟩
        rw [hZ]
        simp [Sym.val, addressOfIndex]
    · exact absurd hm Bool.false_ne_true
  · -- an equality: `XOR` into a cell known `0`
    obtain rfl := Option.some.inj ha
    simp (config := { decide := true }) only [h7, tagSet, tagEntry, tagBounce, tagMulFpg, tagMain, tagIns, tagCopy, tagEq, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨hn1, hd⟩, hca⟩, hst, hm⟩ := h
    have hc := child _ hn1 hca
    have hO := ran _ hd _ (code_at _ hd)
    split at hm
    · rename_i x y z hins
      rw [hins] at hO
      simp only [Bool.and_eq_true, Nat.beq_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
      obtain ⟨vX, vY, hX, hY, hZ⟩ := hO
      have hz : (D.node r.n1).sym = .zero := by simp [NodeRec.sym, symOfNat, hst]
      unfold CellIs at hc
      rw [hz, hZ] at hc
      exact ⟨vX, hX, by rw [hY, eq_of_add_eq_zero (Option.some.inj hc)]⟩
    · exact absurd hm Bool.false_ne_true
  · -- a range check
    split at ha
    · rename_i x y z hins2
      obtain rfl := Option.some.inj ha
      simp (config := { decide := true }) only [h8, tagSet, tagEntry, tagBounce, tagMulFpg, tagMain, tagIns, tagCopy, tagEq, tagRange, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨⟨⟨hn1, hd1⟩, hca⟩, ⟨⟨⟨⟨hst, hlt⟩, hre⟩, hd2⟩, hd3⟩, hm⟩ := h
      have hc := child _ hn1 hca
      rw [sym_one hst] at hc
      have hO1 := ran _ hd1 _ (code_at _ hd1)
      have hO2 := ran _ hd2 _ (code_at _ hd2)
      have hO3 := ran _ hd3 _ (code_at _ hd3)
      rw [hins2] at hm hO2
      split at hm
      · rename_i x1 t1 x2 y2 z2 y3 t2 hi1 hi2 hi3
        cases hi2
        simp only [Bool.and_eq_true, Nat.beq_eq] at hm
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hm
        rw [hi1] at hO1
        rw [hi3] at hO3
        rw [hre]
        exact range_holds (pc1 := entry + r.w2) hκ hO1 hO2 hO3 hc hlt
      · exact absurd hm Bool.false_ne_true
    · exact absurd ha (by simp)

/-- **A node a block's atoms may read holds its fact**, under `BlockHolds`. -/
theorem nodeAt_cellIs (hY : D.lay.ok = true) (hD : D.LanesSpec code) {F : Exec.Facts} (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    {cs ce : ℕ} (hB : BlockHolds D.lay (OffHolds L fp entry code) cs ce) {k : ℕ} {n : NodeRec}
    (h : D.nodeAt k cs ce = some n) : CellIs L fp n.o n.sym := by
  unfold LCert.nodeAt at h
  simp only [seqN_eq, Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq,
    Nat.ble_eq] at h
  split_ifs at h with hc
  cases h
  obtain ⟨⟨hk, htag⟩, hc⟩ := hc
  apply node_cellIs (entry := entry) hY hD hF henv hfp hn k hk (by simpa only [node_def] using htag)
  rcases hc with hc | ⟨⟨hpt, hcs1, hcs2⟩, hce⟩
  · exact .inl hc
  simp only [node_def] at hpt hcs1 hcs2 hce
  right
  intro w hw hwp hpw
  have hs := lane_sub hY hD hw hpt hwp hpw
  obtain ⟨rw, hrw, -, hcsw, hcew⟩ := lane_run hD (by rw [← hD.1]; exact hw)
  exact hB w rw hrw ⟨by rw [← hcsw]; omega, by rw [← hcew]; omega⟩ (by omega)

/-- **An atom of a block the walk passed holds**: its witnesses and the nodes it reads, all
offsets the block's atoms may rest on having run (`BlockHolds`), the lanes, the layout and the
nodes checked. -/
theorem atomOk_holds_block (hY : D.lay.ok = true) (hD : D.LanesSpec code) {F : Exec.Facts} (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    {cs ce : ℕ} (hce : ce ≤ code.length) (hB : BlockHolds D.lay (OffHolds L fp entry code) cs ce)
    {r : AtomRec} {a : Core.Atom} (h : D.atomOk F r cs ce a = true) :
    a.Holds L.read (fun v ↦ wd L fp (D.cellAt v)) :=
  atomOk_holds hF (fun _ _ hk ↦ nodeAt_cellIs hY hD hF henv hfp hn hB hk) (witsHold_of hD hce hB r) h

end

end LeanVM.Guest.Local
