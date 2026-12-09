module

public import LeanVM.Guest.Mode.KInvLive

/-!
# A memory's tokens below a token map

`TMem P τ m`: a cell of `m` holding a token `w` holds `τ`'s, `w` satisfying `P`; a written cell holds none in
`τ`; the cells of a class one in `τ`. Each memory operation keeps it when what it writes is typed by `τ`: a
`put` to a cell `τ` gives no token (`TMem.put`), a link or a copy between cells `τ` gives one token or none
(`TMem.link`, `TMem.copy`, `TMem.store`), a token `j` to a cell `τ` gives `j` (`TMem.putToken`).
-/

namespace LeanVM.Guest.Mode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-- **A memory's tokens below `τ`**, each satisfying `P`. -/
structure TMem (P : ℕ → Prop) (τ : ℕ → Option ℕ) (m : Mem) : Prop where
  tok : ∀ c w, m.tokenOf c = some w → P w ∧ τ c = some w
  data : ∀ c, m.written c = true → τ c = none
  cls : ∀ x y, SameCls m x y → τ x = τ y

/-! ## What a memory operation changes -/

theorem Mem.put_tags {m m' : Mem} {c : ℕ} {v : E} (e : m.put c v = .ok m') : m'.tags = m.tags := by
  have h1 : (m.ensure c).tags = m.tags := rfl
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at e h1
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; exact h1
  · split at e
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
  · simp only [pure_ok] at e; subst e
    rw [Mem.setCell_tags]; exact h1

/-- A `put` gives no cell a token. -/
theorem Mem.put_tokenOf_back {m m' : Mem} {c d w : ℕ} {v : E} (e : m.put c v = .ok m')
    (hd : m'.tokenOf d = some w) : m.tokenOf d = some w := by
  rw [Mem.tokenOf_eq, Mem.put_tags e] at hd
  rw [Mem.tokenOf_eq]
  rcases Mem.put_cellOf (d := d) e with h | ⟨-, h⟩
  · rwa [h] at hd
  · rw [h] at hd; cases hd

theorem sameCls_trans {m : Mem} {x y z : ℕ} (h1 : SameCls m x y) (h2 : SameCls m y z) : SameCls m x z := by
  obtain ⟨k, hx, hy⟩ := h1
  obtain ⟨k', hy', hz⟩ := h2
  rw [hy] at hy'
  cases hy'
  exact ⟨_, hx, hz⟩

/-- The cells linked with `a` or `b`, and `a` and `b`. -/
def LGroup (m : Mem) (a b c : ℕ) : Prop := c = a ∨ c = b ∨ SameCls m a c ∨ SameCls m b c

theorem cval_cls_none {vals : Array (Option E)} {cells : Array Cell} {c k : ℕ}
    (h : cval vals (cells[c]?.getD .free) = none) (hk : cells[c]? = some (.cls k)) : (vals[k]?).join = none := by
  rw [hk] at h; exact h

/-- **A link of two unwritten cells** writes nothing, puts in one class only cells of one class before or of
`a`'s and `b`'s, and gives a cell a token only if it held it or is with `a` or `b`, one of which held it. -/
theorem Mem.link_shape {m : Mem} {a b : ℕ} (hm : m.WF) (ht : m.Tidy) (ha : m.get a = none)
    (hb : m.get b = none) :
    (∀ c, (m.link a b).get c = m.get c) ∧
    (∀ x y, SameCls (m.link a b) x y → SameCls m x y ∨ (LGroup m a b x ∧ LGroup m a b y)) ∧
    (∀ c w, (m.link a b).tokenOf c = some w → m.tokenOf c = some w ∨
      (LGroup m a b c ∧ (m.tokenOf a = some w ∨ m.tokenOf b = some w))) := by
  obtain ⟨cells, vals, members, links, used, tags⟩ := m
  set m0 : Mem := ⟨cells, vals, members, links, used, tags⟩ with hm0
  set m1 : Mem := ⟨cells, vals, members, links.push (a, b), max used (max a b + 1), tags⟩
  have hcl : ∀ c, m1.cellOf c = m0.cellOf c := fun _ ↦ rfl
  have hcls : ∀ c i, cells[c]? = some (.cls i) → m0.cellOf c = .cls i := fun c i h ↦ by
    rw [hm0, Mem.cellOf_mk, h]; rfl
  have hwf1 : m1.WF := ⟨fun c k h ↦ hm.cls c k h, fun c h ↦ by
    have : c < used := hm.used c h
    show c < max used (max a b + 1)
    omega⟩
  have hvn : ∀ c i, m0.get c = none → m0.cellOf c = .cls i → (vals[i]?).join = none :=
    fun c i hg hc ↦ by rw [Mem.get_cls hc] at hg; exact hg
  simp only [Mem.link]
  split
  · rename_i i j hi hj
    have hai := hcls a i hi
    have hbj := hcls b j hj
    have hvi := hvn a i ha hai
    have hvj := hvn b j hb hbj
    -- merging class `j` into class `i`, `x` in `i` and `y` in `j`
    have merge : ∀ i j x y, i ≠ j → m0.cellOf x = .cls i → m0.cellOf y = .cls j → (vals[i]?).join = none →
        (vals[j]?).join = none → (LGroup m0 a b x ∧ LGroup m0 a b y) →
        (m0.tokenOf x = m0.tokenOf a ∨ m0.tokenOf x = m0.tokenOf b) →
        (m0.tokenOf y = m0.tokenOf a ∨ m0.tokenOf y = m0.tokenOf b) →
        (∀ c, (m1.merge i j).get c = m0.get c) ∧
        (∀ x y, SameCls (m1.merge i j) x y → SameCls m0 x y ∨ (LGroup m0 a b x ∧ LGroup m0 a b y)) ∧
        (∀ c w, (m1.merge i j).tokenOf c = some w → m0.tokenOf c = some w ∨
          (LGroup m0 a b c ∧ (m0.tokenOf a = some w ∨ m0.tokenOf b = some w))) := by
      intro i j x y hij hx hy hvi hvj ⟨gx, gy⟩ tx ty
      have hmc := Mem.merge_cellOf (m := m1) hij (fun c hc ↦ ht.mem c j hc)
      -- a cell moved from `j` is with `y`, one staying in `i` with `x`
      have gj : ∀ c, m0.cellOf c = .cls j → LGroup m0 a b c := fun c hc ↦ by
        have hyc : SameCls m0 y c := ⟨j, hy, hc⟩
        rcases gy with rfl | rfl | h | h
        · exact Or.inr (Or.inr (Or.inl hyc))
        · exact Or.inr (Or.inr (Or.inr hyc))
        · exact Or.inr (Or.inr (Or.inl (sameCls_trans h hyc)))
        · exact Or.inr (Or.inr (Or.inr (sameCls_trans h hyc)))
      have gi : ∀ c, m0.cellOf c = .cls i → LGroup m0 a b c := fun c hc ↦ by
        have hxc : SameCls m0 x c := ⟨i, hx, hc⟩
        rcases gx with rfl | rfl | h | h
        · exact Or.inr (Or.inr (Or.inl hxc))
        · exact Or.inr (Or.inr (Or.inr hxc))
        · exact Or.inr (Or.inr (Or.inl (sameCls_trans h hxc)))
        · exact Or.inr (Or.inr (Or.inr (sameCls_trans h hxc)))
      have hback : ∀ c k, (m1.merge i j).cellOf c = .cls k →
          (m0.cellOf c = .cls j ∧ k = i) ∨ (m0.cellOf c = .cls k ∧ k ≠ j) := fun c k hc ↦ by
        rw [hmc, hcl] at hc
        split_ifs at hc with h1
        · cases hc; exact Or.inl ⟨h1, rfl⟩
        · exact Or.inr ⟨hc, fun hkj ↦ h1 (hkj ▸ hc)⟩
      have hilt : i < tags.size := by
        rw [show tags.size = vals.size from ht.tsize]; exact hm.cls x i hx
      -- the token of `x`'s class or of `y`'s is `a`'s or `b`'s
      have tokx : ∀ w, (tags[i]?).join = some w → m0.tokenOf a = some w ∨ m0.tokenOf b = some w := fun w hw ↦ by
        have : m0.tokenOf x = some w := by rw [Mem.tokenOf_eq, hx]; exact hw
        rcases tx with e | e <;> rw [e] at this
        · exact Or.inl this
        · exact Or.inr this
      have toky : ∀ w, (tags[j]?).join = some w → m0.tokenOf a = some w ∨ m0.tokenOf b = some w := fun w hw ↦ by
        have : m0.tokenOf y = some w := by rw [Mem.tokenOf_eq, hy]; exact hw
        rcases ty with e | e <;> rw [e] at this
        · exact Or.inl this
        · exact Or.inr this
      refine ⟨fun c ↦ ?_, fun x' y' ⟨k, hx', hy'⟩ ↦ ?_, fun c w hc ↦ ?_⟩
      · rw [Mem.get_eq, Mem.merge_vals, hmc, hcl, Mem.get_eq m0]
        split_ifs with h1
        · rw [h1]; exact hvi.trans hvj.symm
        · rfl
      · rcases hback x' k hx' with ⟨h1, hk1⟩ | ⟨h1, hk1⟩ <;>
          rcases hback y' k hy' with ⟨h2, hk2⟩ | ⟨h2, hk2⟩
        · exact Or.inl ⟨j, h1, h2⟩
        · exact Or.inr ⟨gj _ h1, gi _ (by rw [← hk1]; exact h2)⟩
        · exact Or.inr ⟨gi _ (by rw [← hk2]; exact h1), gj _ h2⟩
        · exact Or.inl ⟨k, h1, h2⟩
      · rw [Mem.tokenOf_eq] at hc
        rcases hc' : (m1.merge i j).cellOf c with _ | _ | k
        · rw [hc'] at hc; cases hc
        · rw [hc'] at hc; cases hc
        rw [hc', Mem.merge_tags] at hc
        have hT : m1.tags = tags := rfl
        rw [hT] at hc
        simp only [ctok, Array.set!_eq_setIfInBounds] at hc
        have hold : ∀ k', m0.cellOf c = .cls k' → (tags[k']?).join = some w → m0.tokenOf c = some w :=
          fun k' h1 h2 ↦ by rw [Mem.tokenOf_eq, h1]; exact h2
        by_cases hkj : k = j
        · rw [hkj, Array.getElem?_setIfInBounds_self] at hc
          split_ifs at hc <;> simp at hc
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hkj)] at hc
        rcases hback c k hc' with ⟨h1, hk⟩ | ⟨h1, -⟩
        · refine Or.inr ⟨gj _ h1, ?_⟩
          rw [hk] at hc
          split_ifs at hc with hti
          · exact tokx w hc
          · rw [Array.getElem?_setIfInBounds_self_of_lt hilt, Option.join_some] at hc
            exact toky w hc
        · by_cases hki : k = i
          · rw [hki] at hc h1
            split_ifs at hc with hti
            · exact Or.inl (hold _ h1 hc)
            · rw [Array.getElem?_setIfInBounds_self_of_lt hilt, Option.join_some] at hc
              exact Or.inr ⟨gi _ h1, toky w hc⟩
          · split_ifs at hc
            · exact Or.inl (hold k h1 hc)
            · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hki)] at hc
              exact Or.inl (hold k h1 hc)
    have gA : LGroup m0 a b a := Or.inl rfl
    have gB : LGroup m0 a b b := Or.inr (Or.inl rfl)
    split_ifs with hij hsz
    · subst hij
      exact ⟨fun _ ↦ rfl, fun x y h ↦ Or.inl h, fun c w h ↦ Or.inl h⟩
    · exact merge i j a b hij hai hbj hvi hvj ⟨gA, gB⟩ (Or.inl rfl) (Or.inr rfl)
    · exact merge j i b a (Ne.symm hij) hbj hai hvj hvi ⟨gB, gA⟩ (Or.inr rfl) (Or.inl rfl)
  · -- `b` joins `a`'s class `i`
    rename_i i hi hn
    have hai := hcls a i hi
    have hvi := hvn a i ha hai
    have hbf : m1.cellOf b = .free := Mem.cellOf_of_get_none hb fun j hj ↦ hn j hj
    refine ⟨fun c ↦ ?_, fun x y ⟨k, hx, hy⟩ ↦ ?_, fun c w hc ↦ ?_⟩
    · rw [Mem.get_eq, Mem.join_cellOf, Mem.join_vals, Mem.get_eq m0]
      split_ifs with h1
      · subst h1; exact hvi.trans (by rw [← Mem.get_eq]; exact hb.symm)
      · rfl
    · rw [Mem.join_cellOf] at hx hy
      have g : ∀ z, (if z = b then Cell.cls i else m1.cellOf z) = .cls k → LGroup m0 a b z ∧ k = i ∨
          (z ≠ b ∧ m0.cellOf z = .cls k) := fun z hz ↦ by
        split_ifs at hz with h1
        · cases hz; exact Or.inl ⟨Or.inr (Or.inl h1), rfl⟩
        · exact Or.inr ⟨h1, hz⟩
      rcases g x hx with ⟨gx, hk1⟩ | ⟨-, h1⟩ <;> rcases g y hy with ⟨gy, hk2⟩ | ⟨-, h2⟩
      · exact Or.inr ⟨gx, gy⟩
      · exact Or.inr ⟨gx, Or.inr (Or.inr (Or.inl ⟨_, hai, by rw [← hk1]; exact h2⟩))⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨_, hai, by rw [← hk2]; exact h1⟩)), gy⟩
      · exact Or.inl ⟨k, h1, h2⟩
    · rw [Mem.tokenOf_eq, Mem.join_tags, Mem.join_cellOf] at hc
      split_ifs at hc with h1
      · subst h1
        exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inl (by rw [Mem.tokenOf_eq, hai]; exact hc)⟩
      · exact Or.inl (by rw [Mem.tokenOf_eq]; exact hc)
  · -- `a` joins `b`'s class `j`
    rename_i j hj hn
    have hbj := hcls b j hj
    have hvj := hvn b j hb hbj
    have haf : m1.cellOf a = .free := Mem.cellOf_of_get_none ha fun i hi ↦ hn i hi
    refine ⟨fun c ↦ ?_, fun x y ⟨k, hx, hy⟩ ↦ ?_, fun c w hc ↦ ?_⟩
    · rw [Mem.get_eq, Mem.join_cellOf, Mem.join_vals, Mem.get_eq m0]
      split_ifs with h1
      · subst h1; exact hvj.trans (by rw [← Mem.get_eq]; exact ha.symm)
      · rfl
    · rw [Mem.join_cellOf] at hx hy
      have g : ∀ z, (if z = a then Cell.cls j else m1.cellOf z) = .cls k → LGroup m0 a b z ∧ k = j ∨
          (z ≠ a ∧ m0.cellOf z = .cls k) := fun z hz ↦ by
        split_ifs at hz with h1
        · cases hz; exact Or.inl ⟨Or.inl h1, rfl⟩
        · exact Or.inr ⟨h1, hz⟩
      rcases g x hx with ⟨gx, hk1⟩ | ⟨-, h1⟩ <;> rcases g y hy with ⟨gy, hk2⟩ | ⟨-, h2⟩
      · exact Or.inr ⟨gx, gy⟩
      · exact Or.inr ⟨gx, Or.inr (Or.inr (Or.inr ⟨_, hbj, by rw [← hk1]; exact h2⟩))⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨_, hbj, by rw [← hk2]; exact h1⟩)), gy⟩
      · exact Or.inl ⟨k, h1, h2⟩
    · rw [Mem.tokenOf_eq, Mem.join_tags, Mem.join_cellOf] at hc
      split_ifs at hc with h1
      · subst h1
        exact Or.inr ⟨Or.inl rfl, Or.inr (by rw [Mem.tokenOf_eq, hbj]; exact hc)⟩
      · exact Or.inl (by rw [Mem.tokenOf_eq]; exact hc)
  · -- a new class of `a` and `b`, without a token
    rename_i hna hnb _
    have haf : m1.cellOf a = .free := Mem.cellOf_of_get_none ha hna
    have hbf : m1.cellOf b = .free := Mem.cellOf_of_get_none hb hnb
    have hau : a < m1.used := by simp only [m1]; omega
    have hbu : b < m1.used := by simp only [m1]; omega
    obtain ⟨-, -, r3, r4, r5, -, -, r8⟩ := Mem.newClass_ok (cs := [a, b]) (tag := none) hwf1
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl) <;> [exact ⟨haf, hau⟩; exact ⟨hbf, hbu⟩])
    have hab : ∀ c, c ∈ [a, b] ↔ c = a ∨ c = b := by simp
    have hnew : ∀ c k, m0.cellOf c = .cls k → k < vals.size := fun c k h ↦ hm.cls c k h
    refine ⟨fun c ↦ ?_, fun x y ⟨k, hx, hy⟩ ↦ ?_, fun c w hc ↦ ?_⟩
    · rw [Mem.get_eq, r4]
      by_cases hc : c ∈ [a, b]
      · rw [r3 c hc]
        have h0 : cval (m1.vals.push none) (.cls m1.vals.size) = none := by simp [cval]
        rw [h0]
        rcases (hab c).mp hc with h | h <;> rw [h]
        · exact ha.symm
        · exact hb.symm
      · rw [r8 c hc, cval_push_none, Mem.get_eq m0]; rfl
    · by_cases hxa : x ∈ [a, b] <;> by_cases hya : y ∈ [a, b]
      · have g : ∀ z, z ∈ [a, b] → LGroup m0 a b z := fun z hz ↦ by
          rcases (hab z).mp hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        exact Or.inr ⟨g x hxa, g y hya⟩
      · rw [r3 x hxa] at hx; rw [r8 y hya, hcl, ← hx] at hy
        exact absurd (hnew y _ hy) (by simp [m1])
      · rw [r3 y hya] at hy; rw [r8 x hxa, hcl, ← hy] at hx
        exact absurd (hnew x _ hx) (by simp [m1])
      · rw [r8 x hxa] at hx; rw [r8 y hya] at hy; exact Or.inl ⟨k, hx, hy⟩
    · rw [Mem.tokenOf_eq, r5] at hc
      by_cases hca : c ∈ [a, b]
      · rw [r3 c hca] at hc
        have h0 : ctok (m1.tags.push none) (.cls m1.vals.size) = none := by
          show (tags.push none)[vals.size]?.join = none
          rw [← (ht.tsize : tags.size = vals.size), Array.getElem?_push_size]; rfl
        rw [h0] at hc; cases hc
      · rw [r8 c hca, hcl] at hc
        refine Or.inl ?_
        rw [Mem.tokenOf_eq]
        rcases h : m0.cellOf c with _ | _ | k
        · rw [h] at hc; cases hc
        · rw [h] at hc; cases hc
        · rw [h] at hc
          have hk : k < tags.size := by rw [show tags.size = vals.size from ht.tsize]; exact hnew c k h
          have hT : m1.tags = tags := rfl
          simp only [ctok, hT, Array.getElem?_push, Nat.ne_of_lt hk, ↓reduceIte] at hc
          exact hc

/-- **A token written** to an unwritten cell `c` without one: nothing written, `c` alone in a new class or its
class tagged. -/
theorem Mem.putToken_shape {m m' : Mem} {c j : ℕ} (hm : m.WF) (ht : m.Tidy) (e : m.putToken c j = .ok m') :
    (∀ d, m'.get d = m.get d) ∧ (∀ x y, SameCls m' x y → SameCls m x y ∨ (x = c ∧ y = c)) ∧
    (∀ d w, m'.tokenOf d = some w → m.tokenOf d = some w ∨ ((d = c ∨ SameCls m c d) ∧ w = j)) := by
  have hwf1 := hm.ensure c
  have hcu : c < (m.ensure c).used := by simp
  have ht1 : (m.ensure c).Tidy := ⟨fun d k h ↦ ht.mem d k h, ht.tsize⟩
  simp only [Mem.putToken] at e
  change (∀ d, m'.get d = (m.ensure c).get d) ∧ (∀ x y, SameCls m' x y → SameCls (m.ensure c) x y ∨ (x = c ∧ y = c)) ∧
    (∀ d w, m'.tokenOf d = some w → (m.ensure c).tokenOf d = some w ∨
      ((d = c ∨ SameCls (m.ensure c) c d) ∧ w = j))
  generalize m.ensure c = m1 at e hwf1 hcu ht1
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  dsimp only at e
  split at e
  · simp at e
  · rename_i k hk
    split_ifs at e
    simp only [pure_ok] at e; subst e
    have hkc : (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf c = .cls k := by
      rw [Mem.cellOf_mk, hk]; rfl
    refine ⟨fun d ↦ rfl, fun x y h ↦ Or.inl h, fun d w hd ↦ ?_⟩
    rw [Mem.tokenOf_eq] at hd ⊢
    change ctok _ ((⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf d) = _ at hd
    rcases hdc : (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf d with _ | _ | k'
    · rw [hdc] at hd; cases hd
    · rw [hdc] at hd; cases hd
    rw [hdc] at hd
    simp only [ctok, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hd ⊢
    split_ifs at hd with h1 h2
    · subst h1; simp at hd; exact Or.inr ⟨Or.inr ⟨k, hkc, hdc⟩, hd.symm⟩
    · simp at hd
    · exact Or.inl hd
  · rename_i hx1 hx2
    have hfree : (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf c = .free := by
      rw [Mem.cellOf_mk]
      cases h : cells[c]? with
      | none => rfl
      | some x => cases x with
        | free => rfl
        | lit w => exact absurd h (hx1 w)
        | cls k => exact absurd h (hx2 k)
    simp only [pure_ok] at e; subst e
    obtain ⟨-, -, r3, r4, r5, -, -, r8⟩ := Mem.newClass_ok (cs := [c]) (tag := some j) hwf1
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d rfl; exact ⟨hfree, hcu⟩)
    have hnew : ∀ d k, (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf d = .cls k → k < vals.size :=
      fun d k h ↦ hwf1.cls d k h
    refine ⟨fun d ↦ ?_, fun x y ⟨k, hx, hy⟩ ↦ ?_, fun d w hd ↦ ?_⟩
    · rw [Mem.get_eq, r4, Mem.get_eq]
      by_cases hdc : d = c
      · subst hdc; rw [r3 d (List.mem_singleton_self _), hfree]; simp [cval]
      · rw [r8 d (by simpa using hdc), cval_push_none]
    · by_cases hxc : x = c <;> by_cases hyc : y = c
      · exact Or.inr ⟨hxc, hyc⟩
      · subst hxc; rw [r3 x (List.mem_singleton_self _)] at hx; rw [r8 y (by simpa using hyc), ← hx] at hy
        exact absurd (hnew y _ hy) (by simp)
      · subst hyc; rw [r3 y (List.mem_singleton_self _)] at hy; rw [r8 x (by simpa using hxc), ← hy] at hx
        exact absurd (hnew x _ hx) (by simp)
      · rw [r8 x (by simpa using hxc)] at hx; rw [r8 y (by simpa using hyc)] at hy
        exact Or.inl ⟨k, hx, hy⟩
    · rw [Mem.tokenOf_eq, r5] at hd
      by_cases hdc : d = c
      · subst hdc; rw [r3 d (List.mem_singleton_self _)] at hd
        have h0 : ctok (tags.push (some j)) (.cls vals.size) = some j := by
          rw [← (ht1.tsize : tags.size = vals.size)]; simp [ctok]
        dsimp only at hd
        rw [h0] at hd; cases hd; exact Or.inr ⟨Or.inl rfl, rfl⟩
      · rw [r8 d (by simpa using hdc)] at hd
        refine Or.inl ?_
        rw [Mem.tokenOf_eq]
        rcases h : (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf d with _ | _ | k
        · rw [h] at hd; cases hd
        · rw [h] at hd; cases hd
        · rw [h] at hd
          have hk : k < tags.size := by rw [show tags.size = vals.size from ht1.tsize]; exact hnew d k h
          dsimp only at hd
          simp only [ctok, Array.getElem?_push, Nat.ne_of_lt hk, ↓reduceIte] at hd
          exact hd

/-! ## Each operation keeps the tokens below `τ` -/

namespace TMem

variable {P : ℕ → Prop} {τ : ℕ → Option ℕ} {m m' : Mem}

theorem ensure (h : TMem P τ m) (c : ℕ) : TMem P τ (m.ensure c) := ⟨h.tok, h.data, h.cls⟩

theorem foldl_ensure : ∀ (l : List ℕ) {m : Mem}, TMem P τ m → TMem P τ (l.foldl Mem.ensure m)
  | [], _, h => h
  | c :: l, _, h => TMem.foldl_ensure l (h.ensure c)

theorem put {c : ℕ} {v : E} (h : TMem P τ m) (e : m.put c v = .ok m') (hc : τ c = none) : TMem P τ m' where
  tok d w hd := h.tok d w (Mem.put_tokenOf_back e hd)
  data d hd := by
    by_cases hdc : d = c
    · subst hdc; exact hc
    by_cases hs : SameCls m c d
    · rw [← h.cls _ _ hs]; exact hc
    · unfold Mem.written at hd
      rw [Mem.put_get_other e hdc hs] at hd
      exact h.data d hd
  cls x y hxy := h.cls x y (Mem.put_sameCls e hxy)

/-- An invariant kept by each step of a fold is kept by the fold. -/
theorem foldlM_inv {α : Type} (f : Mem → α → Except Fault Mem) (I : Mem → Prop) (A : α → Prop)
    (hf : ∀ m x m', I m → A x → f m x = .ok m' → I m') :
    ∀ (l : List α) (m m' : Mem), I m → (∀ x ∈ l, A x) → l.foldlM f m = .ok m' → I m'
  | [], m, m', h, _, e => by simp only [List.foldlM_nil, pure_ok] at e; subst e; exact h
  | x :: l, m, m', h, hl, e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    exact foldlM_inv f I A hf l m1 m' (hf m x m1 h (hl x List.mem_cons_self) e1)
      (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)) e

theorem putRun {b : ℕ} {vs : List E} (h : TMem P τ m) (e : LeanVM.Prover.Exec.putRun b vs m = .ok m')
    (hc : ∀ k < vs.length, τ (b + k) = none) : TMem P τ m' :=
  foldlM_inv _ (TMem P τ) (fun x : E × ℕ ↦ τ (b + x.2) = none) (fun _ x _ hm hx e ↦ hm.put e hx) _ m m' h
    (fun x hx ↦ by
      obtain ⟨v, k⟩ := x
      have := (List.mem_zipIdx hx).2.1
      exact hc k (by simpa using this)) e

theorem link {a b : ℕ} (h : TMem P τ m) (hS : m.Sound) (ha : m.get a = none) (hb : m.get b = none)
    (hab : τ a = τ b) : TMem P τ (m.link a b) := by
  obtain ⟨hg, hs, htk⟩ := Mem.link_shape hS.wf ⟨hS.mem, hS.tsize⟩ ha hb
  have grp : ∀ c, LGroup m a b c → τ c = τ a := by
    rintro c (rfl | rfl | hc | hc)
    · rfl
    · exact hab.symm
    · exact (h.cls _ _ hc).symm
    · rw [← h.cls _ _ hc, hab]
  refine ⟨fun c w hc ↦ ?_, fun c hc ↦ h.data c (by unfold Mem.written at hc ⊢; rwa [hg] at hc),
    fun x y hxy ↦ ?_⟩
  · rcases htk c w hc with h1 | ⟨hG, h2 | h2⟩
    · exact h.tok c w h1
    · exact ⟨(h.tok a w h2).1, by rw [grp c hG]; exact (h.tok a w h2).2⟩
    · exact ⟨(h.tok b w h2).1, by rw [grp c hG, hab]; exact (h.tok b w h2).2⟩
  · rcases hs x y hxy with h1 | ⟨hx, hy⟩
    · exact h.cls x y h1
    · rw [grp x hx, grp y hy]

theorem copy {src dst : ℕ} (h : TMem P τ m) (hS : m.Sound) (e : m.copy src dst = .ok m')
    (hτ : τ dst = τ src) : TMem P τ m' := by
  unfold Mem.copy at e
  cases hg : m.get src with
  | some v =>
    rw [hg] at e
    exact h.put e (by rw [hτ]; exact h.data src (by simp [Mem.written, hg]))
  | none =>
    rw [hg] at e
    dsimp only at e
    split_ifs at e with hc
    simp only [Bool.or_eq_true, not_or] at hc
    simp only [pure_ok] at e; subst e
    exact h.link hS hg (Mem.get_of_not_written hc.1) hτ.symm

theorem store {a2 a3 : ℕ} (h : TMem P τ m) (hS : m.Sound) (e : m.store a2 a3 = .ok m')
    (hτ : τ a2 = τ a3) : TMem P τ m' := by
  unfold Mem.store at e
  split_ifs at e with hw2 hw3
  · exact h.copy hS e hτ.symm
  · exact h.copy hS e hτ
  · simp only [pure_ok] at e; subst e
    simp only [Mem.held, Bool.or_eq_true, not_or] at hw2 hw3
    exact h.link hS (Mem.get_of_not_written hw2.1) (Mem.get_of_not_written hw3.1) hτ

theorem tok_of_held {m : Mem} {c : ℕ} (hg : m.get c = none) (hh : m.held c = true) :
    (m.tokenOf c).isSome = true := by
  simpa [Mem.held, Mem.written, hg] using hh

theorem combine {op : E → E → E} {one : E} {ca cb cc : ℕ} (h : TMem P τ m) (hS : m.Sound)
    (e : m.combine op one ca cb cc = .ok m')
    (hv : m.written ca = true → m.written cb = true → τ cc = none)
    (ha : (m.tokenOf ca).isSome = true → τ cc = τ ca) (hb : (m.tokenOf cb).isSome = true → τ cc = τ cb) :
    TMem P τ m' := by
  unfold Mem.combine at e
  simp only [bind_ok] at e
  obtain ⟨x, hx, y, hy, e⟩ := e
  obtain ⟨hgx, hhx⟩ := Mem.operand_ok hx
  obtain ⟨hgy, hhy⟩ := Mem.operand_ok hy
  rcases x with _ | va <;> rcases y with _ | vb <;> dsimp only at e
  · cases e
  · split_ifs at e; exact h.copy hS e (ha (tok_of_held hgx hhx))
  · split_ifs at e; exact h.copy hS e (hb (tok_of_held hgy hhy))
  · exact h.put e (hv (by simp [Mem.written, hgx]) (by simp [Mem.written, hgy]))

/-- A `MUL`'s three cells typed by `τ`: no token, or a copy of `a`'s or of `b`'s. -/
def MulTy (τ : ℕ → Option ℕ) (ca cb cc : ℕ) : Prop :=
  (τ ca = none ∧ τ cb = none ∧ τ cc = none) ∨ (τ cb = none ∧ τ cc = τ ca) ∨ (τ ca = none ∧ τ cc = τ cb)

theorem MulTy.swap {ca cb cc : ℕ} (h : MulTy τ ca cb cc) : MulTy τ cb ca cc := by
  rcases h with ⟨h1, h2, h3⟩ | h | h
  · exact Or.inl ⟨h2, h1, h3⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem backSolve {ca cb cc : ℕ} (h : TMem P τ m) (hS : m.Sound) (e : m.backSolve ca cb cc = .ok m')
    (hT : MulTy τ ca cb cc) : TMem P τ m' := by
  unfold Mem.backSolve at e
  by_cases hc : (m.held cc && m.held ca != m.held cb) = true
  · simp only [hc, ↓reduceIte] at e
    obtain ⟨k, u, hku, hk, hT'⟩ : ∃ k u, (if m.held ca = true then (ca, cb) else (cb, ca)) = (k, u) ∧
        m.held k = true ∧ MulTy τ k u cc := by
      by_cases hA : m.held ca = true
      · exact ⟨ca, cb, by simp [hA], hA, hT⟩
      · refine ⟨cb, ca, by simp [hA], ?_, hT.swap⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        cases hcb : m.held cb
        · exact absurd (by rw [hcb]; simpa using hA) hc.2
        · rfl
    rw [hku] at e
    dsimp only at e
    have nok : ∀ x, m.written x = true → τ x = none := h.data
    have wr : ∀ x v, m.get x = some v → m.written x = true := fun x v hx ↦ by simp [Mem.written, hx]
    split at e
    · rename_i vc vk hgc hgk
      split_ifs at e
      refine h.put e ?_
      rcases hT' with ⟨-, h2, -⟩ | ⟨h2, -⟩ | ⟨-, h3⟩
      · exact h2
      · exact h2
      · rw [← h3]; exact nok _ (wr _ _ hgc)
    · cases e
    · rename_i vk hgc hgk
      split_ifs at e
      refine h.copy hS e ?_
      rcases hT' with ⟨-, h2, h3⟩ | ⟨h2, h3⟩ | ⟨-, h3⟩
      · rw [h2, h3]
      · rw [h2, h3]; exact (nok _ (wr _ _ hgk)).symm
      · exact h3.symm
    · rename_i hgc hgk
      split_ifs at e
      refine h.put e ?_
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (tok_of_held hgk hk)
      have hτk := (h.tok k w hw).2
      rcases hT' with ⟨h1, -, -⟩ | ⟨h2, -⟩ | ⟨h1, -⟩
      · rw [h1] at hτk; cases hτk
      · exact h2
      · rw [h1] at hτk; cases hτk
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_ok] at e
    subst e; exact h

theorem putToken {c j : ℕ} (h : TMem P τ m) (hS : m.Sound) (e : m.putToken c j = .ok m')
    (hc : τ c = some j) (hj : P j) : TMem P τ m' := by
  obtain ⟨hg, hs, htk⟩ := Mem.putToken_shape hS.wf ⟨hS.mem, hS.tsize⟩ e
  refine ⟨fun d w hd ↦ ?_, fun d hd ↦ h.data d (by unfold Mem.written at hd ⊢; rwa [hg] at hd),
    fun x y hxy ↦ ?_⟩
  · rcases htk d w hd with h1 | ⟨h2, rfl⟩
    · exact h.tok d w h1
    · refine ⟨hj, ?_⟩
      rcases h2 with rfl | h2
      · exact hc
      · rw [← h.cls _ _ h2]; exact hc
  · rcases hs x y hxy with h1 | ⟨rfl, rfl⟩
    · exact h.cls x y h1
    · rfl

end TMem

end

end LeanVM.Guest.Mode
