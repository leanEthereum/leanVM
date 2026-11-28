/-
  LeanVM.Guest.CoreMode.HeapLocSig

  A signature cell at a site of the lean heap walk: the cell its item checks is the signature cell at the slots'
  words.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocRows

/-!
# Signature cells at a site

A signature cell is checked at a site by `sigCellX` against slots `sl` (`argSlot`, `callSlot`, `retSlot`, `nvSlot`,
`exitSlot`): slot `b` named `(v, o)` holds value `v`'s word times `g^o` (`SlotOk`; `slotOk_arg`, `slotOk_call`,
`slotOk_ret`, `slotOk_nv`, `slotOk_exit`). Its item checks the cell `c` (`CellChk`): a constant, a pointer's cell,
or a product whose factors (kind 23) follow (`steps_fac`, their product `facW`). `sigCellX_valW`: `c`'s word is the
signature cell's at the slots' words.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-- The product of the factors `(v, o, e)`, each `(v·g^o)^e`. -/
def facW (σ : Val) : List (ℕ × ℕ × ℕ) → E
  | [] => 1
  | (v, o, e) :: l => (vw σ v * ofK (addressOfIndex o)) ^ e * facW σ l

/-- **Slots at a site**: slot `b` named `(v, o)` holds value `v`'s word times `g^o`. -/
def SlotOk (σ : Val) (sl : ℕ → Option (ℕ × ℕ)) (w : ℕ → E) : Prop :=
  ∀ b v o, sl b = some (v, o) → w b = vw σ v * ofK (addressOfIndex o)

/-- **The cell an item checks** for a signature cell: the constant `off` (`lv = 1`), a product (`lv = 2`), or the
pointer of value `v` (its row `r`) plus `off`. -/
def CellChk (T : Tabs) (p lv r v off c : ℕ) : Bool :=
  cond (Nat.beq lv 1) (Nat.blt off 4294967296 && Nat.beq c off) (Nat.beq lv 2 || ptrIs T p r v off c)

theorem siteCell_eq (T : Tabs) (p r1 v off lv c : ℕ) : siteCell T p r1 v off lv c = CellChk T p lv r1 v off c :=
  rfl

theorem gpow_zero : ofK (addressOfIndex 0) = 1 := by rw [addressOfIndex, pow_zero, ofK_one]

theorem gpow_add (a b : ℕ) : ofK (addressOfIndex (a + b)) = ofK (addressOfIndex a) * ofK (addressOfIndex b) := by
  rw [addressOfIndex, addressOfIndex, addressOfIndex, pow_add, ofK_mul]

theorem facsOf_prodW {σ : Val} {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hs : SlotOk σ sl w) :
    ∀ {l : List (ℕ × ℕ)} {fl : List (ℕ × ℕ × ℕ)}, facsOf sl l = some fl → prodW w l = facW σ fl
  | [], fl, h => by cases h; rfl
  | (b, e) :: l, fl, h => by
    have e' : facsOf sl ((b, e) :: l) = match sl b, facsOf sl l with
      | some (v, o), some t => some ((v, o, e) :: t)
      | _, _ => none := rfl
    rw [e'] at h
    split at h
    · rename_i v o t hb hl
      cases h
      simp only [prodW, facW]
      rw [hs b v o hb, facsOf_prodW hs hl]
    · cases h

variable {T : Tabs} {S : Sem} {q : ℕ}

theorem def_fac {x p r1 c : ℕ} (h : defItem T x 23 p r1 c = true) :
    dFac T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- **A factor's item** (kind 23): its product the product so far times the factor. -/
theorem fac_valW (hp : prodsOk T = true) (hE : GoodE T S q) {x : ℕ}
    (h : defItem T x 23 q (fld x 89 1048576) (fld x 25 18446744073709551616) = true) :
    (dec T (fld x 25 18446744073709551616)).valW (vw S.σ) = (dec T (fld x 169 18446744073709551616)).valW (vw S.σ) *
      (vw S.σ (fld x 305 18446744073709551616) * ofK (addressOfIndex (fld x 233 18446744073709551616))) ^
        fld x 369 1048576 := by
  have h := def_fac h
  simp only [dFac, natSeq_eq, Bool.and_eq_true, nmod, nadd, nmul] at h
  obtain ⟨⟨⟨hE', hM⟩, -⟩, ho⟩ := h
  rw [valW_isM_off hp hM (beq_t ho), ← hE.env hE']

/-- **The factors of a product expected**: the next items are its factors, the product's word their product from
`acc`; then what is expected after the product. -/
theorem steps_fac {g : G} {so : Option Stmt} {c : Ctx} {pp fs : List Fr} (hp : prodsOk g.T = true)
    (hE : GoodE g.T S q) : ∀ {l : List (ℕ × ℕ × ℕ)} {L : List ℕ} {cn : Cn} {cu : Cur} {acc fin : ℕ} {nx : Ex}
    {cnE : Cn} {cuE : Cur}, l ≠ [] → Steps g q so c pp fs L cn cu (.fac l acc fin nx) cnE cuE →
    (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
    (dec g.T fin).valW (vw S.σ) = (dec g.T acc).valW (vw S.σ) * facW S.σ l ∧
      ∃ L' cn' cu', (∀ y ∈ L', y ∈ L) ∧ Steps g q so c pp fs L' cn' cu' nx cnE cuE
  | [], _, _, _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | (v, o, e) :: l, _, _, _, _, _, _, _, _, _, .cons ho hst, hI => by
    obtain ⟨hIy, hq⟩ := hI _ (List.mem_cons_self ..)
    cases one_view ho with
    | facEnd hk hY hX hZ hJ hfin =>
      have := fac_valW (q := q) hp hE (hq ▸ item_k hIy hk (by omega))
      rw [hY, hX, hZ, hJ, hfin] at this
      refine ⟨by rw [this]; simp only [facW, mul_one], _, _, _, fun y hy ↦ List.mem_cons_of_mem _ hy, hst⟩
    | facMid hne hk hY hX hZ hJ =>
      have := fac_valW (q := q) hp hE (hq ▸ item_k hIy hk (by omega))
      rw [hY, hX, hZ, hJ] at this
      obtain ⟨h1, L', cn', cu', hL', hst'⟩ := steps_fac hp hE hne hst fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
      refine ⟨by rw [h1, this]; simp only [facW]; ring, L', cn', cu', fun y hy ↦ List.mem_cons_of_mem _ (hL' y hy),
        hst'⟩

/-- **What a signature cell's check expects next**: the factors of a product (`lv = 2`), or nothing more. -/
theorem sigCellX_cases {sl : ℕ → Option (ℕ × ℕ)} {cc : CCell} {lv v off c : ℕ} {nx e : Ex}
    (h : sigCellX sl cc lv v off c nx = some e) :
    (lv = 2 ∧ cc.off < 4294967296 ∧ ∃ fl, fl ≠ [] ∧ facsOf sl cc.bases = some fl ∧ e = .fac fl cc.off c nx) ∨
      (lv ≠ 2 ∧ sigCell sl cc lv v off = true ∧ e = nx) := by
  unfold sigCellX at h
  rcases cond_or h with ⟨h2, h⟩ | ⟨h2, h⟩
  · obtain ⟨ho, h⟩ := cond_none h
    split at h
    · rename_i f l hf
      cases h
      exact .inl ⟨beq_t h2, blt_t ho, f :: l, List.cons_ne_nil _ _, hf, rfl⟩
    · cases h
  · obtain ⟨hs, h⟩ := cond_some h
    exact .inr ⟨beq_f h2, hs, h.symm⟩

/-- A signature cell's item names a cell (`lv` 0, 1) or a product (`lv = 2`). -/
theorem sigCellX_lv {sl : ℕ → Option (ℕ × ℕ)} {cc : CCell} {lv v off c : ℕ} {nx e : Ex}
    (h : sigCellX sl cc lv v off c nx = some e) : lv < 4 := by
  rcases sigCellX_cases h with ⟨rfl, -⟩ | ⟨-, h, -⟩
  · omega
  · unfold sigCell at h
    split at h
    · simp only [Bool.and_eq_true] at h; have := beq_t h.1; omega
    · simp only [Bool.and_eq_true] at h; have := beq_t h.1; omega
    · cases h

/-- **A signature cell at a site** (`sigCellX`): the cell its item checks (`CellChk`) is the signature cell at the
slots' words, a product's from its factors (`hfac`). -/
theorem sigCellX_valW (h0 : B0 T) (hE : GoodE T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hsl : SlotOk S.σ sl w)
    {cc : CCell} {lv r v off c : ℕ} {nx e : Ex} (hs : sigCellX sl cc lv v off c nx = some e)
    (hc : CellChk T q lv r v off c = true)
    (hfac : lv = 2 → ∀ fl, e = .fac fl cc.off c nx →
      (dec T c).valW (vw S.σ) = (dec T cc.off).valW (vw S.σ) * facW S.σ fl) :
    (dec T c).valW (vw S.σ) = cc.valW w := by
  rcases sigCellX_cases hs with ⟨h2, ho, fl, -, hf, rfl⟩ | ⟨h2, hs, -⟩
  · rw [hfac h2 fl rfl, dec_const h0 ho, CCell.valW, CCell.valW, facsOf_prodW hsl hf]
    simp only [prodW, one_mul]; ring
  · unfold sigCell at hs
    unfold CellChk at hc
    split at hs
    · rename_i hb
      simp only [Bool.and_eq_true] at hs
      rw [beq_t hs.1, show Nat.beq 1 1 = true from rfl, Bool.cond_true] at hc
      simp only [Bool.and_eq_true] at hc
      rw [beq_t hc.2, dec_const h0 (blt_t hc.1), CCell.valW, CCell.valW, hb, beq_t hs.2]
      rfl
    · rename_i b hb
      simp only [Bool.and_eq_true] at hs
      rw [beq_t hs.1, show Nat.beq 0 1 = false from rfl, Bool.cond_false, show Nat.beq 0 2 = false from rfl,
        Bool.false_or] at hc
      split at hs
      · rename_i w' o hsb
        simp only [Bool.and_eq_true] at hs
        rw [ptrIs_valW hE hc, CCell.valW, hb, beq_t hs.2.2, beq_t hs.2.1]
        simp only [prodW, pow_one, mul_one]
        rw [hsl b w' o hsb, gpow_add]; ring
      · cases hs.2
    · cases hs

/-! ## Slots at sites -/

theorem slotW_of {l : List E} {b : ℕ} {a : E} (h : l[b]? = some a) : slotW l b = a := by
  simp [slotW, List.getD, h]

theorem slotW_append {l : List E} {b : ℕ} {a : E} (h : l[b]? = some a) (X : List E) : slotW (l ++ X) b = a :=
  slotW_of (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h])

theorem argSlot_spec {args : List V} {b n o : ℕ} (h : argSlot args b = some (n, o)) :
    o = 0 ∧ args[b]? = some (V.n n) := by
  unfold argSlot at h
  split at h
  · rename_i a ha
    obtain ⟨n', hn, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    rw [nth_eq] at ha
    exact ⟨rfl, by rw [ha, vnum_eq hn]⟩
  · cases h

/-- **A call's arguments as slots.** -/
theorem slotOk_arg (σ : Val) (args : List V) (X : List E) : SlotOk σ (argSlot args) (slotW (args.map σ ++ X)) := by
  intro b v o h
  obtain ⟨rfl, ha⟩ := argSlot_spec h
  rw [slotW_append (by rw [List.getElem?_map, ha]; rfl), gpow_zero, mul_one]; rfl

/-- **A call's arguments and ghosts as slots**: a ghost named by a monomial of one value to the first power, shifted
(`gSlot`), its word the monomial's. -/
theorem slotOk_garg (σ : Val) (args : List V) (ga : List CCell) :
    SlotOk σ (gSlot args ga) (slotW (args.map σ ++ ga.map fun c ↦ c.valW (vw σ))) := by
  intro b v o h
  unfold gSlot at h
  split at h
  · rename_i a ha
    exact slotOk_arg σ args _ b v o (by unfold argSlot; rw [ha]; exact h)
  · rename_i ha
    rw [nth_eq] at ha
    have hb : args.length ≤ b := List.getElem?_eq_none_iff.mp ha
    split at h
    · rename_i v' o' hg
      obtain ⟨-, h⟩ := cond_some h
      cases h
      rw [nth_eq] at hg
      rw [slotW_of (by
        rw [List.getElem?_append_right (by simpa using hb), List.length_map, List.getElem?_map, hg]; rfl)]
      simp only [CCell.valW, prodW, pow_one, mul_one]
    · cases h

/-- **A call's arguments and returned words as slots**, each returned word its callee's monomial where it lists
one (`RetMOk`). -/
theorem slotOk_call (σ : Val) {args rets : List V} {G : HSig} (hM : RetMOk G (args.map σ) (rets.map σ)) :
    SlotOk σ (callSlot args rets G.retM) (slotW ((args ++ rets).map σ)) := by
  intro b v o h
  rw [List.map_append]
  unfold callSlot at h
  split at h
  · rename_i a ha
    exact slotOk_arg σ args _ b v o (by unfold argSlot; rw [ha]; exact h)
  · rename_i ha
    rw [nth_eq] at ha
    have hb : args.length ≤ b := List.getElem?_eq_none_iff.mp ha
    have hsl : ∀ {a : E}, (rets.map σ)[b - args.length]? = some a → slotW (args.map σ ++ rets.map σ) b = a :=
      fun h ↦ slotW_of (by rw [List.getElem?_append_right (by simpa using hb), List.length_map]; exact h)
    split at h
    · rename_i j cc hf
      split at h
      · rename_i a hcb
        obtain ⟨⟨n, o'⟩, hn, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        obtain ⟨rfl, hna⟩ := argSlot_spec hn
        have hj := List.find?_some hf
        replace hj : j = b - args.length := beq_t hj
        have hm := hM j cc (List.mem_of_find?_eq_some hf)
        rw [hj] at hm
        rw [hsl hm, CCell.valW, hcb]
        simp only [prodW, pow_one, mul_one, Nat.zero_add]
        rw [show slotW (List.map σ args) a = σ (V.n n) from slotW_of (by rw [List.getElem?_map, hna]; rfl)]
        rfl
      · cases h
    · obtain ⟨v', hv', hm⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, he⟩ := Option.map_eq_some_iff.mp hm
      cases he
      rw [nth_eq] at hv'
      rw [hsl (by rw [List.getElem?_map, hv']; rfl), vnum_eq hn, gpow_zero, mul_one]; rfl

/-- **A return's parameters and returned words as slots.** -/
theorem slotOk_ret (σ : Val) (m : ℕ) (vs : List V) :
    SlotOk σ (retSlot m vs) (slotW ((List.range m).map (vw σ) ++ vs.map σ)) := by
  intro b v o h
  unfold retSlot at h
  cases hb : Nat.blt b m
  · rw [hb, Bool.cond_false] at h
    have hb' : m ≤ b := by
      by_contra hc
      rw [show Nat.blt b m = true from Nat.blt_eq.mpr (by omega)] at hb
      cases hb
    obtain ⟨v', hv', hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n, hn, he⟩ := Option.map_eq_some_iff.mp hm
    cases he
    rw [nth_eq] at hv'
    rw [slotW_of (by rw [List.getElem?_append_right (by simpa using hb'), List.length_map, List.length_range,
      List.getElem?_map, hv']; rfl), vnum_eq hn, gpow_zero, mul_one]; rfl
  · rw [hb, Bool.cond_true] at h
    cases h
    rw [slotW_append (by rw [List.getElem?_map, List.getElem?_range (blt_t hb)]; rfl), gpow_zero, mul_one]

/-- **A return's guarantees over values as slots**: slot `b` the value `nv[b]`'s word (`nvSlot`). -/
theorem slotOk_nv (σ : Val) (nv : List ℕ) : SlotOk σ (nvSlot nv) (slotW (nv.map (vw σ))) := by
  intro b v o h
  unfold nvSlot at h
  rw [nth_eq] at h
  obtain ⟨n, hn, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  rw [slotW_of (by rw [List.getElem?_map, hn]; rfl), gpow_zero, mul_one]

/-- **A loop's exit slots**: the parameters' words, the next counter's at slot `1`. -/
theorem slotOk_exit (σ : Val) (m ip : ℕ) :
    SlotOk σ (exitSlot m ip) (Function.update (slotW ((List.range m).map (vw σ))) 1 (vw σ ip)) := by
  intro b v o h
  unfold exitSlot at h
  cases hb : Nat.beq b 1
  · rw [hb, Bool.cond_false] at h
    obtain ⟨hbm, h⟩ := cond_some h
    cases h
    rw [Function.update_of_ne (beq_f hb), gpow_zero, mul_one]
    exact slotW_params (blt_t hbm)
  · rw [hb, Bool.cond_true] at h
    cases h
    rw [beq_t hb, Function.update_self, gpow_zero, mul_one]

end

end LeanVM.Guest.CoreMode.HLoc
