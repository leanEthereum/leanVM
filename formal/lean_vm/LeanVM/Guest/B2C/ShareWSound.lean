/-
  LeanVM.Guest.B2C.ShareWSound

  The sharing walk's soundness: on every returning path, one word per cell.
-/

module

public import LeanVM.Guest.B2C.ShareW
public import LeanVM.Guest.B2C.ShareFacts
public import LeanVM.Guest.B2C.Static
public import LeanVM.Guest.CheckSplit

/-!
# One word per cell

Along a path the walk's state says what holds of `Ψ`, the words of the cells claimed so far
(`Cl`): its cells claimed on every path are claimed, those claimed are claimed on some path, a
value named on every path holds its cell's word, a key of a cell holds of the words (`Inv`).
Naming a value keeps it: in an unclaimed cell it claims the cell with its own word; in a claimed
one its justification gives the cell's word (`just_sound`). An atom's keys hold of its words
(`fileL_inv`), and a join keeps what one of its blocks has. So every value a returning path names
holds its cell's word (`path_of_walk`), the fixed cells their constants, claimed from the start.
-/

namespace LeanVM.Guest.B2C.ShareW

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
open LeanVM.Guest.Check LeanVM.Guest.Memory

@[expose] public section

/-! ## Small facts -/

theorem obind_some {α β : Type} {o : Option α} {k : α → Option β} {b : β} (h : obind o k = some b) :
    ∃ a, o = some a ∧ k a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- Forcing the state changes nothing. -/
theorem force_eq (st : St) : force st = st := by
  obtain ⟨vn, cm, cy, kc, an⟩ := st
  simp only [force, Trie.seq_eq]

/-- `vnOk v` says `v` is the plain value of its number. -/
theorem vn_of_ok {v : V} (h : vnOk v = true) : v = V.n v.idx := by
  unfold vnOk at h
  simp only [Bool.and_eq_true, nbeq_iff] at h
  obtain ⟨h1, h2⟩ := h
  rcases v with ⟨path, tag, idx⟩
  cases path with
  | nil => simp only at h2; subst h2; rfl
  | cons _ _ => cases h1

theorem memN_spec {c : ℕ} : ∀ {l : List ℕ}, memN c l = true → c ∈ l
  | [], h => by cases h
  | d :: l, h => by
      simp only [memN, Bool.or_eq_true, nbeq_iff] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (memN_spec h)

theorem beqN_eq : ∀ {a b : List ℕ}, beqN a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
      simp only [beqN, Bool.and_eq_true, nbeq_iff] at h
      rw [h.1, beqN_eq h.2]

/-- `memOp` finds the operation itself among the list. -/
theorem memOp_spec {o : ℕ} {cs : List ℕ} {l : List (ℕ × List ℕ)} (h : memOp o cs l = true) : (o, cs) ∈ l := by
  simp only [memOp, List.any_eq_true, Bool.and_eq_true, nbeq_iff] at h
  obtain ⟨k, hk, h1, h2⟩ := h
  rw [← h1, ← beqN_eq h2]; exact hk

/-! ## Tagged bit sets -/

theorem two_pow_64 : (18446744073709551615 : ℕ) = 2 ^ 64 - 1 := by norm_num

/-- Setting bit `i` of a tagged set sets bit `i` and keeps the others; the tag is below bit 64. -/
theorem bitT_setT (s i j : ℕ) : bitT (setT s i) j = (bitT s j || decide (i = j)) := by
  have e : setT s i = ((s >>> 64) <<< 64 ||| 1 <<< (i + 64)) ||| (i &&& 18446744073709551615) := rfl
  rw [bitT, bitT, e, bitN_eq, bitN_eq, Nat.add_eq, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_and, two_pow_64, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  have a1 : 64 + (j + 64 - 64) = j + 64 := by omega
  have a2 : decide (j + 64 ≥ 64) = true := decide_eq_true (by omega)
  have a3 : decide (j + 64 < 64) = false := decide_eq_false (by omega)
  have a4 : decide (i + 64 = j + 64) = decide (i = j) := decide_eq_decide.mpr (by omega)
  rw [a1, a2, a3, a4, Bool.true_and, Bool.and_false, Bool.or_false]

theorem bitT_land (a b c : ℕ) : bitT (Nat.land a b) c = (bitT a c && bitT b c) := by
  simp only [bitT, bitN_eq, testBit_land']

theorem bitT_lor (a b c : ℕ) : bitT (Nat.lor a b) c = (bitT a c || bitT b c) := by
  simp only [bitT, bitN_eq, testBit_lor']

theorem bitT_zero (c : ℕ) : bitT 0 c = false := by
  simp only [bitT, bitN_eq, Nat.zero_testBit]

/-! ## The tries of constants and operations -/

/-- A keyable cell is within the tries' depth. -/
theorem keyable_depth {c : ℕ} (h : keyable c = true) : c + 1 < 2 ^ indexDepth := by
  simp only [keyable, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have : (2 : ℕ) ^ indexDepth = 1048576 := by norm_num [indexDepth]
  omega

/-- Setting a cell's constant changes that cell's alone, and only a keyable one. -/
theorem getF_setKc {kc : Trie (ℕ × ℕ)} {c c' : ℕ} {y y' : ℕ × ℕ} (h : getF (setKc kc c y) c' = some y') :
    (keyable c = true ∧ c' = c ∧ y' = y) ∨ getF kc c' = some y' := by
  unfold setKc at h
  cases hb : keyable c with
  | false => rw [hb, Bool.cond_false] at h; exact .inr h
  | true =>
    rw [hb, Bool.cond_true, Check.getF_setF_eq _ kc c' (keyable_depth hb)] at h
    by_cases hc : c' = c
    · subst hc; simp only [↓reduceIte, Option.some.injEq] at h; exact .inl ⟨rfl, rfl, h.symm⟩
    · simp only [hc, ↓reduceIte] at h; exact .inr h

/-- Filing an operation adds it to that cell's alone, and only to a keyable one. -/
theorem opsOf_addOp {an : Trie (List (ℕ × List ℕ))} {c c' o : ℕ} {cs : List ℕ} {k : ℕ × List ℕ}
    (h : k ∈ opsOf (addOp an c o cs) c') : (keyable c = true ∧ c' = c ∧ k = (o, cs)) ∨ k ∈ opsOf an c' := by
  unfold addOp at h
  cases hb : (keyable c && !memOp o cs (opsOf an c)) with
  | false => rw [hb, Bool.cond_false] at h; exact .inr h
  | true =>
    rw [Bool.and_eq_true] at hb
    rw [show (keyable c && !memOp o cs (opsOf an c)) = true from by rw [hb.1, hb.2]; rfl, Bool.cond_true] at h
    unfold opsOf at h
    rw [Check.getF_setF_eq _ an c' (keyable_depth hb.1)] at h
    by_cases hc : c' = c
    · subst hc
      simp only [↓reduceIte, Option.getD_some, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl ⟨hb.1, rfl, rfl⟩
      · exact .inr h
    · simp only [hc, ↓reduceIte] at h
      exact .inr h

theorem keyable_two {c : ℕ} (h : keyable c = true) : 2 ≤ c := by
  simp only [keyable, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1

/-! ## Atoms by operand -/

theorem hint_sub {hh : Hint} {v : V} (h : v ∈ hintUses hh) : v ∈ hh.vals := by
  have hd : ∀ d : Dest, destUses d = d.vals := fun d ↦ by cases d <;> rfl
  cases hh <;> simp only [hintUses, Core.Hint.vals, hd, List.mem_cons, List.mem_append] at h ⊢ <;> tauto

theorem uses_sub {a : Core.Atom} {v : V} (h : v ∈ atomUses a) : v ∈ a.vals := by
  cases a with
  | hint hh => exact hint_sub h
  | _ => simp only [atomUses, Core.Atom.vals, List.mem_cons, List.mem_append] at h ⊢; tauto

theorem tmps_sub {a : Core.Atom} {v : V} (h : v ∈ atomTmps a) : v ∈ a.vals := by
  cases a <;> simp only [atomTmps, Core.Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> tauto

theorem keyAt_mem {a : Core.Atom} {i op : ℕ} {ins : List V} (h : keyAt a i = some (op, ins)) :
    ∀ x ∈ ins, x ∈ a.vals := by
  cases a <;> simp only [keyAt, Bool.cond_eq_ite, nbeq_iff] at h <;> (try split_ifs at h) <;>
    (try obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)) <;> simp_all [Core.Atom.vals]

section Atoms

variable {rd : Reader} {σ : Val}

theorem constAt_sound {a : Core.Atom} {i : ℕ} {y : ℕ × ℕ} {v : V} (h : constAt a i = some y)
    (hv : a.vals[i]? = some v) (ha : a.Holds rd σ) : σ v = OffsetInstruction.immediateWord y.1 y.2 := by
  cases a with
  | const d x =>
    simp only [constAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with hi
    obtain rfl := Option.some.inj h
    subst hi
    simp only [Core.Atom.vals, List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    rw [← eq_imm_of_limbs rfl rfl]; exact ha
  | assertNe x inv p =>
    simp only [constAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with hi
    obtain rfl := Option.some.inj h
    subst hi
    simp only [Core.Atom.vals] at hv
    simp at hv
    subst hv
    rw [imm_of_ofBits K.ofBits_one, ofK_one]; exact ha.2
  | _ => simp [constAt] at h

theorem eqAt_sound {a : Core.Atom} {i : ℕ} {u v : V} (h : eqAt a i = some u)
    (hv : a.vals[i]? = some v) (ha : a.Holds rd σ) : σ v = σ u := by
  cases a with
  | copy d s =>
    have ha' : σ d = σ s := ha
    simp only [eqAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with h0 h1
    · subst h0; obtain rfl := Option.some.inj h
      simp only [Core.Atom.vals, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv; exact ha'
    · subst h1; obtain rfl := Option.some.inj h
      simp [Core.Atom.vals] at hv; subst hv; exact ha'.symm
  | assertEq x y =>
    have ha' : σ x = σ y := eq_of_add_eq_zero ha
    simp only [eqAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with h0 h1
    · subst h0; obtain rfl := Option.some.inj h
      simp only [Core.Atom.vals, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv; exact ha'
    · subst h1; obtain rfl := Option.some.inj h
      simp [Core.Atom.vals] at hv; subst hv; exact ha'.symm
  | _ => simp [eqAt] at h

theorem keyAt_sound {a : Core.Atom} {i op : ℕ} {ins : List V} {v : V} (h : keyAt a i = some (op, ins))
    (hv : a.vals[i]? = some v) (ha : a.Holds rd σ) : KeyHolds rd (σ v) op (ins.map σ) := by
  cases a with
  | add d x y =>
    simp only [keyAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h0; simp only [Core.Atom.vals, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
    simp only [keyHolds_add, List.map_cons, List.map_nil]; exact ha
  | mul d x y =>
    simp only [keyAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h0; simp only [Core.Atom.vals, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
    simp only [keyHolds_mul, List.map_cons, List.map_nil]; exact ha
  | load d p off =>
    simp only [keyAt, Bool.cond_eq_ite, nbeq_iff] at h
    split_ifs at h with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h0; simp only [Core.Atom.vals, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
    simp only [keyHolds_load, List.map_cons, List.map_nil]; exact ha
  | keccak ins' outs inOdd outOdd =>
    obtain ⟨-, ⟨oc, hlo⟩, O, hk, hw⟩ := keccak_holds_full ha
    simp only [keyAt, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    split_ifs at h with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Core.Atom.vals] at hv
    rw [List.getElem?_append_right h0.1] at hv
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    have hj13 : i - ins'.length < 13 := by
      have := hlo ▸ hj; cases oc <;> simp [KeccakOutputCells.cellCount] at this <;> omega
    rw [hw ⟨_, hj13⟩ hj]
    exact keyHolds_keccak (k := ⟨_, hj13⟩) _ hk rfl
  | _ => simp [keyAt] at h

end Atoms

/-! ## The invariant -/

section Inv

variable (F : Fx) (rd : Reader) (σ : Val)

/-- What operation `(o, cs)` filed under cell `c` says of the claimed cells `Cl` and their words
`Ψ`: once its input cells are frame cells, they are claimed and `c`'s word is its output. -/
def OpOk (Ψ : ℕ → E) (Cl : ℕ → Prop) (c : ℕ) (k : ℕ × List ℕ) : Prop :=
  (∀ c' ∈ k.2, 2 ≤ c') → (∀ c' ∈ k.2, Cl c') ∧ KeyHolds rd (Ψ c) k.1 (k.2.map Ψ)

/-- **What a state says on a path**, `Cl` the cells claimed so far and `Ψ` their words: the cells
claimed on every path are claimed, a claimed cell is claimed on some path, a value named on every
path holds its cell's word, a cell's constant and operations hold of the words. -/
structure Inv (st : St) (Ψ : ℕ → E) (Cl : ℕ → Prop) : Prop where
  cm : ∀ c, bitT st.cm c = true → Cl c
  cy : ∀ c, Cl c → bitT st.cy c = true
  vn : ∀ i, bitT st.vn i = true → 2 ≤ F.cl i → Cl (F.cl i) ∧ σ (V.n i) = Ψ (F.cl i)
  kc : ∀ c y, getF st.kc c = some y → Cl c ∧ Ψ c = OffsetInstruction.immediateWord y.1 y.2
  an : ∀ c k, k ∈ opsOf st.an c → Cl c ∧ OpOk rd Ψ Cl c k

/-- Values `vs` hold their cells' words, the cells claimed. -/
def Seen (Ψ : ℕ → E) (Cl : ℕ → Prop) (vs : List V) : Prop :=
  ∀ v ∈ vs, 2 ≤ F.cl v.idx → Cl (F.cl v.idx) ∧ σ v = Ψ (F.cl v.idx)

end Inv

/-- More cells claimed, the claimed ones' words kept. -/
def Ext (Ψ : ℕ → E) (Cl : ℕ → Prop) (Ψ' : ℕ → E) (Cl' : ℕ → Prop) : Prop :=
  (∀ c, Cl c → Cl' c) ∧ ∀ c, Cl c → Ψ' c = Ψ c

section Ext

variable {F : Fx} {rd : Reader} {σ : Val} {Ψ Ψ' Ψ'' : ℕ → E} {Cl Cl' Cl'' : ℕ → Prop}

theorem Ext.refl : Ext Ψ Cl Ψ Cl := ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

theorem Ext.trans (h : Ext Ψ Cl Ψ' Cl') (h' : Ext Ψ' Cl' Ψ'' Cl'') : Ext Ψ Cl Ψ'' Cl'' :=
  ⟨fun c hc ↦ h'.1 c (h.1 c hc), fun c hc ↦ (h'.2 c (h.1 c hc)).trans (h.2 c hc)⟩

/-- An operation's fact survives an extension. -/
theorem OpOk.ext {c : ℕ} {k : ℕ × List ℕ} (hc : Cl c) (hk : OpOk rd Ψ Cl c k) (h : Ext Ψ Cl Ψ' Cl') :
    OpOk rd Ψ' Cl' c k := fun h2 ↦ by
  obtain ⟨hin, hK⟩ := hk h2
  refine ⟨fun c' hc' ↦ h.1 c' (hin c' hc'), ?_⟩
  have hm : k.2.map Ψ' = k.2.map Ψ := List.map_congr_left fun c' hc' ↦ h.2 c' (hin c' hc')
  rw [hm, h.2 c hc]; exact hK

theorem Seen.ext {vs : List V} (hs : Seen F σ Ψ Cl vs) (h : Ext Ψ Cl Ψ' Cl') : Seen F σ Ψ' Cl' vs :=
  fun v hv h2 ↦ ⟨h.1 _ (hs v hv h2).1, by rw [h.2 _ (hs v hv h2).1]; exact (hs v hv h2).2⟩

/-- A state's values, constants and operations still hold past an extension; its cells claimed are
given anew. -/
theorem Inv.ext {st st' : St} (hI : Inv F rd σ st Ψ Cl) (h : Ext Ψ Cl Ψ' Cl')
    (hcm : ∀ c, bitT st'.cm c = true → Cl' c) (hcy : ∀ c, Cl' c → bitT st'.cy c = true)
    (hvn : ∀ i, bitT st'.vn i = true → bitT st.vn i = true) (hkc : st'.kc = st.kc) (han : st'.an = st.an) :
    Inv F rd σ st' Ψ' Cl' where
  cm := hcm
  cy := hcy
  vn i hi h2 := by
    obtain ⟨h1, h3⟩ := hI.vn i (hvn i hi) h2
    exact ⟨h.1 _ h1, by rw [h.2 _ h1]; exact h3⟩
  kc c y hy := by
    rw [hkc] at hy
    obtain ⟨h1, h3⟩ := hI.kc c y hy
    exact ⟨h.1 c h1, by rw [h.2 c h1]; exact h3⟩
  an c k hk := by
    rw [han] at hk
    obtain ⟨h1, h3⟩ := hI.an c k hk
    exact ⟨h.1 c h1, h3.ext h1 h⟩

/-- **A join** has what either block's state has: its values named and cells claimed on both are
the block's, its cells claimed on either include the block's, its constants and operations the
branch point's. -/
theorem inv_join {base a b : St} (hb : Inv F rd σ base Ψ Cl) (h : Ext Ψ Cl Ψ' Cl')
    (hab : Inv F rd σ a Ψ' Cl' ∨ Inv F rd σ b Ψ' Cl') : Inv F rd σ (join base a b) Ψ' Cl' where
  cm c hc := by
    rw [join, bitT_land, Bool.and_eq_true] at hc
    rcases hab with ha | ha
    · exact ha.cm c hc.1
    · exact ha.cm c hc.2
  cy c hc := by
    rw [join, bitT_lor, Bool.or_eq_true]
    rcases hab with ha | ha
    · exact .inl (ha.cy c hc)
    · exact .inr (ha.cy c hc)
  vn i hi h2 := by
    rw [join, bitT_land, Bool.and_eq_true] at hi
    rcases hab with ha | ha
    · exact ha.vn i hi.1 h2
    · exact ha.vn i hi.2 h2
  kc c y hy := by
    obtain ⟨h1, h3⟩ := hb.kc c y hy
    exact ⟨h.1 c h1, by rw [h.2 c h1]; exact h3⟩
  an c k hk := by
    obtain ⟨h1, h3⟩ := hb.an c k hk
    exact ⟨h.1 c h1, h3.ext h1 h⟩

theorem inv_joinO {base b : St} {acc : Option St} (hb : Inv F rd σ base Ψ Cl) (h : Ext Ψ Cl Ψ' Cl')
    (hB : Inv F rd σ b Ψ' Cl') : Inv F rd σ (joinO base acc b) Ψ' Cl' := by
  cases acc with
  | none => exact hB
  | some a => exact inv_join hb h (.inr hB)

end Ext

/-! ## Naming -/

section Names

variable {F : Fx} {rd : Reader} {σ : Val}

/-- **A justification gives the cell's word**: value `u`, operand `i` of atom `a` that holds, in a
cell `c` the state's invariant covers, has `c`'s word when `just` accepts it: the value it equals
holds `c`'s word (`eqAt`), or `c`'s constant is `u`'s (`constAt`), or `c` is the output of the
operation `u` is the output of, on the same input cells, which hold their inputs' words
(`keyAt`, `KeyHolds.unique`). -/
theorem just_sound {st : St} {Ψ : ℕ → E} {Cl : ℕ → Prop} {a : Core.Atom} {i c : ℕ} {u : V}
    (hI : Inv F rd σ st Ψ Cl) (hj : just F st (.atom a) i c = true) (ha : a.Holds rd σ)
    (hv : a.vals[i]? = some u) (h2 : 2 ≤ c) : σ u = Ψ c := by
  simp only [just, Bool.or_eq_true] at hj
  rcases hj with (hj | hj) | hj
  · cases he : eqAt a i with
    | none => rw [he] at hj; cases hj
    | some w =>
      rw [he] at hj
      simp only [Bool.and_eq_true, nbeq_iff] at hj
      obtain ⟨⟨hw, hb⟩, hwc⟩ := hj
      rw [eqAt_sound he hv ha, vn_of_ok hw, ← hwc]
      exact (hI.vn _ hb (hwc ▸ h2)).2
  · cases he : constAt a i with
    | none => rw [he] at hj; cases hj
    | some y =>
      rw [he] at hj
      cases hk : getF st.kc c with
      | none => rw [hk] at hj; cases hj
      | some y' =>
        rw [hk] at hj
        simp only [Bool.and_eq_true, nbeq_iff] at hj
        rw [constAt_sound he hv ha, (hI.kc c y' hk).2, hj.1, hj.2]
  · cases he : keyAt a i with
    | none => rw [he] at hj; cases hj
    | some p =>
      obtain ⟨o, ins⟩ := p
      rw [he, Bool.and_eq_true, List.all_eq_true] at hj
      obtain ⟨hins, hm⟩ := hj
      have hins' : ∀ w ∈ ins, vnOk w = true ∧ bitT st.vn w.idx = true ∧ 2 ≤ F.cl w.idx := fun w hw ↦ by
        have := hins w hw
        simp only [Bool.and_eq_true, Nat.ble_eq] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      obtain ⟨-, hop⟩ := hI.an c _ (memOp_spec hm)
      obtain ⟨-, hK⟩ := hop fun c' hc' ↦ by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (mem_keyCells.mp hc')
        exact (hins' w hw).2.2
      have hmap : ins.map σ = (ins.map fun w ↦ F.cl w.idx).map Ψ := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        obtain ⟨hw1, hw2, hw3⟩ := hins' w hw
        rw [vn_of_ok hw1]
        exact (hI.vn _ hw2 hw3).2
      have hu := keyAt_sound he hv ha
      rw [hmap, ← keyHolds_keyCells] at hu
      exact hu.unique hK

/-- **Naming a value whose word is its cell's**: setting its bit keeps the invariant, the value
of its number, its cell below `2` or holding its word. -/
theorem inv_name {st : St} {Ψ : ℕ → E} {Cl : ℕ → Prop} {u : V} (hI : Inv F rd σ st Ψ Cl)
    (hu : u = V.n u.idx) (hw : 2 ≤ F.cl u.idx → Cl (F.cl u.idx) ∧ σ u = Ψ (F.cl u.idx)) :
    Inv F rd σ ⟨setT st.vn u.idx, st.cm, st.cy, st.kc, st.an⟩ Ψ Cl where
  cm := hI.cm
  cy := hI.cy
  vn i hi h2 := by
    rw [bitT_setT, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hI.vn i hi h2
    · obtain rfl := of_decide_eq_true hi
      rw [← hu]; exact hw h2
  kc := hI.kc
  an := hI.an

/-- **Claiming a cell no path claimed**: the value's word becomes the cell's, the other claimed
cells' words kept. -/
theorem inv_claim {st : St} {Ψ : ℕ → E} {Cl : ℕ → Prop} {u : V} (hI : Inv F rd σ st Ψ Cl)
    (hu : u = V.n u.idx) (hcy : bitT st.cy (F.cl u.idx) = false) :
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧
      Inv F rd σ ⟨setT st.vn u.idx, setT st.cm (F.cl u.idx), setT st.cy (F.cl u.idx), st.kc, st.an⟩ Ψ' Cl' := by
  have hnc : ¬ Cl (F.cl u.idx) := fun hc ↦ by rw [hI.cy _ hc] at hcy; cases hcy
  let Ψ' : ℕ → E := fun c ↦ if c = F.cl u.idx then σ u else Ψ c
  let Cl' : ℕ → Prop := fun c ↦ Cl c ∨ c = F.cl u.idx
  have he : Ext Ψ Cl Ψ' Cl' := ⟨fun c hc ↦ .inl hc, fun c hc ↦ by
    have : c ≠ F.cl u.idx := fun e ↦ hnc (e ▸ hc)
    simp only [Ψ', this, ↓reduceIte]⟩
  refine ⟨Ψ', Cl', he, ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun i hi h2 ↦ ?_, fun c y hy ↦ ?_, fun c k hk ↦ ?_⟩⟩
  · rw [bitT_setT, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact .inl (hI.cm c hc)
    · exact .inr (of_decide_eq_true hc).symm
  · rw [bitT_setT, Bool.or_eq_true]
    rcases hc with hc | rfl
    · exact .inl (hI.cy c hc)
    · exact .inr (decide_eq_true rfl)
  · rw [bitT_setT, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · obtain ⟨h3, h4⟩ := hI.vn i hi h2
      exact ⟨.inl h3, by rw [he.2 _ h3]; exact h4⟩
    · obtain rfl := of_decide_eq_true hi
      refine ⟨.inr rfl, ?_⟩
      simp only [Ψ', ↓reduceIte]; rw [← hu]
  · obtain ⟨h3, h4⟩ := hI.kc c y hy
    exact ⟨.inl h3, by rw [he.2 c h3]; exact h4⟩
  · obtain ⟨h3, h4⟩ := hI.an c k hk
    exact ⟨.inl h3, h4.ext h3 he⟩

/-- What naming values `us` gives: an extension where the state holds, the values named and of
their numbers, the constants and operations kept, every value named before still named. -/
def NameOk (st st' : St) (Ψ : ℕ → E) (Cl : ℕ → Prop) (us : List V) : Prop :=
  ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv F rd σ st' Ψ' Cl' ∧ (∀ u ∈ us, bitT st'.vn u.idx = true ∧ u = V.n u.idx) ∧
    st'.kc = st.kc ∧ st'.an = st.an ∧ ∀ i, bitT st.vn i = true → bitT st'.vn i = true

/-- **One value named**: known on every path, or first on this path and then in a cell below `2`,
claimed fresh, or justified at its atom (`hs` gives the atom's relation and the operand). -/
theorem name1_spec {s : Stmt} {i : ℕ} {u : V} {st st' : St} {Ψ : ℕ → E} {Cl : ℕ → Prop}
    (h : name1 F s i u st = some st') (hI : Inv F rd σ st Ψ Cl)
    (hs : ∀ a, s = .atom a → a.Holds rd σ ∧ a.vals[i]? = some u) :
    NameOk (F := F) (rd := rd) (σ := σ) st st' Ψ Cl [u] := by
  have hmono : ∀ i', bitT st.vn i' = true → bitT (setT st.vn u.idx) i' = true := fun i' hi ↦ by
    rw [bitT_setT, hi]; rfl
  have hself : bitT (setT st.vn u.idx) u.idx = true := by rw [bitT_setT]; simp
  /- the state with `u` named, its word its cell's -/
  have named : u = V.n u.idx → (2 ≤ F.cl u.idx → Cl (F.cl u.idx) ∧ σ u = Ψ (F.cl u.idx)) →
      NameOk (F := F) (rd := rd) (σ := σ) st ⟨setT st.vn u.idx, st.cm, st.cy, st.kc, st.an⟩ Ψ Cl [u] :=
    fun hu hw ↦ ⟨Ψ, Cl, Ext.refl, inv_name hI hu hw, fun u' hu' ↦ by
      rw [List.mem_singleton] at hu'; subst hu'; exact ⟨hself, hu⟩, rfl, rfl, hmono⟩
  unfold name1 at h
  cases hk : bitT st.vn u.idx with
  | true =>
    /- named on every path before: nothing changes -/
    rw [hk, Bool.cond_true] at h
    cases hv : vnOk u with
    | false => rw [hv, Bool.cond_false] at h; cases h
    | true =>
      rw [hv, Bool.cond_true] at h
      obtain rfl := Option.some.inj h.symm
      refine ⟨Ψ, Cl, Ext.refl, hI, fun u' hu' ↦ ?_, rfl, rfl, fun _ h ↦ h⟩
      rw [List.mem_singleton] at hu'; subst hu'
      exact ⟨hk, vn_of_ok hv⟩
  | false =>
  rw [hk, Bool.cond_false, natSeq_eq] at h
  unfold nameC at h
  cases hv : valOk F u (F.cl u.idx) with
  | false => rw [hv, Bool.cond_false] at h; cases h
  | true =>
  rw [hv, Bool.cond_true] at h
  have hu : u = V.n u.idx := by
    simp only [valOk, Bool.and_eq_true] at hv
    exact vn_of_ok hv.1.1.1
  cases h0 : Nat.blt (F.cl u.idx) 2 with
  | true =>
    /- a cell below `2`: no word to hold -/
    rw [h0, Bool.cond_true] at h
    obtain rfl := Option.some.inj h.symm
    exact named hu fun h2 ↦ absurd (Nat.blt_eq.mp h0) (by omega)
  | false =>
  rw [h0, Bool.cond_false] at h
  cases h1 : bitT st.cy (F.cl u.idx) with
  | false =>
    /- a cell no path claimed: claimed -/
    rw [h1, Bool.not_false, Bool.cond_true, Option.some.injEq] at h
    subst h
    obtain ⟨Ψ', Cl', he, I⟩ := inv_claim hI hu h1
    exact ⟨Ψ', Cl', he, I, fun u' hu' ↦ by
      rw [List.mem_singleton] at hu'; subst hu'; exact ⟨hself, hu⟩, rfl, rfl, hmono⟩
  | true =>
    /- a cell every path claimed: justified -/
    rw [h1, Bool.not_true, Bool.cond_false] at h
    cases h2 : (bitT st.cm (F.cl u.idx) && just F st s i (F.cl u.idx)) with
    | false => rw [h2, Bool.cond_false] at h; cases h
    | true =>
      rw [h2, Bool.cond_true] at h
      obtain rfl := Option.some.inj h.symm
      rw [Bool.and_eq_true] at h2
      refine named hu fun h3 ↦ ⟨hI.cm _ h2.1, ?_⟩
      cases s with
      | atom a =>
        obtain ⟨ha, hvi⟩ := hs a rfl
        exact just_sound hI h2.2 ha hvi h3
      | _ => simp [just] at h2

/-- **Values named**: `us` the operands from `i` of statement `s`, an atom's values from `i` if
it is one. -/
theorem names_spec {s : Stmt} : ∀ {i : ℕ} {us : List V} {st st' : St} {Ψ : ℕ → E} {Cl : ℕ → Prop},
    names F s i us st = some st' → Inv F rd σ st Ψ Cl →
    (∀ a, s = .atom a → a.Holds rd σ ∧ a.vals.drop i = us) →
    NameOk (F := F) (rd := rd) (σ := σ) st st' Ψ Cl us
  | _, [], st, st', Ψ, Cl, h, hI, _ => by
      obtain rfl := Option.some.inj h.symm
      exact ⟨Ψ, Cl, Ext.refl, hI, fun _ h ↦ (nomatch h), rfl, rfl, fun _ h ↦ h⟩
  | i, u :: us, st, st', Ψ, Cl, h, hI, hs => by
      obtain ⟨st1, h1, h2⟩ := obind_some h
      have hs1 : ∀ a, s = .atom a → a.Holds rd σ ∧ a.vals[i]? = some u := fun a e ↦ by
        obtain ⟨ha, hd⟩ := hs a e
        refine ⟨ha, ?_⟩
        rw [← List.head?_drop, hd]; rfl
      obtain ⟨Ψ1, Cl1, e1, I1, n1, k1, a1, m1⟩ := name1_spec h1 hI hs1
      obtain ⟨Ψ2, Cl2, e2, I2, n2, k2, a2, m2⟩ := names_spec h2 I1 fun a e ↦ by
        obtain ⟨ha, hd⟩ := hs a e
        refine ⟨ha, ?_⟩
        rw [← List.drop_drop, hd]; rfl
      refine ⟨Ψ2, Cl2, e1.trans e2, I2, fun u' hu' ↦ ?_, k2.trans k1, a2.trans a1, fun i' h ↦ m2 i' (m1 i' h)⟩
      rcases List.mem_cons.mp hu' with rfl | hu'
      · obtain ⟨hb, he⟩ := n1 u' List.mem_cons_self
        exact ⟨m2 _ hb, he⟩
      · exact n2 u' hu'

/-- The values named hold their cells' words. -/
theorem NameOk.seen {st st' : St} {Ψ : ℕ → E} {Cl : ℕ → Prop} {us : List V}
    (h : NameOk (F := F) (rd := rd) (σ := σ) st st' Ψ Cl us) :
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv F rd σ st' Ψ' Cl' ∧ Seen F σ Ψ' Cl' us := by
  obtain ⟨Ψ', Cl', e, I, n, -, -, -⟩ := h
  refine ⟨Ψ', Cl', e, I, fun v hv h2 ↦ ?_⟩
  obtain ⟨hb, hn⟩ := n v hv
  rw [hn]
  exact I.vn _ hb h2

end Names

/-! ## An atom's keys -/

section File

variable {F : Fx} {rd : Reader} {σ : Val}

/-- Filing keeps the values named and the cells claimed. -/
theorem file1_bits (a : Core.Atom) (i : ℕ) (u : V) (st : St) :
    (file1 F a i u st).vn = st.vn ∧ (file1 F a i u st).cm = st.cm ∧ (file1 F a i u st).cy = st.cy := by
  unfold file1; split <;> exact ⟨rfl, rfl, rfl⟩

/-- **An operand's constant or operation holds** once the atom holds and its values are named:
the operand holds its cell's word, a constant's by `constAt_sound`, an operation's output on its
inputs' words by `keyAt_sound`, those holding their cells' words. -/
theorem file1_inv {st : St} {Ψ : ℕ → E} {Cl : ℕ → Prop} {a : Core.Atom} {i : ℕ} {u : V}
    (hI : Inv F rd σ st Ψ Cl) (ha : a.Holds rd σ) (hv : a.vals[i]? = some u)
    (hn : ∀ w ∈ a.vals, bitT st.vn w.idx = true ∧ w = V.n w.idx) : Inv F rd σ (file1 F a i u st) Ψ Cl := by
  have hu : u ∈ a.vals := List.mem_of_getElem? hv
  /- the atom's values hold their cells' words -/
  have hw : ∀ w ∈ a.vals, 2 ≤ F.cl w.idx → Cl (F.cl w.idx) ∧ σ w = Ψ (F.cl w.idx) := fun w hw h2 ↦ by
    obtain ⟨hb, he⟩ := hn w hw
    rw [he]; exact hI.vn _ hb h2
  unfold file1
  split
  · rename_i y hy
    refine ⟨hI.cm, hI.cy, hI.vn, fun c y' hy' ↦ ?_, hI.an⟩
    rcases getF_setKc hy' with ⟨hk, rfl, rfl⟩ | hy'
    · obtain ⟨hc, hσ⟩ := hw u hu (keyable_two hk)
      exact ⟨hc, by rw [← hσ]; exact constAt_sound hy hv ha⟩
    · exact hI.kc c y' hy'
  · rename_i o ins _ hy
    refine ⟨hI.cm, hI.cy, hI.vn, hI.kc, fun c k hk ↦ ?_⟩
    rcases opsOf_addOp hk with ⟨hk2, rfl, rfl⟩ | hk
    · obtain ⟨hc, hσ⟩ := hw u hu (keyable_two hk2)
      refine ⟨hc, fun h2 ↦ ?_⟩
      have hins : ∀ w ∈ ins, Cl (F.cl w.idx) ∧ σ w = Ψ (F.cl w.idx) := fun w hw' ↦
        hw w (keyAt_mem hy w hw') (h2 _ (mem_keyCells.mpr (List.mem_map_of_mem hw')))
      refine ⟨fun c' hc' ↦ ?_, ?_⟩
      · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp (mem_keyCells.mp hc')
        exact (hins w hw').1
      · show KeyHolds rd (Ψ _) o ((keyCells o (ins.map fun w ↦ F.cl w.idx)).map Ψ)
        rw [keyHolds_keyCells, List.map_map, ← hσ]
        have hm : ins.map σ = ins.map (Ψ ∘ fun w ↦ F.cl w.idx) :=
          List.map_congr_left fun w hw' ↦ (hins w hw').2
        rw [← hm]
        exact keyAt_sound hy hv ha
    · exact hI.an c k hk
  · exact hI

/-- **An atom's constants and operations hold**, filed operand by operand from `i`. -/
theorem fileL_inv {Ψ : ℕ → E} {Cl : ℕ → Prop} {a : Core.Atom} (ha : a.Holds rd σ) :
    ∀ (i : ℕ) (us : List V) (st : St), a.vals.drop i = us → Inv F rd σ st Ψ Cl →
      (∀ w ∈ a.vals, bitT st.vn w.idx = true ∧ w = V.n w.idx) →
      Inv F rd σ (fileL F a i us st) Ψ Cl ∧ (fileL F a i us st).vn = st.vn
  | _, [], st, _, hI, _ => ⟨hI, rfl⟩
  | i, u :: us, st, hd, hI, hn => by
      have hv : a.vals[i]? = some u := by rw [← List.head?_drop, hd]; rfl
      have hb := (file1_bits (F := F) a i u st).1
      obtain ⟨h1, h2⟩ := fileL_inv ha (i + 1) us (file1 F a i u st) (by rw [← List.drop_drop, hd]; rfl)
        (file1_inv hI ha hv hn) (fun w hw ↦ by rw [hb]; exact hn w hw)
      exact ⟨h1, h2.trans hb⟩

end File

/-! ## The walk on a path -/

section Path

variable {F : Fx} {rd : Reader} {σ : Val}

/-- **A walk `r` passes on the path `o`**: from a state holding on the path, the path's values hold
their cells' words, and the state after holds if the path falls through. -/
def PathOk (F : Fx) (rd : Reader) (σ : Val) (r : St → Option St) (o : Out) : Prop :=
  ∀ st st' Ψ Cl, r st = some st' → Inv F rd σ st Ψ Cl → (∀ e ∈ o.evs, e.Holds rd σ) →
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Seen F σ Ψ' Cl' (o.evs.flatMap Ev.uses) ∧
      (∀ es vs, o = .ret es vs → Seen F σ Ψ' Cl' vs) ∧ (∀ es, o = .fall es → Inv F rd σ st' Ψ' Cl')

theorem pathOk_stuck {r : St → Option St} : PathOk F rd σ r .stuck :=
  fun _ _ Ψ Cl _ _ _ ↦ ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.evs] at h, fun _ _ h ↦ (by cases h),
    fun _ h ↦ nomatch h⟩

/-- A statement that names `us` and falls through on events naming them. -/
theorem pathOk_names {s : Stmt} {us : List V} {es : List Ev} (hs : ∀ a, s ≠ .atom a)
    (hu : ∀ v ∈ es.flatMap Ev.uses, v ∈ us) : PathOk F rd σ (names F s 0 us) (.fall es) := by
  intro st st' Ψ Cl h hI _
  obtain ⟨Ψ', Cl', e, I, hS⟩ := (names_spec h hI fun a e ↦ absurd e (hs a)).seen
  exact ⟨Ψ', Cl', e, fun v hv ↦ hS v (hu v hv), fun _ _ h ↦ (by cases h), fun _ _ ↦ I⟩

theorem walkS_atom (a : Core.Atom) : walkS F (.atom a) = sAtom F a := rfl

theorem pathOk_atom (a : Core.Atom) : PathOk F rd σ (walkS F (.atom a)) (walk1 σ (.atom a)) := by
  intro st st' Ψ Cl h hI he
  have ha : a.Holds rd σ := he (.atom a) List.mem_cons_self
  rw [walkS_atom] at h
  unfold sAtom at h
  cases hl : listedA F a with
  | false => rw [hl] at h; cases h
  | true =>
  rw [hl] at h
  obtain ⟨st1, h1, h2⟩ := obind_some h
  obtain rfl := Option.some.inj h2.symm
  obtain ⟨Ψ1, Cl1, e1, I1, n1, -, -, -⟩ := names_spec h1 hI fun a' e ↦ by cases e; exact ⟨ha, rfl⟩
  refine ⟨Ψ1, Cl1, e1, fun v hv h2 ↦ ?_, fun _ _ h ↦ (by cases h),
    fun _ _ ↦ (fileL_inv ha 0 a.vals st1 rfl I1 n1).1⟩
  simp only [walk1, Out.evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, Ev.uses] at hv
  obtain ⟨hb, hn⟩ := n1 v (uses_sub hv)
  rw [hn]; exact I1.vn _ hb h2

theorem pick_out {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ),
    pick σ x args rets j fs = .stuck ∨ ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | [], _ => .inl rfl
  | f :: fs, j => by
      unfold pick
      split
      · exact .inr ⟨f, rfl⟩
      · exact pick_out fs (j + 1)

/-- A block after a statement on the path. -/
theorem pathOk_cons {s : Stmt} {ss : List Stmt} (h1 : PathOk F rd σ (walkS F s) (walk1 σ s))
    (h2 : PathOk F rd σ (walkL F ss) (walk σ ss)) : PathOk F rd σ (walkL F (s :: ss)) (walk σ (s :: ss)) := by
  intro st st' Ψ Cl h hI he
  have e : walkL F (s :: ss) st = obind (walkS F s (force st)) (walkL F ss) := rfl
  rw [e, force_eq] at h
  obtain ⟨st1, hs1, hs2⟩ := obind_some h
  rw [show walk σ (s :: ss) = (walk1 σ s).seq (walk σ ss) from rfl] at he ⊢
  rcases ho : walk1 σ s with e1 | ⟨e1, v1⟩ | _
  · rcases hw : walk σ ss with e2 | ⟨e2, v2⟩ | _
    · rw [ho, hw] at he
      simp only [Out.seq, Out.pre, Out.evs, List.mem_append] at he
      obtain ⟨Ψ1, Cl1, x1, S1, -, I1⟩ := h1 st st1 Ψ Cl hs1 hI (by rw [ho]; exact fun e h ↦ he e (.inl h))
      obtain ⟨Ψ2, Cl2, x2, S2, -, I2⟩ := h2 st1 st' Ψ1 Cl1 hs2 (I1 e1 ho) (by rw [hw]; exact fun e h ↦ he e (.inr h))
      rw [ho] at S1; rw [hw] at S2 I2
      refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun _ _ h ↦ (by cases h), fun _ _ ↦ I2 e2 rfl⟩
      simp only [Out.seq, Out.pre, Out.evs, List.flatMap_append, List.mem_append] at hv
      rcases hv with hv | hv
      · exact S1.ext x2 v hv
      · exact S2 v hv
    · rw [ho, hw] at he
      simp only [Out.seq, Out.pre, Out.evs, List.mem_append] at he
      obtain ⟨Ψ1, Cl1, x1, S1, -, I1⟩ := h1 st st1 Ψ Cl hs1 hI (by rw [ho]; exact fun e h ↦ he e (.inl h))
      obtain ⟨Ψ2, Cl2, x2, S2, R2, -⟩ := h2 st1 st' Ψ1 Cl1 hs2 (I1 e1 ho) (by rw [hw]; exact fun e h ↦ he e (.inr h))
      rw [ho] at S1; rw [hw] at S2 R2
      refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun es vs h ↦ ?_, fun _ h ↦ nomatch h⟩
      · simp only [Out.seq, Out.pre, Out.evs, List.flatMap_append, List.mem_append] at hv
        rcases hv with hv | hv
        · exact S1.ext x2 v hv
        · exact S2 v hv
      · simp only [Out.seq, Out.pre, Out.ret.injEq] at h
        rw [← h.2]; exact R2 e2 v2 rfl
    · exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.seq, Out.pre, Out.evs] at h, fun _ _ h ↦ by
        simp [Out.seq, Out.pre] at h, fun _ h ↦ by simp [Out.seq, Out.pre] at h⟩
  · rw [ho] at he
    obtain ⟨Ψ1, Cl1, x1, S1, R1, -⟩ := h1 st st1 Ψ Cl hs1 hI (by rw [ho]; exact he)
    rw [ho] at S1 R1
    exact ⟨Ψ1, Cl1, x1, S1, fun es vs h ↦ by cases h; exact R1 _ _ rfl, fun _ h ↦ nomatch h⟩
  · exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.seq, Out.evs] at h, fun _ _ h ↦ (by cases h),
      fun _ h ↦ nomatch h⟩

theorem pathOk_nil : PathOk F rd σ (walkL F []) (walk σ []) := by
  intro st st' Ψ Cl h hI _
  obtain rfl := Option.some.inj h.symm
  exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [walk, Out.evs] at h, fun _ _ h ↦ (by cases h), fun _ _ ↦ hI⟩

/-- A branch's condition and its block's values: what its path names. -/
theorem uses_inK {c v : V} {e2 : List Ev} (h : v ∈ ([Ev.inK c] ++ e2).flatMap Ev.uses) :
    v = c ∨ v ∈ e2.flatMap Ev.uses := by
  rw [List.flatMap_append, List.mem_append, show [Ev.inK c].flatMap Ev.uses = [c] from rfl,
    List.mem_singleton] at h
  exact h

/-- **A branch**: its condition named, then the block the path takes, joined. -/
theorem pathOk_ite (c : V) (z n : List Stmt) (hz : PathOk F rd σ (walkL F z) (walk σ z))
    (hn : PathOk F rd σ (walkL F n) (walk σ n)) : PathOk F rd σ (walkS F (.ite c z n)) (walk1 σ (.ite c z n)) := by
  intro st st' Ψ Cl h hI he
  have e : walkS F (.ite c z n) st = obind (names F (.ite c z n) 0 [c] st) fun st1 ↦
      obind (walkL F z st1) fun a ↦ obind (walkL F n st1) fun b ↦ some (join st1 a b) := rfl
  rw [e] at h
  obtain ⟨st1, h1, h2⟩ := obind_some h
  obtain ⟨a, ha, h3⟩ := obind_some h2
  obtain ⟨b, hb, h4⟩ := obind_some h3
  obtain rfl := Option.some.inj h4.symm
  obtain ⟨Ψ1, Cl1, x1, I1, S1⟩ := (names_spec h1 hI fun _ e ↦ by cases e).seen
  have hw : walk1 σ (.ite c z n) = (if σ c = 0 then walk σ z else walk σ n).pre [.inK c] := rfl
  rw [hw] at he ⊢
  /- the block the path takes -/
  have blk : ∀ (r : St → Option St) (o : Out) (x : St), PathOk F rd σ r o → r st1 = some x →
      (∀ e ∈ (o.pre [.inK c]).evs, e.Holds rd σ) → (∀ Ψ' Cl', Ext Ψ1 Cl1 Ψ' Cl' → Inv F rd σ x Ψ' Cl' →
        Inv F rd σ (join st1 a b) Ψ' Cl') →
      ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Seen F σ Ψ' Cl' ((o.pre [.inK c]).evs.flatMap Ev.uses) ∧
        (∀ es vs, o.pre [.inK c] = .ret es vs → Seen F σ Ψ' Cl' vs) ∧
        (∀ es, o.pre [.inK c] = .fall es → Inv F rd σ (join st1 a b) Ψ' Cl') := by
    intro r o x hr hx hev hj
    rcases o with e2 | ⟨e2, v2⟩ | _
    · obtain ⟨Ψ2, Cl2, x2, S2, -, I2⟩ := hr st1 x Ψ1 Cl1 hx I1 fun e hm ↦ hev e (List.mem_cons_of_mem _ hm)
      refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun _ _ h ↦ (by cases h), fun _ _ ↦ hj _ _ x2 (I2 e2 rfl)⟩
      rcases uses_inK hv with rfl | hv
      · exact S1.ext x2 v List.mem_cons_self
      · exact S2 v hv
    · obtain ⟨Ψ2, Cl2, x2, S2, R2, -⟩ := hr st1 x Ψ1 Cl1 hx I1 fun e hm ↦ hev e (List.mem_cons_of_mem _ hm)
      refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun es vs h ↦ ?_, fun _ h ↦ nomatch h⟩
      · rcases uses_inK hv with rfl | hv
        · exact S1.ext x2 v List.mem_cons_self
        · exact S2 v hv
      · simp only [Out.pre, Out.ret.injEq] at h
        rw [← h.2]; exact R2 e2 v2 rfl
    · exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.pre, Out.evs] at h, fun _ _ h ↦ (by cases h),
        fun _ h ↦ nomatch h⟩
  by_cases hc : σ c = 0
  · simp only [hc, ↓reduceIte] at he ⊢
    exact blk _ _ a hz ha he fun Ψ' Cl' x I ↦ inv_join I1 x (.inl I)
  · simp only [hc, ↓reduceIte] at he ⊢
    exact blk _ _ b hn hb he fun Ψ' Cl' x I ↦ inv_join I1 x (.inr I)

/-- What a `match`'s arms' walk gives: from a running join that holds, the result holds; on the
path's arm, it passes and the result holds. -/
def ArmsOk (F : Fx) (rd : Reader) (σ : Val) (as : List (List Stmt)) : Prop :=
  ∀ (x : V) (k : ℕ) (base : St) (acc : Option St) (r : St) (Ψ : ℕ → E) (Cl : ℕ → Prop),
    walkA F as base acc = some r → Inv F rd σ base Ψ Cl →
    (∀ a Ψ' Cl', acc = some a → Ext Ψ Cl Ψ' Cl' → Inv F rd σ a Ψ' Cl' → Inv F rd σ r Ψ' Cl') ∧
    ((∀ e ∈ (walkArms σ x k as).evs, e.Holds rd σ) → ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧
      Seen F σ Ψ' Cl' ((walkArms σ x k as).evs.flatMap Ev.uses) ∧
      (∀ es vs, walkArms σ x k as = .ret es vs → Seen F σ Ψ' Cl' vs) ∧
      (∀ es, walkArms σ x k as = .fall es → Inv F rd σ r Ψ' Cl'))

theorem armsOk_nil : ArmsOk F rd σ [] := by
  intro x k base acc r Ψ Cl h _
  obtain rfl := Option.some.inj h.symm
  refine ⟨fun a _ _ e _ I ↦ by subst e; exact I, fun _ ↦ ⟨Ψ, Cl, Ext.refl, ?_, fun _ _ h ↦ (by cases h),
    fun _ h ↦ nomatch h⟩⟩
  intro v hv; simp [walkArms, Out.evs] at hv

theorem armsOk_cons {a : List Stmt} {as : List (List Stmt)} (ha : PathOk F rd σ (walkL F a) (walk σ a))
    (has : ArmsOk F rd σ as) : ArmsOk F rd σ (a :: as) := by
  intro x k base acc r Ψ Cl h hI
  have e : walkA F (a :: as) base acc = obind (walkL F a base) fun b ↦ walkA F as base (some (joinO base acc b)) := rfl
  rw [e] at h
  obtain ⟨b, hb, h2⟩ := obind_some h
  have IH := has x (k + 1) base _ r Ψ Cl h2 hI
  refine ⟨fun a' Ψ' Cl' ea x' I ↦ IH.1 _ Ψ' Cl' rfl x' ?_, fun he ↦ ?_⟩
  · subst ea; exact inv_join hI x' (.inl I)
  · have hw : walkArms σ x k (a :: as) = if σ x = ofK (addressOfIndex k) then walk σ a else walkArms σ x (k + 1) as := rfl
    rw [hw] at he ⊢
    by_cases hx : σ x = ofK (addressOfIndex k)
    · simp only [hx, ↓reduceIte] at he ⊢
      obtain ⟨Ψ', Cl', x', S, R, I⟩ := ha base b Ψ Cl hb hI he
      exact ⟨Ψ', Cl', x', S, R, fun es hf ↦ IH.1 _ Ψ' Cl' rfl x' (inv_joinO hI x' (I es hf))⟩
    · simp only [hx, ↓reduceIte] at he ⊢
      exact IH.2 he

mutual
theorem pathOk_stmt : ∀ s : Stmt, PathOk F rd σ (walkS F s) (walk1 σ s)
  | .atom a => pathOk_atom a
  | .ite c z n => pathOk_ite c z n (pathOk_blk z) (pathOk_blk n)
  | .match_ x arms => by
      intro st st' Ψ Cl h hI he
      have e : walkS F (.match_ x arms) st = obind (names F (.match_ x arms) 0 [x] st) fun st1 ↦
          walkA F arms st1 none := rfl
      rw [e] at h
      obtain ⟨st1, h1, h2⟩ := obind_some h
      obtain ⟨Ψ1, Cl1, x1, I1, -⟩ := (names_spec h1 hI fun _ e ↦ by cases e).seen
      obtain ⟨Ψ2, Cl2, x2, S2, R2, I2⟩ := (pathOk_arms arms x 0 st1 none st' Ψ1 Cl1 h2 I1).2 he
      exact ⟨Ψ2, Cl2, x1.trans x2, S2, R2, I2⟩
  | .call f args rets => pathOk_names (fun _ h ↦ nomatch h) fun v hv ↦ by
      simpa [walk1, Out.evs, Ev.uses] using hv
  | .callIf c f args => by
      have hw : walk1 σ (.callIf c f args) = .fall [.inK c, if σ c = 0 then .skip f args else .call f args []] := rfl
      rw [hw]
      refine pathOk_names (fun _ h ↦ nomatch h) fun v hv ↦ ?_
      by_cases hc : σ c = 0 <;> simp [hc, Ev.uses] at hv ⊢ <;> tauto
  | .dispatch x fs args rets => by
      rcases pick_out (σ := σ) (x := x) (args := args) (rets := rets) fs 0 with hp | ⟨f, hp⟩
      · rw [show walk1 σ (.dispatch x fs args rets) = pick σ x args rets 0 fs from rfl, hp]
        exact pathOk_stuck
      · rw [show walk1 σ (.dispatch x fs args rets) = pick σ x args rets 0 fs from rfl, hp]
        refine pathOk_names (fun _ h ↦ nomatch h) fun v hv ↦ ?_
        simp [Ev.uses] at hv ⊢; tauto
  | .ret vs => by
      intro st st' Ψ Cl h hI _
      obtain ⟨Ψ', Cl', x', I, S⟩ := (names_spec h hI fun _ e ↦ by cases e).seen
      exact ⟨Ψ', Cl', x', fun _ h ↦ by simp [walk1, Out.evs] at h, fun es vs' h ↦ by
        cases h; exact S, fun _ h ↦ nomatch h⟩

theorem pathOk_blk : ∀ ss : List Stmt, PathOk F rd σ (walkL F ss) (walk σ ss)
  | [] => pathOk_nil
  | s :: ss => pathOk_cons (pathOk_stmt s) (pathOk_blk ss)

theorem pathOk_arms : ∀ as : List (List Stmt), ArmsOk F rd σ as
  | [] => armsOk_nil
  | a :: as => armsOk_cons (pathOk_blk a) (pathOk_arms as)
end

end Path

/-! ## What every value met gives -/

section Static

variable {F : Fx}

/-- What the walk checks of the values `vs`, the temporaries `ts` and the atoms `as` it meets,
whatever the path. -/
def StatOk (F : Fx) (vs ts : List V) (as : List Core.Atom) : Prop :=
  (∀ v ∈ vs, valOk F v (F.cl v.idx) = true) ∧ (∀ t ∈ ts, listedT F.tt t (F.cl t.idx) = true) ∧
    ∀ a ∈ as, listedA F a = true

theorem StatOk.append {vs ts vs' ts' : List V} {as as' : List Core.Atom} (h : StatOk F vs ts as)
    (h' : StatOk F vs' ts' as') : StatOk F (vs ++ vs') (ts ++ ts') (as ++ as') := by
  refine ⟨fun v hv ↦ ?_, fun t ht ↦ ?_, fun a ha ↦ ?_⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact h.1 v hv
    · exact h'.1 v hv
  · rcases List.mem_append.mp ht with ht | ht
    · exact h.2.1 t ht
    · exact h'.2.1 t ht
  · rcases List.mem_append.mp ha with ha | ha
    · exact h.2.2 a ha
    · exact h'.2.2 a ha

theorem StatOk.nil : StatOk F [] [] [] := ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ nomatch h⟩

/-- Values checked, no temporary or atom. -/
theorem StatOk.of_vals {vs : List V} (h : ∀ v ∈ vs, valOk F v (F.cl v.idx) = true) : StatOk F vs [] [] :=
  ⟨h, fun _ h ↦ (nomatch h), fun _ h ↦ nomatch h⟩

/-- **Every value named on every path passed its occurrence's checks** when it was first named on
the path: so an occurrence the walk skips (`name1`'s first case) has them too. -/
def VnOk (F : Fx) (st : St) : Prop := ∀ i, bitT st.vn i = true → valOk F (V.n i) (F.cl i) = true

theorem VnOk.join {base a b : St} (ha : VnOk F a) : VnOk F (ShareW.join base a b) := fun i hi ↦ by
  rw [ShareW.join, bitT_land, Bool.and_eq_true] at hi; exact ha i hi.1

theorem VnOk.joinO {base b : St} {acc : Option St} (hacc : ∀ a, acc = some a → VnOk F a) (hb : VnOk F b) :
    VnOk F (joinO base acc b) := by
  cases acc with
  | none => exact hb
  | some a => exact VnOk.join (hacc a rfl)

/-- `valOk` reads a value's cell by its number only, so `V.n` of a value's number passes it when the
value does. -/
theorem valOk_vn {u : V} (hu : u = V.n u.idx) (h : valOk F (V.n u.idx) (F.cl u.idx) = true) :
    valOk F u (F.cl u.idx) = true := by rw [hu]; exact h

/-- **Naming checks every value's occurrence facts**, and keeps `VnOk`. -/
theorem names_valOk {s : Stmt} : ∀ {i : ℕ} {us : List V} {st st' : St}, names F s i us st = some st' →
    VnOk F st → VnOk F st' ∧ ∀ u ∈ us, valOk F u (F.cl u.idx) = true
  | _, [], _, _, h, hv => by obtain rfl := Option.some.inj h.symm; exact ⟨hv, fun _ h ↦ nomatch h⟩
  | i, u :: us, st, st', h, hv => by
      obtain ⟨st1, h1, h2⟩ := obind_some h
      /- one value -/
      have one : VnOk F st1 ∧ valOk F u (F.cl u.idx) = true := by
        unfold name1 at h1
        cases hk : bitT st.vn u.idx with
        | true =>
          rw [hk, Bool.cond_true] at h1
          cases hu : vnOk u with
          | false => rw [hu, Bool.cond_false] at h1; cases h1
          | true =>
            rw [hu, Bool.cond_true] at h1
            obtain rfl := Option.some.inj h1.symm
            exact ⟨hv, valOk_vn (vn_of_ok hu) (hv _ hk)⟩
        | false =>
          rw [hk, Bool.cond_false, natSeq_eq] at h1
          unfold nameC at h1
          cases hvo : valOk F u (F.cl u.idx) with
          | false => rw [hvo, Bool.cond_false] at h1; cases h1
          | true =>
            rw [hvo, Bool.cond_true] at h1
            have hu : u = V.n u.idx := by
              simp only [valOk, Bool.and_eq_true] at hvo; exact vn_of_ok hvo.1.1.1
            /- every outcome sets `u`'s bit alone among the values -/
            have hset : ∀ st'' : St, st''.vn = setT st.vn u.idx → VnOk F st'' := fun st'' e i' hi ↦ by
              rw [e, bitT_setT, Bool.or_eq_true] at hi
              rcases hi with hi | hi
              · exact hv i' hi
              · obtain rfl := of_decide_eq_true hi; rw [← hu]; exact hvo
            refine ⟨?_, rfl⟩
            revert h1
            cases Nat.blt (F.cl u.idx) 2 <;> cases bitT st.cy (F.cl u.idx) <;>
              cases (bitT st.cm (F.cl u.idx) && just F st s i (F.cl u.idx)) <;>
              simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Option.some.injEq,
                reduceCtorEq, false_implies] <;> intro h1 <;> exact hset _ (by rw [← h1])
      obtain ⟨hv2, hall⟩ := names_valOk h2 one.1
      exact ⟨hv2, fun u' hu' ↦ by
        rcases List.mem_cons.mp hu' with rfl | hu'
        · exact one.2
        · exact hall u' hu'⟩

/-- Filing keeps the values named. -/
theorem fileL_vn (a : Core.Atom) : ∀ (i : ℕ) (us : List V) (st : St), (fileL F a i us st).vn = st.vn
  | _, [], _ => rfl
  | i, u :: us, st => (fileL_vn a (i + 1) us _).trans (file1_bits a i u st).1

/-- A statement that names `us`, its uses among them, has no atom and no temporary. -/
theorem stat_names {s : Stmt} {us : List V} {st st' : St} (h : names F s 0 us st = some st') (hv : VnOk F st)
    (hu : ∀ v ∈ Stmt.uses s, v ∈ us) (ht : Stmt.tmps s = []) (ha : sAtoms s = []) :
    VnOk F st' ∧ StatOk F (Stmt.uses s ++ Stmt.tmps s) (Stmt.tmps s) (sAtoms s) := by
  rw [ht, ha, List.append_nil]
  obtain ⟨h1, h2⟩ := names_valOk h hv
  exact ⟨h1, StatOk.of_vals fun v hv ↦ h2 v (hu v hv)⟩

mutual
/-- **A statement's walk checks every value and atom it meets.** -/
theorem stat_stmt : ∀ (s : Stmt) (st st' : St), walkS F s st = some st' → VnOk F st →
    VnOk F st' ∧ StatOk F (Stmt.uses s ++ Stmt.tmps s) (Stmt.tmps s) (sAtoms s)
  | .atom a, st, st', h, hv => by
      rw [walkS_atom] at h
      unfold sAtom at h
      cases hl : listedA F a with
      | false => rw [hl] at h; cases h
      | true =>
      rw [hl] at h
      obtain ⟨st1, h1, h2⟩ := obind_some h
      obtain rfl := Option.some.inj h2.symm
      obtain ⟨hv1, hval⟩ := names_valOk h1 hv
      refine ⟨fun i hi ↦ hv1 i (by rwa [fileL_vn] at hi), fun v hv' ↦ hval v ?_, fun t ht ↦ ?_, fun a' ha' ↦ ?_⟩
      · simp only [Stmt.uses, Stmt.tmps, List.mem_append] at hv'
        rcases hv' with hv' | hv'
        · exact uses_sub hv'
        · exact tmps_sub hv'
      · simp only [Stmt.tmps] at ht
        cases a <;> simp only [atomTmps, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
          simp only [listedA, Bool.and_eq_true] at hl
        · rcases ht with rfl | rfl
          · exact hl.1
          · exact hl.2
        · subst ht; exact hl
      · simp only [sAtoms, List.mem_singleton] at ha'; subst ha'; exact hl
  | .ite c z n, st, st', h, hv => by
      have e : walkS F (.ite c z n) st = obind (names F (.ite c z n) 0 [c] st) fun st1 ↦
          obind (walkL F z st1) fun a ↦ obind (walkL F n st1) fun b ↦ some (join st1 a b) := rfl
      rw [e] at h
      obtain ⟨st1, h1, h2⟩ := obind_some h
      obtain ⟨a, ha, h3⟩ := obind_some h2
      obtain ⟨b, hb, h4⟩ := obind_some h3
      obtain rfl := Option.some.inj h4.symm
      obtain ⟨hv1, hc⟩ := names_valOk h1 hv
      obtain ⟨hva, Hz⟩ := stat_blk z st1 a ha hv1
      obtain ⟨-, Hn⟩ := stat_blk n st1 b hb hv1
      have Hc : StatOk F [c] [] [] := StatOk.of_vals hc
      have H := Hc.append (Hz.append Hn)
      refine ⟨VnOk.join hva, fun v hv ↦ H.1 v ?_, fun t ht ↦ H.2.1 t ?_, fun a' ha' ↦ H.2.2 a' ?_⟩
      · simp only [Stmt.uses, Stmt.tmps, List.mem_append, List.mem_cons] at hv ⊢; tauto
      · simp only [Stmt.tmps, List.mem_append, List.nil_append] at ht ⊢; tauto
      · simpa [sAtoms] using ha'
  | .match_ x arms, st, st', h, hv => by
      have e : walkS F (.match_ x arms) st = obind (names F (.match_ x arms) 0 [x] st) fun st1 ↦
          walkA F arms st1 none := rfl
      rw [e] at h
      obtain ⟨st1, h1, h2⟩ := obind_some h
      obtain ⟨hv1, hx⟩ := names_valOk h1 hv
      obtain ⟨hvr, Ha⟩ := stat_arms arms st1 none st' h2 hv1 fun _ h ↦ nomatch h
      have Hx : StatOk F [x] [] [] := StatOk.of_vals hx
      have H := Hx.append Ha
      refine ⟨hvr, fun v hv ↦ H.1 v ?_, fun t ht ↦ H.2.1 t ?_, fun a' ha' ↦ H.2.2 a' ?_⟩
      · simp only [Stmt.uses, Stmt.tmps, List.mem_append, List.mem_cons] at hv ⊢; tauto
      · simpa [Stmt.tmps] using ht
      · simpa [sAtoms] using ha'
  | .call f args rets, _, _, h, hv => stat_names h hv (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | .callIf c f args, _, _, h, hv => stat_names h hv (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | .dispatch x fs args rets, _, _, h, hv => stat_names h hv (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | .ret vs, _, _, h, hv => stat_names h hv (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl

/-- **A block's walk checks every value and atom it meets.** -/
theorem stat_blk : ∀ (ss : List Stmt) (st st' : St), walkL F ss st = some st' → VnOk F st →
    VnOk F st' ∧ StatOk F (Stmt.usesList ss ++ Stmt.tmpsList ss) (Stmt.tmpsList ss) (lAtoms ss)
  | [], st, st', h, hv => by obtain rfl := Option.some.inj h.symm; exact ⟨hv, StatOk.nil⟩
  | s :: ss, st, st', h, hv => by
      have e : walkL F (s :: ss) st = obind (walkS F s (force st)) (walkL F ss) := rfl
      rw [e, force_eq] at h
      obtain ⟨st1, h1, h2⟩ := obind_some h
      obtain ⟨hv1, H1⟩ := stat_stmt s st st1 h1 hv
      obtain ⟨hv2, H2⟩ := stat_blk ss st1 st' h2 hv1
      have H := H1.append H2
      refine ⟨hv2, fun v hv ↦ H.1 v ?_, fun t ht ↦ H.2.1 t ?_, fun a ha ↦ H.2.2 a ?_⟩
      · simp only [Stmt.usesList, Stmt.tmpsList, List.mem_append] at hv ⊢; tauto
      · simpa [Stmt.tmpsList] using ht
      · simpa [lAtoms] using ha

/-- **The arms' walk checks every value and atom it meets**, the running join keeping `VnOk`. -/
theorem stat_arms : ∀ (as : List (List Stmt)) (base : St) (acc : Option St) (r : St), walkA F as base acc = some r →
    VnOk F base → (∀ a, acc = some a → VnOk F a) →
    VnOk F r ∧ StatOk F (Stmt.usesArms as ++ Stmt.tmpsArms as) (Stmt.tmpsArms as) (aAtoms as)
  | [], base, acc, r, h, hv, hacc => by
      obtain rfl := Option.some.inj h.symm
      refine ⟨?_, StatOk.nil⟩
      cases acc with
      | none => exact hv
      | some a => exact hacc a rfl
  | a :: as, base, acc, r, h, hv, hacc => by
      have e : walkA F (a :: as) base acc = obind (walkL F a base) fun b ↦ walkA F as base (some (joinO base acc b)) := rfl
      rw [e] at h
      obtain ⟨b, hb, h2⟩ := obind_some h
      obtain ⟨hvb, H1⟩ := stat_blk a base b hb hv
      obtain ⟨hvr, H2⟩ := stat_arms as base _ r h2 hv fun a' e ↦ by
        cases e; exact VnOk.joinO hacc hvb
      have H := H1.append H2
      refine ⟨hvr, fun v hv ↦ H.1 v ?_, fun t ht ↦ H.2.1 t ?_, fun a' ha ↦ H.2.2 a' ?_⟩
      · simp only [Stmt.usesArms, Stmt.tmpsArms, List.mem_append] at hv ⊢; tauto
      · simpa [Stmt.tmpsArms] using ht
      · simpa [aAtoms] using ha
end

theorem runOk_spec {base : ℕ} : ∀ {k0 : ℕ} {vs : List V}, runOk F base k0 vs = true → ∀ (k : ℕ) (hk : k < vs.length),
    vs[k] = V.n vs[k].idx ∧ F.cl vs[k].idx = base + (k0 + k) ∧ (vs[k].idx, base + (k0 + k)) ∈ F.runs
  | _, [], _, k, hk => by simp at hk
  | k0, v :: vs, h, k, hk => by
      simp only [runOk, Bool.and_eq_true, nbeq_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases k with
      | zero =>
        obtain ⟨e, hm⟩ := listed_spec h2
        simp only [List.getElem_cons_zero, Nat.add_zero]
        exact ⟨e, h1, hm⟩
      | succ k =>
        have := runOk_spec h3 k (by simpa using hk)
        simp only [List.getElem_cons_succ]
        rw [show k0 + (k + 1) = k0 + 1 + k by omega]; exact this

end Static

/-! ## The start and the whole path -/

section Init

variable {F : Fx} {rd : Reader} {σ : Val}

/-- What the start's state holds while the fixed cells are claimed: no value named, the cells
claimed on every path those on some path, no operation, each constant a fixed cell's, claimed. -/
def InitOk (P : Plumb) (st : St) : Prop :=
  st.vn = 0 ∧ st.cm = st.cy ∧ st.an = .nil ∧
    ∀ c y, getF st.kc c = some y → bitT st.cy c = true ∧ (c, PC.k y.1 y.2) ∈ P.stat

/-- A cell claimed stays claimed through the start's steps. -/
theorem init_keep (o : ℕ) : ∀ (l : List (ℕ × PC)) (st : St), bitT st.cy o = true →
    bitT (l.foldl initStep st).cy o = true
  | [], _, h => h
  | q :: l, st, h => init_keep o l _ (by
      unfold initStep; split
      · simp only [bitT_setT, h, Bool.true_or]
      · exact h)

/-- The start's steps over fixed cells of `P` keep `InitOk` and claim each constant's cell. -/
theorem init_go (P : Plumb) : ∀ (l : List (ℕ × PC)) (st : St), (∀ q ∈ l, q ∈ P.stat) → InitOk P st →
    InitOk P (l.foldl initStep st) ∧ ∀ o a b, (o, PC.k a b) ∈ l → bitT (l.foldl initStep st).cy o = true
  | [], st, _, h => ⟨h, fun _ _ _ h ↦ (by cases h)⟩
  | q :: l, st, hl, h => by
      obtain ⟨o, pc⟩ := q
      /- one step keeps `InitOk` -/
      have step : InitOk P (initStep st (o, pc)) := by
        unfold initStep
        cases pc with
        | fpg e => exact h
        | k a b =>
          refine ⟨h.1, by simp only [h.2.1], h.2.2.1, fun c y hy ↦ ?_⟩
          rcases getF_setKc hy with ⟨-, rfl, rfl⟩ | hy
          · exact ⟨by simp [bitT_setT], hl _ List.mem_cons_self⟩
          · obtain ⟨h1, h2⟩ := h.2.2.2 c y hy
            exact ⟨by simp [bitT_setT, h1], h2⟩
      have IH := init_go P l _ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) step
      refine ⟨IH.1, fun o' a b hm ↦ ?_⟩
      rcases List.mem_cons.mp hm with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact init_keep o' l _ (by simp [initStep, bitT_setT])
      · exact IH.2 o' a b hm

/-- The fixed cells' words. -/
noncomputable def psi0 (P : Plumb) (c : ℕ) : E :=
  match getF (statCst P) c with
  | some (a, b) => OffsetInstruction.immediateWord a b
  | none => 0

/-- `listsOk` keeps each fixed cell's constant in `statCst`. -/
theorem statCst_of {P : Plumb} {n : ℕ} (hl : listsOk P n = true) {o a b : ℕ} (hm : (o, PC.k a b) ∈ P.stat) :
    getF (statCst P) o = some (a, b) := by
  simp only [listsOk, Exec.Trie.seq_eq, natSeq_eq, Bool.and_eq_true, List.all_eq_true] at hl
  have := (hl.1.1.1.1.1 _ hm).2
  simpa using this

/-- **The start holds** with the fixed cells claimed at their constants. -/
theorem init_inv {P : Plumb} {n : ℕ} (hl : listsOk P n = true) :
    Inv F rd σ (init P) (psi0 P) (fun c ↦ bitT (init P).cy c = true) ∧
      ∀ o a b, (o, PC.k a b) ∈ P.stat → bitT (init P).cy o = true := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := init_go P P.stat ⟨0, 0, 0, .nil, .nil⟩ (fun _ h ↦ h)
    ⟨rfl, rfl, rfl, fun c y hy ↦ by simp [getF_eq, Trie.get] at hy⟩
  refine ⟨⟨fun c hc ↦ ?_, fun c hc ↦ hc, fun i hi ↦ ?_, fun c y hy ↦ ?_, fun c k hk ↦ ?_⟩, h4⟩
  · show bitT (init P).cy c = true
    have : (init P).cm = (init P).cy := h1
    rw [← this]; exact hc
  · have : (init P).vn = 0 := h0
    rw [this, bitT_zero] at hi; cases hi
  · obtain ⟨hc, hm⟩ := h3 c y hy
    refine ⟨hc, ?_⟩
    show psi0 P c = _
    simp only [psi0, statCst_of hl hm]
  · have : (init P).an = .nil := h2
    rw [this] at hk
    simp [opsOf, getF_eq, Trie.get] at hk

/-- No value is named at the start. -/
theorem init_vn (P : Plumb) : (init P).vn = 0 := by
  have : ∀ (l : List (ℕ × PC)) (st : St), (l.foldl initStep st).vn = st.vn := by
    intro l
    induction l with
    | nil => exact fun _ ↦ rfl
    | cons q l ih => intro st; rw [List.foldl_cons, ih]; unfold initStep; split <;> rfl
  exact this _ _

/-- The start has `VnOk`: no value named. -/
theorem vnOk_init (F : Fx) (P : Plumb) : VnOk F (init P) := fun i hi ↦ by
  rw [init_vn, bitT_zero] at hi; cases hi

end Init

section Whole

variable {F : Fx} {rd : Reader} {σ : Val}

/-- **One word per cell on a returning path**: the parameters named at the start, the body
walked, every value the path names holds its cell's word, the fixed cells their constants. -/
theorem path_of_walk {P : Plumb} {n : ℕ} {params : List V} {body : List Stmt} {st0 st' : St} {es : List Ev}
    {vs : List V} (hl : listsOk P n = true) (hp : names F (.ret params) 0 params (init P) = some st0)
    (hb : walkL F body st0 = some st') (hw : walk σ body = .ret es vs) (he : ∀ e ∈ es, e.Holds rd σ) :
    ∃ Ψ : ℕ → E, (∀ v ∈ params ++ es.flatMap Ev.uses ++ vs, 2 ≤ F.cl v.idx → σ v = Ψ (F.cl v.idx)) ∧
      ∀ o a b, (o, PC.k a b) ∈ P.stat → Ψ o = OffsetInstruction.immediateWord a b := by
  obtain ⟨I0, hstat⟩ := init_inv (F := F) (rd := rd) (σ := σ) hl
  obtain ⟨Ψ1, Cl1, x1, I1, S1⟩ := (names_spec hp I0 fun _ e ↦ by cases e).seen
  obtain ⟨Ψ2, Cl2, x2, S2, R2, -⟩ := pathOk_blk body st0 st' Ψ1 Cl1 hb I1 (by rw [hw]; exact he)
  rw [hw] at S2 R2
  refine ⟨Ψ2, fun v hv h2 ↦ ?_, fun o a b hm ↦ ?_⟩
  · simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact ((S1.ext x2) v hv h2).2
    · exact (S2 v hv h2).2
    · exact (R2 es vs rfl v hv h2).2
  · have := (x1.trans x2).2 o (hstat o a b hm)
    rw [this]
    show psi0 P o = _
    simp only [psi0, statCst_of hl hm]

end Whole

end
end LeanVM.Guest.B2C.ShareW
