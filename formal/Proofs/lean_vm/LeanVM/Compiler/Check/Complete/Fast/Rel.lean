/-
  LeanVM.Compiler.Check.Complete.Fast.Rel

  The fast state against the state of `checkC`.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.Prim

/-!
# The fast state is the state of `checkC`

`Rel f s`: the fast state `f` says what `s` says. The sets agree from bit 64 on, and the definition of every cell and
the loads every cell holds are the same. Nothing else is asked, of the tables or of the sets among themselves, so a
merge keeps it with any sets. Every read of `Prim.lean` equals its counterpart (`atCell_eq`, ...), and every write
keeps `Rel`.
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

/-! ## The recursors as usual functions -/


theorem beq_of_ne {m n : Nat} (h : m ≠ n) : Nat.beq m n = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h

/-! ## Sets -/

theorem sh_stir (X r : Nat) : stir X r >>> 64 = X >>> 64 := by
  have h : (r % 18446744073709551557) >>> 64 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
  show (X ^^^ r % 18446744073709551557) >>> 64 = _
  rw [Nat.shiftRight_xor_distrib, h, Nat.xor_zero]

/-- **The union.** -/
theorem sh_un (A B : Nat) : un A B >>> 64 = A >>> 64 ||| B >>> 64 := by
  rw [un, sh_stir]; exact Nat.shiftRight_or_distrib

/-- **The intersection.** -/
theorem sh_it (A B : Nat) : it A B >>> 64 = A >>> 64 &&& B >>> 64 := by
  rw [it, sh_stir]; exact Nat.shiftRight_and_distrib

theorem sh_one (c : Nat) : Nat.shiftLeft 1 (Nat.add c 64) >>> 64 = 1 <<< c := by
  show 1 <<< (c + 64) >>> 64 = _
  rw [Nat.shiftLeft_add, Nat.shiftLeft_shiftRight]

theorem sh_ins (S c : Nat) : ins S c >>> 64 = S >>> 64 ||| 1 <<< c := by rw [ins, sh_un, sh_one]

theorem bit_eq (S c : Nat) : bit S c = (S >>> 64).testBit c := by
  rw [Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]
  show Nat.beq (S >>> (c + 64) &&& 1) 1 = _
  rw [Nat.add_comm c 64, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-- Disjoint. -/
theorem dj_eq (A B : Nat) : dj A B = Nat.beq (A >>> 64 &&& B >>> 64) 0 := by
  show Nat.beq ((A &&& B) >>> 64) 0 = _
  rw [Nat.shiftRight_and_distrib]

theorem one_bit (c n : Nat) : (1 <<< c).testBit n = Nat.beq n c := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff, eq_comm]

theorem bit_ins (S c n : Nat) : bit (ins S c) n = (bit S n || Nat.beq n c) := by
  rw [bit_eq, sh_ins, Nat.testBit_or, ← bit_eq, one_bit]

theorem bit_flip (S c n : Nat) : bit (Nat.xor S (Nat.shiftLeft 1 (Nat.add c 64))) n = (bit S n ^^ Nat.beq n c) := by
  have h : Nat.xor S (Nat.shiftLeft 1 (Nat.add c 64)) >>> 64 = S >>> 64 ^^^ 1 <<< c := by
    rw [← sh_one]; exact Nat.shiftRight_xor_distrib
  rw [bit_eq, h, Nat.testBit_xor, ← bit_eq, one_bit]

theorem bit_flip1 (S c n : Nat) : bit (S ^^^ 1 <<< (c + 64)) n = (bit S n ^^ Nat.beq n c) := bit_flip S c n

/-! ## The relation -/

/-- What `checkC` reads of the function. -/
def FEnv.env (e : FEnv) : Env := ⟨e.P.places, e.size, e.id, e.nargs, e.reg, e.shared, e.kcs⟩

/-- **The fast state `f` is the state `s`.** -/
structure Rel (f : FSt) (s : CSt) : Prop where
  W : f.W >>> 64 = s.W
  L : f.L >>> 64 = s.L
  K : f.K >>> 64 = s.K
  D : ∀ n, f.dget n = s.D.get? n
  R : ∀ n p off, loaded f n p off = CheckC.loaded s n p off

variable {e : FEnv} {f : FSt} {s : CSt}

/-- **Other sets**, the facts on cells those of `f`: a merge, a write of several cells, a stage's end. -/
theorem Rel.sets (h : Rel f s) {W L K W1 L1 K1 : Nat} (hW : W >>> 64 = W1) (hL : L >>> 64 = L1) (hK : K >>> 64 = K1) :
    Rel ⟨W, L, K, f.F, f.D, f.R, f.tb⟩ ⟨W1, L1, K1, s.D, s.R⟩ :=
  ⟨hW, hL, hK, h.D, h.R⟩

/-- **The first state**, no cell defined. -/
theorem Rel.init (W : Nat) (tb : Tabs) : Rel ⟨W, 0, 0, 0, {}, {}, tb⟩ ⟨W >>> 64, 0, 0, {}, {}⟩ := by
  have h0 : ∀ n, bit 0 n = false := fun n => by rw [bit_eq]; simp
  refine ⟨rfl, Nat.zero_shiftRight _, Nat.zero_shiftRight _, fun n => ?_, fun n p off => ?_⟩
  · simp [FSt.dget, h0]
  · simp [loaded, CheckC.loaded, h0]

/-! ## Places -/

theorem canon_eq (v : V) : canon v = CheckC.canon v := by
  obtain ⟨_ | _, _ | _, _⟩ := v <;> rfl

theorem known_eq (h : Rel f s) (v : V) : f.known v = s.known v := by
  obtain ⟨_ | _, _ | t, i⟩ := v
  · show band true (bit f.K i) = _
    rw [band_eq, bit_eq, h.K]; rfl
  all_goals rfl

/-- What `pl` gives, by the code: `v` has no place, or is `val i` with the code `y`. -/
theorem pl_code (P : PlaceTable) (v : V) :
    (P.places v = none ∧ ∀ {β : Type} (z : β) (k : Nat → Nat → β), pl P v z k = z) ∨
    ∃ i y, v = PlaceTable.val i ∧ P.code i = y ∧ y ≠ 0 ∧ P.places v = unpackLoc y ∧
      ∀ {β : Type} (z : β) (k : Nat → Nat → β), pl P v z k = k i y := by
  obtain ⟨_ | _, _ | t, i⟩ := v
  · have hp : P.places ⟨[], 0, i⟩ = unpackLoc (P.code i) := P.find_eq i
    have hl : ∀ {β : Type} (z : β) (k : Nat → Nat → β), pl P ⟨[], 0, i⟩ z k =
        Nat.rec (motive := fun _ => β) z (fun m _ => k i (Nat.succ m)) (P.code i) := fun _ _ => rfl
    cases hy : P.code i with
    | zero => rw [hy] at hp hl; exact Or.inl ⟨hp, hl⟩
    | succ m => rw [hy] at hp hl; exact Or.inr ⟨i, m + 1, rfl, hy, Nat.succ_ne_zero m, hp, hl⟩
  all_goals exact Or.inl ⟨rfl, fun _ _ => rfl⟩

/-- What `pl` gives, by the place. -/
theorem pl_cases (P : PlaceTable) (v : V) :
    (P.places v = none ∧ ∀ {β : Type} (z : β) (k : Nat → Nat → β), pl P v z k = z) ∨
    (∃ n, n < 1048576 ∧ P.places v = some (.cell n) ∧ CheckC.canon v = true ∧
      ∀ {β : Type} (z : β) (k : Nat → Nat → β), pl P v z k = k v.idx n) ∨
    ∃ y, 1048576 ≤ y ∧ P.places v = some (.shifted (base y) (shift y)) ∧ CheckC.canon v = true ∧
      ∀ {β : Type} (z : β) (k : Nat → Nat → β), pl P v z k = k v.idx y := by
  rcases pl_code P v with h | ⟨i, y, rfl, -, h0, hp, hl⟩
  · exact Or.inl h
  · right
    rw [hp]
    have hd : Nat.shiftRight y 20 = y / 2 ^ 20 := Nat.shiftRight_eq_div_pow y 20
    unfold unpackLoc
    cases hs : Nat.shiftRight y 20 with
    | zero =>
      left
      have h1 : y / 2 ^ 20 = 0 := hd.symm.trans hs
      refine ⟨y, show y < 2 ^ 20 from Nat.lt_of_div_eq_zero (by omega) h1, ?_, rfl, hl⟩
      cases y with
      | zero => exact absurd rfl h0
      | succ _ => rfl
    | succ x =>
      right
      have h1 : y / 2 ^ 20 = x + 1 := hd.symm.trans hs
      refine ⟨y, Nat.le_of_not_lt fun hlt => (by
        rw [Nat.div_eq_of_lt (show y < 2 ^ 20 from hlt)] at h1; omega), ?_, rfl, hl⟩
      show _ = some (Loc.shifted (Nat.land y 1048575) (Nat.pred (Nat.shiftRight y 20)))
      rw [hs]; rfl

theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.blt_eq.mpr h
theorem blt_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega

theorem cellV_eq (e : FEnv) (v : V) : cellV e v = CheckC.cellV e.env v := by
  unfold cellV CheckC.cellV
  rcases pl_cases e.P v with ⟨h, hl⟩ | ⟨n, hn, h, -, hl⟩ | ⟨y, hy, h, -, hl⟩ <;> rw [hl] <;> simp only [FEnv.env, h]
  · rw [ife_eq, blt_of_le (Nat.le_of_lt_succ hn)]; rfl
  · rw [ife_eq, blt_of_lt hy]; rfl

theorem kc_eq (h : Rel f s) (v : V) : kc e f v = CheckC.kc e.env s v := by
  rw [kc, ife_eq, known_eq h, cellV_eq]; rfl

theorem fr_eq (h : Rel f s) (n : Nat) : fr e f n = CheckC.fr e.env s n := by
  rw [fr, ife_eq, bit_eq, h.W, CheckC.fr]
  cases s.W.testBit n <;> rfl

/-! ## Definitions -/

/-- `x` is a code of the definition `d`. -/
def IsCode (tb : Tabs) (x : Nat) (d : Def) : Prop := ∀ z, ddef tb x z = some d

theorem ddef_load {tb : Tabs} {x : Nat} (h : Nat.land x 7 = 4) (z : Option Def) : ddef tb x z = z := by
  simp only [ddef, natSeqK_eq, ife_eq, h]; rfl

/-- The code of a definition is no load's. -/
theorem IsCode.tag {tb : Tabs} {x : Nat} {d : Def} (h : IsCode tb x d) : Nat.land x 7 ≠ 4 := fun h4 => by
  have := h none
  rw [ddef_load h4] at this
  cases this

theorem enc_val {t x y : Nat} (ht : t < 8) : enc t x y = 8 * (x ||| y <<< 20) + t := by
  show (x ||| y <<< 20) <<< 3 ||| t = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show t < 2 ^ 3 from ht), Nat.shiftLeft_eq]; omega

theorem tag_enc {t x y : Nat} (ht : t < 8) : Nat.land (enc t x y) 7 = t := by
  rw [enc_val ht]
  show _ &&& (2 ^ 3 - 1) = t
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem pay_enc {t x y : Nat} (ht : t < 8) : Nat.shiftRight (enc t x y) 3 = x ||| y <<< 20 := by
  rw [enc_val ht]
  show _ >>> 3 = _
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem or_val {x : Nat} (hx : x < 1048576) (y : Nat) : x ||| y <<< 20 = 1048576 * y + x := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show x < 2 ^ 20 from hx), Nat.shiftLeft_eq]; omega

theorem low_or {x : Nat} (hx : x < 1048576) (y : Nat) : Nat.land (x ||| y <<< 20) 1048575 = x := by
  rw [or_val hx]
  show _ &&& (2 ^ 20 - 1) = x
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem high_or {x : Nat} (hx : x < 1048576) (y : Nat) : Nat.shiftRight (x ||| y <<< 20) 20 = y := by
  rw [or_val hx]
  show _ >>> 20 = y
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem isCode_mul (tb : Tabs) {a : Nat} (ha : a < 1048576) (b : Nat) : IsCode tb (enc 0 a b) (.mul a b) := fun z => by
  simp only [ddef, natSeqK_eq, ife_eq, tag_enc (show 0 < 8 by omega), pay_enc (show 0 < 8 by omega), low_or ha,
    high_or ha]
  rfl

theorem isCode_xor (tb : Tabs) {a : Nat} (ha : a < 1048576) (b : Nat) : IsCode tb (enc 2 a b) (.xor a b) := fun z => by
  simp only [ddef, natSeqK_eq, ife_eq, tag_enc (show 2 < 8 by omega), pay_enc (show 2 < 8 by omega), low_or ha,
    high_or ha]
  rfl

theorem isCode_const (tb : Tabs) (x : Nat) : IsCode tb (Nat.add (Nat.mul x 8) 1) (.const x 0 0) := fun z => by
  have h1 : Nat.land (Nat.add (Nat.mul x 8) 1) 7 = 1 := by
    show (x * 8 + 1) &&& (2 ^ 3 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : Nat.shiftRight (Nat.add (Nat.mul x 8) 1) 3 = x := by
    show (x * 8 + 1) >>> 3 = x
    rw [Nat.shiftRight_eq_div_pow]; omega
  simp only [ddef, natSeqK_eq, ife_eq, h1, h2]; rfl

theorem isCode_fpw (tb : Tabs) : IsCode tb 3 .fpw := fun _ => rfl

theorem isCode_wide {tb : Tabs} {c x y z : Nat} (h : isWide tb c x y z = true) :
    IsCode tb c (.const x y z) := fun w => by
  simp only [isWide, band_eq, natSeqK_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h5, rfl, rfl, rfl⟩ := h
  simp only [ddef, natSeqK_eq, ife_eq, h5]; rfl

/-- The definition of a cell, `F` and `D` apart. -/
theorem dget_eq (f : FSt) (n : Nat) :
    f.dget n = bif bit f.F n then ddef f.tb (f.tb.at n) (f.D.get? n) else f.D.get? n := ife_eq _ _ _

theorem loaded_eq (f : FSt) (n p off : Nat) : loaded f n p off =
    ((bit f.F n && Nat.blt p 1048576 && Nat.beq (f.tb.at n) (enc 4 p off)) || match f.R.get? n with
      | some l => isLoad p off l
      | none => false) := by
  simp only [loaded, bor_eq, band_eq, FSt.at]; rfl

/-- **A definition the table has**: the bit of the cell is the whole write. -/
theorem Rel.tab_df (h : Rel f s) {n : Nat} {d : Def} (hd : IsCode f.tb (f.tb.at n) d) :
    Rel ⟨f.W, f.L, f.K, ins f.F n, f.D, f.R, f.tb⟩ (s.df n d) := by
  refine ⟨h.W, h.L, h.K, fun m => ?_, fun m p off => ?_⟩
  · have hm := h.D m
    rw [dget_eq] at hm ⊢
    dsimp only [CSt.df] at hm ⊢
    rw [bit_ins, NMap.get?_insert]
    by_cases hmn : m = n
    · subst hmn
      simp [hd _]
    · simpa [beq_of_ne hmn, hmn] using hm
  · refine Eq.trans ?_ (h.R m p off)
    rw [loaded_eq, loaded_eq]
    dsimp only
    rw [bit_ins]
    by_cases hmn : m = n
    · subst hmn
      have : Nat.beq (f.tb.at m) (enc 4 p off) = false :=
        beq_of_ne fun he => hd.tag (by rw [he]; exact tag_enc (by omega))
      simp [this]
    · simp [beq_of_ne hmn]

/-- **A definition the table does not have.** -/
theorem Rel.map_df (h : Rel f s) (n : Nat) (d : Def) :
    Rel ⟨f.W, f.L, f.K, ife (band (bit f.F n) (bnot (Nat.beq (Nat.land (f.tb.at n) 7) 4)))
      (Nat.xor f.F (Nat.shiftLeft 1 (Nat.add n 64))) f.F, f.D.insert n d, f.R, f.tb⟩ (s.df n d) := by
  have hF : ∀ m, bit (ife (band (bit f.F n) (bnot (Nat.beq (Nat.land (f.tb.at n) 7) 4)))
      (Nat.xor f.F (Nat.shiftLeft 1 (Nat.add n 64))) f.F) m =
        bif Nat.beq m n then bit f.F n && Nat.beq (Nat.land (f.tb.at n) 7) 4 else bit f.F m := by
    intro m
    rw [ife_eq, band_eq, bnot_eq]
    by_cases hmn : m = n
    · subst hmn
      cases h1 : bit f.F m <;> cases h2 : Nat.beq (Nat.land (f.tb.at m) 7) 4 <;> simp [h1, bit_flip1]
    · cases h1 : bit f.F n <;> cases h2 : Nat.beq (Nat.land (f.tb.at n) 7) 4 <;> simp [beq_of_ne hmn, bit_flip1]
  refine ⟨h.W, h.L, h.K, fun m => ?_, fun m p off => ?_⟩
  · have hm := h.D m
    rw [dget_eq] at hm ⊢
    dsimp only [CSt.df] at hm ⊢
    rw [hF, NMap.get?_insert, NMap.get?_insert]
    by_cases hmn : m = n
    · subst hmn
      cases h2 : Nat.beq (Nat.land (f.tb.at m) 7) 4
      · simp
      · rw [ddef_load (Nat.eq_of_beq_eq_true h2)]; simp
    · simpa [beq_of_ne hmn, hmn] using hm
  · refine Eq.trans ?_ (h.R m p off)
    rw [loaded_eq, loaded_eq]
    dsimp only
    rw [hF]
    by_cases hmn : m = n
    · subst hmn
      cases h4 : Nat.beq (f.tb.at m) (enc 4 p off)
      · simp
      · have : Nat.beq (Nat.land (f.tb.at m) 7) 4 = true := by
          rw [Nat.eq_of_beq_eq_true h4, tag_enc (by omega)]; rfl
        rw [this]; simp
    · simp [beq_of_ne hmn]

theorem Rel.dfx (h : Rel f s) {n x : Nat} {ok : Bool} {d : Def} (hx : ok = true → IsCode f.tb x d) :
    Rel (f.dfx n x ok d) (s.df n d) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold FSt.dfx
  dsimp only
  rw [ife_eq, natSeqK_eq, natSeqK_eq, band_eq]
  cases hc : ok && Nat.beq (tb.at n) x
  · exact h.map_df n d
  · rw [Bool.and_eq_true, Nat.beq_eq] at hc
    exact h.tab_df (hc.2 ▸ hx hc.1)

theorem small_lt {a b : Nat} (h : small a b = true) : a < 1048576 ∧ b < 1048576 := by
  have h1 : a ||| b < 1048576 := by simpa [small, Nat.blt_eq] using h
  exact ⟨lt_of_le_of_lt Nat.left_le_or h1, lt_of_le_of_lt Nat.right_le_or h1⟩

/-- **A cell's definition.** -/
theorem Rel.df (h : Rel f s) (n : Nat) (d : Def) : Rel (f.df n d) (s.df n d) := by
  cases d with
  | const x y z =>
    unfold FSt.df
    dsimp only
    rw [ife_eq]
    cases h0 : Nat.beq (Nat.lor y z) 0
    · rw [Bool.cond_false, natSeqK_eq]
      exact h.dfx fun hw => isCode_wide hw
    · have h1 : y ||| z = 0 := Nat.eq_of_beq_eq_true h0
      obtain ⟨rfl, rfl⟩ := Nat.or_eq_zero_iff.mp h1
      exact h.dfx fun _ => isCode_const _ x
  | xor a b => exact h.dfx fun hb => isCode_xor _ (small_lt hb).1 b
  | mul a b => exact h.dfx fun hb => isCode_mul _ (small_lt hb).1 b
  | fpw => exact h.dfx fun _ => isCode_fpw _

/-! ## Loads -/

theorem enc_inj {t p off p1 o1 : Nat} (ht : t < 8) (hp : p < 1048576) (hp1 : p1 < 1048576)
    (h : enc t p off = enc t p1 o1) : p = p1 ∧ off = o1 := by
  rw [enc_val ht, enc_val ht, or_val hp, or_val hp1] at h
  omega

theorem loaded_ld (s : CSt) (n p off m p1 o1 : Nat) : CheckC.loaded (s.ld n p off) m p1 o1 =
    ((Nat.beq m n && (Nat.beq p p1 && Nat.beq off o1)) || CheckC.loaded s m p1 o1) := by
  have hd : ∀ a b : Nat, Nat.beq a b = decide (a = b) := fun _ _ => by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  unfold CSt.ld CheckC.loaded
  by_cases hmn : m = n
  · subst hmn
    cases h : s.R.get? m <;> simp [NMap.get?_insert, isLoad, hd]
  · cases h : s.R.get? n <;> simp [NMap.get?_insert, hmn, beq_of_ne hmn]

theorem ld_rest (s : CSt) (n p off : Nat) :
    (s.ld n p off).W = s.W ∧ (s.ld n p off).L = s.L ∧ (s.ld n p off).K = s.K ∧ (s.ld n p off).D = s.D := by
  unfold CSt.ld; cases s.R.get? n <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A load the table has.** -/
theorem Rel.tab_ld (h : Rel f s) {n p off : Nat} (hp : p < 1048576) (hc : f.tb.at n = enc 4 p off) :
    Rel ⟨f.W, f.L, f.K, ins f.F n, f.D, f.R, f.tb⟩ (s.ld n p off) := by
  have hs := ld_rest s n p off
  refine ⟨h.W.trans hs.1.symm, h.L.trans hs.2.1.symm, h.K.trans hs.2.2.1.symm, fun m => ?_, fun m p1 o1 => ?_⟩
  · rw [hs.2.2.2, ← h.D m, dget_eq, dget_eq]
    dsimp only
    rw [bit_ins]
    by_cases hmn : m = n
    · subst hmn
      rw [hc, ddef_load (tag_enc (by omega))]
      simp
    · simp [beq_of_ne hmn]
  · rw [loaded_ld, ← h.R m p1 o1, loaded_eq, loaded_eq]
    dsimp only
    rw [bit_ins]
    by_cases hmn : m = n
    · subst hmn
      rw [hc]
      have : (Nat.blt p1 1048576 && Nat.beq (enc 4 p off) (enc 4 p1 o1)) = (Nat.beq p p1 && Nat.beq off o1) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact enc_inj (by omega) hp h1 h2
        · rintro ⟨rfl, rfl⟩; exact ⟨hp, rfl⟩
      rw [Bool.and_assoc, Bool.and_assoc, this, Nat.beq_refl]
      cases bit f.F m <;> cases Nat.beq p p1 && Nat.beq off o1 <;> simp
    · simp [beq_of_ne hmn]

/-- **A cell's load.** -/
theorem Rel.ld (h : Rel f s) (n p off : Nat) : Rel (f.ld n p off) (s.ld n p off) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold FSt.ld
  dsimp only
  rw [ife_eq, natSeqK_eq, band_eq]
  cases hc : Nat.blt p 1048576 && Nat.beq (tb.at n) (enc 4 p off)
  · have key : ∀ R' : NMap (List (Nat × Nat)), (∀ m p1 o1,
        (match R'.get? m with | some l => isLoad p1 o1 l | none => false) =
          ((Nat.beq m n && (Nat.beq p p1 && Nat.beq off o1)) || match R.get? m with
            | some l => isLoad p1 o1 l
            | none => false)) → Rel ⟨W, L, K, F, D, R', tb⟩ (s.ld n p off) := by
      intro R' hR
      have hs := ld_rest s n p off
      refine ⟨h.W.trans hs.1.symm, h.L.trans hs.2.1.symm, h.K.trans hs.2.2.1.symm, fun m => ?_, fun m p1 o1 => ?_⟩
      · rw [hs.2.2.2]; exact h.D m
      · rw [loaded_ld, ← h.R m p1 o1, loaded_eq, loaded_eq]
        dsimp only
        rw [hR, Bool.or_left_comm]
    have hR := fun m p1 o1 => loaded_ld ⟨0, 0, 0, {}, R⟩ n p off m p1 o1
    unfold CSt.ld CheckC.loaded at hR
    dsimp only at hR ⊢
    cases hg : R.get? n <;> rw [hg] at hR <;> exact key _ hR
  · rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
    exact h.tab_ld hc.1 hc.2

/-! ## The other writes -/

theorem Rel.wr (h : Rel f s) (n : Nat) : Rel (f.wr n) (s.wr n) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold FSt.wr
  dsimp only
  rw [natSeqK_eq, natSeqK_eq]
  exact h.sets (by rw [sh_ins, h.W]) (by rw [sh_ins, h.L]) h.K

theorem Rel.know (h : Rel f s) (v : V) : Rel (f.know v) (s.know v) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold FSt.know
  dsimp only
  rw [natSeqK_eq]
  exact h.sets h.W h.L (by rw [sh_ins, h.K])

/-- **A run of cells and of values**: `M` and `N` as sets are those of `checkC`. -/
theorem Rel.runs (h : Rel f s) (M N : Nat) : Rel (f.runs M N) (s.run (M >>> 64) (N >>> 64)) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold FSt.runs
  dsimp only
  rw [natSeqK_eq, natSeqK_eq, natSeqK_eq]
  exact h.sets (by rw [sh_un, h.W]) (by rw [sh_un, h.L]) (by rw [sh_un, h.K])

/-- **A merge** of two branches from the states `f`, `s`. -/
theorem Rel.joinS (h : Rel f s) {fa fb : FSt} {a b : CSt} (ha : Rel fa a) (hb : Rel fb b) :
    Rel ⟨un fa.W fb.W, it fa.L fb.L, it fa.K fb.K, f.F, f.D, f.R, f.tb⟩
      ⟨a.W ||| b.W, a.L &&& b.L, a.K &&& b.K, s.D, s.R⟩ :=
  h.sets (by rw [sh_un, ha.W, hb.W]) (by rw [sh_it, ha.L, hb.L]) (by rw [sh_it, ha.K, hb.K])

/-- A summary of arms is the one of `checkC`. -/
def SmRel : Sm → Sm → Prop
  | .ret, .ret => True
  | .fall W L K, .fall W1 L1 K1 => W >>> 64 = W1 ∧ L >>> 64 = L1 ∧ K >>> 64 = K1
  | _, _ => False

/-- How a block leaves. -/
def RRel : FRes → Res → Prop
  | .ret, .ret => True
  | .fall f ps, .fall s qs => Rel f s ∧ ps = qs
  | _, _ => False

/-! ## Reads -/

theorem bitW_eq (h : Rel f s) (c : Nat) : bit f.W c = s.W.testBit c := by rw [bit_eq, h.W]
theorem bitL_eq (h : Rel f s) (c : Nat) : bit f.L c = s.L.testBit c := by rw [bit_eq, h.L]

theorem isConst_eq (h : Rel f s) (n x y z : Nat) : isConst f n x y z = CheckC.isConst s n x y z := by
  unfold isConst CheckC.isConst
  rw [h.D]
  simp only [band_eq]
  rfl

theorem isOne_eq (h : Rel f s) (n : Nat) : isOne f n = CheckC.isOne s n := by
  unfold isOne CheckC.isOne
  rw [bor_eq, band_eq, isConst_eq h]
  cases hb : bit f.F n && Nat.beq (f.at n) 9
  · rfl
  · rw [Bool.and_eq_true, Nat.beq_eq] at hb
    have hd := h.D n
    rw [dget_eq, hb.1, Bool.cond_true, show f.tb.at n = 9 from hb.2, isCode_const f.tb 1] at hd
    simp [CheckC.isConst, ← hd]

theorem isFp_eq (h : Rel f s) (n : Nat) : isFp e f n = CheckC.isFp e.env s n := by
  unfold isFp CheckC.isFp
  rw [bor_eq, band_eq, h.D]
  simp only [band_eq]
  cases hb : bit f.F n && Nat.beq (f.at n) 3
  · rfl
  · rw [Bool.and_eq_true, Nat.beq_eq] at hb
    have hd := h.D n
    rw [dget_eq, hb.1, Bool.cond_true, show f.tb.at n = 3 from hb.2, isCode_fpw f.tb] at hd
    rw [← hd]; rfl

theorem hitAt_eq (h : Rel f s) (c : Nat) (p : Def → Bool) : hitAt f c p = CheckC.hitAt s c p := by
  unfold hitAt CheckC.hitAt; rw [h.D]; rfl

theorem mat_eq (h : Rel f s) (stop : Nat → Bool) (t : Nat) :
    ∀ n x acc, mat f stop t n x acc = CheckC.mat s stop t n x acc
  | 0, _, _ => rfl
  | n + 1, x, acc => by
    have ih := mat_eq h stop t n
    rw [CheckC.mat]
    show ife (stop x) _ _ = _
    rw [ife_eq, band_eq, h.D]
    congr 1
    rcases s.D.get? x with _ | d
    · rfl
    · cases d with
      | mul a c =>
        dsimp only
        rw [h.D]
        rcases s.D.get? c with _ | d
        · rfl
        · cases d with
          | const c0 c1 c2 =>
            dsimp only
            rw [band_eq, band_eq, natSeqK_eq]
            exact congrArg (fun b => Nat.beq c1 0 && (Nat.beq c2 0 && b)) (ih _ _)
          | _ => rfl
      | _ => rfl

theorem offsY_cell {n : Nat} (hn : n < 1048576) (x : Nat) : offsY f n x = bif Nat.beq n x then some 0 else none := by
  rw [offsY, ife_eq, blt_of_lt hn, Bool.cond_true, ife_eq]

theorem offsY_shifted (h : Rel f s) {y : Nat} (hy : 1048576 ≤ y) (x : Nat) :
    offsY f y x = bif Nat.beq (base y) x then some (shift y)
      else bif CheckC.mat s (Nat.beq (base y)) (shift y) matFuel x 1 then some 0 else none := by
  rw [offsY, ife_eq, blt_of_le hy, Bool.cond_false, natSeqK_eq, natSeqK_eq, ife_eq, ife_eq, mat_eq h]

theorem known_of (h : Rel f s) {v : V} (hv : CheckC.canon v = true) : bit f.K v.idx = s.known v := by
  rw [bit_eq, h.K, CSt.known, hv, Bool.true_and]

theorem offs_eq (h : Rel f s) (v : V) (x : Nat) : offs e f v x = CheckC.offs e.env s v x := by
  unfold offs CheckC.offs
  rcases pl_cases e.P v with ⟨hp, hl⟩ | ⟨n, hn, hp, hv, hl⟩ | ⟨y, hy, hp, hv, hl⟩ <;> rw [hl] <;>
    simp only [FEnv.env, hp]
  · cases s.known v <;> rfl
  · rw [ife_eq, known_of h hv, offsY_cell hn]
  · rw [ife_eq, known_of h hv, offsY_shifted h hy]

theorem atCell_eq (h : Rel f s) (v : V) (x : Nat) : atCell e f v x = CheckC.atCell e.env s v x := by
  rw [CheckC.atCell, ← offs_eq h]
  unfold atCell offs
  rcases pl_cases e.P v with ⟨hp, hl⟩ | ⟨n, hn, hp, hv, hl⟩ | ⟨y, hy, hp, hv, hl⟩ <;> rw [hl, hl]
  all_goals rw [band_eq, ife_eq]; cases bit f.K v.idx <;> rfl

theorem inCell_eq (h : Rel f s) (v : V) (n : Nat) : inCell e f v n = CheckC.inCell e.env s v n := by
  unfold inCell CheckC.inCell CheckC.kc CheckC.cellV
  rcases pl_cases e.P v with ⟨hp, hl⟩ | ⟨c, hn, hp, hv, hl⟩ | ⟨y, hy, hp, hv, hl⟩ <;> rw [hl] <;>
    simp only [FEnv.env, hp]
  · cases s.known v <;> rfl
  · rw [band_eq, band_eq, known_of h hv, blt_of_lt hn]
    cases s.known v <;> rfl
  · rw [band_eq, band_eq, known_of h hv, blt_of_le hy]
    cases s.known v <;> rfl

/-! ## Draining -/

/-- `drainK` at the two loads of the frame pointer. -/
theorem drainK_fp {β : Type} (k : FSt → List PStmt → β) (hs h1 : List LHint) (q o1 o2 q1 o3 d : Nat) (ps : List PStmt)
    (f : FSt) : drainK e k (.op hs (.deref q o1 o2 .fp) :: .op h1 (.deref q1 o3 d .cell) :: ps) false f =
      ife (band (Nat.beq o1 0) (Nat.beq o2 0))
        (ife (band (Nat.beq o3 0) (band (Nat.beq q1 q) (band (Nat.beq d (Nat.succ q))
            (band (fr e f q) (fr e f (Nat.succ q))))))
          (drainK e k (.op h1 (.deref q1 o3 d .cell) :: ps) true (((f.wr q).wr (Nat.succ q)).df (Nat.succ q) .fpw))
          (k f (.op hs (.deref q o1 o2 .fp) :: .op h1 (.deref q1 o3 d .cell) :: ps)))
        (k f (.op hs (.deref q o1 o2 .fp) :: .op h1 (.deref q1 o3 d .cell) :: ps)) := rfl

/-- What goes on after a drain gets the state and the code `drain` gives. -/
theorem drainK_pair {β : Type} (k : FSt → List PStmt → β) : ∀ (ps : List PStmt) (sk : Bool) (f : FSt),
    drainK e k ps sk f = k (drainK e (fun st ps => (st, ps)) ps sk f).1 (drainK e (fun st ps => (st, ps)) ps sk f).2
  | [], _, _ => rfl
  | p :: ps, sk, f => by
    have ih := drainK_pair k ps
    cases sk with
    | true => exact ih false f
    | false =>
      have hk : ∀ (g : FSt) (sk : Bool) (c : Bool), (ife c (drainK e k ps sk g) (k f (p :: ps))) =
          k (ife c (drainK e (fun st ps => (st, ps)) ps sk g) (f, p :: ps)).1
            (ife c (drainK e (fun st ps => (st, ps)) ps sk g) (f, p :: ps)).2 := by
        intro g sk c; cases c
        · rfl
        · exact ih sk g
      cases p with
      | op hs o =>
        cases o with
        | set c v => cases v <;> first | rfl | exact hk _ _ _
        | xor a b c => exact hk _ _ _
        | mul a b c => exact hk _ _ _
        | deref q o1 o2 m =>
          cases m with
          | fp =>
            rcases ps with _ | ⟨p1, ps1⟩
            · show ife _ _ _ = k (ife (β := FSt × List PStmt) _ _ _).1 (ife (β := FSt × List PStmt) _ _ _).2
              cases band (Nat.beq o1 0) (Nat.beq o2 0) <;> rfl
            · cases p1 with
              | op h1 o =>
                cases o with
                | deref q1 o3 d m1 =>
                  cases m1 with
                  | cell =>
                    rw [drainK_fp, drainK_fp]
                    cases band (Nat.beq o1 0) (Nat.beq o2 0)
                    · rfl
                    · exact hk _ true _
                  | _ =>
                    show ife _ _ _ = k (ife (β := FSt × List PStmt) _ _ _).1 (ife (β := FSt × List PStmt) _ _ _).2
                    cases band (Nat.beq o1 0) (Nat.beq o2 0) <;> rfl
                | _ =>
                  show ife _ _ _ = k (ife (β := FSt × List PStmt) _ _ _).1 (ife (β := FSt × List PStmt) _ _ _).2
                  cases band (Nat.beq o1 0) (Nat.beq o2 0) <;> rfl
              | _ =>
                show ife _ _ _ = k (ife (β := FSt × List PStmt) _ _ _).1 (ife (β := FSt × List PStmt) _ _ _).2
                cases band (Nat.beq o1 0) (Nat.beq o2 0) <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl

theorem drainK_eq {β : Type} (k : FSt → List PStmt → β) (ps : List PStmt) (f : FSt) :
    drainK e k ps false f = k (drain e f ps).1 (drain e f ps).2 := drainK_pair k ps false f

/-- **`drain`.** -/
theorem drain_rel : ∀ (ps : List PStmt) {f : FSt} {s : CSt}, Rel f s →
    Rel (drain e f ps).1 (CheckC.drain e.env s ps).1 ∧ (drain e f ps).2 = (CheckC.drain e.env s ps).2
  | [], _, _, h => ⟨h, rfl⟩
  | p :: ps, f, s, h => by
    have hsh : ∀ (c : Bool) (g : FSt) (t : CSt) (l qs : List PStmt),
        (Rel (drain e g l).1 (CheckC.drain e.env t l).1 ∧ (drain e g l).2 = (CheckC.drain e.env t l).2) →
        Rel (bif c then drain e g l else (f, qs)).1 (bif c then CheckC.drain e.env t l else (s, qs)).1 ∧
          (bif c then drain e g l else (f, qs)).2 = (bif c then CheckC.drain e.env t l else (s, qs)).2 := by
      intro c g t l qs hl
      cases c
      · exact ⟨h, rfl⟩
      · exact hl
    cases p with
    | op hs o =>
      cases o with
      | set c v =>
        cases v with
        | const x y z =>
          have hf : drain e f (.op hs (.set c (.const x y z)) :: ps) =
              bif fr e f c then drain e ((f.wr c).df c (.const x y z)) ps
              else (f, .op hs (.set c (.const x y z)) :: ps) := by
            rw [← ife_eq]; rfl
          rw [hf, CheckC.drain, fr_eq h]
          exact hsh _ _ _ _ _ (drain_rel ps ((h.wr c).df c _))
        | _ => exact ⟨h, rfl⟩
      | xor a b c =>
        have hf : drain e f (.op hs (.xor a b c) :: ps) = bif fr e f c && (bit f.L a && bit f.L b) then
            drain e ((f.wr c).df c (.xor a b)) ps else (f, .op hs (.xor a b c) :: ps) := by
          simp only [← ife_eq, ← band_eq]; rfl
        rw [hf, CheckC.drain, fr_eq h, bitL_eq h, bitL_eq h]
        exact hsh _ _ _ _ _ (drain_rel ps ((h.wr c).df c _))
      | mul a b c =>
        have hf : drain e f (.op hs (.mul a b c) :: ps) = bif fr e f c && (bit f.L a && bit f.L b) then
            drain e ((f.wr c).df c (.mul a b)) ps else (f, .op hs (.mul a b c) :: ps) := by
          simp only [← ife_eq, ← band_eq]; rfl
        rw [hf, CheckC.drain, fr_eq h, bitL_eq h, bitL_eq h]
        exact hsh _ _ _ _ _ (drain_rel ps ((h.wr c).df c _))
      | deref q o1 o2 m =>
        cases m with
        | fp =>
          rcases o1 with _ | o1
          · rcases o2 with _ | o2
            · rcases ps with _ | ⟨p1, ps1⟩
              · exact ⟨h, rfl⟩
              · cases p1 with
                | op h1 o =>
                  cases o with
                  | deref q1 o3 d m1 =>
                    cases m1 with
                    | cell =>
                      have hf : drain e f (.op hs (.deref q 0 0 .fp) :: .op h1 (.deref q1 o3 d .cell) :: ps1) =
                          bif Nat.beq o3 0 && (Nat.beq q1 q && (Nat.beq d (q + 1) && (fr e f q && fr e f (q + 1)))) then
                            drain e (((f.wr q).wr (q + 1)).df (q + 1) .fpw) ps1
                          else (f, .op hs (.deref q 0 0 .fp) :: .op h1 (.deref q1 o3 d .cell) :: ps1) := by
                        simp only [← ife_eq, ← band_eq]; rfl
                      rw [hf, fr_eq h, fr_eq h]
                      rcases o3 with _ | o3
                      · rw [CheckC.drain]
                        exact hsh _ _ _ _ _ (drain_rel ps1 (((h.wr q).wr (q + 1)).df (q + 1) _))
                      · exact ⟨h, rfl⟩
                    | _ => rcases o3 with _ | o3 <;> exact ⟨h, rfl⟩
                  | _ => exact ⟨h, rfl⟩
                | _ => exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
          · exact ⟨h, rfl⟩
        | _ => rcases o1 with _ | o1 <;> rcases o2 with _ | o2 <;> exact ⟨h, rfl⟩
      | _ => exact ⟨h, rfl⟩
    | _ => exact ⟨h, rfl⟩

end
end LeanVM.Compiler.CheckC.Fast
