/-
  LeanVM.Compiler.Check.Complete.Frame.Inv

  The invariant of the walk of the completeness check.
-/

module

public import LeanVM.Compiler.Check.Complete.Check
public import LeanVM.Compiler.Complete.BranchW

/-!
# The invariant of the walk

The words the walk has fixed on the path taken are a partial frame `Φ`. The state is true of it (`Inv`), a step only
adds words (`Le`), and an instruction holds on every frame that extends it (`Ext`, `Ops`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-! ## Reading a check -/

theorem band_iff {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by rw [band_eq, Bool.and_eq_true]
theorem bor_iff {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by rw [bor_eq, Bool.or_eq_true]
theorem bnot_iff {a : Bool} : bnot a = true ↔ a = false := by rw [bnot_eq, Bool.not_eq_true']
theorem ife_ite {β : Type} (c : Bool) (t e : β) : ife c t e = if c = true then t else e := by
  rw [ife_eq, Bool.cond_eq_ite]

theorem ife_some {β : Type} {c : Bool} {t : Option β} {r : β} (h : ife c t none = some r) : c = true ∧ t = some r := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

theorem ife_cases {β : Type} {c : Bool} {t e r : β} (h : ife c t e = r) : c = true ∧ t = r ∨ c = false ∧ e = r := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

/-! ## Sets -/

theorem sh_stir (X r : ℕ) : stir X r >>> 64 = X >>> 64 := by
  have h : (r % 18446744073709551557) >>> 64 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
  show (X ^^^ r % 18446744073709551557) >>> 64 = _
  rw [Nat.shiftRight_xor_distrib, h, Nat.xor_zero]

theorem bit_eq (S c : ℕ) : bit S c = (S >>> 64).testBit c := by
  rw [Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]
  show Nat.beq (S >>> (c + 64) &&& 1) 1 = _
  rw [Nat.add_comm c 64, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem bit_un (A B n : ℕ) : bit (un A B) n = (bit A n || bit B n) := by
  rw [bit_eq, un, sh_stir, bit_eq, bit_eq, ← Nat.testBit_or]
  exact congrArg (·.testBit n) Nat.shiftRight_or_distrib

theorem bit_it (A B n : ℕ) : bit (it A B) n = (bit A n && bit B n) := by
  rw [bit_eq, it, sh_stir, bit_eq, bit_eq, ← Nat.testBit_and]
  exact congrArg (·.testBit n) Nat.shiftRight_and_distrib

theorem bit_ins {S c n : ℕ} : bit (ins S c) n = true ↔ bit S n = true ∨ n = c := by
  have h : bit (Nat.shiftLeft 1 (Nat.add c 64)) n = decide (c = n) := by
    rw [bit_eq]
    show (1 <<< (c + 64) >>> 64).testBit n = _
    rw [Nat.shiftLeft_add, Nat.shiftLeft_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [ins, bit_un, h, Bool.or_eq_true, decide_eq_true_iff, eq_comm (a := c)]

theorem bit_zero (n : ℕ) : bit 0 n = false := by rw [bit_eq, Nat.zero_shiftRight, Nat.zero_testBit]

theorem bit_of_same {A B : ℕ} (h : sameSet A B = true) (n : ℕ) : bit B n = bit A n := by
  rw [bit_eq, bit_eq, show A >>> 64 = B >>> 64 from Nat.eq_of_beq_eq_true h]

/-! ## Fixed words -/

/-- The words fixed so far, by cell. -/
abbrev PF := ℕ → Option E

/-- The frame words agree with the fixed ones. -/
def Ext (Φ : PF) (Ψ : ℕ → E) : Prop := ∀ n w, Φ n = some w → Ψ n = w

def Le (Φ Φ1 : PF) : Prop := ∀ n w, Φ n = some w → Φ1 n = some w

theorem Le.refl (Φ : PF) : Le Φ Φ := fun _ _ h => h

theorem Le.trans {Φ Φ1 Φ2 : PF} (h : Le Φ Φ1) (h1 : Le Φ1 Φ2) : Le Φ Φ2 := fun n w hn => h1 n w (h n w hn)

theorem Ext.mono {Φ Φ1 : PF} (h : Le Φ Φ1) {Ψ : ℕ → E} (hΨ : Ext Φ1 Ψ) : Ext Φ Ψ := fun n w hn => hΨ n w (h n w hn)

/-- The place `l` has the word of `v`: in its cell, or as the word of its cell times `g^s`. -/
def Held (I : Inst) (Φ : PF) (v : V) : Loc → Prop
  | .cell n => Φ n = some (I.σ v)
  | .shifted n s => ∃ w, Φ n = some w ∧ I.σ v = w * ofK (addressOfIndex s)

theorem Held.mono {I : Inst} {Φ Φ1 : PF} (hl : Le Φ Φ1) {v : V} : ∀ {l : Loc}, Held I Φ v l → Held I Φ1 v l
  | .cell _, h => hl _ _ h
  | .shifted _ _, ⟨w, h, hw⟩ => ⟨w, hl _ _ h, hw⟩

/-- `v` has a place that has its word. -/
def Good (I : Inst) (Φ : PF) (v : V) : Prop := ∃ l, I.locs[v]? = some l ∧ Held I Φ v l

theorem Good.mono {I : Inst} {Φ Φ1 : PF} (hl : Le Φ Φ1) {v : V} : Good I Φ v → Good I Φ1 v :=
  fun ⟨l, h1, h2⟩ => ⟨l, h1, h2.mono hl⟩

theorem Good.of_cell {I : Inst} {Φ : PF} {v : V} {n : ℕ} (h : I.locs[v]? = some (.cell n)) (hw : Φ n = some (I.σ v)) :
    Good I Φ v := ⟨_, h, hw⟩

theorem Good.held {I : Inst} {Φ : PF} {v : V} (hg : Good I Φ v) {l : Loc} (h : I.locs[v]? = some l) :
    Held I Φ v l := by
  obtain ⟨m, h1, h2⟩ := hg
  rw [h] at h1
  cases h1
  exact h2

/-- The definition `x` of the cell `n` is true of the fixed words. -/
def DefOK (I : Inst) (Φ : PF) (n : ℕ) : Def → Prop
  | .const x y z => Φ n = some (Core.word x y z)
  | .xor a b => ∃ wa wb, Φ a = some wa ∧ Φ b = some wb ∧ Φ n = some (wa + wb)
  | .mul a b => ∃ wa wb, Φ a = some wa ∧ Φ b = some wb ∧ Φ n = some (wa * wb)
  | .load p off => ∃ wp w, Φ p = some wp ∧ Φ n = some w ∧ ∀ rd, I.Rd rd → LoadHolds rd wp off w
  | .fpw => Φ n = some I.fpw
  | .self => Φ n = some (ofK (addressOfIndex (I.fp + (n + 1))))

theorem DefOK.mono {I : Inst} {Φ Φ1 : PF} (hl : Le Φ Φ1) {n : ℕ} : ∀ {x : Def}, DefOK I Φ n x → DefOK I Φ1 n x
  | .const _ _ _, h | .fpw, h | .self, h => hl _ _ h
  | .xor _ _, ⟨a, b, h1, h2, h3⟩ | .mul _ _, ⟨a, b, h1, h2, h3⟩ => ⟨a, b, hl _ _ h1, hl _ _ h2, hl _ _ h3⟩
  | .load _ _, ⟨a, b, h1, h2, h3⟩ => ⟨a, b, hl _ _ h1, hl _ _ h2, h3⟩

/-- The environment of the walk is the instance. -/
structure EnvOK (e : Env) (I : Inst) : Prop where
  tabs : ∀ s k, e.tabs[s]? = some k → ((∃ f i, k = .at f i) ∨ ∃ f, k = .entry f) → I.tab (I.size + s) k
  P : ∀ v l, e.P.places v = some l → I.locs[v]? = some l
  size : e.size = I.size
  two : 2 ≤ I.size
  main : e.id = 1 → I.fp = 0

/-- **The state is true of the fixed words**: what each set and each definition means. -/
structure Inv (e : Env) (I : Inst) (st : CSt) (Φ : PF) : Prop where
  dom : ∀ n w, Φ n = some w → bit st.W n = true ∧ 2 ≤ n ∧ n < I.size ∧ ¬ I.tc n
  occ : ∀ n, n < 2 ∨ I.tc n → bit st.W n = true
  lv : ∀ n, bit st.L n = true → ∃ w, Φ n = some w
  k : ∀ i, bit st.K i = true → Good I Φ ⟨[], 0, i⟩
  f : ∀ n x, bit st.F n = true → e.tb.dec (e.tb.at n) = some x → DefOK I Φ n x
  d : ∀ p ∈ st.D, DefOK I Φ p.1 p.2

/-! ## The table -/

section Table

variable {tb : Tabs}

theorem dec_enc {n t x y : ℕ} {d : Def} (ht : t < 8)
    (h : band (Nat.blt x 1048576) (Nat.beq (tb.at n) (enc t x y)) = true) (hd : ∀ c, Nat.land c 7 = t →
      Nat.land (Nat.shiftRight c 3) 1048575 = x → Nat.shiftRight (Nat.shiftRight c 3) 20 = y → tb.dec c = some d) :
    tb.dec (tb.at n) = some d := by
  simp only [band_iff, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨hx, h⟩ := h
  have hv : enc t x y = 8 * (1048576 * y + x) + t := by
    show (x ||| y <<< 20) <<< 3 ||| t = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show t < 2 ^ 3 from ht), Nat.or_comm x,
      ← Nat.shiftLeft_add_eq_or_of_lt (show x < 2 ^ 20 from hx), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have hs : Nat.shiftRight (enc t x y) 3 = 1048576 * y + x := by
    rw [hv]
    show _ >>> 3 = _
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [h]
  apply hd
  · rw [hv]
    show _ &&& (2 ^ 3 - 1) = t
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [hs]
    show _ &&& (2 ^ 20 - 1) = x
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [hs]
    show _ >>> 20 = y
    rw [Nat.shiftRight_eq_div_pow]; omega

/-- **The code of a definition gives it back.** -/
theorem dec_of_has {n : ℕ} {x : Def} (h : tb.has n x = true) : tb.dec (tb.at n) = some x := by
  cases x with
  | const a b c =>
    unfold Tabs.has at h
    rcases ife_cases h with ⟨h0, h⟩ | ⟨-, h⟩
    · obtain ⟨rfl, rfl⟩ := Nat.or_eq_zero_iff.mp (Nat.eq_of_beq_eq_true h0)
      rw [Nat.eq_of_beq_eq_true h]
      have h1 : Nat.land (Nat.add (Nat.mul a 8) 1) 7 = 1 := by
        show (a * 8 + 1) &&& (2 ^ 3 - 1) = 1
        rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have h2 : Nat.shiftRight (Nat.add (Nat.mul a 8) 1) 3 = a := by
        show (a * 8 + 1) >>> 3 = a
        rw [Nat.shiftRight_eq_div_pow]; omega
      simp only [Tabs.dec, natSeqK_eq, h1, h2]; rfl
    · simp only [natSeqK_eq, band_iff, Nat.beq_eq] at h
      obtain ⟨h5, rfl, rfl, rfl⟩ := h
      simp only [Tabs.dec, natSeqK_eq, h5]; rfl
  | xor | mul | load =>
    refine dec_enc (by decide) h fun c h1 h2 h3 => ?_
    simp only [Tabs.dec, natSeqK_eq, h1, h2, h3]; rfl
  | fpw | self =>
    rw [show tb.at n = _ from Nat.eq_of_beq_eq_true h]; rfl

theorem Def.eqB_eq {x y : Def} (h : x.eqB y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h | (simp only [Def.eqB, band_iff, Nat.beq_eq] at h; simp only [h])

theorem anyD_ok {n : ℕ} {p : Def → Bool} : ∀ {l : List (ℕ × Def)}, anyD n p l = true → ∃ x, (n, x) ∈ l ∧ p x = true
  | (m, x) :: l, h => by
    rcases bor_iff.mp h with h | h
    · obtain ⟨h1, h2⟩ := band_iff.mp h
      rw [← Nat.eq_of_beq_eq_true h1]
      exact ⟨x, List.mem_cons_self, h2⟩
    · obtain ⟨y, h1, h2⟩ := anyD_ok h
      exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

end Table

/-! ## The state changed -/

section

variable {e : Env} {I : Inst} {st : CSt} {Φ : PF}

theorem fr_iff {n : ℕ} : fr e st n = true ↔ bit st.W n = false ∧ n < e.size := by
  rw [fr, ife_eq]
  cases bit st.W n <;> simp [Nat.blt_eq]

theorem Inv.fresh (h : Inv e I st Φ) {n : ℕ} (hf : fr e st n = true) : Φ n = none := by
  cases hn : Φ n with
  | none => rfl
  | some w => have := (h.dom n w hn).1; rw [(fr_iff.mp hf).1] at this; cases this

/-- **A cell no path has written gets a word.** -/
theorem Inv.wr (h : Inv e I st Φ) (hE : EnvOK e I) {n : ℕ} (hf : fr e st n = true) (w : E) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv e I (st.wr n) Φ1 ∧ Φ1 n = some w := by
  have h0 := h.fresh hf
  obtain ⟨hW, hs⟩ := fr_iff.mp hf
  have hl : Le Φ (Function.update Φ n (some w)) := fun m x hm => by
    rwa [Function.update_of_ne (by rintro rfl; rw [h0] at hm; cases hm)]
  have hw : st.wr n = ⟨ins st.W n, ins st.L n, st.K, st.F, st.D⟩ := by simp only [CSt.wr, natSeqK_eq]
  rw [hw]
  refine ⟨Function.update Φ n (some w), hl, ⟨fun m x hm => ?_, fun m hm => bit_ins.mpr (Or.inl (h.occ m hm)),
    fun m hm => ?_, fun i hi => (h.k i hi).mono hl, fun m x hm hx => (h.f m x hm hx).mono hl,
    fun p hp => (h.d p hp).mono hl⟩, by simp⟩
  · by_cases hmn : m = n
    · subst hmn
      refine ⟨bit_ins.mpr (Or.inr rfl), ?_, hE.size ▸ hs, fun ht => ?_⟩
      · by_contra hc
        rw [h.occ m (Or.inl (by omega))] at hW; cases hW
      · rw [h.occ m (Or.inr ht)] at hW; cases hW
    · rw [Function.update_of_ne hmn] at hm
      exact ⟨bit_ins.mpr (Or.inl (h.dom m x hm).1), (h.dom m x hm).2⟩
  · rcases bit_ins.mp hm with hm | rfl
    · obtain ⟨x, hx⟩ := h.lv m hm
      exact ⟨x, hl _ _ hx⟩
    · exact ⟨w, by simp⟩

theorem Inv.df (h : Inv e I st Φ) {n : ℕ} {x : Def} (hx : DefOK I Φ n x) (new : Bool) :
    Inv e I (st.df e n x new) Φ := by
  simp only [CSt.df, natSeqK_eq]
  rw [ife_ite]
  split
  · next ht =>
    refine { h with f := fun m y hm hy => ?_ }
    rcases bit_ins.mp hm with hm | rfl
    · exact h.f m y hm hy
    · rw [dec_of_has ht] at hy; cases hy; exact hx
  · refine { h with d := fun p hp => ?_ }
    dsimp only at hp
    rw [ife_ite] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hx
      · exact h.d p hp
    · exact h.d p hp

theorem Inv.know (h : Inv e I st Φ) {i : ℕ} (hg : Good I Φ ⟨[], 0, i⟩) : Inv e I (st.know i) Φ := by
  simp only [CSt.know, natSeqK_eq]
  refine { h with k := fun j hj => ?_ }
  rcases bit_ins.mp hj with hj | rfl
  · exact h.k j hj
  · exact hg

/-- **A definition the state has is true.** -/
theorem hit_ok (h : Inv e I st Φ) {n : ℕ} {p : Def → Bool} (hc : hit e st n p = true) :
    ∃ x, DefOK I Φ n x ∧ p x = true := by
  rcases bor_iff.mp hc with hc | hc
  · obtain ⟨h1, h2⟩ := band_iff.mp hc
    split at h2
    · next x hx => exact ⟨x, h.f n x h1 hx, h2⟩
    · cases h2
  · obtain ⟨x, h1, h2⟩ := anyD_ok hc
    exact ⟨x, h.d _ h1, h2⟩

theorem isDef_ok (h : Inv e I st Φ) {n : ℕ} {x : Def} (hc : isDef e st n x = true) : DefOK I Φ n x := by
  rcases bor_iff.mp hc with hc | hc
  · obtain ⟨h1, h2⟩ := band_iff.mp hc
    exact h.f n x h1 (dec_of_has h2)
  · obtain ⟨y, h1, h2⟩ := anyD_ok hc
    rw [Def.eqB_eq h2]
    exact h.d _ h1

/-- A fixed word is the frame word. -/
theorem Inv.fw (h : Inv e I st Φ) {n : ℕ} {w : E} (hn : Φ n = some w) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) :
    fw I Ψ n = w := by
  have := (h.dom n w hn).2.1
  unfold Complete.fw
  rw [ite_eq_right (by omega), ite_eq_right (by omega), hΨ n w hn]

theorem isOne_ok (h : Inv e I st Φ) {n : ℕ} (hc : isOne e st n = true) : Φ n = some 1 :=
  (isDef_ok h hc).trans (congrArg some word_one)

theorem isFp_ok (hE : EnvOK e I) (h : Inv e I st Φ) {n : ℕ} (hc : isFp e st n = true) : Φ n = some I.fpw := by
  rcases bor_iff.mp hc with hc | hc
  · exact isDef_ok h hc
  · obtain ⟨hi, hc⟩ := band_iff.mp hc
    rw [isOne_ok h hc, Inst.fpw, hE.main (Nat.eq_of_beq_eq_true hi), ofK_gpow_zero]

/-! ## Places -/

/-- `y` is the code of the place of `v`. -/
def IsPl (locs : VMap Loc) (v : V) (y : ℕ) : Prop :=
  isCell y = true ∧ locs[v]? = some (.cell y) ∨ isCell y = false ∧ locs[v]? = some (.shifted (base y) (shift y))

theorem isCell_base {y : ℕ} (h : isCell y = true) : base y = y ∧ shift y = 0 := by
  have hy : y < 2 ^ 20 := Nat.blt_eq.mp h
  constructor
  · show y &&& (2 ^ 20 - 1) = y
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
  · show Nat.pred (y >>> 20) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hy]; rfl

/-- **The value whose place `pl` reads.** -/
theorem pl_ok {locs : VMap Loc} (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {β : Type}
    {v : V} {z : β} {k : ℕ → ℕ → β} {p : β → Prop} (hz : ¬ p z)
    (h : p (pl e.P v z k)) : ∃ i y, v = ⟨[], 0, i⟩ ∧ IsPl locs v y ∧ p (k i y) := by
  rcases v with ⟨_ | _, _ | _, i⟩ <;> try exact absurd h hz
  change p (Nat.rec (motive := fun _ => β) z (fun m _ => k i (Nat.succ m)) (e.P.code i)) at h
  cases hm : e.P.code i with
  | zero => rw [hm] at h; exact absurd h hz
  | succ m =>
  rw [hm] at h
  refine ⟨i, m + 1, rfl, ?_, h⟩
  have hp : e.P.places ⟨[], 0, i⟩ = unpackLoc (m + 1) := (e.P.find_eq i).trans (congrArg unpackLoc hm)
  have hd : Nat.shiftRight (m + 1) 20 = (m + 1) / 2 ^ 20 := Nat.shiftRight_eq_div_pow _ 20
  unfold unpackLoc at hp
  cases hs : Nat.shiftRight (m + 1) 20 with
  | zero =>
    rw [hs] at hp
    have : (m + 1) / 2 ^ 20 = 0 := hd.symm.trans hs
    exact Or.inl ⟨Nat.blt_eq.mpr (show m + 1 < 2 ^ 20 from Nat.lt_of_div_eq_zero (by omega) this), hP _ _ hp⟩
  | succ x =>
    rw [hs] at hp
    have h1 : (m + 1) / 2 ^ 20 = x + 1 := hd.symm.trans hs
    refine Or.inr ⟨Bool.eq_false_iff.mpr fun hc => ?_, hP _ _ (hp.trans ?_)⟩
    · rw [Nat.div_eq_of_lt (show m + 1 < 2 ^ 20 from Nat.blt_eq.mp hc)] at h1; omega
    · show _ = some (Loc.shifted (Nat.land (m + 1) 1048575) (Nat.pred (Nat.shiftRight (m + 1) 20)))
      rw [hs]; rfl

theorem pl_some {locs : VMap Loc} (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {β : Type}
    {v : V} {k : ℕ → ℕ → Option β} {r : β}
    (h : pl e.P v none k = some r) : ∃ i y, v = ⟨[], 0, i⟩ ∧ IsPl locs v y ∧ k i y = some r :=
  pl_ok hP (p := (· = some r)) (by simp) h

theorem pl_true {locs : VMap Loc} (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {v : V}
    {k : ℕ → ℕ → Bool} (h : pl e.P v false k = true) :
    ∃ i y, v = ⟨[], 0, i⟩ ∧ IsPl locs v y ∧ k i y = true := pl_ok hP (p := (· = true)) (by simp) h

/-- A place has its value's word if its cell has the word that the shift makes it. -/
theorem IsPl.good {v : V} {y : ℕ} (h : IsPl I.locs v y) :
    Good I Φ v ↔ ∃ w, Φ (base y) = some w ∧ I.σ v = w * ofK (addressOfIndex (shift y)) := by
  rcases h with ⟨hc, h⟩ | ⟨-, h⟩
  · rw [(isCell_base hc).1, (isCell_base hc).2]
    refine ⟨fun hg => ⟨_, hg.held h, mul_gpow_zero _⟩, fun ⟨w, h1, h2⟩ => ⟨_, h, ?_⟩⟩
    rw [← mul_gpow_zero] at h2
    exact h1.trans (congrArg some h2.symm)
  · exact ⟨fun hg => hg.held h, fun hw => ⟨_, h, hw⟩⟩

theorem IsPl.cell {v : V} {y : ℕ} {locs : VMap Loc} (h : IsPl locs v y) (hc : isCell y = true) :
    locs[v]? = some (.cell y) :=
  h.elim (·.2) fun h => by rw [hc] at h; cases h.1

theorem cellV_loc {locs : VMap Loc} (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {v : V} {n : ℕ}
    (h : cellV e v = some n) : locs[v]? = some (.cell n) := by
  obtain ⟨i, y, rfl, hp, h⟩ := pl_some hP h
  obtain ⟨hc, h⟩ := ife_some h
  cases h
  exact hp.cell hc

theorem known_good (h : Inv e I st Φ) {v : V} (hk : st.known v = true) : Good I Φ v := by
  unfold CSt.known at hk
  split at hk
  · exact h.k _ hk
  · cases hk

theorem allKnown_ok (h : Inv e I st Φ) : ∀ {vs : List V}, allKnown st vs = true → ∀ v ∈ vs, Good I Φ v
  | [], _, _, hv => nomatch hv
  | _ :: _, hk, v, hv => by
    obtain ⟨h1, h2⟩ := band_iff.mp hk
    rcases List.mem_cons.mp hv with rfl | hv
    · exact known_good h h1
    · exact allKnown_ok h h2 v hv

/-- **A product chain** has the word of its base cell times `g^s`. -/
theorem mat_ok (h : Inv e I st Φ) {stop : ℕ → Bool} {s : ℕ} {w : E} (hs : ∀ x, stop x = true → Φ x = some w) :
    ∀ (n : ℕ) (x acc : ℕ), mat e st stop s n x acc = true →
      ∃ y, Φ x = some y ∧ y * ofK (K.ofBits acc) = w * ofK (addressOfIndex s)
  | 0, _, _, hm => by cases hm
  | n + 1, x, acc, hm => by
    rw [mat] at hm
    rcases ife_cases hm with ⟨hc, hm⟩ | ⟨-, hm⟩
    · simp only [band_iff, Nat.beq_eq, Nat.blt_eq] at hm
      exact ⟨w, hs x hc, by rw [hm.2, gpowBits_ok hm.1]⟩
    · obtain ⟨x1, hx, hm⟩ := hit_ok h hm
      split at hm
      · next a c =>
        obtain ⟨x2, hy, hm⟩ := hit_ok h hm
        split at hm
        · next c0 c1 c2 =>
          simp only [band_iff, Nat.beq_eq, natSeqK_eq] at hm
          obtain ⟨rfl, rfl, hm⟩ := hm
          obtain ⟨y, h1, h2⟩ := mat_ok h hs n a _ hm
          obtain ⟨wa, wb, g1, g2, g3⟩ := hx
          have g4 : Φ c = some (Core.word c0 0 0) := hy
          rw [h1] at g1; rw [g4] at g2
          cases g1; cases g2
          refine ⟨_, g3, ?_⟩
          rw [← h2, word_low, Parameters.ofBits_mulN, ofK_mul]
          ring
        · cases hm
      · cases hm

/-- The cell `x` holds the word of `v` divided by `g^s`. -/
theorem offsY_ok (h : Inv e I st Φ) {v : V} {y x s : ℕ} (hp : IsPl I.locs v y) (hg : Good I Φ v)
    (hc : offsY e st y x = some s) : ∃ w, Φ x = some w ∧ I.σ v = w * ofK (addressOfIndex s) := by
  obtain ⟨w, h1, h2⟩ := hp.good.mp hg
  unfold offsY at hc
  rcases ife_cases hc with ⟨h0, hc⟩ | ⟨-, hc⟩
  · obtain ⟨hb, hc⟩ := ife_some hc
    cases hc
    rw [(isCell_base h0).1] at h1; rw [(isCell_base h0).2] at h2
    rw [← Nat.eq_of_beq_eq_true hb]
    exact ⟨w, h1, h2⟩
  · simp only [natSeqK_eq] at hc
    rcases ife_cases hc with ⟨hb, hc⟩ | ⟨-, hc⟩
    · cases hc; rw [← Nat.eq_of_beq_eq_true hb]; exact ⟨w, h1, h2⟩
    · obtain ⟨hm, hc⟩ := ife_some hc
      cases hc
      obtain ⟨z, g1, g2⟩ := mat_ok h (w := w) (fun x hx => by rw [← Nat.eq_of_beq_eq_true hx]; exact h1) _ _ _ hm
      rw [ofBits_one, mul_one] at g2
      exact ⟨z, g1, by rw [h2, ← g2]; exact mul_gpow_zero _⟩

theorem offs_ok (hE : EnvOK e I) (h : Inv e I st Φ) {v : V} {x s : ℕ} (hc : offs e st v x = some s) :
    Good I Φ v ∧ ∃ w, Φ x = some w ∧ I.σ v = w * ofK (addressOfIndex s) := by
  obtain ⟨i, y, rfl, hp, hc⟩ := pl_some hE.P hc
  obtain ⟨hk, hc⟩ := ife_some hc
  exact ⟨h.k i hk, offsY_ok h hp (h.k i hk) hc⟩

theorem isAt_ok (h : Inv e I st Φ) {v : V} {y x : ℕ} (hp : IsPl I.locs v y) (hg : Good I Φ v)
    (hc : isAt e st y x = true) : Φ x = some (I.σ v) := by
  have key : offsY e st y x = some 0 := by
    unfold isAt at hc
    rcases ife_cases hc with ⟨h0, hc⟩ | ⟨-, hc⟩
    · simp only [offsY, h0, hc]; rfl
    · split at hc
      · next hs => rw [hs, Nat.eq_of_beq_eq_true hc]
      · cases hc
  obtain ⟨w, h1, h2⟩ := offsY_ok h hp hg key
  rw [← mul_gpow_zero] at h2
  exact h1.trans (congrArg some h2.symm)

/-- **The value is in the cell.** -/
theorem atCell_ok (hE : EnvOK e I) (h : Inv e I st Φ) {v : V} {n : ℕ} (hc : atCell e st v n = true) :
    Good I Φ v ∧ Φ n = some (I.σ v) := by
  obtain ⟨i, y, rfl, hp, hc⟩ := pl_true hE.P hc
  obtain ⟨hk, hc⟩ := band_iff.mp hc
  exact ⟨h.k i hk, isAt_ok h hp (h.k i hk) hc⟩

theorem atRun_ok (hE : EnvOK e I) (h : Inv e I st Φ) : ∀ {vs : List V} {c : ℕ}, atRun e st vs c = true →
    ∀ k (hk : k < vs.length), I.locs[vs[k]]? = some (.cell (c + k)) ∧ Φ (c + k) = some (I.σ vs[k])
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | v :: vs, c, hc, k, hk => by
    obtain ⟨h1, h2⟩ := band_iff.mp hc
    cases k with
    | zero =>
      obtain ⟨i, y, rfl, hp, h1⟩ := pl_true hE.P h1
      simp only [band_iff, Nat.beq_eq] at h1
      obtain ⟨hk, hy, rfl⟩ := h1
      exact ⟨hp.cell hy, (h.k i hk).held (hp.cell hy)⟩
    | succ k =>
      have := atRun_ok hE h h2 k (Nat.lt_of_succ_lt_succ hk)
      rwa [Nat.succ_add_eq_add_succ] at this

theorem pair_ok (hE : EnvOK e I) (h : Inv e I st Φ) {a b : V} {x y : ℕ} (hc : pair e st a b x y = true) :
    Good I Φ a ∧ Good I Φ b ∧ ((Φ x = some (I.σ a) ∧ Φ y = some (I.σ b)) ∨
    (Φ x = some (I.σ b) ∧ Φ y = some (I.σ a))) := by
  simp only [pair, bor_iff, band_iff] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(atCell_ok hE h h1).1, (atCell_ok hE h h2).1, Or.inl ⟨(atCell_ok hE h h1).2, (atCell_ok hE h h2).2⟩⟩
  · exact ⟨(atCell_ok hE h h1).1, (atCell_ok hE h h2).1, Or.inr ⟨(atCell_ok hE h h2).2, (atCell_ok hE h h1).2⟩⟩

theorem prodIs_ok (hE : EnvOK e I) (h : Inv e I st Φ) {a b : V} {x y s : ℕ} (hc : prodIs e st a b x y s = true) :
    (Good I Φ a ∧ Good I Φ b) ∧
      ∃ wx wy, Φ x = some wx ∧ Φ y = some wy ∧ I.σ a * I.σ b = wx * wy * ofK (addressOfIndex s) := by
  have key : ∀ {p q : V}, sumIs (offs e st p x) (offs e st q y) s = true →
      (Good I Φ p ∧ Good I Φ q) ∧
        ∃ wx wy, Φ x = some wx ∧ Φ y = some wy ∧ I.σ p * I.σ q = wx * wy * ofK (addressOfIndex s) := by
    intro p q hs
    unfold sumIs at hs
    split at hs
    · next s1 s2 h1 h2 =>
      obtain ⟨ga, wx, a1, a2⟩ := offs_ok hE h h1
      obtain ⟨gb, wy, b1, b2⟩ := offs_ok hE h h2
      refine ⟨⟨ga, gb⟩, wx, wy, a1, b1, ?_⟩
      rw [a2, b2, ← show s1 + s2 = s from Nat.eq_of_beq_eq_true hs, ← ofK_gpow_add]
      ring
    · cases hs
  rcases bor_iff.mp hc with hc | hc
  · exact key hc
  · rw [mul_comm (I.σ a), and_comm (a := Good I Φ a)]
    unfold sumIs at hc
    split at hc
    · next s1 s2 h1 h2 =>
      exact key (by rw [h1, h2]; exact Nat.beq_eq.mpr ((Nat.add_comm _ _).trans (Nat.eq_of_beq_eq_true hc)))
    · cases hc

theorem ptr_ok (hE : EnvOK e I) (h : Inv e I st Φ) {p : V} {off A o : ℕ} (hc : ptr e st p off = some (A, o)) :
    Good I Φ p ∧ ∃ w s, Φ A = some w ∧ I.σ p = w * ofK (addressOfIndex s) ∧ o = s + off := by
  obtain ⟨i, y, rfl, hp, hc⟩ := pl_some hE.P hc
  obtain ⟨hk, hc⟩ := ife_some hc
  cases hc
  obtain ⟨w, h1, h2⟩ := hp.good.mp (h.k i hk)
  exact ⟨h.k i hk, w, _, h1, h2, rfl⟩

end

end
end LeanVM.Compiler.CheckC
