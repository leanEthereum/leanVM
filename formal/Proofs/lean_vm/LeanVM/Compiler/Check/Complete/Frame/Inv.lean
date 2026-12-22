/-
  LeanVM.Compiler.Check.Complete.Frame.Inv

  The invariant of the walk of `checkC`.
-/

module

public import LeanVM.Compiler.Check.Complete.Check
public import LeanVM.Compiler.Complete.BranchW

/-!
# The invariant of `checkC`

The words the walk has fixed on the path taken are a partial frame `Φ`. The state is true of it (`Inv`), a step only
adds words (`Le`), and an instruction holds on every frame that extends it (`Ext`, `Ops`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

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
  | .fpw => Φ n = some I.fpw

theorem DefOK.mono {I : Inst} {Φ Φ1 : PF} (hl : Le Φ Φ1) {n : ℕ} : ∀ {x : Def}, DefOK I Φ n x → DefOK I Φ1 n x
  | .const _ _ _, h => hl _ _ h
  | .xor _ _, ⟨a, b, h1, h2, h3⟩ => ⟨a, b, hl _ _ h1, hl _ _ h2, hl _ _ h3⟩
  | .mul _ _, ⟨a, b, h1, h2, h3⟩ => ⟨a, b, hl _ _ h1, hl _ _ h2, hl _ _ h3⟩
  | .fpw, h => hl _ _ h

/-- The cell `n` holds the word at the pointer in the cell `p` past `off`. -/
def LdOK (I : Inst) (Φ : PF) (n p off : ℕ) : Prop :=
  ∃ wp w, Φ p = some wp ∧ Φ n = some w ∧ ∀ rd, I.Rd rd → LoadHolds rd wp off w

theorem LdOK.mono {I : Inst} {Φ Φ1 : PF} (hl : Le Φ Φ1) {n p off : ℕ} : LdOK I Φ n p off → LdOK I Φ1 n p off :=
  fun ⟨a, b, h1, h2, h3⟩ => ⟨a, b, hl _ _ h1, hl _ _ h2, h3⟩

/-- The environment of the walk is the instance. -/
structure EnvOK (e : Env) (I : Inst) : Prop where
  P : ∀ v l, e.P v = some l → I.locs[v]? = some l
  size : e.size = I.size
  two : 2 ≤ I.size
  main : e.id = 1 → I.fp = 0

/-- **The state is true of the fixed words.** -/
structure Inv (I : Inst) (st : CSt) (Φ : PF) : Prop where
  dom : ∀ n w, Φ n = some w → st.W.testBit n = true ∧ 2 ≤ n ∧ n < I.size ∧ ¬ I.tc n
  occ : ∀ n, n < 2 ∨ I.tc n → st.W.testBit n = true
  lv : ∀ n, st.L.testBit n = true → ∃ w, Φ n = some w
  k : ∀ i, st.K.testBit i = true → Good I Φ ⟨[], 0, i⟩
  d : ∀ n x, st.D.get? n = some x → DefOK I Φ n x
  r : ∀ n l, st.R.get? n = some l → ∀ q ∈ l, LdOK I Φ n q.1 q.2

theorem testBit_set (W n m : ℕ) : (W ||| 1 <<< n).testBit m = (W.testBit m || decide (n = m)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem CSt.wr_W (st : CSt) (n m : ℕ) : (st.wr n).W.testBit m = (st.W.testBit m || decide (n = m)) :=
  testBit_set _ _ _

theorem canon_eq {v : V} (h : canon v = true) : v = ⟨[], 0, v.idx⟩ := by
  unfold canon at h
  split at h
  · rfl
  · cases h

section

variable {e : Env} {I : Inst} {st : CSt} {Φ : PF}

theorem fr_iff {n : ℕ} : fr e st n = true ↔ st.W.testBit n = false ∧ n < e.size := by
  simp [fr]

theorem Inv.fresh (h : Inv I st Φ) {n : ℕ} (hf : fr e st n = true) : Φ n = none := by
  cases hn : Φ n with
  | none => rfl
  | some w => have := (h.dom n w hn).1; rw [(fr_iff.mp hf).1] at this; cases this

/-- **A cell no path has written gets a word.** -/
theorem Inv.wr (h : Inv I st Φ) (hE : EnvOK e I) {n : ℕ} (hf : fr e st n = true) (w : E) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv I (st.wr n) Φ1 ∧ Φ1 n = some w := by
  have h0 := h.fresh hf
  obtain ⟨hW, hs⟩ := fr_iff.mp hf
  have hl : Le Φ (Function.update Φ n (some w)) := fun m x hm => by
    rw [Function.update_of_ne]
    · exact hm
    · rintro rfl; rw [h0] at hm; cases hm
  refine ⟨Function.update Φ n (some w), hl, ⟨fun m x hm => ?_, fun m hm => ?_, fun m hm => ?_, fun i hi =>
    (h.k i hi).mono hl, fun m x hx => (h.d m x hx).mono hl, fun m l hx q hq =>
    (h.r m l hx q hq).mono hl⟩, by simp⟩
  · by_cases hmn : m = n
    · subst hmn
      refine ⟨by simp [CSt.wr_W], ?_, hE.size ▸ hs, fun ht => ?_⟩
      · by_contra hc
        rw [h.occ m (Or.inl (by omega))] at hW; cases hW
      · rw [h.occ m (Or.inr ht)] at hW; cases hW
    · rw [Function.update_of_ne hmn] at hm
      obtain ⟨h1, h2⟩ := h.dom m x hm
      exact ⟨by rw [CSt.wr_W, h1]; rfl, h2⟩
  · rw [CSt.wr_W, h.occ m hm]; rfl
  · by_cases hmn : m = n
    · subst hmn; exact ⟨w, by simp⟩
    · have : st.L.testBit m = true := by
        have hm1 : (st.L ||| 1 <<< n).testBit m = true := hm
        rw [testBit_set] at hm1
        simpa [Ne.symm hmn] using hm1
      obtain ⟨x, hx⟩ := h.lv m this
      exact ⟨x, hl _ _ hx⟩

theorem Inv.df (h : Inv I st Φ) {n : ℕ} {x : Def} (hx : DefOK I Φ n x) : Inv I (st.df n x) Φ :=
  ⟨h.dom, h.occ, h.lv, h.k, fun m y hy => by
    have hy1 : (st.D.insert n x).get? m = some y := hy
    rw [NMap.get?_insert] at hy1
    split at hy1
    · next he => cases hy1; subst he; exact hx
    · exact h.d m y hy1, h.r⟩

theorem Inv.ld (h : Inv I st Φ) {n p off : ℕ} (hx : LdOK I Φ n p off) : Inv I (st.ld n p off) Φ := by
  unfold CSt.ld
  split
  · next l hl =>
    refine ⟨h.dom, h.occ, h.lv, h.k, h.d, fun m y hy q hq => ?_⟩
    have hy1 : (st.R.insert n ((p, off) :: l)).get? m = some y := hy
    rw [NMap.get?_insert] at hy1
    split at hy1
    · next he =>
      cases hy1; subst he
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hx
      · exact h.r _ l hl q hq
    · exact h.r m y hy1 q hq
  · refine ⟨h.dom, h.occ, h.lv, h.k, h.d, fun m y hy q hq => ?_⟩
    have hy1 : (st.R.insert n [(p, off)]).get? m = some y := hy
    rw [NMap.get?_insert] at hy1
    split at hy1
    · next he =>
      cases hy1; subst he
      rw [List.mem_singleton.mp hq]; exact hx
    · exact h.r m y hy1 q hq

theorem isLoad_mem {p off : ℕ} : ∀ l : List (ℕ × ℕ), isLoad p off l = true → (p, off) ∈ l
  | [], h => nomatch h
  | (a, b) :: l, h => by
    rw [isLoad, Bool.cond_eq_ite] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isLoad_mem l h)

theorem loaded_ok (h : Inv I st Φ) {n p off : ℕ} (hl : loaded st n p off = true) : LdOK I Φ n p off := by
  unfold loaded at hl
  split at hl
  · next l hr => exact h.r n l hr _ (isLoad_mem l hl)
  · cases hl

theorem Inv.know (h : Inv I st Φ) {v : V} (hc : canon v = true) (hg : Good I Φ v) : Inv I (st.know v) Φ :=
  ⟨h.dom, h.occ, h.lv, fun i hi => by
    have hi1 : (st.K ||| 1 <<< v.idx).testBit i = true := hi
    rw [testBit_set, Bool.or_eq_true] at hi1
    rcases hi1 with hi1 | hi1
    · exact h.k i hi1
    · have := of_decide_eq_true hi1
      subst this
      rw [← canon_eq hc]; exact hg, h.d, h.r⟩

theorem cellV_loc (hE : EnvOK e I) {v : V} {n : ℕ} (h : cellV e v = some n) : I.locs[v]? = some (.cell n) := by
  unfold cellV at h
  split at h
  · next m hm => cases h; exact hE.P _ _ hm
  · cases h

theorem known_good (h : Inv I st Φ) {v : V} (hk : st.known v = true) : Good I Φ v := by
  unfold CSt.known at hk
  rw [Bool.and_eq_true] at hk
  rw [canon_eq hk.1]
  exact h.k _ hk.2

theorem kc_loc (hE : EnvOK e I) (h : Inv I st Φ) {v : V} {n : ℕ} (hk : kc e st v = some n) :
    I.locs[v]? = some (.cell n) ∧ Φ n = some (I.σ v) := by
  unfold kc at hk
  cases hv : st.known v with
  | false => simp [hv] at hk
  | true =>
    rw [hv] at hk
    have hl := cellV_loc hE hk
    exact ⟨hl, (known_good h hv).held hl⟩

theorem kc_good (hE : EnvOK e I) (h : Inv I st Φ) {v : V} {n : ℕ} (hk : kc e st v = some n) : Good I Φ v :=
  Good.of_cell (kc_loc hE h hk).1 (kc_loc hE h hk).2

/-- A fixed word is the frame word. -/
theorem Inv.fw (h : Inv I st Φ) {n : ℕ} {w : E} (hn : Φ n = some w) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) : fw I Ψ n = w := by
  have := (h.dom n w hn).2.1
  unfold Complete.fw
  rw [ite_eq_right (by omega), ite_eq_right (by omega), hΨ n w hn]

theorem isConst_ok (h : Inv I st Φ) {n x y z : ℕ} (hc : isConst st n x y z = true) :
    Φ n = some (Core.word x y z) := by
  unfold isConst at hc
  split at hc
  · next x1 y1 z1 hd =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact h.d _ _ hd
  · cases hc

theorem isOne_ok (h : Inv I st Φ) {n : ℕ} (hc : isOne st n = true) : Φ n = some 1 :=
  (isConst_ok h hc).trans (congrArg some word_one)

theorem isFp_ok (hE : EnvOK e I) (h : Inv I st Φ) {n : ℕ} (hc : isFp e st n = true) : Φ n = some I.fpw := by
  unfold isFp at hc
  split at hc
  · next hd => exact h.d _ _ hd
  · next x y z hd =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨hi, rfl, rfl, rfl⟩ := hc
    have hd1 := h.d _ _ hd
    simp only [DefOK] at hd1
    rw [hd1, Inst.fpw, hE.main hi, ofK_gpow_zero]
    exact congrArg some word_one
  · cases hc

/-! ## Shifted values -/

/-- **A product chain** has the word of its base cell times `g^s`. -/
theorem mat_ok (h : Inv I st Φ) {stop : ℕ → Bool} {s : ℕ} {w : E} (hs : ∀ x, stop x = true → Φ x = some w) :
    ∀ (n : ℕ) (x acc : ℕ), mat st stop s n x acc = true →
      ∃ y, Φ x = some y ∧ y * ofK (K.ofBits acc) = w * ofK (addressOfIndex s)
  | 0, _, _, hm => by simp [mat] at hm
  | n + 1, x, acc, hm => by
    rw [mat, Bool.cond_eq_ite] at hm
    split at hm
    · next hc =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hm
      exact ⟨w, hs x hc, by rw [hm.2, gpowBits_ok hm.1]⟩
    · split at hm
      · next a c hx =>
        split at hm
        · next c0 c1 c2 hy =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at hm
          obtain ⟨rfl, rfl, hm⟩ := hm
          obtain ⟨y, h1, h2⟩ := mat_ok h hs n a _ hm
          obtain ⟨wa, wb, g1, g2, g3⟩ := h.d _ _ hx
          have g4 : Φ c = some (Core.word c0 0 0) := h.d _ _ hy
          rw [h1] at g1; rw [g4] at g2
          cases g1; cases g2
          refine ⟨_, g3, ?_⟩
          rw [← h2, word_low, Parameters.ofBits_mulN, ofK_mul]
          ring
        · cases hm
      · cases hm

/-- **The shift found**: the value is known, the word of the cell times `g^s`. -/
theorem offs_ok (hE : EnvOK e I) (h : Inv I st Φ) {v : V} {x s : ℕ} (hc : offs e st v x = some s) :
    Good I Φ v ∧ ∃ w, Φ x = some w ∧ I.σ v = w * ofK (addressOfIndex s) := by
  unfold offs at hc
  rw [Bool.cond_eq_ite] at hc
  split at hc
  · next hk =>
    have hg := known_good h hk
    refine ⟨hg, ?_⟩
    split at hc
    · next n hv =>
      have hh := hg.held (hE.P _ _ hv)
      rw [Bool.cond_eq_ite] at hc
      split at hc
      · next hb => cases hc; rw [← Nat.eq_of_beq_eq_true hb]; exact ⟨_, hh, mul_gpow_zero _⟩
      · cases hc
    · next n s1 hv =>
      obtain ⟨w, h1, h2⟩ := hg.held (hE.P _ _ hv)
      rw [Bool.cond_eq_ite] at hc
      split at hc
      · next hb => cases hc; rw [← Nat.eq_of_beq_eq_true hb]; exact ⟨w, h1, h2⟩
      · rw [Bool.cond_eq_ite] at hc
        split at hc
        · next hm =>
          cases hc
          obtain ⟨y, g1, g2⟩ := mat_ok h (w := w) (fun x hx => by rw [← Nat.eq_of_beq_eq_true hx]; exact h1) _ _ _ hm
          rw [ofBits_one, mul_one] at g2
          exact ⟨y, g1, by rw [h2, ← g2]; exact mul_gpow_zero _⟩
        · cases hc
    · cases hc
  · cases hc

/-- **The value is in the cell.** -/
theorem atCell_ok (hE : EnvOK e I) (h : Inv I st Φ) {v : V} {n : ℕ} (hc : atCell e st v n = true) :
    Good I Φ v ∧ Φ n = some (I.σ v) := by
  unfold atCell at hc
  split at hc
  · next s hs =>
    obtain ⟨hg, w, h1, h2⟩ := offs_ok hE h hs
    rw [Nat.eq_of_beq_eq_true hc, ← mul_gpow_zero] at h2
    exact ⟨hg, by rw [h2]; exact h1⟩
  · cases hc

theorem pair_ok (hE : EnvOK e I) (h : Inv I st Φ) {a b : V} {x y : ℕ} (hc : pair e st a b x y = true) :
    Good I Φ a ∧ Good I Φ b ∧ ((Φ x = some (I.σ a) ∧ Φ y = some (I.σ b)) ∨
    (Φ x = some (I.σ b) ∧ Φ y = some (I.σ a))) := by
  unfold pair at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(atCell_ok hE h h1).1, (atCell_ok hE h h2).1, Or.inl ⟨(atCell_ok hE h h1).2, (atCell_ok hE h h2).2⟩⟩
  · exact ⟨(atCell_ok hE h h1).1, (atCell_ok hE h h2).1, Or.inr ⟨(atCell_ok hE h h2).2, (atCell_ok hE h h1).2⟩⟩

theorem sumIs_iff {a b : Option ℕ} {s : ℕ} (h : sumIs a b s = true) : ∃ x y, a = some x ∧ b = some y ∧ x + y = s := by
  unfold sumIs at h
  split at h
  · exact ⟨_, _, rfl, rfl, Nat.eq_of_beq_eq_true h⟩
  · cases h

theorem prodIs_ok (hE : EnvOK e I) (h : Inv I st Φ) {a b : V} {x y s : ℕ} (hc : prodIs e st a b x y s = true) :
    ∃ wx wy, Φ x = some wx ∧ Φ y = some wy ∧ I.σ a * I.σ b = wx * wy * ofK (addressOfIndex s) := by
  unfold prodIs at hc
  rw [Bool.or_eq_true] at hc
  have key : ∀ {p q : V} {s1 s2 : ℕ}, offs e st p x = some s1 → offs e st q y = some s2 → s1 + s2 = s →
      ∃ wx wy, Φ x = some wx ∧ Φ y = some wy ∧ I.σ p * I.σ q = wx * wy * ofK (addressOfIndex s) := by
    intro p q s1 s2 h1 h2 hs
    obtain ⟨-, wx, a1, a2⟩ := offs_ok hE h h1
    obtain ⟨-, wy, b1, b2⟩ := offs_ok hE h h2
    refine ⟨wx, wy, a1, b1, ?_⟩
    rw [a2, b2, ← hs, ← ofK_gpow_add]
    ring
  rcases hc with hc | hc
  · obtain ⟨s1, s2, h1, h2, hs⟩ := sumIs_iff hc
    exact key h1 h2 hs
  · obtain ⟨s1, s2, h1, h2, hs⟩ := sumIs_iff hc
    rw [mul_comm]
    exact key h2 h1 (by omega)

theorem ptr_ok (hE : EnvOK e I) (h : Inv I st Φ) {p : V} {off A o : ℕ} (hc : ptr e st p off = some (A, o)) :
    Good I Φ p ∧ ∃ w s, Φ A = some w ∧ I.σ p = w * ofK (addressOfIndex s) ∧ o = s + off := by
  unfold ptr at hc
  rw [Bool.cond_eq_ite] at hc
  split at hc
  · next hk =>
    have hg := known_good h hk
    refine ⟨hg, ?_⟩
    split at hc
    · next n hv => cases hc; exact ⟨_, 0, hg.held (hE.P _ _ hv), mul_gpow_zero _, (Nat.zero_add _).symm⟩
    · next n s hv =>
      cases hc
      obtain ⟨w, h1, h2⟩ := hg.held (hE.P _ _ hv)
      exact ⟨w, s, h1, h2, rfl⟩
    · cases hc
  · cases hc

/-! ## Straight-line instructions -/

/-- Straight-line instructions that hold on every frame the fixed words allow. -/
def Ops (I : Inst) (Φ : PF) (ops : List PStmt) : Prop :=
  ∀ s ∈ ops, ∃ h o, s = PStmt.op h o ∧ ∀ Ψ, Ext Φ Ψ → OpW I Ψ o

theorem Ops.nil (I : Inst) (Φ : PF) : Ops I Φ [] := fun _ h => nomatch h

theorem Ops.cons {h : List LHint} {o : LOp} {ops : List PStmt} (ho : ∀ Ψ, Ext Φ Ψ → OpW I Ψ o) (hs : Ops I Φ ops) :
    Ops I Φ (.op h o :: ops) := fun s hs1 => by
  rcases List.mem_cons.mp hs1 with rfl | hs1
  · exact ⟨h, o, rfl, ho⟩
  · exact hs s hs1

theorem Ops.mono {Φ1 : PF} (hl : Le Φ Φ1) {ops : List PStmt} (h : Ops I Φ ops) : Ops I Φ1 ops := fun s hs =>
  let ⟨a, b, c, d⟩ := h s hs
  ⟨a, b, c, fun Ψ hΨ => d Ψ (hΨ.mono hl)⟩

/-- **The drained instructions define their cells.** -/
theorem drain_ok (hE : EnvOK e I) (hk : ∀ x y z, I.kw (.const x y z) = Core.word x y z) :
    ∀ (st : CSt) (ps : List PStmt) (Φ : PF), Inv I st Φ →
    ∃ ops Φ1, ps = ops ++ (drain e st ps).2 ∧ Le Φ Φ1 ∧ Inv I (drain e st ps).1 Φ1 ∧ Ops I Φ1 ops := by
  intro st ps
  have stop : ∀ (st : CSt) (ps : List PStmt) (Φ : PF), Inv I st Φ → ∃ ops Φ1, ps = ops ++ ps ∧ Le Φ Φ1 ∧
      Inv I st Φ1 ∧ Ops I Φ1 ops := fun st ps Φ h => ⟨[], Φ, rfl, Le.refl _, h, Ops.nil _ _⟩
  -- one instruction defining `c`, then the rest
  have step : ∀ (st : CSt) (h : List LHint) (o : LOp) (ps : List PStmt) (c : ℕ) (x : Def) (Φ : PF), Inv I st Φ →
      fr e st c = true → (∃ w, (∀ Φ1, Le Φ Φ1 → Φ1 c = some w → DefOK I Φ1 c x) ∧
        ∀ Φ1 st1, Inv I st1 Φ1 → Le Φ Φ1 → Φ1 c = some w → ∀ Ψ, Ext Φ1 Ψ → OpW I Ψ o) →
      (∀ Φ1, Inv I ((st.wr c).df c x) Φ1 → ∃ ops Φ2, ps = ops ++ (drain e ((st.wr c).df c x) ps).2 ∧ Le Φ1 Φ2 ∧
        Inv I (drain e ((st.wr c).df c x) ps).1 Φ2 ∧ Ops I Φ2 ops) →
      ∃ ops Φ1, .op h o :: ps = ops ++ (drain e ((st.wr c).df c x) ps).2 ∧ Le Φ Φ1 ∧
        Inv I (drain e ((st.wr c).df c x) ps).1 Φ1 ∧ Ops I Φ1 ops := by
    intro st h o ps c x Φ hi hf ⟨w, hd, ho⟩ ih
    obtain ⟨Φ1, h1, h2, h3⟩ := hi.wr hE hf w
    have h4 := h2.df (hd Φ1 h1 h3)
    obtain ⟨ops, Φ2, g1, g2, g3, g4⟩ := ih Φ1 h4
    exact ⟨.op h o :: ops, Φ2, by rw [List.cons_append, ← g1], h1.trans g2, g3,
      Ops.cons (fun Ψ hΨ => ho Φ1 _ h4 h1 h3 Ψ (hΨ.mono g2)) g4⟩
  fun_induction drain e st ps with
  | case1 st => intro Φ h; exact stop _ _ _ h
  | case2 st h ps c x y z hc ih =>
    intro Φ hi
    refine step st h _ ps c _ Φ hi hc ⟨Core.word x y z, fun Φ1 _ h => h, fun Φ1 st1 hi1 _ h1 Ψ hΨ => ?_⟩ ih
    show Complete.fw I Ψ c = _
    rw [hi1.fw h1 hΨ, hk]
  | case4 st h ps a b c hc ih =>
    intro Φ hi
    simp only [Bool.and_eq_true] at hc
    obtain ⟨wa, ha⟩ := hi.lv a hc.2.1
    obtain ⟨wb, hb⟩ := hi.lv b hc.2.2
    refine step st h _ ps c _ Φ hi hc.1 ⟨wa + wb, fun Φ1 hl h => ⟨wa, wb, hl _ _ ha, hl _ _ hb, h⟩,
      fun Φ1 st1 hi1 hl h1 Ψ hΨ => ?_⟩ ih
    show Complete.fw I Ψ c = _
    rw [hi1.fw h1 hΨ, hi1.fw (hl _ _ ha) hΨ, hi1.fw (hl _ _ hb) hΨ]
  | case6 st h ps a b c hc ih =>
    intro Φ hi
    simp only [Bool.and_eq_true] at hc
    obtain ⟨wa, ha⟩ := hi.lv a hc.2.1
    obtain ⟨wb, hb⟩ := hi.lv b hc.2.2
    refine step st h _ ps c _ Φ hi hc.1 ⟨wa * wb, fun Φ1 hl h => ⟨wa, wb, hl _ _ ha, hl _ _ hb, h⟩,
      fun Φ1 st1 hi1 hl h1 Ψ hΨ => ?_⟩ ih
    show Complete.fw I Ψ c = _
    rw [hi1.fw h1 hΨ, hi1.fw (hl _ _ ha) hΨ, hi1.fw (hl _ _ hb) hΨ]
  | case8 st h q h1 q1 d ps1 hc ih =>
    intro Φ hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨rfl, rfl, hq, hq1⟩ := hc
    obtain ⟨Φ1, a1, a2, a3⟩ := hi.wr hE hq (ofK (addressOfIndex (I.fp + (q1 + 1))))
    have hq2 : fr e (st.wr q1) (q1 + 1) = true := by
      rw [fr_iff] at hq1 ⊢
      exact ⟨by simp [CSt.wr_W, hq1.1], hq1.2⟩
    obtain ⟨Φ2, b1, b2, b3⟩ := a2.wr hE hq2 I.fpw
    have b4 := b2.df (n := q1 + 1) (x := .fpw) b3
    obtain ⟨ops, Φ3, g1, g2, g3, g4⟩ := ih Φ2 b4
    have hcell := b2.dom _ _ b3
    refine ⟨.op h (.deref q1 0 0 .fp) :: .op h1 (.deref q1 0 (q1 + 1) .cell) :: ops, Φ3,
      by rw [List.cons_append, List.cons_append, ← g1], (a1.trans b1).trans g2, g3, Ops.cons (fun Ψ hΨ => ?_)
      (Ops.cons (fun Ψ hΨ => ?_) g4)⟩
    all_goals
      have hp := b2.fw (b1 _ _ a3) (hΨ.mono g2)
      have hrd : ∀ rd, FrameRd I Ψ rd → rd ((ofK (addressOfIndex (I.fp + (q1 + 1)))).limb 0 * addressOfIndex 0) =
          some I.fpw := fun rd hr => by
        rw [Complete.limb_ofK, idx_mul, Nat.add_zero, hr.2.2 _ hcell.2.1 hcell.2.2.1 hcell.2.2.2,
          hΨ.mono g2 _ _ b3]
    · refine ⟨by rw [hp]; exact isInK_ofK _, hp, fun rd hr _ => by rw [hp]; exact hrd rd hr⟩
    · refine ⟨by rw [hp]; exact isInK_ofK _, fun ht => absurd ht hcell.2.2.2, fun _ rd hr _ => ?_⟩
      rw [hp, b2.fw b3 (hΨ.mono g2)]; exact hrd rd hr
  | _ => intro Φ hi; exact stop _ _ _ hi

end

end
end LeanVM.Compiler.CheckC
