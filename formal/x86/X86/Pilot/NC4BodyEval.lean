module

public import X86.Pilot.NC4BodyModel5
public import X86.Sym.LaneSimp

/-!
# `skip::sums`' fold body (`New_call_4`): a mixed point's row, its value

The 64-bit lanes of the turn's vectors (`ln`): of a 256-bit XOR, low half, carry-less product (immediates 0 and 17)
and 64-bit unpack, of `lanes4`; a run's product's lane (`prod_lane`), the accumulator's (`chain_lane`), the row's
(`rowEval`): the old word XOR the five products, `contribRow`.
-/

namespace X86.Pilot.NC4BodyEval

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4
open X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks4

@[expose] public section

/-! ## `MIXED_POINTS`' facts -/

def doneB (t s : Nat) : Bool := hpl s == 0 || (List.range t).any fun t' => mpP t' == s

def tOk (t : Nat) : Bool :=
  hpl (mpP t) == mpL t && decide (0 < mpL t) && decide (mpP t < 162) && decide (2 * mpL t ≤ mpP t) &&
    doneB t (mpP t - 2 * mpL t) && doneB t (mpP t - mpL t)

theorem tOk_all : ∀ t < 130, tOk t = true := by decide +kernel

theorem done_of {t s : Nat} (h : doneB t s = true) : Done t s := by
  unfold doneB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (beq_iff_eq.mp h)
  · obtain ⟨t', ht', he⟩ := List.any_eq_true.mp h
    exact .inr ⟨t', List.mem_range.mp ht', beq_iff_eq.mp he⟩

theorem tFacts {t : Nat} (ht : t < 130) : hpl (mpP t) = mpL t ∧ 0 < mpL t ∧ mpP t < 162 ∧ 2 * mpL t ≤ mpP t ∧
    Done t (mpP t - 2 * mpL t) ∧ Done t (mpP t - mpL t) := by
  have h := tOk_all t ht
  unfold tOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, done_of h5, done_of h6⟩

theorem sv_mix {m : MachineData} {j pos s i : Nat} (h : hpl s ≠ 0) :
    sv m j pos s i = sv m j pos (s - 2 * hpl s) i ^^^ sv m j pos (s - hpl s) i := by
  rw [sv]
  simp only [h, ↓reduceDIte]

theorem sv_bin {m : MachineData} {j pos s i : Nat} (h : hpl s = 0) : sv m j pos s i = emb m j pos (binIdx s) i := by
  rw [sv]
  simp only [h, ↓reduceDIte]

section
variable [Labels] (E : Env)

/-- Lane `e` of a vector. -/
def ln (v : VSym) (e : Nat) : BitVec 64 := (v.eval E).extractLsb' (64 * e) 64

theorem ln_xor (x y : VSym) {e : Nat} (he : e < 4) : ln E (.bin .xor .W256 x y) e = ln E x e ^^^ ln E y e := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_low (x : VSym) {e : Nat} (he : e < 4) : ln E (.un .low .W256 x) e = ln E x e := by
  unfold ln
  simp only [VSym.eval, VUn.apply]
  generalize x.eval E = X
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_clmul0 (x y : VSym) {e : Nat} (he : e < 4) : ln E (.bin (.clmul 0) .W256 x y) e =
    (BitVec.clmul (ln E x (2 * (e / 2))) (ln E y (2 * (e / 2)))).extractLsb' (64 * (e % 2)) 64 := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_clmul17 (x y : VSym) {e : Nat} (he : e < 4) : ln E (.bin (.clmul 17) .W256 x y) e =
    (BitVec.clmul (ln E x (2 * (e / 2) + 1)) (ln E y (2 * (e / 2) + 1))).extractLsb' (64 * (e % 2)) 64 := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_unpack (x y : VSym) {e : Nat} (he : e < 4) :
    ln E (.bin (.unpack 64 false) .W256 x y) e = if e % 2 = 0 then ln E x e else ln E y (e - 1) := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_l (a b c d : Sym) : ln E (.lanes4 a b c d) 0 = a.eval E ∧ ln E (.lanes4 a b c d) 1 = b.eval E ∧
    ln E (.lanes4 a b c d) 2 = c.eval E ∧ ln E (.lanes4 a b c d) 3 = d.eval E := by
  unfold ln
  simp only [VSym.eval]
  generalize a.eval E = A
  generalize b.eval E = B
  generalize c.eval E = C
  generalize d.eval E = D
  refine ⟨?_, ?_, ?_, ?_⟩ <;> lane_simp

theorem ln_aV (t q k : Nat) {e : Nat} (he : e < 4) : ln E (aV t q k) e = (xS t q (4 * k + e)).eval E := by
  unfold aV
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact (ln_l E _ _ _ _).1
  · exact (ln_l E _ _ _ _).2.1
  · exact (ln_l E _ _ _ _).2.2.1
  · exact (ln_l E _ _ _ _).2.2.2

theorem ln_wV (x h k : Nat) {e : Nat} (he : e < 4) : ln E (wV x h k) e = (ldW x h k e).eval E := by
  unfold wV
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact (ln_l E _ _ _ _).1
  · exact (ln_l E _ _ _ _).2.1
  · exact (ln_l E _ _ _ _).2.2.1
  · exact (ln_l E _ _ _ _).2.2.2

theorem ln_oldV (t G : Nat) {e : Nat} (he : e < 4) : ln E (oldV t G) e = (ldR t G e).eval E := by
  unfold oldV
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact (ln_l E _ _ _ _).1
  · exact (ln_l E _ _ _ _).2.1
  · exact (ln_l E _ _ _ _).2.2.1
  · exact (ln_l E _ _ _ _).2.2.2

theorem ln_zero {e : Nat} (he : e < 4) : ln E zeroV e = 0 := by
  unfold zeroV
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact (ln_l E _ _ _ _).1
  · exact (ln_l E _ _ _ _).2.1
  · exact (ln_l E _ _ _ _).2.2.1
  · exact (ln_l E _ _ _ _).2.2.2

/-- **A run's product's lane**: lane `i = 4 (g / 2) + 2 (e / 2) + g % 2` of the two copies' slots, times the weight. -/
theorem prod_lane (t g h x : Nat) {e : Nat} (he : e < 4) :
    ln E (prodV t g h x) e = (BitVec.clmul (lo64 ((xS t ((x + 1) % 5) (4 * (g / 2) + (2 * (e / 2) + g % 2))).eval E)
      ((xS t ((x + 2) % 5) (4 * (g / 2) + (2 * (e / 2) + g % 2))).eval E))
      ((ldW x h (g / 2) (2 * (e / 2) + g % 2)).eval E)).extractLsb' (64 * (e % 2)) 64 := by
  unfold prodV lo64
  rcases Nat.mod_two_eq_zero_or_one g with hg2 | hg2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg2), ln_clmul0 E _ _ he, ln_clmul0 E _ _ (by omega),
      ln_aV E _ _ _ (by omega),
      ln_aV E _ _ _ (by omega), ln_wV E _ _ _ (by omega), hg2]
    simp only [Nat.add_zero, show 2 * (e / 2) / 2 = e / 2 by omega, show 2 * (e / 2) % 2 = 0 by omega,
      Nat.mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ln_clmul17 E _ _ he, ln_unpack E _ _ (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ln_clmul17 E _ _ (by omega), ln_aV E _ _ _ (by omega), ln_aV E _ _ _ (by omega), ln_wV E _ _ _ (by omega), hg2]
    simp only [show (2 * (e / 2) + 1 - 1) / 2 = e / 2 by omega, show (2 * (e / 2) + 1 - 1) % 2 = 0 by omega,
      Nat.mul_zero]

theorem chain_lane (t g h : Nat) {e : Nat} (he : e < 4) :
    ln E (chainV t g h) e = ln E (prodV t g h 4) e ^^^ (ln E (prodV t g h 3) e ^^^ (ln E (prodV t g h 2) e ^^^
      (ln E (prodV t g h 1) e ^^^ (ln E (prodV t g h 0) e ^^^ 0)))) := by
  rw [show chainV t g h = .bin .xor .W256 (prodV t g h 4) (.bin .xor .W256 (prodV t g h 3) (.bin .xor .W256
    (prodV t g h 2) (.bin .xor .W256 (prodV t g h 1) (.bin .xor .W256 (prodV t g h 0) zeroV)))) from rfl]
  rw [ln_xor E _ _ he, ln_xor E _ _ he, ln_xor E _ _ he, ln_xor E _ _ he, ln_xor E _ _ he, ln_zero E he]

end

theorem xs5 (f : Nat → BitVec 64) : xs 5 f = (((((0 : BitVec 64) ^^^ f 0) ^^^ f 1) ^^^ f 2) ^^^ f 3) ^^^ f 4 := rfl

section
variable [XHostV]

/-- **A turn's row**, over the loads it reads. -/
theorem rowEval : RowEval := by
  intro m j r z t ra E ht hl w hw
  obtain ⟨hsl, hwt, hold⟩ := hl
  obtain ⟨tp1, tp2, -, tp4, -, -⟩ := tFacts ht
  have hx : ∀ q < 5, ∀ i < 8, (xS t q i).eval E = sv m j (jsN r z q) (mpP t) i := fun q hq i hi => by
    show BinOp.apply .xor .W64 (E.load 0 _ 8) (E.load 0 _ 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [(hsl q hq i hi).1, (hsl q hq i hi).2, sv_mix (m := m) (j := j) (pos := jsN r z q) (s := mpP t) (i := i)
      (by rw [tp1]; omega), tp1]
  have he : w % 4 < 4 := Nat.mod_lt _ (by decide)
  have hi : 4 * (w / 4 % 4 / 2) + (2 * (w % 4 / 2) + w / 4 % 4 % 2) = laneOf w := by unfold laneOf; omega
  have hli : laneOf w < 8 := by unfold laneOf; omega
  have hk : ∀ x < 5, (ldW x (w / 16) (w / 4 % 4 / 2) (2 * (w % 4 / 2) + w / 4 % 4 % 2)).eval E =
      wdW m (jsN r z x + 1600 * (w / 16) + laneOf w) := fun x hx => by
    rw [← hi]; exact hwt x hx (w / 16) (by omega) _ (by omega) _ (by omega)
  have hr : (ldR t (w / 4) (w % 4)).eval E = ra t w := by
    rw [show (ldR t (w / 4) (w % 4)).eval E = E.load 0 (58592 + 256 * t + 8 * w) 8 by
      unfold ldR; rw [show 58592 + 256 * t + 32 * (w / 4) + 8 * (w % 4) = 58592 + 256 * t + 8 * w by omega]; rfl]
    exact hold w hw
  show ln E (.un .low .W256 (.bin .xor .W256 (chainV t (w / 4 % 4) (w / 16)) (oldV t (w / 4)))) (w % 4) = _
  rw [ln_low E _ he, ln_xor E _ _ he, chain_lane E _ _ _ he, ln_oldV E _ _ he, hr,
    prod_lane E t _ _ 0 he, prod_lane E t _ _ 1 he, prod_lane E t _ _ 2 he, prod_lane E t _ _ 3 he,
    prod_lane E t _ _ 4 he, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide),
    hi, hx _ (by decide) _ hli, hx _ (by decide) _ hli, hx _ (by decide) _ hli, hx _ (by decide) _ hli,
    hx _ (by decide) _ hli, show w % 4 % 2 = w % 2 by omega]
  unfold contribRow
  rw [xs5]
  simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add]
  ac_rfl

end

end

end X86.Pilot.NC4BodyEval
