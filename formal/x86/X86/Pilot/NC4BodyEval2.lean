module

public import X86.Pilot.NC4BodyModel6

/-!
# `skip::sums`' fold body (`New_call_4`), stage 5: the values of the turn's templates

A row word read back from its `vinserti128`/`vperm2i128` pair is the word (`lnS_eval`); `AtS::eval`'s words
(`evS_eval`) are the row's sums (`evW`).
-/

namespace X86.Pilot.NC4BodyEval2

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem xs_congr {n : Nat} {f g : Nat → BitVec 64} (h : ∀ u < n, f u = g u) : xs n f = xs n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show xs n f ^^^ f n = xs n g ^^^ g n
    rw [ih fun u hu => h u (by omega), h n (by omega)]

theorem pe_lt : ∀ u < 8, pe u ≤ 14 := by decide

section
variable [Labels]

omit [Labels] in
theorem ext128 {n : Nat} (x : BitVec n) (o s : Nat) (hs : s + 64 ≤ 128) :
    (x.extractLsb' o 128).extractLsb' s 64 = x.extractLsb' (o + s) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show s + i < 128 by omega, Nat.add_assoc]

theorem vl_ins (E : Env) (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) :
    (vl 0 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 0).eval E = a0.eval E ∧
    (vl 0 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 1).eval E = a1.eval E ∧
    (vl 0 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 2).eval E = b0.eval E ∧
    (vl 0 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 3).eval E = b1.eval E := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [vl, ↓reduceIte, Sym.eval, VSym.eval, VBin.apply, VUn.apply] <;>
    lane_simp <;>
    simp only [ext128 _ _ _ (by decide : 0 + 64 ≤ 128), ext128 _ _ _ (by decide : 64 + 64 ≤ 128)] <;> lane_simp

theorem vl_perm (E : Env) (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) :
    (vl 1 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 0).eval E = a2.eval E ∧
    (vl 1 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 1).eval E = a3.eval E ∧
    (vl 1 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 2).eval E = b2.eval E ∧
    (vl 1 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) 3).eval E = b3.eval E := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [vl, Nat.one_ne_zero, ↓reduceIte, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.permute128] <;>
    lane_simp <;>
    simp only [ext128 _ _ _ (by decide : 0 + 64 ≤ 128), ext128 _ _ _ (by decide : 64 + 64 ≤ 128)] <;> lane_simp

theorem rowL_congr (E : Env) (t : Nat) {a b : Nat} (h : a = b) : (rowL t a).eval E = (rowL t b).eval E := by
  rw [h]

/-- **A row word read back** from its pair is the word. -/
theorem lnS_eval (E : Env) (t : Nat) (w : Nat) : (lnS t w).eval E = (rowL t w).eval E := by
  obtain ⟨G, k, rfl, hk⟩ : ∃ G k, w = 8 * G + k ∧ k < 8 :=
    ⟨w / 8, w % 8, by omega, Nat.mod_lt _ (by decide)⟩
  unfold lnS rowV
  rw [show (8 * G + k) / 8 = G by omega, show (8 * G + k) % 8 = k by omega,
    show (8 * G + k) % 2 = k % 2 by omega]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact (vl_ins E _ _ _ _ _ _ _ _).1.trans (rowL_congr E t (by omega))
  · exact (vl_ins E _ _ _ _ _ _ _ _).2.1.trans (rowL_congr E t (by omega))
  · exact (vl_perm E _ _ _ _ _ _ _ _).1.trans (rowL_congr E t (by omega))
  · exact (vl_perm E _ _ _ _ _ _ _ _).2.1.trans (rowL_congr E t (by omega))
  · exact (vl_ins E _ _ _ _ _ _ _ _).2.2.1.trans (rowL_congr E t (by omega))
  · exact (vl_ins E _ _ _ _ _ _ _ _).2.2.2.trans (rowL_congr E t (by omega))
  · exact (vl_perm E _ _ _ _ _ _ _ _).2.2.1.trans (rowL_congr E t (by omega))
  · exact (vl_perm E _ _ _ _ _ _ _ _).2.2.2.trans (rowL_congr E t (by omega))

theorem chS_eval (E : Env) (t b n : Nat) : (chS t b n).eval E = xs n fun u => (rowL t (b + pe u)).eval E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show BinOp.apply .xor .W64 ((chS t b n).eval E) ((lnS t (b + pe n)).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ih, lnS_eval]
    rfl

/-- **`AtS::eval`'s words**, the row's sums, from the row's words. -/
theorem evS_eval (E : Env) (t : Nat) (ra : Nat → Nat → BitVec 64)
    (hrow : ∀ w < 32, E.load 0 (58592 + 256 * t + 8 * w) 8 = ra t w) {q : Nat} (hq : q < 3) :
    (evS t q).eval E = evW ra t q := by
  have hs : ∀ b h e, b = 16 * h + e → b + 15 ≤ 32 →
      (xs 8 fun u => (rowL t (b + pe u)).eval E) = rsum ra t h e := fun b h e hb hb2 => by
    unfold rsum
    exact xs_congr fun u hu => (hrow _ (by have := pe_lt u hu; omega)).trans
      (by rw [show b + pe u = 16 * h + pe u + e by omega])
  unfold evS evW
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  · simp only [↓reduceIte]
    rw [chS_eval, hs 0 0 0 rfl (by omega)]
  · simp only [Nat.one_ne_zero, ↓reduceIte]
    show BinOp.apply .xor .W64 ((chS t 16 8).eval E) ((chS t 1 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [chS_eval, chS_eval, hs 16 1 0 rfl (by omega), hs 1 0 1 rfl (by omega)]
  · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    rw [chS_eval, hs 17 1 1 rfl (by omega)]

end

end

end X86.Pilot.NC4BodyEval2
