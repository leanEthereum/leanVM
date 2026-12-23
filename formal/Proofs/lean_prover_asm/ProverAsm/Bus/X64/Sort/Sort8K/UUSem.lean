module

public import ProverAsm.Bus.X64.Sort.Sort8K.UUCuts
public import ProverAsm.Bus.X64.Sort.Sort8K.Eval

/-!
# What `sort8_stable<(usize, usize)>`'s edges compute

`is_less` is `ltUU`: not `y ≤ x` lexicographically (`LexLe`). The code's byte of a comparison (`lessF`), its
complement (`nb`) and its tests (`tst`, `tstz`) as `bitv`; from them the ghosts (`sigA`, `sigB`, `sigM1`, `sigM`)
and the values each edge writes (`runW`, `m1fW`, `m1bW`, `upW`, `downW`), which `Sort8K.UU` finds in its walks. The
last walk's panic leaves test `left != left_rev + 1` (`condL`) or `right != right_rev + 1` (`condR`), which the
ends' meeting falsifies.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K.UU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Sort (LexLe lexLe_total lexLe_trans)
open ProverAsm.Bus.X64.Sort.InsUU (lessF_eval)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64)

@[expose] public section

/-- `(usize, usize)`'s `is_less`: not `y ≤ x`, lexicographically. -/
def ltUU (x y : Nat × Nat) : Bool := !decide (LexLe y x)

theorem ltOf : LtOf ltUU LexLe where
  lt_iff x y := by simp [ltUU]
  total := lexLe_total
  trans := lexLe_trans

/-! ## The writes -/

/-- `c5 = is_less(unknown_right, unknown_left)`. -/
def c5 : Sym := lt (wx 0 25) (wx 8 25) (wx 0 24) (wx 8 24)

/-- `sort4_stable`'s four writes to the scratch from byte `o`. -/
def runW (o : Nat) : List (Nat × Sym) :=
  [(o, wx 0 22), (o + 8, wx 8 22), (o + 16, .ite (tst c5) (wx 0 25) (wx 0 24)),
    (o + 24, .ite (tst c5) (wx 8 25) (wx 8 24)), (o + 32, .ite (tst c5) (wx 0 24) (wx 0 25)),
    (o + 40, .ite (tst c5) (wx 8 24) (wx 8 25)), (o + 48, wx 0 23), (o + 56, wx 8 23)]

/-- The merge's first step from the front, to `dst[0]`. -/
def m1fW : List (Nat × Sym) :=
  [(0, .ite (tstz m0f) (.load 3 0 8) (wx 0 22)), (8, .ite (tstz m0f) (.load 3 8 8) (wx 8 22))]

/-- From the back, to `dst[7]`. -/
def m1bW : List (Nat × Sym) :=
  [(112, .ite (tst m0b) (.load 3 48 8) (wx 0 23)), (120, .ite (tst m0b) (.load 3 56 8) (wx 8 23))]

/-- A step from the front, to `dst` at `o`. -/
def upW (o : Nat) : List (Nat × Sym) :=
  [(o, .ite (tst mf) (.load 4 0 8) (.load 3 0 8)), (o + 8, .ite (tst mf) (.load 4 8 8) (.load 3 8 8))]

/-- A step from the back, to `dst` at `o`. -/
def downW (o : Nat) : List (Nat × Sym) :=
  [(o, .ite (tst mb) (.load 5 0 8) (.load 6 0 8)), (o + 8, .ite (tst mb) (.load 5 8 8) (.load 6 8 8))]

/-! ## The last walk's checks -/

/-- `left != left_rev + 1`, after the last steps. -/
def condL : SBool :=
  .not (.cmp .eq .W64 (.bin .add .W64 (.ptr 3 0) (sh4 (zb (nb mf))))
    (.bin .add .W64 (.lit 16) (.bin .sub .W64 (.ptr 5 0) (sh4 (zb mb)))))

/-- `right_rev + 1`, after the last steps. -/
def rrS : Sym :=
  .bin .add .W64 (.lit (2 ^ 64 - 16)) (.bin .add .W64 (sh4 (zb mb)) (.bin .add .W64 (.ptr 6 0) (.lit 16)))

/-- `right != right_rev + 1`'s byte. -/
def neR : Sym :=
  .bin .merge .W8 rrS (.ite (.not (.cmp .eq .W64 (.bin .add .W64 (.ptr 4 0) (sh4 (zb mf))) rrS)) (.lit 1) (.lit 0))

/-- `right != right_rev + 1`. -/
def condR : SBool := .not (.cmp .eq .W8 (.bin .and .W8 neR neR) (.lit 0))

section
variable [Kraken.Labels] {E : Env}

/-! ## Comparisons -/

/-- **A comparison of two elements**, the code's byte. -/
theorem lt_el {a0 a1 b0 b1 : Sym} {r o r' o' : Nat} (ha0 : a0.eval E = E.load r o 8)
    (ha1 : a1.eval E = E.load r (o + 8) 8) (hb0 : b0.eval E = E.load r' o' 8) (hb1 : b1.eval E = E.load r' (o' + 8) 8) :
    (lt a0 a1 b0 b1).eval E = bitv (ltUU (elAt E r o) (elAt E r' o')) := by
  rw [lt, lessF_eval (elAt_lt E r o) (elAt_lt E r' o') (ha0.trans (load_fst ..)) (ha1.trans (load_snd ..))
    (hb0.trans (load_fst ..)) (hb1.trans (load_snd ..))]
  unfold ltUU bitv
  by_cases h : LexLe (elAt E r' o') (elAt E r o) <;> simp [h]

variable {c : Sym} {p : Bool}

theorem zb_eval (h : c.eval E = bitv p) : (zb c).eval E = bitv p := by
  simp only [zb, Sym.eval, h]; cases p <;> decide

theorem sh4_zb (h : c.eval E = bitv p) : (sh4 (zb c)).eval E = BitVec.ofNat 64 (16 * p.toNat) := by
  simp only [sh4, zb, Sym.eval, h]; cases p <;> decide

theorem sh4_nb (h : c.eval E = bitv p) : (sh4 (zb (nb c))).eval E = BitVec.ofNat 64 (16 * (!p).toNat) := by
  simp only [sh4, zb, nb, Sym.eval, h]; cases p <;> decide

theorem sh4_xor3 (h : c.eval E = bitv p) :
    (sh4 (.bin .xor .W32 (zb c) (.lit 3))).eval E = BitVec.ofNat 64 (16 * (3 - p.toNat)) := by
  simp only [sh4, zb, Sym.eval, h]; cases p <;> decide

theorem tst_eval (h : c.eval E = bitv p) : (tst c).eval E = p := by
  simp only [tst, SBool.eval, Sym.eval, h]; cases p <;> decide

theorem tstz_eval (h : c.eval E = bitv p) : (tstz c).eval E = !p := by
  simp only [tstz, SBool.eval, Sym.eval, h]; cases p <;> decide

theorem c1_eval {g i0 : Nat} (hg : g = 16 * i0) : (c1 g).eval E = bitv (c1E ltUU E i0) := by
  subst hg; refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem c2_eval {g i0 : Nat} (hg : g = 16 * i0) : (c2 g).eval E = bitv (c2E ltUU E i0) := by
  subst hg; refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem c3_eval {g i0 : Nat} (hg : g = 16 * i0) : (c3 g).eval E = bitv (c3E ltUU E i0) := by
  subst hg; refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem c4_eval {g i0 : Nat} (hg : g = 16 * i0) : (c4 g).eval E = bitv (c4E ltUU E i0) := by
  subst hg; refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem c5_eval : c5.eval E = bitv (c5E ltUU E) := by
  refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem m0f_eval : m0f.eval E = bitv (Sort8K.m0f ltUU E) := by
  refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem m0b_eval : m0b.eval E = bitv (Sort8K.m0b ltUU E) := by
  refine lt_el ?_ ?_ ?_ ?_ <;> sort8_word [w1, wx]

theorem mf_eval : mf.eval E = bitv (mF ltUU E) := lt_el rfl rfl rfl rfl

theorem mb_eval : mb.eval E = bitv (mB ltUU E) := lt_el rfl rfl rfl rfl

/-! ## The ghosts -/

theorem sigA {g i0 : Nat} (hg : g = 16 * i0) : SigA ltUU (σA g) E i0 :=
  ⟨sh4_zb (c1_eval hg), sh4_nb (zb_eval (c1_eval hg)), sh4_zb (c2_eval hg), sh4_xor3 (c2_eval hg)⟩

theorem sigB {g i0 : Nat} (hg : g = 16 * i0) (hA : (offV (pA g)).eval E = oA E i0)
    (hB : (offV (pB g)).eval E = oB E i0) (hC : (offV (pC g)).eval E = oC E i0)
    (hD : (offV (pD g)).eval E = oD E i0) : SigB ltUU (σB g) E i0 :=
  sigB_of (tst_eval (c3_eval hg)) (tst_eval (c4_eval hg)) (tstz_eval (c4_eval hg)) hA hB hC hD

theorem sigB0 : SigB ltUU (σB 0) E 0 := by
  refine sigB rfl ?_ ?_ ?_ ?_ <;> sort8_offs [offV, pA, pB, pC, pD, at1, at1g]

theorem sigB4 : SigB ltUU (σB 64) E 4 := by
  refine sigB rfl ?_ ?_ ?_ ?_ <;> sort8_offs [offV, pA, pB, pC, pD, at1, at1g]

theorem sigM1 : SigM1 ltUU σM1 E := by
  sort8_ghosts [σM1, sh4_zb m0f_eval, sh4_nb m0f_eval, sh4_zb m0b_eval]
    on Sort8K.m0f ltUU E, Sort8K.m0b ltUU E

theorem sigM : SigM ltUU σM E := by
  sort8_ghosts [σM, sh4_zb mf_eval, sh4_nb mf_eval, sh4_zb mb_eval, nL, nR, nLR, nRR] on mF ltUU E, mB ltUU E

/-! ## The writes' values -/

omit [Kraken.Labels] in
/-- **`sort4_stable`'s writes to the scratch.** -/
theorem run_of {S : SState} {o : Nat} (h : wrOk 3 S (runW o) = true) : CopyRun ltUU S o := by
  refine ⟨copyW_of (v0 := wx 0 22) (v1 := wx 8 22) ?_ ?_ ?_ ?_,
    copyW_of (v0 := .ite (tst c5) (wx 0 25) (wx 0 24)) (v1 := .ite (tst c5) (wx 8 25) (wx 8 24)) ?_ ?_ ?_ ?_,
    copyW_of (v0 := .ite (tst c5) (wx 0 24) (wx 0 25)) (v1 := .ite (tst c5) (wx 8 24) (wx 8 25)) ?_ ?_ ?_ ?_,
    copyW_of (v0 := wx 0 23) (v1 := wx 8 23) ?_ ?_ ?_ ?_⟩
  all_goals first | sort8_wr h [runW] | sort8_val [wx, tst_eval c5_eval]

omit [Kraken.Labels] in
/-- **The merge's first steps' writes.** -/
theorem m1_of {S : SState} (h : wrOk 2 S (m1fW ++ m1bW) = true) : CopyM1 ltUU S := by
  refine ⟨copyW_of (v0 := .ite (tstz m0f) (.load 3 0 8) (wx 0 22)) (v1 := .ite (tstz m0f) (.load 3 8 8) (wx 8 22))
      ?_ ?_ ?_ ?_,
    copyW_of (v0 := .ite (tst m0b) (.load 3 48 8) (wx 0 23)) (v1 := .ite (tst m0b) (.load 3 56 8) (wx 8 23))
      ?_ ?_ ?_ ?_⟩
  all_goals first | sort8_wr h [m1fW, m1bW] | sort8_val [wx, tstz_eval m0f_eval, tst_eval m0b_eval]

omit [Kraken.Labels] in
/-- **A merge step's writes.** -/
theorem step_of {S : SState} {o o' : Nat} (h : wrOk 1 S (upW o ++ downW o') = true) :
    UpW ltUU S o ∧ DownW ltUU S o' := by
  refine ⟨copyW_of (v0 := .ite (tst mf) (.load 4 0 8) (.load 3 0 8))
      (v1 := .ite (tst mf) (.load 4 8 8) (.load 3 8 8)) ?_ ?_ ?_ ?_,
    copyW_of (v0 := .ite (tst mb) (.load 5 0 8) (.load 6 0 8))
      (v1 := .ite (tst mb) (.load 5 8 8) (.load 6 8 8)) ?_ ?_ ?_ ?_⟩
  all_goals first | sort8_wr h [upW, downW] | sort8_val [tst_eval mf_eval, tst_eval mb_eval]

/-! ## The merge's aliases -/

theorem alM1 (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64) :
    AlIn (cm shape 1) ((cm shape 1).toCut.env (gOf σM1 ((b2 shape).toCut.env g d ret)) d' ret') := by
  rw [AlIn, show (cm shape 1).aliases = aliasesM 1 from rfl, aliasesM]
  sort8_aliases [σM1]

theorem alM {j : Nat} (hj : j ≠ 0) (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64) :
    AlIn (cm shape (j + 1)) ((cm shape (j + 1)).toCut.env (gOf σM ((cm shape j).toCut.env g d ret)) d' ret') := by
  rw [AlIn, show (cm shape (j + 1)).aliases = aliasesM (j + 1) from rfl, aliasesM]
  · sort8_aliases [σM]
  · omega

/-! ## The ends' meeting -/

theorem condL_met (hc : condL.eval E = true) : ¬MetE ltUU E := by
  rintro ⟨h1, -⟩
  simp only [condL, SBool.eval, Sym.eval, add64, sub64, eq64, sh4_nb mf_eval, sh4_zb mb_eval, BitVec.ofInt_ofNat,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  simp only [nL, nLR] at h1
  revert hc h1
  sort8_bits mF ltUU E, mB ltUU E

theorem condR_met (hc : condR.eval E = true) : ¬MetE ltUU E := by
  rintro ⟨-, h2⟩
  simp only [condR, neR, tst_merge, SBool.eval, Sym.eval, rrS, add64, eq64, sh4_zb mf_eval,
    sh4_zb mb_eval, BitVec.ofInt_ofNat, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  simp only [nR, nRR] at h2
  revert hc h2
  sort8_bits mF ltUU E, mB ltUU E

end

end

end ProverAsm.Bus.X64.Sort.Sort8K.UU
