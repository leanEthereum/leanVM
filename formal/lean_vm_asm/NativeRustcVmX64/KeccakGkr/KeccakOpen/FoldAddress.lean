module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Entry2

/-!
# `keccak_open`: the fold's addresses, variables and known registers

The rows' addresses the blocks compute (`eval_P3`, `eval_srcA`, `eval_srcB0`, `eval_srcB1`), a
looped round's next row (`next_kR`) and its test (`row_test`), the known registers and saved words
between rounds (`kS_of`, `K2_of`, `W4_of`).
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript (off)

public section

theorem shl11 (x : BitVec 64) : x <<< 11 = BitVec.ofNat 64 (2048 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [Labels] {m0 d : MachineData} {sl : Array EW} {t i : Nat}

theorem eval_P3 : P3.eval (envK m0 (varsOf m0 sl t i)) = off (rwA m0) (1024 * i) := by
  simp only [P3, Sym.eval, BinOp.apply, low_W64, ext_W64]
  change (rwA m0 + 0#64) + varsOf m0 sl t i 3 = _
  simp [varsOf, off]

theorem eval_sh2 (hi : i < 64) :
    sh2.eval (envK m0 (varsOf m0 sl t i)) = BitVec.ofNat 64 (1024 * (2 * i)) := by
  simp only [sh2, Sym.eval, BinOp.apply, low_W64, ext_W64]
  change varsOf m0 sl t i 2 <<< 11 = _
  simp only [varsOf, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false,
    ite_true]
  rw [shl11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    show 2048 * i = 1024 * (2 * i) by omega]

theorem eval_srcA (hi : i < 64) :
    srcA0.eval (envK m0 (varsOf m0 sl t i)) = off (rwA m0) (1024 * (2 * i)) := by
  change BinOp.apply .add .W64 (sh2.eval (envK m0 (varsOf m0 sl t i))) (rwA m0 + 0#64) = _
  rw [eval_sh2 hi]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
  rw [BitVec.add_comm]

theorem eval_srcB0 (hi : i < 64) :
    srcB0.eval (envK m0 (varsOf m0 sl t i)) = off (rwA m0) (1024 * (2 * i + 1)) := by
  change BinOp.apply .add .W64 1024#64 (srcA0.eval (envK m0 (varsOf m0 sl t i))) = _
  rw [eval_srcA hi]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]
  change (rwA m0 + BitVec.ofNat 64 (1024 * (2 * i))) + BitVec.ofNat 64 1024 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

theorem eval_srcB1 (hi : i < 64) :
    srcB1.eval (envK m0 (varsOf m0 sl t i)) = off (rwA m0) (1024 * (2 * i + 1)) := by
  change BinOp.apply .add .W64 (rwA m0 + 0#64)
    (BinOp.apply .add .W64 (sh2.eval (envK m0 (varsOf m0 sl t i))) 1024#64) = _
  rw [eval_sh2 hi]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
  change rwA m0 + (BitVec.ofNat 64 (1024 * (2 * i)) + BitVec.ofNat 64 1024) = _
  rw [← BitVec.ofNat_add]
  congr 2

theorem eval_nextI : (Sym.bin .add .W64 (.var 2) (.lit 1)).eval (envK m0 (varsOf m0 sl t i)) =
    BitVec.ofNat 64 (i + 1) := by
  change BinOp.apply .add .W64 (varsOf m0 sl t i 2) 1#64 = _
  simp only [varsOf, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false,
    ite_true]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem eval_nextP : (Sym.bin .add .W64 (.lit 1024) P3).eval (envK m0 (varsOf m0 sl t i)) =
    P3.eval (envK m0 (varsOf m0 sl t (i + 1))) := by
  change BinOp.apply .add .W64 1024#64 (P3.eval (envK m0 (varsOf m0 sl t i))) = _
  rw [eval_P3, eval_P3]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]
  change (rwA m0 + BitVec.ofNat 64 (1024 * i)) + BitVec.ofNat 64 1024 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- The rows' address does not depend on the variables. -/
theorem P_eval (v v' : Nat → BitVec 64) : P.eval (envK m0 v) = P.eval (envK m0 v') := rfl

omit [Labels] in
theorem varsOf_four {t' i' : Nat} : varsOf m0 sl t i 4 = varsOf m0 sl t' i' 4 := by
  simp [varsOf]

theorem next_kR (hk : KAt m0 (varsOf m0 sl t i) kN d) :
    KAt m0 (varsOf m0 sl t (i + 1)) kR d := by
  obtain ⟨h12, h15, hbp, h14, _⟩ := hk
  refine ⟨?_, h15.trans eval_nextP, hbp.trans (P_eval _ _),
    h14.trans (varsOf_four (sl := sl) (t := t) (i := i) (t' := t) (i' := i + 1)), trivial⟩
  refine h12.trans (eval_nextI.trans ?_)
  show _ = varsOf m0 sl t (i + 1) 2
  simp [varsOf]

/-- A looped round's start is its head at row `0`. -/
theorem kZ_kR (hk : KAt m0 (varsOf m0 sl t 0) kZ d) : KAt m0 (varsOf m0 sl t 0) kR d := by
  obtain ⟨h12, h15, hbp, h14, _⟩ := hk
  refine ⟨h12.trans (by show 0#64 = varsOf m0 sl t 0 2; simp [varsOf]), h15.trans ?_, hbp, h14,
    trivial⟩
  change (rwA m0 + BitVec.ofInt 64 0) = (rwA m0 + BitVec.ofInt 64 0) + varsOf m0 sl t 0 3
  simp [varsOf]

theorem row_test {ret : BitVec 64} {n : Nat} (hi : i < n) (hn : n ≤ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 2) (.lit 1)) (.lit n))).eval
      (E m0 d (varsOf m0 sl t i) ret) = decide (i + 1 < n) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [show (Sym.bin .add .W64 (.var 2) (.lit 1)).eval (E m0 d (varsOf m0 sl t i) ret) =
    BitVec.ofNat 64 (i + 1) from eval_nextI]
  change (!(BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 n)) = _
  by_cases he : i + 1 = n
  · simp [he]
  · have hne : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 n := by
      intro hx
      have hx' := congrArg BitVec.toNat hx
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at hx'
      exact he hx'
    simp [hne, show i + 1 < n by omega]

/-- The rows and the `Scaled` known under other variables. -/
theorem kS_of {vars vars' : Nat → BitVec 64} {ks : List (Reg64 × Sym)} (hk : KAt m0 vars ks d)
    (h1 : (.rbp, P) ∈ ks) (h2 : (.r14, SC) ∈ ks) (hv : vars 4 = vars' 4) : KAt m0 vars' kS d :=
  ⟨(hk.get h1).trans (P_eval _ _), (hk.get h2).trans hv, trivial⟩

/-- Rounds 2 to 5's known registers under other variables. -/
theorem K2_of {vars vars' : Nat → BitVec 64} (hk : KAt m0 vars K2 d) (hv : vars 4 = vars' 4) :
    KAt m0 vars' K2 d :=
  ⟨hk.1.trans (P_eval _ _), hk.2.1.trans hv, hk.2.2.1.trans rfl, trivial⟩

/-- Rounds 2 to 5's saved words under other variables. -/
theorem W4_of {vars vars' : Nat → BitVec 64} (hw : Words m0 vars W4 d) : Words m0 vars' W4 d := hw

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
