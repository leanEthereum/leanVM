module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD4
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.CutsC
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1848 to the return: the cuts and the stack's sizes

From 1848 the code writes the 208 bytes of the result, frees the heights' buffer (`c1848` to `e1890`) and returns.
`muE` is the stack's log-size and `laE` the number of its lanes, as the code computes them; `muE_val` and `laE_val` are
their values in the model.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout (divCeil)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option Elab.async false

@[expose] public section

/-- The stack's log-size is at least 17. -/
def big94 : SBool := .not (.cmp .ult .W64 (.var 94) (.lit 17))

/-- The stack's log-size, at least 16. -/
def muE : Sym := .ite big94 (.var 94) (.lit 16)

/-- The shift count, 58 more. -/
def shE : Sym := .un .trunc .W32
  (.ite big94 (.bin .add .W64 (.var 94) (.lit 58)) (.bin .add .W64 (.lit 16) (.lit 58)))

/-- The number of lanes. -/
def laE : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.var 95) shE) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.bin .bzhi .W64 (.var 95) (.bin .and .W32 shE (.lit 63))) (.lit 1)) (.lit 1) (.lit 0))

/-- The new ghosts: the two sizes, and the six row counts. -/
def σE : List (Nat × Sym) := [(110, muE), (111, laE), (112, .load 2 0 8), (113, .load 2 8 8), (114, .load 2 16 8),
  (115, .load 2 24 8), (116, .load 2 32 8), (117, .load 2 40 8)]

/-- The result's 26 words. -/
def wsR : List Write := [⟨1, 0, 8, .var 43⟩, ⟨1, 8, 8, .var 44⟩, ⟨1, 16, 8, .var 45⟩, ⟨1, 24, 8, .var 46⟩,
  ⟨1, 32, 8, .var 47⟩, ⟨1, 40, 8, .var 48⟩, ⟨1, 48, 8, .var 49⟩, ⟨1, 56, 8, .var 50⟩, ⟨1, 64, 8, .var 51⟩,
  ⟨1, 72, 8, .lit 210⟩, ⟨1, 80, 8, .var 97⟩, ⟨1, 88, 8, .lit 210⟩, ⟨1, 96, 8, .var 110⟩, ⟨1, 104, 8, .var 111⟩,
  ⟨1, 112, 8, .var 70⟩, ⟨1, 120, 8, .var 71⟩, ⟨1, 128, 8, .var 72⟩, ⟨1, 136, 8, .var 73⟩, ⟨1, 144, 8, .var 74⟩,
  ⟨1, 152, 8, .var 75⟩, ⟨1, 160, 8, .var 112⟩, ⟨1, 168, 8, .var 113⟩, ⟨1, 176, 8, .var 114⟩,
  ⟨1, 184, 8, .var 115⟩, ⟨1, 192, 8, .var 116⟩, ⟨1, 200, 8, .var 117⟩]

/-- After the free: the result is written. -/
def e1890 : Cut2 := mkT [] bdA 1890 0 [] [] [] wsR

/-- The leaf's writes. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, 912), (1, 0, 208)]

def r1848 := run code J [] c1848.i c1848.S
def r1890 := run code J [] e1890.i e1890.S

theorem sh1848 : shape r1848 [([], .call "free" 1890)] = true := by decide +kernel
theorem ck1848 : kCk [] σE [] [] c1848 e1890 (leafS r1848 0) limE [] = true := by decide +kernel
theorem rg1848 : (leafS r1848 0).reg .rdi = some (.var 42) := by decide +kernel
theorem sh1890 : shape r1890 [([], .ret (.var 16))] = true := by decide +kernel
theorem ck1890 : retCk 912 (nbT []) [1] e1890 (leafS r1890 0) [] = true := by decide +kernel
theorem wd1890 : wsR.all (wordOk [] [] e1890.toCut e1890.toCut (leafS r1890 0)) = true := by decide +kernel
theorem rs1890 : rsOk 912 (nbT []) c1848 = true ∧ rsOk 912 (nbT []) e1890 = true := by decide +kernel

end

public section

/-- The two shift counts are the log-size less 6. -/
theorem cnt_val : ∀ m < 44, 16 ≤ m → shiftCount .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (m + 58))) = m - 6 ∧
    (low .W8 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (m + 58))) (BitVec.ofNat 64 63))).toNat =
      m - 6 := by decide +kernel

theorem bzhi_val (x y : BitVec 64) :
    (BinOp.apply .bzhi .W64 x y).toNat = x.toNat % 2 ^ (low .W8 y).toNat % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.toNat_setWidth ..).trans (congrArg (· % 2 ^ 64) (BitVec.toNat_setWidth ..))

theorem shr_val (x y : BitVec 64) : (BinOp.apply .shr .W64 x y).toNat = x.toNat / 2 ^ shiftCount .W64 y := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.toNat_ushiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)

variable [Kraken.Labels] {env : Env}

theorem big94_eval : big94.eval env = decide (17 ≤ (env.vars 94).toNat) := by
  show (!CmpOp.apply .ult .W64 (env.vars 94) (BitVec.ofNat 64 17)) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  by_cases h : (env.vars 94).toNat < 17
  · simp [h]
  · simp [h, Nat.not_lt.mp h]

/-- **The stack's log-size.** -/
theorem muE_val : (muE.eval env).toNat = max 16 (env.vars 94).toNat := by
  show (if big94.eval env then env.vars 94 else BitVec.ofNat 64 16).toNat = _
  rw [big94_eval]
  by_cases h : 17 ≤ (env.vars 94).toNat
  · rw [ite_eq_left (decide_eq_true h)]
    omega
  · rw [ite_eq_right (by simpa using h)]
    show 16 = _
    omega

theorem shE_val (h : (env.vars 94).toNat ≤ 43) :
    shE.eval env = UnOp.apply .trunc .W32 (BitVec.ofNat 64 (max 16 (env.vars 94).toNat + 58)) := by
  show UnOp.apply .trunc .W32 (if big94.eval env then BinOp.apply .add .W64 (env.vars 94) (BitVec.ofNat 64 58) else
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 58)) = _
  rw [big94_eval]
  congr 1
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  by_cases h' : 17 ≤ (env.vars 94).toNat
  · rw [ite_eq_left (decide_eq_true h'), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by simpa using h'), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega

/-- **The lanes.** -/
theorem laE_val (h : (env.vars 94).toNat ≤ 43) (hs : (env.vars 95).toNat ≤ 108 * 2 ^ 36) :
    (laE.eval env).toNat = divCeil (env.vars 95).toNat (2 ^ (max 16 (env.vars 94).toNat - 6)) := by
  obtain ⟨c1, c2⟩ := cnt_val (max 16 (env.vars 94).toNat) (by omega) (by omega)
  show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (env.vars 95) (shE.eval env))
    (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BinOp.apply .bzhi .W64 (env.vars 95)
      (BinOp.apply .and .W32 (shE.eval env) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else
        BitVec.ofNat 64 0)).toNat = _
  rw [shE_val h]
  have hq := shr_val (env.vars 95) (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (max 16 (env.vars 94).toNat + 58)))
  have hr := bzhi_val (env.vars 95) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32
    (BitVec.ofNat 64 (max 16 (env.vars 94).toNat + 58))) (BitVec.ofNat 64 63))
  rw [c1] at hq
  rw [c2] at hr
  generalize BinOp.apply .shr .W64 (env.vars 95) _ = a at hq ⊢
  generalize BinOp.apply .bzhi .W64 (env.vars 95) _ = b at hr ⊢
  generalize 2 ^ (max 16 (env.vars 94).toNat - 6) = D at hq hr ⊢
  have h1 : (env.vars 95).toNat / D ≤ (env.vars 95).toNat := Nat.div_le_self ..
  have h2 : (env.vars 95).toNat % D ≤ (env.vars 95).toNat := Nat.mod_le ..
  rw [Nat.mod_eq_of_lt (by omega)] at hr
  simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
    Width.bits]
  unfold divCeil
  rw [← hq, ← hr]
  rw [← hq] at h1
  by_cases h0 : b.toNat = 0
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

end

#guard_axioms muE_val
#guard_axioms laE_val

end ProverAsm.Bus.X64.LayoutOf.Tail.End
