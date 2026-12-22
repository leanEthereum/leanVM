module

public import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public import ProverAsm.Model.Ntt.Fused
public import ProverAsm.Heavy
public meta import ProverAsm.Model.Ntt.Fused
public meta import ProverAsm.Commit.X64.RunLayers.Driver.Cuts

/-!
# `run_layers`' driver: the radix it picks

At `.LBB633_5` the code computes `radix_layers(left)`, `left = log_d - layer`, without a division: `left % 3 = 1`
as `left · 3⁻¹ + ⌊(2^64 - 1) / 3⌋ < ⌈2^64 / 3⌉` modulo `2^64` (`radSym`). `radSym_eval`: below `64` layers left,
that is the model's `radixLayers`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Ntt

@[expose] public section

/-- `min(left, 3)`, as the code computes it. -/
def min3Sym (x : Sym) : Sym := .ite (.cmp .ult .W64 x (.lit 3)) x (.lit 3)

/-- `radix_layers(left)`, as the code computes it. -/
def radSym (x : Sym) : Sym :=
  .ite (.cmp .ult .W64 x (.lit 4)) (min3Sym x)
    (.ite (.cmp .ult .W64 (.bin .add .W64 (.lit 6148914691236517205) (.bin .mul .W64 x (.lit 12297829382473034411)))
      (.lit 6148914691236517205)) (.lit 2) (min3Sym x))

/-- `left = log_d - layer`, ghosts `9` and `20`. -/
def leftSym : Sym := .bin .sub .W64 (.var 9) (.var 20)

/-- The code's radix on a value. -/
def radOf (x : BitVec 64) : BitVec 64 :=
  if (BitVec.ult x 4) then (if BitVec.ult x 3 then x else 3)
  else if BitVec.ult (6148914691236517205 + x * 12297829382473034411) 6148914691236517205 then 2
  else if BitVec.ult x 3 then x else 3

theorem radSym_eval_of [Kraken.Labels] (env : Env) (x : Sym) : (radSym x).eval env = radOf (x.eval env) := by
  simp only [radSym, min3Sym, radOf, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq]
  rfl

/-- The code's radix, below `64` layers left, decided. -/
theorem radOf_small : ∀ d : Fin 64, radOf (BitVec.ofNat 64 d.val) = BitVec.ofNat 64 (radixLayers d.val) := by
  heavy_decide

/-- **The code's radix is the model's**, below `64` layers left. -/
theorem radSym_eval [Kraken.Labels] (env : Env) {x : Sym} {d : Nat} (hx : x.eval env = BitVec.ofNat 64 d)
    (hd : d < 64) : (radSym x).eval env = BitVec.ofNat 64 (radixLayers d) := by
  rw [radSym_eval_of, hx]
  exact radOf_small ⟨d, hd⟩

/-! ## The sweep's shifts -/

/-- The shift `log_d - layer`, as the code computes it (`shS`) from the difference. -/
def shOf (x : BitVec 64) : BitVec 64 := BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63)

/-- `num_blocks = 1 << (layer - outer_log)`, as the code computes it (`nbS`). -/
def nbOf (x y : BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 x) y)

theorem shOf_small : ∀ d : Fin 64, shOf (BitVec.ofNat 64 d.val) = BitVec.ofNat 64 d.val := by heavy_decide

theorem nbOf_small : ∀ L o : Fin 64, o.val ≤ L.val →
    nbOf (BitVec.ofNat 64 L.val) (BitVec.ofNat 64 o.val) = BitVec.ofNat 64 (2 ^ (L.val - o.val)) := by
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Driver
