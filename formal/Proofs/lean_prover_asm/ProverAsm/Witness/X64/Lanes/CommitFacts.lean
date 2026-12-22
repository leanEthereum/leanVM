module

public import ProverAsm.Witness.X64.Lanes.Loop
public import ProverAsm.Runtime.Bytes

/-!
# The commit's walks, their leaves and their arithmetic

The leaves of the commit's walks (`ProverAsm.Witness.X64.Lanes.CommitWalks`), as symbolic values
(`dS` the destination, `hS` its distance `h` to the next 64-byte boundary, `bS` the loop's bound,
...) checked against the walks by the kernel, and the arithmetic of their values: with `D` the
destination (no wrap over its 512 bytes), `h = hOf D`, the aligned destination `D + h`, the loop's
bound `bOf h = (512 - h) / 64 · 64` and the tail `(512 - h) mod 64`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- `-64`, the mask of a 64-byte alignment. -/
def M64 : Nat := 18446744073709551552

def gS' : Sym := .bin .shl .W64 (.load 2 0 8) (.lit 12)
def rowS : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .mul .W64 (.load 1 8 8) (.load 0 80 8)) (.lit 8))
def baseS : Sym := .bin .add .W64 gS' rowS
def wS9 : Sym := .bin .shl .W64 (.var 18) (.lit 9)
/-- The destination. -/
def dS : Sym := .bin .add .W64 baseS wS9
/-- Its distance to the next 64-byte boundary. -/
def hS : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) (.bin .add .W64 wS9 baseS)) (.lit M64)) dS
def tS : Sym := .bin .sub .W64 (.lit 512) hS
/-- The loop's bound. -/
def bS : Sym := .bin .and .W32 tS (.lit M64)

/-- The aligned destination, as `wC2` computes it. -/
def aS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 24 8) (.var 51))
    (.bin .add .W64 (.var 62) (.bin .add .W64 (.load 0 88 8) (.load 0 32 8)))) (.lit M64)
/-- The source of the aligned chunks. -/
def svS : Sym :=
  .bin .add .W64 (.load 0 680 8) (.bin .sub .W64 (.bin .sub .W64
    (.bin .add .W64 aS (.bin .mul .W64 (.var 51) (.load 0 16 8))) (.load 0 88 8)) (.var 62))

def orS : Sym := .bin .or .W64 (.var 61) (.var 60)

/-- The distance of `d` to the next multiple of 64. -/
def hOf (d : Nat) : Nat := (64 - d % 64) % 64

/-- The loop's bound for a distance `h`. -/
def bOf (h : Nat) : Nat := (512 - h) / 64 * 64

end

public theorem wC1_regs : wC1.S0.reg .rdi = some dS ∧ wC1.S0.reg .rsi = some (.ptr 0 104) ∧
    wC1.S0.reg .rdx = some hS ∧ wC1.S0.reg .rbx = some hS ∧ wC1.S0.reg .r12 = some bS ∧
    wC1.S0.reg .r13 = some gS' ∧ wC1.S0.reg .r15 = some (.load 1 8 8) ∧
    wC1.S0.reg .rsp = some (.ptr 0 0) ∧ wC1.S0.reg .rbp = some (.reg .rbp) ∧
    wC1.S0.reg .r14 = some (.reg .r14) := by decide +kernel

public theorem wC1_mem : wC1.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 648, 8, dS⟩, ⟨0, 616, 8, tS⟩,
    ⟨0, 680, 8, .var 30⟩, ⟨0, 88, 8, .load 1 0 8⟩] := by decide +kernel

public theorem wC2_regs : wC2.S0.reg .rax = some aS ∧ wC2.S0.reg .r15 = some svS ∧
    wC2.S0.reg .rcx = some (.lit 0) ∧ wC2.S0.reg .r12 = some (.var 61) ∧
    wC2.S0.reg .rbx = some (.var 60) ∧ wC2.S0.reg .r13 = some (.load 0 680 8) ∧
    wC2.S0.reg .rsp = some (.ptr 0 8) ∧ wC2.S0.reg .rbp = some (.reg .rbp) ∧
    wC2.S0.reg .r14 = some (.reg .r14) ∧ wC2.S0.mem = [] := by decide +kernel

public theorem wC3_regs : wC3.S0.reg .rdi = some (.bin .add .W64 orS (.load 0 648 8)) ∧
    wC3.S0.reg .rsi = some (.bin .add .W64 (.lit 96) (.bin .add .W64 (.ptr 0 8) orS)) ∧
    wC3.S0.reg .rdx = some (.bin .and .W32 (.load 0 616 8) (.lit 63)) ∧
    wC3.S0.reg .rsp = some (.ptr 0 0) ∧ wC3.S0.reg .r13 = some (.reg .r13) ∧
    wC3.S0.reg .rbp = some (.reg .rbp) ∧ wC3.S0.reg .r14 = some (.reg .r14) ∧
    wC3.S0.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel

public section

/-! ## Arithmetic -/

theorem and_m64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 M64).toNat = x.toNat / 64 * 64 := by
  have hc0 : ∀ i : Fin 64, (BitVec.ofNat 64 M64).getLsbD i = decide (6 ≤ i.val) := by decide
  have h : x &&& BitVec.ofNat 64 M64 = (x >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hc0 ⟨i, hi⟩]
    by_cases h6 : i < 6
    · simp [h6, show ¬ 6 ≤ i by omega]
    · simp [h6, hi, show 6 ≤ i by omega, show 6 + (i - 6) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem and_m32 (x : BitVec 32) : (x &&& 4294967232#32).toNat = x.toNat / 64 * 64 := by
  have hc0 : ∀ i : Fin 32, (4294967232#32).getLsbD i = decide (6 ≤ i.val) := by decide
  have h : x &&& 4294967232#32 = (x >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hc0 ⟨i, hi⟩]
    by_cases h6 : i < 6
    · simp [h6, show ¬ 6 ≤ i by omega]
    · simp [h6, hi, show 6 ≤ i by omega, show 6 + (i - 6) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem hOf_lt (d : Nat) : hOf d < 64 := by unfold hOf; omega

theorem hOf_mod (d : Nat) : (d + hOf d) % 64 = 0 := by unfold hOf; omega

theorem hOf_eq (d : Nat) : (d + 63) / 64 * 64 = d + hOf d := by unfold hOf; omega

theorem bOf_le (h : Nat) : bOf h ≤ 512 - h := by unfold bOf; omega

theorem bOf_ge {h : Nat} (hh : h < 64) : 448 ≤ bOf h := by unfold bOf; omega

theorem bOf_mod (h : Nat) : bOf h % 64 = 0 := by unfold bOf; omega

theorem bOf_tail {h : Nat} (hh : h < 64) : (512 - h) % 64 = 512 - h - bOf h := by unfold bOf; omega

theorem or_eq_add {B h : Nat} (hB : B % 64 = 0) (hh : h < 64) : B ||| h = B + h := by
  have := (Nat.shiftLeft_add_eq_or_of_lt (show h < 2 ^ 6 by omega) (B / 64)).symm
  rw [Nat.shiftLeft_eq, show B / 64 * 2 ^ 6 = B by omega] at this
  exact this

section
variable [Kraken.Labels] {env : Env}

theorem eval_shl12 (x : Sym) : (Sym.bin .shl .W64 x (.lit 12)).eval env = x.eval env <<< 12 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

theorem eval_shl9 (x : Sym) : (Sym.bin .shl .W64 x (.lit 9)).eval env = x.eval env <<< 9 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

/-- **The distance**: `hS` is `hOf D`, `D` the destination, when its 512 bytes do not wrap. -/
theorem eval_hS {D : BitVec 64} (hd : dS.eval env = D) (hnw : D.toNat + 512 ≤ 2 ^ 64) :
    hS.eval env = BitVec.ofNat 64 (hOf D.toNat) := by
  have hd' : (Sym.bin .add .W64 wS9 baseS).eval env = D := by
    rw [← hd]; simp only [dS, Sym.eval, BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _
  simp only [hS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hd' ⊢
  rw [hd', hd]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 63 + D).toNat = D.toNat + 63 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 := and_m64 (BitVec.ofNat 64 63 + D)
  rw [h1, hOf_eq] at h2
  rw [BitVec.toNat_sub, h2, BitVec.toNat_ofNat]
  have := hOf_lt D.toNat
  have := D.isLt
  simp only [Width.bits] at *
  omega

/-- **The tail's word**: `tS` is `512 - h`. -/
theorem eval_tS {D : BitVec 64} (hd : dS.eval env = D) (hnw : D.toNat + 512 ≤ 2 ^ 64) :
    tS.eval env = BitVec.ofNat 64 (512 - hOf D.toNat) := by
  simp only [tS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (hS.eval env) = _ from eval_hS hd hnw]
  apply BitVec.eq_of_toNat_eq
  have := hOf_lt D.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- **The loop's bound**: `bS` is `bOf h`. -/
theorem eval_bS {D : BitVec 64} (hd : dS.eval env = D) (hnw : D.toNat + 512 ≤ 2 ^ 64) :
    bS.eval env = BitVec.ofNat 64 (bOf (hOf D.toNat)) := by
  simp only [bS, Sym.eval, BinOp.apply]
  rw [show (tS.eval env) = _ from eval_tS hd hnw]
  have := hOf_lt D.toNat
  apply BitVec.eq_of_toNat_eq
  rw [Sym.ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hm : Sym.low .W32 (BitVec.ofNat 64 M64) = 4294967232#32 := by decide
  rw [hm, and_m32, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  unfold bOf
  omega

end

end

end ProverAsm.Witness.X64.Lanes
