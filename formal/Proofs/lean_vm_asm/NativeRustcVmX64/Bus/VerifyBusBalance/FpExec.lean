module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kpow.Names
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance

/-! # The final bytecode value and the two generator-index evaluations -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Transcript
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance

@[expose] public section

/-- The body, with the bus address loaded from the frame's spill at `96`. -/
def fpBusS : SState :=
  init [7128, 153560] [(.rsp, .ptr 0 88)] (aliases := [(.load 0 96 8, 1, 0)])

end

set_option Elab.async false

sym_block fpStage39 := exec b39 fpBusS
sym_block fpStage40 := exec b40 (fS 88)
sym_block fpStage41 := exec b41 (fS 88)

public theorem fpExit39 : exec b39 fpBusS =
    some (after b39 fpBusS, .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage39.trans (by rw [after_eq fpStage39])

public theorem fpOk39 : Mid 80 (after b39 fpBusS) ∧ W01 80 136 145624 145648 (after b39 fpBusS) ∧
    Wrote 0 [(112, .lit 2), (120, .lit 0), (128, .lit 0)] (after b39 fpBusS) ∧
    Wrote 1 [(145624, .load 0 1952 8), (145632, .load 0 1960 8), (145640, .load 0 1968 8)]
      (after b39 fpBusS) ∧
    (after b39 fpBusS).reg .rdi = some (.ptr 0 2096) ∧
    (after b39 fpBusS).reg .rsi = some (.ptr 0 112) ∧
    (after b39 fpBusS).reg .rdx = some (.load 0 88 8) ∧
    (after b39 fpBusS).reg .rcx = some (.reg .r15) ∧
    (after b39 fpBusS).reg .r12 = some (.load 0 88 8) ∧
    (after b39 fpBusS).reg .r13 = some (.load 0 96 8) ∧
    Keeps [.rbx, .rbp, .r14, .r15] (after b39 fpBusS) := by
  decide +kernel

public theorem fpExit40 : exec b40 (fS 88) =
    some (after b40 (fS 88), .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage40.trans (by rw [after_eq fpStage40])

public theorem fpOk40 : Mid 80 (after b40 (fS 88)) ∧ W0 80 136 (after b40 (fS 88)) ∧
    Wrote 0 [(112, .lit 2), (120, .lit 0), (128, .lit 0)] (after b40 (fS 88)) ∧
    (after b40 (fS 88)).reg .rdi = some (.ptr 0 2120) ∧
    (after b40 (fS 88)).reg .rsi = some (.ptr 0 112) ∧
    (after b40 (fS 88)).reg .rdx = some (.reg .r12) ∧
    (after b40 (fS 88)).reg .rcx = some (.load 0 104 8) ∧
    Keeps cs (after b40 (fS 88)) := by
  decide +kernel

public theorem fpExit41 : exec b41 (fS 88) =
    some (after b41 (fS 88), .call NativeRustcVmX64.Vm.Kpow.entryLabel) :=
  fpStage41.trans (by rw [after_eq fpStage41])

public theorem fpOk41 : Mid 80 (after b41 (fS 88)) ∧ W0 80 88 (after b41 (fS 88)) ∧
    (after b41 (fS 88)).reg .rdi = some (.un .not .W64 (.bin .shl .W64
      (.lit 18446744073709551615) (.un .trunc .W32 (.reg .rbp)))) ∧
    Keeps cs (after b41 (fS 88)) := by
  decide +kernel

/-- The shift and complement before `kpow` compute the last bytecode row. -/
public theorem mask_toNat {x : BitVec 64} (hx : x.toNat < 64) :
    (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
      (UnOp.apply .trunc .W32 x))).toNat = 2 ^ x.toNat - 1 := by
  have hs : shiftCount .W64 (ext .W32 (low .W32 x)) = x.toNat := by
    simp only [shiftCount, low, ext, shiftMask, BitVec.toNat_setWidth]
    rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Width.bits]
    omega
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [hs, BitVec.toNat_not, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have h1 := Nat.one_le_two_pow (n := x.toNat)
  have h2 : 2 ^ x.toNat ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := h2
  generalize 2 ^ x.toNat = P at h1 hc ⊢
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at hc ⊢
  have hc1 : 1 ≤ c := by rcases c with _ | c <;> simp_all
  have e : 18446744073709551615 % 18446744073709551616 * P =
      18446744073709551616 * (P - 1) + (18446744073709551616 - P) := by
    rw [Nat.mod_eq_of_lt (by omega)]
    have : P ≤ 18446744073709551616 := by rw [hc]; exact Nat.le_mul_of_pos_right _ hc1
    rw [Nat.mul_sub, Nat.mul_one]
    have : 18446744073709551616 ≤ 18446744073709551616 * P := Nat.le_mul_of_pos_right _ h1
    omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

end NativeRustcVmX64.Bus.VerifyBusBalance

