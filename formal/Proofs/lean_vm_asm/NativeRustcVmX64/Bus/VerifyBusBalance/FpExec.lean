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

/-- The body, with the bus address loaded from the frame's spill. -/
def fpBusS : SState :=
  init [7096, 153560] [(.rsp, .ptr 0 88)] (aliases := [(.load 0 104 8, 1, 0)])

end

set_option Elab.async false

sym_block fpStage42 := exec b42 fpBusS
sym_block fpStage43 := exec b43 (fS 88)
sym_block fpStage44 := exec b44 (fS 88)

public theorem fpExit42 : exec b42 fpBusS =
    some (after b42 fpBusS, .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage42.trans (by rw [after_eq fpStage42])

public theorem fpOk42 : Mid 80 (after b42 fpBusS) ∧ W01 80 432 145624 145648 (after b42 fpBusS) ∧
    Wrote 0 [(408, .lit 2), (416, .lit 0), (424, .lit 0)] (after b42 fpBusS) ∧
    Wrote 1 [(145624, .load 0 136 8), (145632, .load 0 144 8), (145640, .load 0 152 8)]
      (after b42 fpBusS) ∧
    (after b42 fpBusS).reg .rdi = some (.ptr 0 2016) ∧
    (after b42 fpBusS).reg .rsi = some (.ptr 0 408) ∧
    (after b42 fpBusS).reg .rdx = some (.reg .r12) ∧
    (after b42 fpBusS).reg .rcx = some (.reg .r15) ∧
    (after b42 fpBusS).reg .r13 = some (.load 0 104 8) ∧
    Keeps [.rbx, .rbp, .r12, .r14, .r15] (after b42 fpBusS) := by
  decide +kernel

public theorem fpExit43 : exec b43 (fS 88) =
    some (after b43 (fS 88), .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage43.trans (by rw [after_eq fpStage43])

public theorem fpOk43 : Mid 80 (after b43 (fS 88)) ∧ W0 80 432 (after b43 (fS 88)) ∧
    Wrote 0 [(408, .lit 2), (416, .lit 0), (424, .lit 0)] (after b43 (fS 88)) ∧
    (after b43 (fS 88)).reg .rdi = some (.ptr 0 2040) ∧
    (after b43 (fS 88)).reg .rsi = some (.ptr 0 408) ∧
    (after b43 (fS 88)).reg .rdx = some (.reg .r12) ∧
    (after b43 (fS 88)).reg .rcx = some (.reg .rbx) ∧
    Keeps cs (after b43 (fS 88)) := by
  decide +kernel

public theorem fpExit44 : exec b44 (fS 88) =
    some (after b44 (fS 88), .call NativeRustcVmX64.Vm.Kpow.entryLabel) :=
  fpStage44.trans (by rw [after_eq fpStage44])

public theorem fpOk44 : Mid 80 (after b44 (fS 88)) ∧ W0 80 88 (after b44 (fS 88)) ∧
    (after b44 (fS 88)).reg .rdi = some (.un .not .W64 (.bin .shl .W64
      (.lit 18446744073709551615) (.un .trunc .W32 (.reg .rbp)))) ∧
    Keeps cs (after b44 (fS 88)) := by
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

