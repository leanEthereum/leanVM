module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public import NativeRustcVmX64.Bus.VerifyBusBalance.SideExec
public import Bridge.NativeRustcVmX64.Code.Vm.InputLimbs.Names
public import Bridge.NativeRustcVmX64.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kpow.Names
import NativeRustcVm.Bus.Rep
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.SideExec
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance

/-! # The bytecode value, the public input's limbs and the three index evaluations -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Transcript
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVm.Bus (busBytecodeValueOff busScratchOff)

@[expose] public section

/-- The body, with the point's address loaded from the frame's spill. -/
def fpPointS : SState :=
  init [7080] [(.rsp, .ptr 0 88)] (aliases := [(.load 0 96 8, 0, 2368)])

/-- The seed `g` of an index evaluation, at frame offset `416`. -/
abbrev seedWords : List (Nat × Sym) := [(416, .lit 2), (424, .lit 0), (432, .lit 0)]

/-- `setne` of the point's length: `1` unless the point is empty. -/
abbrev lenOne : Sym := .bin .merge .W8 (.lit 0)
  (.ite (.not (.cmp .eq .W64 (.load 0 88 8) (.lit 0))) (.lit 1) (.lit 0))

end

set_option Elab.async false

sym_block fpStage42 := exec b42 sideBusS
sym_block fpStage43 := exec b43 fpPointS
sym_block fpStage44 := exec b44 (fS 88)
sym_block fpStage45 := exec b45 (fS 88)
sym_block fpStage46 := exec b46 (fS 88)
sym_block fpStage47 := exec b47 (fS 88)
sym_block fpStage48 := exec b48 (fS 88)
sym_block fpStage49 := exec b49 (fS 88)

public theorem fpExit42 : exec b42 sideBusS =
    some (after b42 sideBusS, .cond (wordZ 88) label_22) :=
  fpStage42.trans (by rw [after_eq fpStage42]; rfl)

public theorem fpOk42 : Mid 88 (after b42 sideBusS) ∧
    W01 0 0 lit% busBytecodeValueOff lit% busScratchOff (after b42 sideBusS) ∧
    Wrote 1 [(lit% busBytecodeValueOff, .load 0 128 8), (lit% (busBytecodeValueOff + 8), .load 0 136 8),
      (lit% (busBytecodeValueOff + 16), .load 0 144 8)]
      (after b42 sideBusS) ∧
    Keeps [.rbx, .rbp, .r12, .r13, .r14, .r15] (after b42 sideBusS) := by
  decide +kernel

public theorem fpExit43 : exec b43 fpPointS = some (after b43 fpPointS, .jump label_23) :=
  fpStage43.trans (by rw [after_eq fpStage43])

public theorem fpOk43 : Mid 88 (after b43 fpPointS) ∧ W0 416 440 (after b43 fpPointS) ∧
    Wrote 0 [(416, .load 0 2368 8), (424, .load 0 2376 8), (432, .load 0 2384 8)] (after b43 fpPointS) ∧
    Keeps [.rbp, .r12, .r13, .r14, .r15] (after b43 fpPointS) := by
  decide +kernel

public theorem fpExit44 : exec b44 (fS 88) = some (after b44 (fS 88), .fall) :=
  fpStage44.trans (by rw [after_eq fpStage44])

public theorem fpOk44 : Mid 88 (after b44 (fS 88)) ∧ W0 416 440 (after b44 (fS 88)) ∧
    Wrote 0 [(416, .lit 0), (424, .lit 0), (432, .lit 0)] (after b44 (fS 88)) ∧
    Keeps cs (after b44 (fS 88)) := by
  decide +kernel

public theorem fpExit45 : exec b45 (fS 88) =
    some (after b45 (fS 88), .call NativeRustcVmX64.Vm.InputLimbs.entryLabel) :=
  fpStage45.trans (by rw [after_eq fpStage45])

public theorem fpOk45 : Mid 80 (after b45 (fS 88)) ∧ W0 80 88 (after b45 (fS 88)) ∧
    (after b45 (fS 88)).reg .rdi = some (.ptr 0 2120) ∧
    (after b45 (fS 88)).reg .rsi = some (.load 0 232 8) ∧
    (after b45 (fS 88)).reg .rdx = some (.ptr 0 416) ∧
    (after b45 (fS 88)).reg .rbx = some lenOne ∧
    Keeps [.rbp, .r12, .r13, .r14, .r15] (after b45 (fS 88)) := by
  decide +kernel

public theorem fpExit46 : exec b46 (fS 88) =
    some (after b46 (fS 88), .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage46.trans (by rw [after_eq fpStage46])

public theorem fpOk46 : Mid 80 (after b46 (fS 88)) ∧ W0 80 440 (after b46 (fS 88)) ∧
    Wrote 0 seedWords (after b46 (fS 88)) ∧
    (after b46 (fS 88)).reg .rdi = some (.ptr 0 2024) ∧
    (after b46 (fS 88)).reg .rsi = some (.ptr 0 416) ∧
    (after b46 (fS 88)).reg .rdx = some (.load 0 96 8) ∧
    (after b46 (fS 88)).reg .rcx = some (.reg .rbx) ∧
    (after b46 (fS 88)).reg .r12 = some (.load 0 96 8) ∧
    Keeps [.rbx, .rbp, .r13, .r14, .r15] (after b46 (fS 88)) := by
  decide +kernel

public theorem fpExit47 : exec b47 (fS 88) =
    some (after b47 (fS 88), .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage47.trans (by rw [after_eq fpStage47])

public theorem fpOk47 : Mid 80 (after b47 (fS 88)) ∧ W0 80 440 (after b47 (fS 88)) ∧
    Wrote 0 seedWords (after b47 (fS 88)) ∧
    (after b47 (fS 88)).reg .rdi = some (.ptr 0 2048) ∧
    (after b47 (fS 88)).reg .rsi = some (.ptr 0 416) ∧
    (after b47 (fS 88)).reg .rdx = some (.reg .r12) ∧
    (after b47 (fS 88)).reg .rcx = some (.reg .r15) ∧
    Keeps cs (after b47 (fS 88)) := by
  decide +kernel

public theorem fpExit48 : exec b48 (fS 88) =
    some (after b48 (fS 88), .call NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) :=
  fpStage48.trans (by rw [after_eq fpStage48])

public theorem fpOk48 : Mid 80 (after b48 (fS 88)) ∧ W0 80 440 (after b48 (fS 88)) ∧
    Wrote 0 seedWords (after b48 (fS 88)) ∧
    (after b48 (fS 88)).reg .rdi = some (.ptr 0 2072) ∧
    (after b48 (fS 88)).reg .rsi = some (.ptr 0 416) ∧
    (after b48 (fS 88)).reg .rdx = some (.reg .r12) ∧
    (after b48 (fS 88)).reg .rcx = some (.reg .r13) ∧
    Keeps cs (after b48 (fS 88)) := by
  decide +kernel

public theorem fpExit49 : exec b49 (fS 88) =
    some (after b49 (fS 88), .call NativeRustcVmX64.Vm.Kpow.entryLabel) :=
  fpStage49.trans (by rw [after_eq fpStage49])

public theorem fpOk49 : Mid 80 (after b49 (fS 88)) ∧ W0 80 88 (after b49 (fS 88)) ∧
    (after b49 (fS 88)).reg .rdi = some (.un .not .W64 (.bin .shl .W64
      (.lit 18446744073709551615) (.un .trunc .W32 (.reg .rbp)))) ∧
    Keeps cs (after b49 (fS 88)) := by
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
