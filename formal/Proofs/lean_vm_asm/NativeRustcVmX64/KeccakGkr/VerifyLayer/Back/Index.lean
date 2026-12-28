module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Exec
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Model
public import NativeRustcVmX64.Arrays.Common
import Mathlib.Tactic.FinCases
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Mem

/-! Check the compiler's bounded modulo-five arithmetic by executing b66 at each of its 25
lane indices. The loaded cubic limbs stay symbolic. -/
namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVmX64.Arrays NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.VerifyLayer

@[expose] public section

def shiftedLane (i n : Nat) : Nat := (i % 5 + n) % 5 + 5 * (i / 5)

def laneSlot (i : Nat) : Nat := 576 + 24 * i

def wLoad (o : Nat) : Sym := .load 0 o 8

def wAdd (a b : Sym) : Sym := .bin .add .W64 a b

def wXor (a b : Sym) : Sym := .bin .xor .W64 a b

def wRegs (S : SState) (rs : List (Reg64 × Sym)) : Prop := ∀ p ∈ rs, S.reg p.1 = some p.2

instance (S : SState) (rs : List (Reg64 × Sym)) : Decidable (wRegs S rs) := by
  unfold wRegs; infer_instance

def wWrite (S : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ j < 8, findWrite r (o + j) S.mem = some (v, j)

instance (S : SState) (r o : Nat) (v : Sym) : Decidable (wWrite S r o v) := by
  unfold wWrite; infer_instance

def wWrites (S : SState) (rs : List (Nat × Sym)) : Prop := ∀ p ∈ rs, wWrite S 0 p.1 p.2

instance (S : SState) (rs : List (Nat × Sym)) : Decidable (wWrites S rs) := by
  unfold wWrites; infer_instance

def wLocalWrites (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 112

instance (S : SState) : Decidable (wLocalWrites S) := by
  unfold wLocalWrites; infer_instance

def laneResult (i : Nat) : SState := NativeRustcVmX64.Arrays.after b66 (laneS i)

def LaneCert (i : Nat) : Prop :=
  let S := laneResult i
  exec b66 (laneS i) = some (S, .call NativeRustcVmX64.Vm.EWMul.entryLabel) ∧
  MidOk frameBytes 0 slots S = true ∧ wLocalWrites S ∧
  wRegs S [(.rdi, .reg .r14), (.rsi, .ptr 0 552), (.rdx, .ptr 0 (laneSlot (shiftedLane i 3))),
    (.rbx, .ptr 0 552), (.r14, .reg .r14), (.r13, .reg .r13),
    (.r15, wLoad (laneSlot i)), (.rbp, wLoad (laneSlot (shiftedLane i 4))),
    (.r12, wLoad (laneSlot (shiftedLane i 4) + 8))] ∧
  wWrites S [(40, wLoad (laneSlot i + 16)), (48, .lit i), (56, .lit (1600 - 64 * i)),
    (96, wLoad (laneSlot i + 8)), (104, wLoad (laneSlot (shiftedLane i 4) + 16))] ∧
  missB 64 8 S = true

instance (i : Nat) : Decidable (LaneCert i) := by
  unfold LaneCert; dsimp only; infer_instance

end

public section

theorem lane_cert (i : Fin 25) : LaneCert i := by
  fin_cases i <;> decide +kernel

theorem shiftedLane_lt {i : Nat} (hi : i < 25) (n : Nat) : shiftedLane i n < 25 := by
  unfold shiftedLane
  omega

theorem shiftedLane_eq (i n : Nat) : keccakAlong (64 * i) n / 64 = shiftedLane i n := by
  simp only [keccakAlong, shiftedLane]
  omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
