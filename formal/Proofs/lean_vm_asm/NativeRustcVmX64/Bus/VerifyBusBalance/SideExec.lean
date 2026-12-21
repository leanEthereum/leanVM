module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints.Names
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW63Extend.Names
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.Exec

/-! Exact blocks for the three accumulation calls and the final bus output writes. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus

@[expose] public section

/-- The first side initializes the form counts through R13. -/
def sideInitS : SState := init [7176, 153560] [(.rsp, .ptr 0 88), (.r13, .ptr 1 0)]

/-- The final output blocks load the bus pointer out of the saved slot. -/
def sideBusS : SState := init [7176, 153560] [(.rsp, .ptr 0 88)] (aliases := [(.load 0 96 8, 1, 0)])

/-- Byte ranges of the persistent side inputs in the local frame. -/
abbrev sideIv : List (Nat × Nat) := [(88, 104), (184, 192), (224, 272), (2000, 2168), (2240, 7120)]

/-- Every write in region zero misses every supplied frame interval. -/
abbrev MissIv (ivs : List (Nat × Nat)) (s : SState) : Prop :=
  (s.mem.all fun w ↦ w.r != 0 ||
    ivs.all (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) = true

abbrev fargWords : List (Nat × Sym) := [(56, .ptr 0 112), (64, .ptr 0 136), (72, .ptr 0 160)]

abbrev pushConstWords : List (Nat × Sym) :=
  [(112, .lit 1), (120, .lit 0), (128, .lit 0), (136, .lit 1), (144, .lit 0),
    (152, .lit 0), (160, .lit 1), (168, .lit 0), (176, .lit 0)]

abbrev pullConstWords : List (Nat × Sym) :=
  [(112, .load 0 104 8), (120, .lit 0), (128, .lit 0),
    (136, .load 0 224 8), (144, .load 0 232 8), (152, .load 0 240 8),
    (160, .load 0 248 8), (168, .load 0 256 8), (176, .load 0 264 8)]

/-- The compiler saves a returned cubic total before it reuses the option's storage. -/
abbrev totalCopy (dst src : Nat) : List (Nat × Sym) :=
  [(dst, .load 0 src 8), (dst + 8, .load 0 (src + 8) 8), (dst + 16, .load 0 (src + 16) 8)]

abbrev accWords (sideL tree : Nat) (pt : Sym) : List (Nat × Sym) :=
  [(8, .reg .r14), (16, .ptr 0 sideL), (24, .reg .rbp), (32, .lit 3),
    (40, .reg .rbx), (48, .lit 16), (56, .ptr 0 2144), (64, pt), (72, .load 0 184 8),
    (80, .ptr 0 tree)]

abbrev countWords : List (Nat × Sym) :=
  [(8, .reg .r14), (16, .ptr 0 6152), (24, .lit 8), (32, .lit 0),
    (40, .label (NativeRustcVmX64.itemLabel .one)), (48, .lit 1),
    (56, .label (NativeRustcVmX64.itemLabel .zero)), (64, .load 0 88 8), (72, .load 0 184 8), (80, .ptr 0 2288)]

abbrev totalsWords : List (Nat × Sym) :=
  totalCopy 143936 1880 ++ totalCopy 143960 1904 ++ totalCopy 143984 1928
end

set_option Elab.async false

sym_block run_b42 := exec b42 sideInitS
sym_block run_b43 := exec b43 (fS 56)
sym_block run_b44 := exec b44 (fS 8)
sym_block run_b45 := exec b45 (fS 88)
sym_block run_b46 := exec b46 (fS 56)
sym_block run_b47 := exec b47 (fS 8)
sym_block run_b48 := exec b48 (fS 88)
sym_block run_b49 := exec b49 (fS 8)
sym_block run_b50 := exec b50 sideBusS
sym_block run_b51 := exec b51 (fS 88)
sym_block run_b52 := exec b52 sideBusS

public section

theorem exit_b42 : exec b42 sideInitS = some (after b42 sideInitS, .call NativeRustcVmX64.Vm.Fingerprints.entryLabel) :=
  run_b42.trans (by rw [after_eq run_b42])

theorem ok_b42 : Mid 48 (after b42 sideInitS) ∧ W01 48 184 0 142416 (after b42 sideInitS) ∧
    MissIv sideIv (after b42 sideInitS) ∧
    Wrote 0 (fargWords ++ pushConstWords ++ [(104, .reg .rax)]) (after b42 sideInitS) ∧
    Wrote 1 ((List.range 18).map fun i ↦ (7912 * i, .lit 0)) (after b42 sideInitS) := by
  decide +kernel

theorem exit_b43 : exec b43 (fS 56) =
    some (after b43 (fS 56), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b43.trans (by rw [after_eq run_b43])

theorem ok_b43 : Mid 0 (after b43 (fS 56)) ∧ W0 0 88 (after b43 (fS 56)) ∧
    Wrote 0 (accWords 4216 2240 (.reg .r12)) (after b43 (fS 56)) := by decide +kernel

theorem exit_b44 : exec b44 (fS 8) = some (after b44 (fS 8), .cond (tag32 192) lF) :=
  run_b44.trans (by rw [after_eq run_b44]; rfl)

theorem ok_b44 : TestOk (after b44 (fS 8)) := by decide +kernel

theorem exit_b45 : exec b45 (fS 88) =
    some (after b45 (fS 88), .call NativeRustcVmX64.Vm.Fingerprints.entryLabel) :=
  run_b45.trans (by rw [after_eq run_b45])

theorem ok_b45 : Mid 48 (after b45 (fS 88)) ∧ W0 48 1904 (after b45 (fS 88)) ∧
    MissIv (sideIv ++ [(104, 112)]) (after b45 (fS 88)) ∧
    Wrote 0 (fargWords ++ pullConstWords ++ totalCopy 1880 200) (after b45 (fS 88)) := by
  decide +kernel

theorem exit_b46 : exec b46 (fS 56) =
    some (after b46 (fS 56), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b46.trans (by rw [after_eq run_b46])

theorem ok_b46 : Mid 0 (after b46 (fS 56)) ∧ W0 0 88 (after b46 (fS 56)) ∧
    Wrote 0 (accWords 5184 2264 (.load 0 88 8)) (after b46 (fS 56)) := by decide +kernel

theorem exit_b47 : exec b47 (fS 8) = some (after b47 (fS 8), .cond (tag8 192) lF) :=
  run_b47.trans (by rw [after_eq run_b47]; rfl)

theorem ok_b47 : TestOk (after b47 (fS 8)) := by decide +kernel

theorem exit_b48 : exec b48 (fS 88) =
    some (after b48 (fS 88), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b48.trans (by rw [after_eq run_b48])

theorem ok_b48 : Mid 0 (after b48 (fS 88)) ∧ W0 0 1928 (after b48 (fS 88)) ∧
    MissIv (sideIv ++ [(1880, 1904)]) (after b48 (fS 88)) ∧
    Wrote 0 (countWords ++ totalCopy 1904 200) (after b48 (fS 88)) := by decide +kernel

theorem exit_b49 : exec b49 (fS 8) = some (after b49 (fS 8), .cond (tag8 112) lF) :=
  run_b49.trans (by rw [after_eq run_b49]; rfl)

theorem ok_b49 : TestOk (after b49 (fS 8)) := by decide +kernel

theorem exit_b50 : exec b50 sideBusS =
    some (after b50 sideBusS, .call NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) :=
  run_b50.trans (by rw [after_eq run_b50])

theorem ok_b50 : Mid 80 (after b50 sideBusS) ∧ W01 80 1952 142416 142424 (after b50 sideBusS) ∧
    MissIv (sideIv ++ [(1880, 1928)]) (after b50 sideBusS) ∧
    Wrote 0 (totalCopy 1928 120) (after b50 sideBusS) ∧ Wrote 1 [(142416, .lit 0)] (after b50 sideBusS) := by
  decide +kernel

theorem exit_b51 : exec b51 (fS 88) = some (after b51 (fS 88), .cond alZ lF) :=
  run_b51.trans (by rw [after_eq run_b51]; rfl)

theorem ok_b51 : TestOk (after b51 (fS 88)) := by decide +kernel

theorem exit_b52 : exec b52 sideBusS = some (after b52 sideBusS, .jump label_24) :=
  run_b52.trans (by rw [after_eq run_b52])

theorem ok_b52 : Mid 88 (after b52 sideBusS) ∧ W01 0 0 143936 144008 (after b52 sideBusS) ∧
    Wrote 1 totalsWords (after b52 sideBusS) := by decide +kernel

end

end NativeRustcVmX64.Bus.VerifyBusBalance
