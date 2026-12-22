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
def sideInitS : SState := init [7096, 153560] [(.rsp, .ptr 0 88), (.r13, .ptr 1 0)]

/-- The final output blocks load the bus pointer out of the saved slot. -/
def sideBusS : SState := init [7096, 153560] [(.rsp, .ptr 0 88)] (aliases := [(.load 0 104 8, 1, 0)])

/-- Byte ranges of the persistent side inputs in the local frame. -/
abbrev sideIv : List (Nat × Nat) :=
  [(104, 128), (136, 160), (192, 240), (336, 408), (2016, 3680), (3752, 7040)]

/-- Every write in region zero misses every supplied frame interval. -/
abbrev MissIv (ivs : List (Nat × Nat)) (s : SState) : Prop :=
  (s.mem.all fun w ↦ w.r != 0 ||
    ivs.all (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) = true

abbrev fargWords : List (Nat × Sym) := [(56, .ptr 0 408), (64, .ptr 0 432), (72, .ptr 0 456)]

abbrev pushConstWords : List (Nat × Sym) :=
  [(408, .lit 1), (416, .lit 0), (424, .lit 0), (432, .lit 1), (440, .lit 0),
    (448, .lit 0), (456, .lit 1), (464, .lit 0), (472, .lit 0)]

abbrev pullConstWords : List (Nat × Sym) :=
  [(408, .load 0 128 8), (416, .lit 0), (424, .lit 0),
    (432, .load 0 192 8), (440, .load 0 200 8), (448, .load 0 208 8),
    (456, .load 0 216 8), (464, .load 0 224 8), (472, .load 0 232 8)]

/-- The compiler saves a returned cubic total before it reuses the option's storage. -/
abbrev totalCopy (dst src : Nat) : List (Nat × Sym) :=
  [(dst, .load 0 src 8), (dst + 8, .load 0 (src + 8) 8), (dst + 16, .load 0 (src + 16) 8)]

/-- `accumulate_side`'s stack arguments: layout, fingerprint output, weights, point and tree. -/
abbrev accWords (sideL tree : Nat) (fo wt pt : Sym) : List (Nat × Sym) :=
  [(8, .reg .r14), (16, .ptr 0 sideL), (24, fo), (32, .lit 3),
    (40, wt), (48, .lit 16), (56, .ptr 0 2064), (64, pt), (72, .load 0 112 8),
    (80, .ptr 0 tree)]

abbrev countWords : List (Nat × Sym) :=
  [(8, .reg .r14), (16, .ptr 0 6072), (24, .lit 8), (32, .lit 0),
    (40, .label (NativeRustcVmX64.itemLabel .one)), (48, .lit 1),
    (56, .label (NativeRustcVmX64.itemLabel .zero)), (64, .load 0 120 8), (72, .load 0 112 8),
    (80, .ptr 0 2136)]

abbrev totalsWords : List (Nat × Sym) :=
  totalCopy 143936 240 ++ totalCopy 143960 264 ++ totalCopy 143984 288
end

set_option Elab.async false

sym_block run_b45 := exec b45 sideInitS
sym_block run_b46 := exec b46 (fS 56)
sym_block run_b47 := exec b47 (fS 8)
sym_block run_b48 := exec b48 (fS 88)
sym_block run_b49 := exec b49 (fS 56)
sym_block run_b50 := exec b50 (fS 8)
sym_block run_b51 := exec b51 (fS 88)
sym_block run_b52 := exec b52 (fS 8)
sym_block run_b53 := exec b53 sideBusS
sym_block run_b54 := exec b54 (fS 88)
sym_block run_b55 := exec b55 sideBusS

public section

theorem exit_b45 : exec b45 sideInitS = some (after b45 sideInitS, .call NativeRustcVmX64.Vm.Fingerprints.entryLabel) :=
  run_b45.trans (by rw [after_eq run_b45])

theorem ok_b45 : Mid 48 (after b45 sideInitS) ∧ W01 48 480 0 142416 (after b45 sideInitS) ∧
    MissIv sideIv (after b45 sideInitS) ∧
    Wrote 0 (fargWords ++ pushConstWords ++ [(128, .reg .rax)]) (after b45 sideInitS) ∧
    Wrote 1 ((List.range 18).map fun i ↦ (7912 * i, .lit 0)) (after b45 sideInitS) := by
  decide +kernel

theorem exit_b46 : exec b46 (fS 56) =
    some (after b46 (fS 56), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b46.trans (by rw [after_eq run_b46])

theorem ok_b46 : Mid 0 (after b46 (fS 56)) ∧ W0 0 104 (after b46 (fS 56)) ∧
    Wrote 0 (accWords 4136 2088 (.reg .r15) (.reg .rbp) (.reg .r12) ++ [(96, .reg .r13)])
      (after b46 (fS 56)) := by decide +kernel

theorem exit_b47 : exec b47 (fS 8) = some (after b47 (fS 8), .cond (tag32 160) lF) :=
  run_b47.trans (by rw [after_eq run_b47]; rfl)

theorem ok_b47 : TestOk (after b47 (fS 8)) := by decide +kernel

theorem exit_b48 : exec b48 (fS 88) =
    some (after b48 (fS 88), .call NativeRustcVmX64.Vm.Fingerprints.entryLabel) :=
  run_b48.trans (by rw [after_eq run_b48])

theorem ok_b48 : Mid 48 (after b48 (fS 88)) ∧ W0 48 480 (after b48 (fS 88)) ∧
    MissIv (sideIv ++ [(96, 104)]) (after b48 (fS 88)) ∧
    Wrote 0 (fargWords ++ pullConstWords ++ totalCopy 240 168) (after b48 (fS 88)) := by
  decide +kernel

theorem exit_b49 : exec b49 (fS 56) =
    some (after b49 (fS 56), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b49.trans (by rw [after_eq run_b49])

theorem ok_b49 : Mid 0 (after b49 (fS 56)) ∧ W0 0 88 (after b49 (fS 56)) ∧
    Wrote 0 (accWords 5104 2112 (.reg .rbx) (.reg .r15) (.load 0 120 8)) (after b49 (fS 56)) := by
  decide +kernel

theorem exit_b50 : exec b50 (fS 8) = some (after b50 (fS 8), .cond (tag8 160) lF) :=
  run_b50.trans (by rw [after_eq run_b50]; rfl)

theorem ok_b50 : TestOk (after b50 (fS 8)) := by decide +kernel

theorem exit_b51 : exec b51 (fS 88) =
    some (after b51 (fS 88), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b51.trans (by rw [after_eq run_b51])

theorem ok_b51 : Mid 0 (after b51 (fS 88)) ∧ W0 0 288 (after b51 (fS 88)) ∧
    MissIv (sideIv ++ [(240, 264)]) (after b51 (fS 88)) ∧
    Wrote 0 (countWords ++ totalCopy 264 168) (after b51 (fS 88)) := by decide +kernel

theorem exit_b52 : exec b52 (fS 8) = some (after b52 (fS 8), .cond (tag8 408) lF) :=
  run_b52.trans (by rw [after_eq run_b52]; rfl)

theorem ok_b52 : TestOk (after b52 (fS 8)) := by decide +kernel

theorem exit_b53 : exec b53 sideBusS =
    some (after b53 sideBusS, .call NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) :=
  run_b53.trans (by rw [after_eq run_b53])

theorem ok_b53 : Mid 80 (after b53 sideBusS) ∧ W01 80 312 142416 142424 (after b53 sideBusS) ∧
    MissIv (sideIv ++ [(240, 288)]) (after b53 sideBusS) ∧
    Wrote 0 (totalCopy 288 416) (after b53 sideBusS) ∧ Wrote 1 [(142416, .lit 0)] (after b53 sideBusS) := by
  decide +kernel

theorem exit_b54 : exec b54 (fS 88) = some (after b54 (fS 88), .cond alZ lF) :=
  run_b54.trans (by rw [after_eq run_b54]; rfl)

theorem ok_b54 : TestOk (after b54 (fS 88)) := by decide +kernel

theorem exit_b55 : exec b55 sideBusS = some (after b55 sideBusS, .jump label_26) :=
  run_b55.trans (by rw [after_eq run_b55])

theorem ok_b55 : Mid 88 (after b55 sideBusS) ∧ W01 0 0 143936 144008 (after b55 sideBusS) ∧
    Wrote 1 totalsWords (after b55 sideBusS) := by decide +kernel

end

end NativeRustcVmX64.Bus.VerifyBusBalance
