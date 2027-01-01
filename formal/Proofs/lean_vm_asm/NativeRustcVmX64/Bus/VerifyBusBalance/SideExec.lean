module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints.Names
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW63Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kpow.Names
import NativeRustcVm.Bus.Rep
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.Exec

/-! Exact blocks for the three accumulation calls and the final bus output writes. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus
open NativeRustcVm.Bus (busBytecodePointOff busBytes busPointOff busScratchOff busTotalsOff)
open NativeRustcVm.Layout (formBufBytes)

@[expose] public section

/-- The blocks that load the bus pointer out of its saved slot. -/
def sideBusS : SState := init [7080, lit% busBytes] [(.rsp, .ptr 0 88)] (aliases := [(.load 0 104 8, 1, 0)])

/-- Byte ranges of the persistent side inputs in the local frame. -/
abbrev sideIv : List (Nat × Nat) :=
  [(88, 112), (128, 152), (184, 232), (312, 384), (2024, 2192), (2288, 3880), (3880, 7024)]

/-- Every write in region zero misses every supplied frame interval. -/
abbrev MissIv (ivs : List (Nat × Nat)) (s : SState) : Prop :=
  (s.mem.all fun w ↦ w.r != 0 ||
    ivs.all (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) = true

/-- `fingerprints`'s stack arguments. -/
abbrev fargWords : List (Nat × Sym) :=
  [(40, .ptr 0 2072), (48, .ptr 0 128), (56, .ptr 0 416), (64, .ptr 0 440), (72, .ptr 0 464),
    (80, .ptr 0 488)]

/-- The push side's PC and counts: `1`, `g`, `1`, `1`. -/
abbrev pushConstWords : List (Nat × Sym) :=
  [(416, .lit 1), (424, .lit 0), (432, .lit 0), (440, .reg .rax), (448, .lit 0), (456, .lit 0),
    (464, .lit 1), (472, .lit 0), (480, .lit 0), (488, .lit 1), (496, .lit 0), (504, .lit 0)]

/-- The pull side's PC and counts: the final PC, `1`, the two final counters. -/
abbrev pullConstWords : List (Nat × Sym) :=
  [(416, .load 0 112 8), (424, .lit 0), (432, .lit 0), (440, .lit 1), (448, .lit 0), (456, .lit 0),
    (464, .load 0 184 8), (472, .load 0 192 8), (480, .load 0 200 8),
    (488, .load 0 208 8), (496, .load 0 216 8), (504, .load 0 224 8)]

/-- The compiler saves a returned cubic total before it reuses the option's storage. -/
abbrev totalCopy (dst src : Nat) : List (Nat × Sym) :=
  [(dst, .load 0 src 8), (dst + 8, .load 0 (src + 8) 8), (dst + 16, .load 0 (src + 16) 8)]

/-- `accumulate_side`'s stack arguments: layout, fingerprint output, weights, point and tree. -/
abbrev accWords (sideL tree : Nat) (fo wt pt : Sym) : List (Nat × Sym) :=
  [(8, .reg .r14), (16, .ptr 0 sideL), (24, fo), (32, .lit 4),
    (40, wt), (48, .lit 16), (56, .ptr 0 2096), (64, pt), (72, .load 0 88 8),
    (80, .ptr 0 tree)]

abbrev countWords : List (Nat × Sym) :=
  [(8, .reg .r14), (16, .ptr 0 6104), (24, .lit 8), (32, .lit 0),
    (40, .label (NativeRustcVmX64.itemLabel .one)), (48, .lit 1),
    (56, .label (NativeRustcVmX64.itemLabel .zero)), (64, .load 0 96 8), (72, .load 0 88 8),
    (80, .ptr 0 2336)]

abbrev totalsWords : List (Nat × Sym) :=
  totalCopy lit% busTotalsOff 240 ++ totalCopy lit% (busTotalsOff + 24) 264 ++ totalCopy lit% (busTotalsOff + 48) 288
end

set_option Elab.async false

sym_block run_b50 := exec b50 sideBusS
sym_block run_b51 := exec b51 (fS 88)
sym_block run_b52 := exec b52 (fS 40)
sym_block run_b53 := exec b53 (fS 8)
sym_block run_b54 := exec b54 (fS 88)
sym_block run_b55 := exec b55 (fS 40)
sym_block run_b56 := exec b56 (fS 8)
sym_block run_b57 := exec b57 (fS 88)
sym_block run_b58 := exec b58 (fS 8)
sym_block run_b59 := exec b59 sideBusS
sym_block run_b60 := exec b60 (fS 88)
sym_block run_b61 := exec b61 sideBusS

public section

theorem exit_b50 : exec b50 sideBusS = some (after b50 sideBusS, .call NativeRustcVmX64.Vm.Kpow.entryLabel) :=
  run_b50.trans (by rw [after_eq run_b50])

theorem ok_b50 : Mid 80 (after b50 sideBusS) ∧ W01 80 120 0 lit% busPointOff (after b50 sideBusS) ∧
    MissIv sideIv (after b50 sideBusS) ∧ Wrote 0 [(112, .reg .rax)] (after b50 sideBusS) ∧
    Wrote 1 ((List.range 18).map fun i ↦ (lit% formBufBytes * i, .lit 0)) (after b50 sideBusS) ∧
    (after b50 sideBusS).reg .rdi = some (.lit 1) ∧
    (after b50 sideBusS).reg .r15 = some (.load 0 104 8) ∧
    (after b50 sideBusS).reg .rbx = some (.bin .add .W64 (.load 0 104 8) (.lit lit% busScratchOff)) ∧
    Keeps [.rbp, .r12, .r13, .r14] (after b50 sideBusS) := by
  decide +kernel

theorem exit_b51 : exec b51 (fS 88) =
    some (after b51 (fS 88), .call NativeRustcVmX64.Vm.Fingerprints.entryLabel) :=
  run_b51.trans (by rw [after_eq run_b51])

theorem ok_b51 : Mid 32 (after b51 (fS 88)) ∧ W0 32 512 (after b51 (fS 88)) ∧
    MissIv (sideIv ++ [(112, 120)]) (after b51 (fS 88)) ∧
    Wrote 0 (fargWords ++ pushConstWords) (after b51 (fS 88)) ∧
    (after b51 (fS 88)).reg .rdi = some (.ptr 0 2192) ∧
    (after b51 (fS 88)).reg .rsi = some (.ptr 0 3880) ∧
    (after b51 (fS 88)).reg .rdx = some (.ptr 0 2120) ∧
    (after b51 (fS 88)).reg .rcx = some (.ptr 0 2024) ∧
    (after b51 (fS 88)).reg .r8 = some (.ptr 0 312) ∧
    (after b51 (fS 88)).reg .r9 = some (.ptr 0 2048) ∧
    (after b51 (fS 88)).reg .rbp = some (.ptr 0 3880) ∧
    Keeps [.rbx, .r12, .r14, .r15] (after b51 (fS 88)) := by
  decide +kernel

theorem exit_b52 : exec b52 (fS 40) =
    some (after b52 (fS 40), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b52.trans (by rw [after_eq run_b52])

theorem ok_b52 : Mid 0 (after b52 (fS 40)) ∧ W0 0 88 (after b52 (fS 40)) ∧
    Wrote 0 (accWords 4264 2288 (.ptr 0 2192) (.reg .rbp) (.reg .r12)) (after b52 (fS 40)) ∧
    (after b52 (fS 40)).reg .rdi = some (.ptr 0 152) ∧
    (after b52 (fS 40)).reg .rsi = some (.reg .r15) ∧
    (after b52 (fS 40)).reg .rdx = some (.reg .rbx) ∧
    (after b52 (fS 40)).reg .rcx = some (.lit 0) ∧
    (after b52 (fS 40)).reg .r8 = some (.label (NativeRustcVmX64.itemLabel .pushBlocks)) ∧
    (after b52 (fS 40)).reg .r9 = some (.lit 52) ∧
    (after b52 (fS 40)).reg .r12 = some (.ptr 0 2192) ∧
    (after b52 (fS 40)).reg .r15 = some (.reg .rbx) ∧
    Keeps [.rbx, .rbp, .r14] (after b52 (fS 40)) := by decide +kernel

theorem exit_b53 : exec b53 (fS 8) = some (after b53 (fS 8), .cond (tag32 152) lF) :=
  run_b53.trans (by rw [after_eq run_b53]; rfl)

theorem ok_b53 : TestOk (after b53 (fS 8)) := by decide +kernel

theorem exit_b54 : exec b54 (fS 88) =
    some (after b54 (fS 88), .call NativeRustcVmX64.Vm.Fingerprints.entryLabel) :=
  run_b54.trans (by rw [after_eq run_b54])

theorem ok_b54 : Mid 32 (after b54 (fS 88)) ∧ W0 32 512 (after b54 (fS 88)) ∧
    MissIv sideIv (after b54 (fS 88)) ∧
    Wrote 0 (fargWords ++ pullConstWords ++ totalCopy 240 160) (after b54 (fS 88)) ∧
    (after b54 (fS 88)).reg .rdi = some (.reg .r12) ∧
    (after b54 (fS 88)).reg .rsi = some (.ptr 0 3880) ∧
    (after b54 (fS 88)).reg .rdx = some (.ptr 0 2120) ∧
    (after b54 (fS 88)).reg .rcx = some (.ptr 0 2024) ∧
    (after b54 (fS 88)).reg .r8 = some (.ptr 0 312) ∧
    (after b54 (fS 88)).reg .r9 = some (.ptr 0 2048) ∧
    (after b54 (fS 88)).reg .rbx = some (.ptr 0 3880) ∧
    Keeps [.rbp, .r12, .r14, .r15] (after b54 (fS 88)) := by
  decide +kernel

theorem exit_b55 : exec b55 (fS 40) =
    some (after b55 (fS 40), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b55.trans (by rw [after_eq run_b55])

theorem ok_b55 : Mid 0 (after b55 (fS 40)) ∧ W0 0 88 (after b55 (fS 40)) ∧
    Wrote 0 (accWords 5184 2312 (.reg .r12) (.reg .rbx) (.load 0 96 8)) (after b55 (fS 40)) ∧
    (after b55 (fS 40)).reg .rdi = some (.ptr 0 152) ∧
    (after b55 (fS 40)).reg .rsi = some (.load 0 104 8) ∧
    (after b55 (fS 40)).reg .rdx = some (.reg .r15) ∧
    (after b55 (fS 40)).reg .rcx = some (.lit 1) ∧
    (after b55 (fS 40)).reg .r8 = some (.label (NativeRustcVmX64.itemLabel .pullBlocks)) ∧
    (after b55 (fS 40)).reg .r9 = some (.lit 52) ∧
    Keeps [.rbx, .rbp, .r12, .r14, .r15] (after b55 (fS 40)) := by
  decide +kernel

theorem exit_b56 : exec b56 (fS 8) = some (after b56 (fS 8), .cond (tag8 152) lF) :=
  run_b56.trans (by rw [after_eq run_b56]; rfl)

theorem ok_b56 : TestOk (after b56 (fS 8)) := by decide +kernel

theorem exit_b57 : exec b57 (fS 88) =
    some (after b57 (fS 88), .call NativeRustcVmX64.Vm.AccumulateSide.entryLabel) :=
  run_b57.trans (by rw [after_eq run_b57])

theorem ok_b57 : Mid 0 (after b57 (fS 88)) ∧ W0 0 288 (after b57 (fS 88)) ∧
    MissIv (sideIv ++ [(240, 264)]) (after b57 (fS 88)) ∧
    Wrote 0 (countWords ++ totalCopy 264 160) (after b57 (fS 88)) ∧
    (after b57 (fS 88)).reg .rdi = some (.ptr 0 416) ∧
    (after b57 (fS 88)).reg .rsi = some (.load 0 104 8) ∧
    (after b57 (fS 88)).reg .rdx = some (.reg .r15) ∧
    (after b57 (fS 88)).reg .rcx = some (.lit 2) ∧
    (after b57 (fS 88)).reg .r8 = some (.label (NativeRustcVmX64.itemLabel .countBlocks)) ∧
    (after b57 (fS 88)).reg .r9 = some (.lit 45) := by decide +kernel

theorem exit_b58 : exec b58 (fS 8) = some (after b58 (fS 8), .cond (tag8 416) lF) :=
  run_b58.trans (by rw [after_eq run_b58]; rfl)

theorem ok_b58 : TestOk (after b58 (fS 8)) := by decide +kernel

theorem exit_b59 : exec b59 sideBusS =
    some (after b59 sideBusS, .call NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) :=
  run_b59.trans (by rw [after_eq run_b59])

theorem ok_b59 : Mid 80 (after b59 sideBusS) ∧ W01 80 312 lit% busPointOff lit% (busPointOff + 8) (after b59 sideBusS) ∧
    MissIv (sideIv ++ [(240, 288)]) (after b59 sideBusS) ∧
    Wrote 0 (totalCopy 288 424) (after b59 sideBusS) ∧ Wrote 1 [(lit% busPointOff, .lit 0)] (after b59 sideBusS) := by
  decide +kernel

theorem exit_b60 : exec b60 (fS 88) = some (after b60 (fS 88), .cond alZ lF) :=
  run_b60.trans (by rw [after_eq run_b60]; rfl)

theorem ok_b60 : TestOk (after b60 (fS 88)) := by decide +kernel

theorem exit_b61 : exec b61 sideBusS = some (after b61 sideBusS, .jump label_29) :=
  run_b61.trans (by rw [after_eq run_b61])

theorem ok_b61 : Mid 88 (after b61 sideBusS) ∧ W01 0 0 lit% busTotalsOff lit% busBytecodePointOff (after b61 sideBusS) ∧
    Wrote 1 totalsWords (after b61 sideBusS) := by decide +kernel

end

end NativeRustcVmX64.Bus.VerifyBusBalance
