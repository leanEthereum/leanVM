module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RingSwitch
public import Bridge.NativeRustcVmX64.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingCoefficients.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingTarget.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.RingSwitch
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `ring_switch` on x86-64: symbolic blocks

The 464-byte frame includes the callees' return slot, a 24-byte field result at offset 8,
then the two groups of eight challenges at offsets 32 and 224. The first two calls clear
these groups, the next two sample them, and the final two compute coefficients and target.
-/

namespace NativeRustcVmX64.Ring.Switch

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RingSwitch NativeRustcVmX64.Transcript

@[expose] public section

/-- The nonvolatile registers pushed by the prologue. -/
def slots : Slots := [(456, .rbp), (448, .r15), (440, .r14), (432, .r13), (424, .r12), (416, .rbx)]

def entryS : SState :=
  (init [472, 8] [(.rsp, .ptr 0 464)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")

def setS : SState := init [472] [(.rsp, .ptr 0 8), (.rbp, .label "memset")]
def sampleS : SState := init [472] [(.rsp, .ptr 0 8), (.r15, .ptr 0 32), (.r12, .ptr 0 224)]
def outS : SState := init [472, 1560]
  [(.rsp, .ptr 0 8), (.r15, .ptr 0 32), (.r12, .ptr 0 224), (.rbx, .ptr 1 0)]
def epilogueS : SState := init [472, 1560] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

abbrev bodyS (S : SState) : Prop :=
  MidOk 464 0 slots S = true ∧ ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 8

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 setS
sym_block run_b2 := exec b2 sampleS
sym_block run_b3 := exec b3 sampleS
sym_block run_b4 := exec b4 outS
sym_block run_b5 := exec b5 sampleS
sym_block run_b6 := exec b6 epilogueS

public section

theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])

theorem exit_b1 : exec b1 setS = some (after b1 setS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])

theorem exit_b2 : exec b2 sampleS =
    some (after b2 sampleS, .call NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])

theorem exit_b3 : exec b3 sampleS =
    some (after b3 sampleS, .call NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) :=
  run_b3.trans (by rw [after_eq run_b3])

theorem exit_b4 : exec b4 outS =
    some (after b4 outS, .call NativeRustcVmX64.Vm.RingCoefficients.entryLabel) :=
  run_b4.trans (by rw [after_eq run_b4])

theorem exit_b5 : exec b5 sampleS =
    some (after b5 sampleS, .call NativeRustcVmX64.Vm.RingTarget.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])

theorem exit_b6 : exec b6 epilogueS = some (after b6 epilogueS, .ret (.load 0 464 8)) :=
  run_b6.trans (by rw [after_eq run_b6])

theorem ok_b0 :
    let S := after b0 entryS
    ProOk 464 0 slots S = true ∧ (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 464) ∧
    S.reg .rdi = some (.ptr 0 32) ∧ S.reg .rsi = some (.lit 0) ∧ S.reg .rdx = some (.lit 192) ∧
    S.reg .rbx = some (.reg .rdx) ∧ S.reg .r14 = some (.reg .rsi) ∧
    S.reg .r13 = some (.reg .rdi) ∧ S.reg .r15 = some (.ptr 0 32) ∧
    S.reg .rbp = some (.label "memset") := by decide +kernel

theorem ok_b1 :
    let S := after b1 setS
    bodyS S ∧ S.reg .rdi = some (.ptr 0 224) ∧ S.reg .rsi = some (.lit 0) ∧
    S.reg .rdx = some (.lit 192) ∧ S.reg .r12 = some (.ptr 0 224) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .r14 = some (.reg .r14) ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .r15 = some (.reg .r15) := by decide +kernel

abbrev SampleArgs (S : SState) (o : Nat) : Prop :=
  bodyS S ∧ S.reg .rdi = some (.reg .r13) ∧
    S.reg .rsi = some (.ptr 0 (o : Int)) ∧ S.reg .rdx = some (.lit 8) ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .r14 = some (.reg .r14) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .r15 = some (.ptr 0 32) ∧
    S.reg .r12 = some (.ptr 0 224)

theorem ok_b2 : SampleArgs (after b2 sampleS) 32 := by decide +kernel
theorem ok_b3 : SampleArgs (after b3 sampleS) 224 := by decide +kernel

theorem ok_b4 :
    let S := after b4 outS
    bodyS S ∧ S.reg .rdi = some (.ptr 0 32) ∧ S.reg .rsi = some (.ptr 0 224) ∧
    S.reg .rdx = some (.ptr 1 24) ∧ S.reg .rbx = some (.ptr 1 0) ∧
    S.reg .r15 = some (.ptr 0 32) ∧ S.reg .r12 = some (.ptr 0 224) ∧
    S.reg .r14 = some (.reg .r14) ∧ S.reg .r13 = some (.reg .r13) := by decide +kernel

theorem ok_b5 :
    let S := after b5 sampleS
    bodyS S ∧ S.reg .rdi = some (.ptr 0 8) ∧ S.reg .rsi = some (.reg .r14) ∧
    S.reg .rdx = some (.ptr 0 32) ∧ S.reg .rcx = some (.ptr 0 224) ∧
    S.reg .rbx = some (.reg .rbx) := by decide +kernel

theorem ok_b6 :
    let S := after b6 epilogueS
    EpiOk 464 slots S = true ∧ (∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 i S.mem = some (.load 0 8 8, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) S.mem = some (.load 0 16 8, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) S.mem = some (.load 0 24 8, i)) := by decide +kernel

end
end NativeRustcVmX64.Ring.Switch
