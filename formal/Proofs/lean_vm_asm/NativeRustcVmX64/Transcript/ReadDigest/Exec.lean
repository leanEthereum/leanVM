module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadDigest
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateReadDigest
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Transcript.ReadDigest

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateReadDigest

@[expose] public section

/-- The caller return address is at byte 96; the scalar temporaries start at byte 16. -/
def slots : Slots := [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]

def entryS : SState := init [104, 728] [(.rsp, .ptr 0 96), (.rsi, .ptr 1 0)]
def countS : SState := init [104, 728] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]
def parseS : SState := init [104, 728, 32] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]
  (aliases := [(.load 1 368 8, (2, 0))])
def callS : SState := init [104] [(.rsp, .ptr 0 8)]
def storeS : SState := init [104, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def rejectS : SState := init [104, 40] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

def take32 : Sym := .bin .add .W64 (.lit 18446744073709551584) (.reg .rax)

def ParseOk (S : SState) : Prop :=
  MidOk 96 0 slots S = true ∧
  (∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 48) ∨ (w.r = 1 ∧ 368 ≤ w.off ∧ w.off + w.n ≤ 384)) ∧
  S.reg .rdi = some (.ptr 1 0) ∧ S.reg .rsi = some (.ptr 0 16) ∧ S.reg .rdx = some (.lit 1) ∧
  S.reg .rbx = some (.ptr 1 0) ∧ S.reg .r14 = some (.reg .rdi) ∧ S.reg .rbp = some (.lit 1) ∧
  S.reg .r15 = some (.load 2 8 8) ∧ S.reg .r12 = some (.load 2 16 8) ∧ S.reg .r13 = some (.load 2 24 8) ∧
  (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.load 2 0 8, i)) ∧
  (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.load 2 8 8, i)) ∧
  (∀ i < 8, findWrite 0 (32 + i) S.mem = some (.lit 0, i)) ∧
  (∀ i < 8, findWrite 0 (40 + i) S.mem = some (.load 2 0 8, i)) ∧
  (∀ i < 8, findWrite 1 (368 + i) S.mem = some (.bin .add .W64 (.lit 32) (.load 1 368 8), i)) ∧
  (∀ i < 8, findWrite 1 (376 + i) S.mem = some (take32, i))

instance (S : SState) : Decidable (ParseOk S) := by unfold ParseOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 countS
sym_block run_b2 := exec b2 parseS
sym_block run_b3 := exec b3 callS
sym_block run_b4 := exec b4 storeS
sym_block run_b5 := exec b5 rejectS
sym_block run_b6s := exec b6 (after b4 storeS)
sym_block run_b6n := exec b6 (after b5 rejectS)

public theorem ok_b0 : ProOk 96 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (after b0 entryS).reg .rsi = some (.ptr 1 0) ∧ (after b0 entryS).reg .rdi = some (.reg .rdi) := by
  decide +kernel

public theorem ok_b1 : MidOk 96 8 slots (after b1 countS) = true ∧ (after b1 countS).mem = [] ∧
    (after b1 countS).reg .rax = some (.load 1 376 8) ∧
    (after b1 countS).reg .rsi = some (.ptr 1 0) ∧ (after b1 countS).reg .rdi = some (.reg .rdi) := by
  decide +kernel

public theorem ok_b2 : ParseOk (after b2 parseS) := by decide +kernel

public theorem ok_b3 : MidOk 96 0 slots (after b3 callS) = true ∧
    (∀ w ∈ (after b3 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (after b3 callS).reg .rdi = some (.reg .rbx) ∧
    (after b3 callS).reg .rsi = some (.ptr 0 16) ∧ (after b3 callS).reg .rdx = some (.lit 1) ∧
    (∀ r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15], (after b3 callS).reg r = some (.reg r)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b3 callS).mem = some (.reg .r12, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b3 callS).mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b3 callS).mem = some (.lit 0, i)) := by decide +kernel

public theorem ok_some : EpiOk 96 slots (after b6 (after b4 storeS)) = true ∧
    (∀ w ∈ (after b6 (after b4 storeS)).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    (∀ i < 8, findWrite 1 i (after b6 (after b4 storeS)).mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b6 (after b4 storeS)).mem = some (.load 0 40 8, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b6 (after b4 storeS)).mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) (after b6 (after b4 storeS)).mem = some (.reg .r12, i)) ∧
    (∀ i < 8, findWrite 1 (32 + i) (after b6 (after b4 storeS)).mem = some (.reg .r13, i)) := by decide +kernel

public theorem ok_none : EpiOk 96 slots (after b6 (after b5 rejectS)) = true ∧
    (∀ w ∈ (after b6 (after b5 rejectS)).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    (∀ i < 8, findWrite 1 i (after b6 (after b5 rejectS)).mem = some (.lit 0, i)) := by decide +kernel

end NativeRustcVmX64.Transcript.ReadDigest
