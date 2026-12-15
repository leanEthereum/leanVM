module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze
public meta import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Transcript.Squeeze

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SpongeWSqueeze

@[expose] public section

/-- The spill of RAX is only stack padding. -/
def slots : Slots := [(24, .r14), (16, .rbx)]

def entryS : SState := init [40, 368, 24] [(.rsp, .ptr 0 32), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
def groundS : SState := init [40, 368, 24] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rbx, .ptr 2 0)]
def callS : SState := init [40] [(.rsp, .ptr 0 8)]
def duplexS : SState := init [40, 368, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 2 0)]

/-- The three limbs at the result address, and restoration of the caller's registers. -/
def ReturnOk (w0 w1 w2 : Sym) (S : SState) : Prop :=
  EpiOk 32 slots S = true ∧
  (∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 24) ∧
  (∀ i < 8, findWrite 2 i S.mem = some (w0, i)) ∧
  (∀ i < 8, findWrite 2 (8 + i) S.mem = some (w1, i)) ∧
  (∀ i < 8, findWrite 2 (16 + i) S.mem = some (w2, i))

instance (w0 w1 w2 : Sym) (S : SState) : Decidable (ReturnOk w0 w1 w2 S) := by
  unfold ReturnOk
  infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 groundS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 duplexS

public theorem ok_b0 : ProOk 32 8 slots (after b0 entryS) = true ∧
    (after b0 entryS).reg .rsi = some (.ptr 1 0) ∧
    (after b0 entryS).reg .rbx = some (.ptr 2 0) ∧
    (∀ i < 8, findWrite 1 (336 + i) (after b0 entryS).mem = some (.lit 0, i)) ∧
    (∀ w ∈ (after b0 entryS).mem,
      (w.r = 0 ∧ w.off + w.n ≤ 32) ∨ (w.r = 1 ∧ 336 ≤ w.off ∧ w.off + w.n ≤ 344)) := by
  decide +kernel

public theorem ok_b1 : ReturnOk (.load 1 344 8) (.load 1 352 8) (.load 1 360 8)
    (after b1 groundS) := by decide +kernel

public theorem ok_b2 : MidOk 32 0 slots (after b2 callS) = true ∧
    (∀ w ∈ (after b2 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 callS).reg .rdi = some (.reg .rsi) ∧
    (after b2 callS).reg .r14 = some (.reg .rsi) ∧
    (after b2 callS).reg .rbx = some (.reg .rbx) := by decide +kernel

public theorem ok_b3 : ReturnOk (.bin .xor .W64 (.load 1 0 8) (.load 1 24 8))
    (.bin .xor .W64 (.load 1 24 8) (.load 1 8 8)) (.load 1 16 8)
    (after b3 duplexS) := by decide +kernel

end NativeRustcVmX64.Transcript.Squeeze
