module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.Seed
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakF.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.Seed
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `seed`'s blocks, run by the symbolic executor (x86-64)

Region 0 the 224-byte frame below the entry's RSP and the return address (R14, RBX pushed at
offsets `216`, `208`; RSP at offset `8` in the body, the state from offset `8`, a callee's return
address at `0`). `entryS` at the entry (`b0`: the prologue, the IV at RSI, region 1, copied to the
state's first four words, `memset`'s arguments for the frame's bytes 72 to 207, the loader slot as
region 2); `pubS` after `memset` (`b1`: the public input at R14, region 1, copied to the state's
words 4 to 7, `keccak_f`'s argument); `gotS` before `memcpy` (`b2`: from the state to the
output); `bodyS` at the epilogue (`b3`).
-/

namespace NativeRustcVmX64.Top.Seed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Seed NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(216, .r14), (208, .rbx)]

def entryS : SState :=
  (init [232, 32, 8] [(.rsp, .ptr 0 224), (.rsi, .ptr 1 0)] [] []
    [(.label "memset@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "memset")
def pubS : SState := init [232, 32] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def gotS (symbol : Label) : SState :=
  (init [232, 8] [(.rsp, .ptr 0 8)] [] [] [(.label (gotLabel symbol), 1, 0)]).withKnownBytes 1 0 8
    (.label symbol)
def bodyS : SState := init [232] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 pubS
sym_block run_b2 := exec b2 (gotS "memcpy")
sym_block run_b3 := exec b3 bodyS

public theorem exit_b0 :
    exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 :
    exec b1 pubS = some (after b1 pubS, .call NativeRustcVmX64.Vm.KeccakF.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 :
    exec b2 (gotS "memcpy") =
      some (after b2 (gotS "memcpy"), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem exit_b3 : exec b3 bodyS = some (after b3 bodyS, .ret (.load 0 224 8)) :=
  run_b3.trans (by rw [after_eq run_b3])

public theorem ok_b0 : ProOk 224 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 224) ∧
    (∀ q < 4, ∀ i < 8, findWrite 0 (8 + 8 * q + i) (after b0 entryS).mem =
      some (.load 1 (8 * q) 8, i)) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 72) ∧
    (after b0 entryS).reg .rdx = some (.lit 136) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) := by
  decide +kernel

public theorem ok_b1 : MidOk 224 0 slots (after b1 pubS) = true ∧
    (∀ w ∈ (after b1 pubS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 40 ≤ w.off ∧ w.off + w.n ≤ 72)) ∧
    (∀ q < 4, ∀ i < 8, findWrite 0 (40 + 8 * q + i) (after b1 pubS).mem =
      some (.load 1 (8 * q) 8, i)) ∧
    (after b1 pubS).reg .rdi = some (.ptr 0 8) ∧ (after b1 pubS).reg .rbx = some (.reg .rbx) ∧
    (after b1 pubS).reg .r14 = some (.ptr 0 8) := by
  decide +kernel

public theorem ok_b2 : MidOk 224 0 slots (after b2 (gotS "memcpy")) = true ∧
    (∀ w ∈ (after b2 (gotS "memcpy")).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 (gotS "memcpy")).reg .rdi = some (.reg .rbx) ∧
    (after b2 (gotS "memcpy")).reg .rsi = some (.reg .r14) ∧
    (after b2 (gotS "memcpy")).reg .rdx = some (.lit 200) := by
  decide +kernel

public theorem ok_b3 : EpiOk 224 slots (after b3 bodyS) = true ∧ (after b3 bodyS).mem = [] := by
  decide +kernel

end NativeRustcVmX64.Top.Seed
