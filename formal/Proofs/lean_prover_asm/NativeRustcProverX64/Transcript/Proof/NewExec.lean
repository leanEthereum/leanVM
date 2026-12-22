module

public import Elf.X64.Sym
public import Bridge.NativeRustcProverX64.Transcript.Code.New
public import NativeRustcX64.Hasher.FinalizeExec
public meta import Bridge.NativeRustcProverX64.Transcript.Code.New

/-!
# `transcript_new`'s blocks, run by the symbolic executor (x86-64)

The frame: the 344 bytes from 336 below the entry's RSP (`frAt`): the return-address slot of its
calls (offset 0), the copies of the IV (16 to 47) and of the public input (48 to 79), the state it
builds (80 to 319: the tag of `ground` at 80, its limbs at 88, the lanes at 112, `n_pending` at
312), the pushed registers (320 to 335) and its return address (336). After the prologue RSP is the
frame's offset 8.

The symbolic states its proof starts blocks from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`: the two digests copied into the frame, the tag zeroed, then an
  indirect `memset` of the lanes past the digests and of `n_pending`): region 0 the frame (RSP at
  336), regions 1 and 2 the IV (RSI) and the public input (RDX), region 3 the loader's slot, the
  last three read-only;
- `seedS`, after `memset` (`b1`: the digests copied over the first 8 lanes, ending in
  `call keccak_f`): region 0 the frame, R14 the lanes;
- `zeroS`, after `keccak_f` (`b2`: the rate and `n_pending` zeroed, then an indirect `memcpy` of
  the state to `fs`): region 0 the frame, region 1 the loader's slot;
- `outS`, after `memcpy` (`b3`: the epilogue, `retq`): region 0 the frame.
-/

namespace NativeRustcProverX64.Transcript.New

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcX64.Hasher.Finalize (after after_eq)

@[expose] public section

/-- At the entry. -/
def entryS : SState :=
  (initRo [1, 2, 3] [344, 32, 32, 8] [(.rsp, .ptr 0 336), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)]
    (aliases := [(.label "memset@GOTPCREL", 3, 0)])).withKnownBytes 3 0 8 (.label "memset")

/-- After `memset`. -/
def seedS : SState := init [344] [(.rsp, .ptr 0 8), (.r14, .ptr 0 112)]

/-- After `keccak_f`. -/
def zeroS : SState :=
  (init [344, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "memcpy@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "memcpy")

/-- After `memcpy`. -/
def outS : SState := init [344] [(.rsp, .ptr 0 8)]

/-- The prologue's slots in the frame. -/
def slots : List (Nat × Reg64) := [(320, .rbx), (328, .r14)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 seedS
sym_block run_b2 := exec b2 zeroS
sym_block run_b3 := exec b3 outS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

/-- The IV's copy. -/
public theorem b0_iv : ∀ j < 32, findWrite 0 (16 + j) (after b0 entryS).mem =
    some (.load 1 (8 * (j / 8)) 8, j % 8) := by
  decide +kernel

/-- The public input's copy. -/
public theorem b0_input : ∀ j < 32, findWrite 0 (48 + j) (after b0 entryS).mem =
    some (.load 2 (8 * (j / 8)) 8, j % 8) := by
  decide +kernel

/-- The tag of `ground` zeroed. -/
public theorem b0_tag : ∀ j < 8, findWrite 0 (80 + j) (after b0 entryS).mem = some (.lit 0, j) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 336 := by
  decide +kernel

/-- The first 8 lanes: the digests' copies. -/
public theorem b1_lanes : ∀ j < 64, findWrite 0 (112 + j) (after b1 seedS).mem =
    some (.load 0 (16 + 8 * (j / 8)) 8, j % 8) := by
  decide +kernel

public theorem b1_mem : ∀ w ∈ (after b1 seedS).mem,
    w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 112 ≤ w.off ∧ w.off + w.n ≤ 176) := by
  decide +kernel

/-- The rate zeroed. -/
public theorem b2_rate : ∀ j < 128, findWrite 0 (112 + j) (after b2 zeroS).mem =
    some (.lit 0, j % 8) := by
  decide +kernel

/-- `n_pending` zeroed. -/
public theorem b2_count : ∀ j < 8, findWrite 0 (312 + j) (after b2 zeroS).mem = some (.lit 0, j) := by
  decide +kernel

/-- The bytes of the frame `b2` leaves. -/
public theorem b2_none : ∀ j < 344, 8 ≤ j → j < 112 ∨ 240 ≤ j ∧ j < 312 ∨ 320 ≤ j →
    findWrite 0 j (after b2 zeroS).mem = none := by
  decide +kernel

public theorem b2_mem : ∀ w ∈ (after b2 zeroS).mem, w.r = 0 ∧
    (w.off + w.n ≤ 8 ∨ 112 ≤ w.off ∧ w.off + w.n ≤ 240 ∨ 312 ≤ w.off ∧ w.off + w.n ≤ 320) := by
  decide +kernel

public theorem b3_mem : (after b3 outS).mem = [] := by decide +kernel

end NativeRustcProverX64.Transcript.New
