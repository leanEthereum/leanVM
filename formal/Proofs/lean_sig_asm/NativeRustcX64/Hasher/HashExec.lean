module

public import Elf.X64.Sym
public import Bridge.NativeRustcX64.Code.Common.Hash
public import NativeRustcX64.Hasher.FinalizeExec
public meta import Bridge.NativeRustcX64.Code.Common.Hash
public meta import NativeRustcX64.Hasher.FinalizeExec

/-!
# `keccak256::hash`'s blocks, run by the symbolic executor (x86-64)

The frame: the 376 bytes from 368 below the entry's RSP (`frAt`): the return-address slot of its
calls (offset 0), the block (8 to 143), the state (144 to 343), the pushed registers (344 to 367)
and its return address (368). After the prologue RSP is the frame's offset 8.

The symbolic states its proof starts blocks from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`: the state's last 8 lanes zeroed, then an indirect `memset` of the
  block past the input's length): region 0 the frame (RSP at 368), region 1 the loader's slot;
- `cpyS`, after it (`b1`, an indirect `memcpy` of the input over the block's start): likewise;
- `padS`, after `memcpy` (`b2`'s first instruction, `b2a`: `PAD_FIRST`): region 0 the byte at
  `(%rsp,%r14)`;
- `xorS`, after it (the rest of `b2`, `b2b`: `PAD_LAST`, the block's lanes copied into the state,
  ending in `call keccak_f`; its writes `finMem`, `findWrite_finMem`): region 0 the frame;
- `outS`, after `keccak_f` (`b3`: the digest copied out, the epilogue, `retq`): region 0 the
  frame, region 1 the output (RBX).
-/

namespace NativeRustcX64.Hasher.Hash

open NativeRustcX64.Sym NativeRustcX64.Common.Hash
open NativeRustcX64.Hasher.Finalize (after after_eq exec_after)

@[expose] public section

/-- `b2`'s first instruction: `PAD_FIRST`. -/
def b2a : List Directive := b2.take 1
/-- The rest of `b2`. -/
def b2b : List Directive := b2.drop 1

/-- At the entry. -/
def entryS : SState :=
  (init [376, 8] [(.rsp, .ptr 0 368)]
    (aliases := [(.gotSlot "memset", 1, 0)])).withKnownBytes 1 0 8 (.label "memset")

/-- After `memset`. -/
def cpyS : SState :=
  (init [376, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.gotSlot "memcpy", 1, 0)])).withKnownBytes 1 0 8 (.label "memcpy")

/-- The address `(%rsp,%r14)`. -/
def padAddr : Sym := .bin .add .W64 (.reg .rsp) (.reg .r14)

/-- After `memcpy`: the byte at `(%rsp,%r14)` (region 0). -/
def padS : SState := init [1] [] (aliases := [(padAddr, (0, 0))])

/-- After `PAD_FIRST`. -/
def xorS : SState := init [376] [(.rsp, .ptr 0 8)]

/-- After `keccak_f`. -/
def outS : SState := init [376, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- `PAD_LAST`'s write. -/
def padW : Write := ⟨0, 143, 1, .bin .xor .W8 (.load 0 143 1) (.lit 18446744073709551488)⟩

/-- Lane `i < 16` of the state: lane `i` of the block. -/
def laneW (i : Nat) : Write := ⟨0, 144 + 8 * i, 8, .load 0 (8 + 8 * i) 8⟩

/-- Lane 16: the block's lane holds `PAD_LAST`'s byte. -/
def lane16 : Write := ⟨0, 272, 8, assemble [padW] 0 136 8⟩

/-- `b2b`'s writes, newest first: the return address, the lanes, `PAD_LAST`. -/
def finMem : List Write :=
  ⟨0, 0, 8, .retAddr⟩ :: lane16 :: ((List.range 16).reverse.map laneW ++ [padW])

/-- The prologue's slots in the frame. -/
def slots : List (Nat × Reg64) := [(344, .rbx), (352, .r14), (360, .r15)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 cpyS
sym_block run_b2a := exec b2a padS
sym_block run_b2b := exec b2b xorS
sym_block run_b3 := exec b3 outS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  native_decide

/-- The state's last 8 lanes zeroed. -/
public theorem b0_zero : ∀ j < 64, findWrite 0 (280 + j) (after b0 entryS).mem = some (.lit 0, j % 8) := by
  native_decide

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem,
    w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 280 ≤ w.off ∧ w.off + w.n ≤ 368) := by
  native_decide

public theorem b1_mem : (after b1 cpyS).mem = [⟨0, 0, 8, .retAddr⟩] := by native_decide

public theorem b2a_mem : (after b2a padS).mem =
    [⟨0, 0, 1, .bin .xor .W8 (.load 0 0 1) (.lit 1)⟩] := by native_decide

public theorem b2b_mem : (after b2b xorS).mem = finMem := by native_decide

public theorem finMem_bounds : ∀ w ∈ finMem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 143 ≤ w.off ∧ w.off + w.n ≤ 280) := by
  native_decide

/-- The write covering byte `j` of the state after `b2b`. -/
public theorem findWrite_finMem : ∀ j < 200, findWrite 0 (144 + j) finMem =
    if j < 128 then some ((laneW (j / 8)).v, j % 8)
    else if j < 136 then some (lane16.v, j - 128)
    else none := by
  native_decide

public theorem b3_out : ∀ j < 32, findWrite 1 j (after b3 outS).mem =
    some (.load 0 (144 + 8 * (j / 8)) 8, j % 8) := by
  native_decide

public theorem b3_mem : ∀ w ∈ (after b3 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by
  native_decide

end NativeRustcX64.Hasher.Hash
