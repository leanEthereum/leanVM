module

public import Elf.Arm.Sym
public import NativeRustcArm.Code.Common.Hash
public meta import NativeRustcArm.Code.Common.Hash

/-!
# `keccak256::hash`'s blocks, run by the symbolic executor

The symbolic states its proof starts blocks from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`, ending in `bl memset`): region 0 the 400-byte frame below SP;
- `copyS`, after `memset` (`b1`, ending in `bl memcpy`): region 0 the frame (X29 at its byte 336);
- `padS`, after `memcpy` (`b2`'s first five instructions, `b2a`: the block's last byte loaded,
  `PAD_FIRST` XORed into the byte after the input): region 0 that byte, at X22 + X20, region 1 the
  block's last byte, the frame's byte 335 (X29 one past it);
- `xorS`, after them (the rest of `b2`, `b2b`: `PAD_LAST`, the block copied to the state, ending
  in `bl keccak_f`; its writes `blockMem`, `findWrite_blockMem`): region 0 the frame;
- `outS`, after `keccak_f` (`b3`, the digest copied out, the epilogue): region 0 the frame,
  region 1 the output (X19).
-/

namespace NativeRustcArm.Hasher.Hash

open NativeRustcArm.Sym NativeRustcArm.Common.Hash

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- `b2`'s first five instructions: the block's last byte loaded, `PAD_FIRST`. -/
def b2a : List Directive := b2.take 5
/-- The rest of `b2`. -/
def b2b : List Directive := b2.drop 5

/-- At the entry: the frame (region 0). -/
def entryS : SState := init [(400, true)] (.ptr 0 400)

/-- After `memset`: the frame (region 0). -/
def copyS : SState := init [(400, true)] (.ptr 0 0) [(.X29, .ptr 0 336)]

/-- The address `[x22, x20]`. -/
def padAddr : Sym := .bin .add .W64 (.reg .X22) (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X20))

/-- After `memcpy`: the byte at `[x22, x20]` (region 0) and the frame's byte 335 (region 1). -/
def padS : SState := init [(1, false), (1, false)] .sp [(.X29, .ptr 1 1)] (aliases := [(padAddr, (0, 0))])

/-- After `PAD_FIRST`: the frame (region 0). -/
def xorS : SState := init [(400, true)] (.ptr 0 0) [(.X29, .ptr 0 336)]

/-- After `keccak_f`: the frame (region 0) and the output (region 1, X19). -/
def outS : SState := init [(400, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- `PAD_LAST`'s write: the block's last byte, loaded into X9 by `b2a`, XOR `0x80`. -/
def padW : Write := ⟨0, 335, 1, .bin .eor .W32 (.reg .X9) (.lit 128)⟩

/-- Lane `i < 16` of the state: lane `i` of the block. -/
def laneW (i : Nat) : Write := ⟨0, 8 * i, 8, .load 0 (200 + 8 * i) 8⟩

/-- Lane 16 of the state: the block's lane 16, `PAD_LAST`'s byte its last. -/
def lane16 : Write := ⟨0, 128, 8, assemble [padW] 0 328 8⟩

/-- `b2b`'s writes, newest first. -/
def blockMem : List Write := lane16 :: ((List.range 16).reverse.map laneW ++ [padW])

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(392, .X19), (384, .X20), (376, .X21), (368, .X22), (352, .X28), (344, .X30), (336, .X29)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 copyS
sym_block run_b2a := exec b2a padS
sym_block run_b2b := exec b2b xorS
sym_block run_b3 := exec b3 outS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

/-- The prologue zeroes the state's last 64 bytes. -/
public theorem b0_zero : ∀ j < 64, findWrite 0 (136 + j) (after b0 entryS).mem = some (.lit 0, j % 8) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 136 ≤ w.off ∧ w.off + w.n ≤ 400 := by
  decide +kernel

public theorem b2a_mem : (after b2a padS).mem =
    [⟨0, 0, 1, .bin .eor .W32 (.load 0 0 1) (.lit 1)⟩] := by decide +kernel

public theorem b2b_mem : (after b2b xorS).mem = blockMem := by decide +kernel

public theorem blockMem_bounds : ∀ w ∈ blockMem, w.r = 0 ∧ w.off + w.n ≤ 336 := by decide +kernel

/-- The write covering byte `j` of the frame after `b2b`. -/
public theorem findWrite_blockMem : ∀ j < 400, findWrite 0 j blockMem =
    if j < 128 then some ((laneW (j / 8)).v, j % 8)
    else if j < 136 then some (lane16.v, j - 128)
    else if j = 335 then some (padW.v, 0)
    else none := by
  decide +kernel

public theorem b3_out : ∀ j < 32, findWrite 1 j (after b3 outS).mem =
    some (.load 0 (8 * (j / 8)) 8, j % 8) := by
  decide +kernel

public theorem b3_mem : ∀ w ∈ (after b3 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by
  decide +kernel

end NativeRustcArm.Hasher.Hash
