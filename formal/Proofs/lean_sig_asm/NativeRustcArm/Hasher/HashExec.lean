module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Code.Common.Hash
public meta import Bridge.NativeRustcArm.Code.Common.Hash

/-!
# `keccak256::hash`'s blocks, run by the symbolic executor

rustc compiles `hash` for its callers' lengths, all shorter than a block: one block, no loop. The
frame is the 400 bytes below SP at the entry: the state at bytes 0 to 199, the final block at 200
to 335, the callee-saved registers at 336 to 399. The symbolic states its proof starts blocks from
(region 0 the frame, SP its base unless at the entry):
- `entryS`, at the entry (`b0`, the prologue, the state's last 64 bytes zeroed, ending in
  `bl memset` over the block past the input's length);
- `cpyS`, after `memset` (`b1`, ending in `bl memcpy` of the input into the block);
- `padS`, after `memcpy` (`b2`'s first six instructions, `b2a`: `PAD_FIRST` XORed into the byte
  after the input, `PAD_LAST` into byte 135 read): region 0 that byte, at X22 + X20, region 1 the
  block's last byte;
- `xorS`, after them (the rest of `b2`, `b2b`: `PAD_LAST` stored, the block copied into the state's
  rate, ending in `bl keccak_f`; its writes `findWrite_fin`);
- `outS`, after `keccak_f` (`b3`, the digest copied out, the epilogue): region 1 the output (X19).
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

/-- `b2`'s first six instructions: `PAD_FIRST`, and `PAD_LAST`'s byte read. -/
def b2a : List Directive := b2.take 6
/-- The rest of `b2`. -/
def b2b : List Directive := b2.drop 6

/-- At the entry: the frame (region 0). -/
def entryS : SState := init [(400, true)] (.ptr 0 400)

/-- After `memset`: the frame (region 0). -/
def cpyS : SState := init [(400, true)] (.ptr 0 0) [(.X29, .ptr 0 336)]

/-- The address `[x22, x20]`. -/
def padAddr : Sym := .bin .add .W64 (.reg .X22) (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X20))

/-- After `memcpy`: the byte at `[x22, x20]` (region 0) and the block's last byte (region 1). -/
def padS : SState := init [(1, false), (1, false)] .sp [(.X29, .ptr 1 1)] (aliases := [(padAddr, (0, 0))])

/-- `PAD_LAST`'s byte. -/
def padLast : Sym := .bin .eor .W32 (.load 0 335 1) (.lit 128)

/-- After `PAD_FIRST`: the frame (region 0), X9 `PAD_LAST`'s byte. -/
def xorS : SState := init [(400, true)] (.ptr 0 0) [(.X29, .ptr 0 336), (.X0, .ptr 0 0), (.X9, padLast)]

/-- After `keccak_f`: the frame (region 0) and the output (region 1, X19). -/
def outS : SState := init [(400, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- `PAD_LAST`'s write. -/
def padW : Write := ⟨0, 335, 1, padLast⟩

/-- The state's lane 16: the block's last lane, which holds `PAD_LAST`. -/
def lane16 : Sym := assemble [padW] 0 328 8

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(392, .X19), (384, .X20), (376, .X21), (368, .X22), (352, .X28), (344, .X30), (336, .X29)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b0_zero : ∀ j < 64, findWrite 0 (136 + j) (after b0 entryS).mem = some (.lit 0, j % 8) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem,
    w.r = 0 ∧ 136 ≤ w.off ∧ (w.off + w.n ≤ 200 ∨ 336 ≤ w.off ∧ w.off + w.n ≤ 400) := by
  decide +kernel

sym_block run_b1 := exec b1 cpyS

public theorem b1_mem : (after b1 cpyS).mem = [] := by decide +kernel

sym_block run_b2a := exec b2a padS

public theorem b2a_mem : (after b2a padS).mem =
    [⟨0, 0, 1, .bin .eor .W32 (.load 0 0 1) (.lit 1)⟩] := by decide +kernel

sym_block run_b2b := exec b2b xorS

/-- The write covering byte `j` of the state after `b2b`: the block's. -/
public theorem findWrite_fin : ∀ j < 136, findWrite 0 j (after b2b xorS).mem =
    if j < 128 then some (.load 0 (200 + 8 * (j / 8)) 8, j % 8) else some (lane16, j - 128) := by
  decide +kernel

public theorem b2b_mem : ∀ w ∈ (after b2b xorS).mem, w.r = 0 ∧ (w.off + w.n ≤ 136 ∨ w = padW) := by
  decide +kernel

sym_block run_b3 := exec b3 outS

public theorem b3_out : ∀ j < 32, findWrite 1 j (after b3 outS).mem = some (.load 0 (8 * (j / 8)) 8, j % 8) := by
  decide +kernel

public theorem b3_mem : ∀ w ∈ (after b3 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by
  decide +kernel

public theorem b3_slots : ∀ p ∈ slots, (after b3 outS).reg p.2 = some (.load 0 p.1 8) := by
  decide +kernel

end NativeRustcArm.Hasher.Hash
