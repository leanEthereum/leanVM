module

public import Elf.Arm.Sym
public import Bridge.NativeRustcProverArm.Transcript.Code.Sample
public meta import Bridge.NativeRustcProverArm.Transcript.Code.Sample

/-!
# `transcript_sample`'s blocks, run by the symbolic executor

The symbolic states its proof starts blocks from and the executor's results (`run_b<k>`):
- `entryS`, at the entry (`b0`, the prologue, the tag of `ground` read and zeroed, ending in the
  branch on it; then `b1`, the waiting challenge copied out and the epilogue, or `b2`, ending in
  `bl keccak_f`): region 0 the 32-byte frame below SP, region 1 the state (X0), region 2 the
  output (X1);
- `outS`, after `keccak_f` (`b3`, the challenge written, the rate and the count zeroed, the
  epilogue): region 0 the frame (SP), region 1 the state (X20), region 2 the output (X19).

`after ds S` is the state `exec ds S` ends in.
-/

namespace NativeRustcProverArm.Transcript.Sample

open NativeRustcArm NativeRustcArm.Sym

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- At the entry: the frame (region 0), the state (region 1, X0) and the output (region 2, X1). -/
def entryS : SState :=
  init [(32, true), (240, false), (24, false)] (.ptr 0 32) [(.X0, .ptr 1 0), (.X1, .ptr 2 0)]

/-- After `keccak_f`: the frame (region 0), the state (region 1, X20) and the output (region 2,
X19). -/
def outS : SState :=
  init [(32, true), (240, false), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0), (.X19, .ptr 2 0)]

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) := [(24, .X19), (16, .X20), (8, .X30), (0, .X29)]

/-- Word `i < 3` of the challenge `b3` writes: lanes 0 and 1 of the state, each XORed with lane 3,
and lane 2. -/
def challengeW : Nat → Sym
  | 0 => .bin .eor .W64 (.load 1 56 8) (.load 1 32 8)
  | 1 => .bin .eor .W64 (.load 1 40 8) (.load 1 56 8)
  | _ => .load 1 48 8

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 (after b0 entryS)
sym_block run_b3 := exec b3 outS

/-- `b1` zeroes the tag and writes nothing else in the state. -/
public theorem b1_state : ∀ j < 240, findWrite 1 j (after b1 (after b0 entryS)).mem =
    if j < 8 then some (.lit 0, j) else none := by
  decide +kernel

/-- `b1` copies the three words after the tag to the output. -/
public theorem b1_out : ∀ j < 24, findWrite 2 j (after b1 (after b0 entryS)).mem =
    some (.load 1 (8 + 8 * (j / 8)) 8, j % 8) := by
  decide +kernel

/-- `b1` restores SP and the callee-saved registers. -/
public theorem b1_keeps : keeps entryS (after b1 (after b0 entryS)) = true := by decide +kernel

public theorem b2_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b2 (after b0 entryS)).mem = some (.reg p.2, i) := by
  decide +kernel

/-- Up to `bl keccak_f` the tag is zeroed and nothing else in the state is written. -/
public theorem b2_state : ∀ j < 240, findWrite 1 j (after b2 (after b0 entryS)).mem =
    if j < 8 then some (.lit 0, j) else none := by
  decide +kernel

/-- `b3` zeroes the rate and the count and writes nothing else in the state. -/
public theorem b3_state : ∀ j < 240, findWrite 1 j (after b3 outS).mem =
    if (32 ≤ j ∧ j < 160) ∨ 232 ≤ j then some (.lit 0, j % 8) else none := by
  decide +kernel

/-- `b3` writes the challenge's three words to the output. -/
public theorem b3_out : ∀ i < 3, ∀ t < 8,
    findWrite 2 (8 * i + t) (after b3 outS).mem = some (challengeW i, t) := by
  decide +kernel

end NativeRustcProverArm.Transcript.Sample
