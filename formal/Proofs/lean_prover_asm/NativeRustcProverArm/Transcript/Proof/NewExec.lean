module

public import Elf.Arm.Sym
public import Bridge.NativeRustcProverArm.Transcript.Code.New
public meta import Bridge.NativeRustcProverArm.Transcript.Code.New

/-!
# `transcript_new`'s blocks, run by the symbolic executor

rustc builds the state in the frame and copies it out: no branch, two calls. The frame is the 336
bytes below SP at the entry: the state at bytes 0 to 239 (the tag of `ground` at 0, the lanes at 32
to 231, the count at 232), the two digests at 240 to 303, the callee-saved registers at 304 to 335.
The symbolic states its proof starts blocks from (region 0 the frame, SP its base unless at the
entry):
- `entryS`, at the entry (`b0`'s first fourteen directives, `b0a`: the prologue, the IV copied into
  the frame, the lanes' last 64 bytes zeroed): region 1 the IV (X1);
- `midS`, after them (the rest of `b0`, `b0b`: the public input copied into the frame, the tag and
  the lanes written, ending in `bl keccak_f`): region 1 the public input (X2). The two digests are
  one region each, a block apart, since nothing keeps them apart from each other;
- `frameS`, after `keccak_f` (`b1`, the rate and the count zeroed, ending in `bl memcpy` of the
  state to X19) and after `memcpy` (`b2`, the epilogue).
-/

namespace NativeRustcProverArm.Transcript.New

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

/-- `b0`'s first fourteen directives: the prologue and the IV read. -/
def b0a : List Directive := b0.take 14
/-- The rest of `b0`. -/
def b0b : List Directive := b0.drop 14

/-- At the entry: the frame (region 0) and the IV (region 1, X1). -/
def entryS : SState := init [(336, true), (32, false)] (.ptr 0 336) [(.X1, .ptr 1 0)]

/-- After the IV is read: the frame (region 0) and the public input (region 1, X2). -/
def midS : SState := init [(336, true), (32, false)] (.ptr 0 0) [(.X29, .ptr 0 304), (.X2, .ptr 1 0)]

/-- After a call: the frame (region 0). -/
def frameS : SState := init [(336, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) := [(328, .X19), (320, .X28), (312, .X30), (304, .X29)]

end

set_option Elab.async false

sym_block run_b0a := exec b0a entryS

public theorem b0a_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0a entryS).mem = some (.reg p.2, i) := by
  decide +kernel

/-- The write covering byte `j` of the IV's copy after `b0a`. -/
public theorem b0a_iv : ∀ j < 32,
    findWrite 0 (240 + j) (after b0a entryS).mem = some (.load 1 (8 * (j / 8)) 8, j % 8) := by
  decide +kernel

public theorem b0a_zero : ∀ j < 64, findWrite 0 (176 + j) (after b0a entryS).mem = some (.lit 0, j % 8) := by
  decide +kernel

public theorem b0a_mem : ∀ w ∈ (after b0a entryS).mem, w.r = 0 ∧ 176 ≤ w.off ∧ w.off + w.n ≤ 336 := by
  decide +kernel

sym_block run_b0b := exec b0b midS

public theorem b0b_tag : ∀ j < 8, findWrite 0 j (after b0b midS).mem = some (.lit 0, j) := by
  decide +kernel

/-- The write covering byte `j` of the lanes after `b0b`: the IV's copy, the public input, zeros,
and none over the bytes `b0a` zeroed. -/
public theorem b0b_lanes : ∀ j < 200, findWrite 0 (32 + j) (after b0b midS).mem =
    if j < 32 then some (.load 0 (240 + 8 * (j / 8)) 8, j % 8)
    else if j < 64 then some (.load 1 (8 * (j / 8) - 32) 8, j % 8)
    else if j < 144 then some (.lit 0, j % 8) else none := by
  decide +kernel

public theorem b0b_mem : ∀ w ∈ (after b0b midS).mem, w.r = 0 ∧ w.off + w.n ≤ 304 := by
  decide +kernel

sym_block run_b1 := exec b1 frameS

/-- The write covering byte `j` of the state after `b1`: zeros over the rate and the count, none
elsewhere. -/
public theorem b1_state : ∀ j < 240, findWrite 0 j (after b1 frameS).mem =
    if 32 ≤ j ∧ j < 160 ∨ 232 ≤ j then some (.lit 0, j % 8) else none := by
  decide +kernel

public theorem b1_mem : ∀ w ∈ (after b1 frameS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 240 := by
  decide +kernel

sym_block run_b2 := exec b2 frameS

public theorem b2_mem : (after b2 frameS).mem = [] := by decide +kernel

public theorem b2_slots : ∀ p ∈ slots, (after b2 frameS).reg p.2 = some (.load 0 p.1 8) := by
  decide +kernel

end NativeRustcProverArm.Transcript.New
