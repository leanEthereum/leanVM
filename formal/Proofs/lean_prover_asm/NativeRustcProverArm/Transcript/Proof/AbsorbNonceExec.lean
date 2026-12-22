module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Code.Common.KeccakF.Names
public import Bridge.NativeRustcProverArm.Transcript.Code.AbsorbNonce
public meta import Bridge.NativeRustcProverArm.Transcript.Code.AbsorbNonce

/-!
# `transcript_absorb_nonce`'s blocks, run by the symbolic executor

The symbolic states its proof starts blocks from and the executor's results (`run_b<k>`):
- `entryS`, at the entry (`b0`, then `b1`, then `b2`, ending in `bl keccak_f`, or `b4`): region 0
  the 32-byte frame below SP, region 1 the state (X0);
- `midS`, after the first `keccak_f` (`b3`, the rate and the count zeroed): region 0 the state
  (X19);
- `absS k`, at `.LAbsorbNonce_4` with `k` scalars waiting (`b5`, the nonce and its tag written at
  byte `32 k` of the lanes, ending in `bl keccak_f`): region 0 the state (X19), X0 `4 k`;
- `outS`, after the second `keccak_f` (`b6`, the challenge kept, the rate and the count zeroed,
  the epilogue): region 0 the frame (SP), region 1 the state (X19).

`after ds S` is the state `exec ds S` ends in; `exec_after` reads a run from it as one from the
literal state. `Framed S`: a state of the entry's environment keeps the prologue's frame, as
those before the first `keccak_f` and at `.LAbsorbNonce_4` do (`b2_framed`, `b4_framed`).
-/

namespace NativeRustcProverArm.Transcript.AbsorbNonce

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

theorem exec_after {ds ds' : List Directive} {S S₁ : SState} {x : Exit}
    (h : exec ds S = some (S₁, x)) {r : Option (SState × Exit)} (h' : exec ds' (after ds S) = r) :
    exec ds' S₁ = r := by
  rw [after, h] at h'
  exact h'

/-- At the entry: the frame (region 0) and the state (region 1, X0). -/
def entryS : SState := init [(32, true), (240, false)] (.ptr 0 32) [(.X0, .ptr 1 0)]

/-- After the first `keccak_f`: the state (region 0, X19). -/
def midS : SState := init [(240, false)] .sp [(.X19, .ptr 0 0)]

/-- At `.LAbsorbNonce_4` with `k` scalars waiting: the state (region 0, X19) and `4 k` (X0). -/
def absS (k : Nat) : SState := init [(240, false)] .sp [(.X19, .ptr 0 0), (.X0, .lit (4 * k))]

/-- After the second `keccak_f`: the frame (region 0, SP) and the state (region 1, X19). -/
def outS : SState := init [(32, true), (240, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) := [(24, .X19), (16, .X20), (8, .X30), (0, .X29)]

/-- What a symbolic state of the entry's environment keeps of the prologue's: its writes, SP at
the frame, the state's address in X19, the nonce in X20, and X21 to X28. -/
def Framed (S : SState) : Prop :=
  S.mem = (after b0 entryS).mem ∧ S.sp = .ptr 0 0 ∧ S.reg .X19 = some (.ptr 1 0) ∧
    S.reg .X20 = some (.reg .X1) ∧
    ∀ r ∈ [XReg.X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28], S.reg r = some (.reg r)

/-- The words `b5` writes over four lanes: the nonce (X20), two zero limbs, the tag. -/
def nonceWords : List Sym := [.reg .X20, .lit 0, .lit 0, .lit 4]

/-- The words `b6` writes over `ground`: its tag, then lanes 0 and 1 each XORed with lane 3, and
lane 2. -/
def groundWords : List Sym :=
  [.lit 1, .bin .eor .W64 (.load 1 56 8) (.load 1 32 8),
    .bin .eor .W64 (.load 1 40 8) (.load 1 56 8), .load 1 48 8]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 (after b1 (after b0 entryS))
sym_block run_b4 := exec b4 (after b1 (after b0 entryS))
sym_block run_b3 := exec b3 midS
sym_block run_b6 := exec b6 outS

/-- `b5` from each count of waiting scalars: it ends in `bl keccak_f`. -/
public theorem run_b5 : ∀ k < 4, exec b5 (absS k) =
    some (after b5 (absS k), .call NativeRustcArm.Common.KeccakF.entryLabel) := by
  decide +kernel

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 32 := by
  decide +kernel

public theorem b2_framed : Framed (after b2 (after b1 (after b0 entryS))) := by
  unfold Framed
  decide +kernel

public theorem b4_framed : Framed (after b4 (after b1 (after b0 entryS))) := by
  unfold Framed
  decide +kernel

public theorem b3_mem : ∀ w ∈ (after b3 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

/-- The write covering byte `j` of the lanes after `b3`: zero in the rate. -/
public theorem b3_rate : ∀ j < 200, findWrite 0 (32 + j) (after b3 midS).mem =
    if j < 128 then some (.lit 0, j % 8) else none := by
  decide +kernel

/-- What `b5` leaves in the registers: the lanes' address in X0, and the registers and SP the
function keeps. -/
public theorem b5_regs : ∀ k < 4, (after b5 (absS k)).reg .X0 = some (.ptr 0 32) ∧
    (after b5 (absS k)).sp = .sp ∧
    ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28],
      (after b5 (absS k)).reg r = (absS k).reg r := by
  decide +kernel

public theorem b5_mem : ∀ k < 4, ∀ w ∈ (after b5 (absS k)).mem, w.r = 0 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

/-- The write covering byte `j` of the lanes after `b5`: a word of `nonceWords` in the four lanes
from `4 k`. -/
public theorem b5_lanes : ∀ k < 4, ∀ j < 200, findWrite 0 (32 + j) (after b5 (absS k)).mem =
    if 32 * k ≤ j ∧ j < 32 * k + 32 then
      some (nonceWords.getD ((j - 32 * k) / 8) (.lit 0), (j - 32 * k) % 8)
    else none := by
  decide +kernel

public theorem b6_mem : ∀ w ∈ (after b6 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

/-- The write covering byte `j` of `ground` after `b6`: a word of `groundWords`. -/
public theorem b6_ground : ∀ j < 32, findWrite 1 j (after b6 outS).mem =
    some (groundWords.getD (j / 8) (.lit 0), j % 8) := by
  decide +kernel

/-- The write covering byte `j` of the lanes after `b6`: zero in the rate. -/
public theorem b6_rate : ∀ j < 200, findWrite 1 (32 + j) (after b6 outS).mem =
    if j < 128 then some (.lit 0, j % 8) else none := by
  decide +kernel

/-- The write covering byte `j` of the count after `b6`: zero. -/
public theorem b6_count : ∀ j < 8, findWrite 1 (232 + j) (after b6 outS).mem =
    some (.lit 0, j) := by
  decide +kernel

end NativeRustcProverArm.Transcript.AbsorbNonce
