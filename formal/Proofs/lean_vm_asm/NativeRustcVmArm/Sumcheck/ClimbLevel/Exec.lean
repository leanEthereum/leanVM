module

public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVmArm.Transcript.FrameRun
public import Bridge.NativeRustcVmArm.Code.Vm.TStateClimbLevel
public import Bridge.NativeRustcVmArm.Code.Vm.TStateClimbLevel.Names
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateClimbLevel
public meta import NativeRustcVmArm.Transcript.Glue
public meta import NativeRustcVmArm.Transcript.FrameRun

/-!
# `TState::climb_level`'s blocks, run by the symbolic executor (AArch64)

Region 0 the 208-byte frame (X29, X30 saved at `112`, then X28 to X19 to `200`; the sibling at
`8`, `back_digest`'s output at `40`, `hash_pair`'s at `80`). The `TState`, the nodes and `n` stay
in X23, X22, X21, `40` in X26, the frame's `40` in X24; X20 is the node's index, X19 the parents'
count, X25 the next parent's digest.

- `entryS` at the entry: `b0` (the prologue; `n = 0`?), then `b1` (the loop's registers).
- `frS`, the frame alone: the head `b5` (X28 node `i`, X27 = `i + 1`, against `n`); `b9`
  (`bl back_digest`); `b10` (its tag); `b3`, `b13` (the count against `226`); `b8`; the ends
  `b14`, `b15`, `b16`, then `b17` (X1 = X19, the epilogue).
- `cmpS` at `b6`: region 1 node `i` (X28), region 2 node `i + 1` (`sibAddr`): the sibling test;
  then `b7` (the sibling copied, X20 = `i + 2`, the key's low bit).
- `sibS` at `b11`: region 1 node `i`: `back_digest`'s digest copied, X20 = `i + 1`, the low bit.
- `nodeS` at `b2`, `b12`: region 1 node `i` (`bl hash_pair`, its digest right or left).
- `writeS` at `b4`: region 1 the next level's node (X25 its digest): the parent written.
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateClimbLevel
open NativeRustcVmArm.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(112, .X29), (120, .X30), (128, .X28), (136, .X27), (144, .X26), (152, .X25), (160, .X24),
    (168, .X23), (176, .X22), (184, .X21), (192, .X20), (200, .X19)]

def entryS : SState := init [(208, true)] (.ptr 0 208)
def frS : SState := init [(208, true)] (.ptr 0 0)

/-- Node `i + 1`'s address, as `b6` computes it. -/
def sibAddr : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X27) (.reg .X26)) (.reg .X22)
/-- Node `i`'s address, as `b5` computes it. -/
def nodeAddr : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X20) (.reg .X26)) (.reg .X22)

def cmpS : SState :=
  init [(208, true), (40, false), (40, false)] (.ptr 0 0) [(.X28, .ptr 1 0)]
    (aliases := [(sibAddr, (2, 0))])
def sibS : SState := init [(208, true), (40, false)] (.ptr 0 0) [(.X28, .ptr 1 0), (.X24, .ptr 0 40)]
def nodeS : SState := init [(208, true), (40, false)] (.ptr 0 0) [(.X28, .ptr 1 0)]
def writeS : SState := init [(208, true), (40, false)] (.ptr 0 0) [(.X25, .ptr 1 8)]

/-- Four words of region `r` at `o`, word `i` the value `v i`. -/
def WordsW (r o : Nat) (v : Nat → Sym) (S : SState) : Prop :=
  ∀ i < 4, ∀ t < 8, findWrite r (o + 8 * i + t) S.mem = some (v i, t)

instance (r o : Nat) (v : Nat → Sym) (S : SState) : Decidable (WordsW r o v S) := by
  unfold WordsW; infer_instance

/-- A word of region `r` at `o` written as `v`. -/
def WordW (r o : Nat) (v : Sym) (S : SState) : Prop :=
  ∀ t < 8, findWrite r (o + t) S.mem = some (v, t)

instance (r o : Nat) (v : Sym) (S : SState) : Decidable (WordW r o v S) := by
  unfold WordW; infer_instance

/-- The registers `rs` kept. -/
def Keeps (S : SState) (rs : List XReg) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)

instance (S : SState) (rs : List XReg) : Decidable (Keeps S rs) := by
  unfold Keeps; infer_instance

/-- The registers kept through the body (the loop's invariant ones). -/
def inv : List XReg := [.X21, .X22, .X23, .X24, .X26]

/-- The callee-saved registers. -/
def cs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

/-- An end's epilogue: X0 and X1. -/
def EndOk (S : SState) (v w : Sym) : Prop :=
  EpiOk 208 slots S = true ∧ S.mem = [] ∧ S.reg .X0 = some v ∧ S.reg .X1 = some w

instance (S : SState) (v w : Sym) : Decidable (EndOk S v w) := by unfold EndOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 cmpS
sym_block run_b7 := exec b7 (after b6 cmpS)
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 sibS
sym_block run_b2 := exec b2 nodeS
sym_block run_b12 := exec b12 nodeS
sym_block run_b3 := exec b3 frS
sym_block run_b13 := exec b13 frS
sym_block run_b4 := exec b4 writeS
sym_block run_b14 := exec b14 frS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frS
sym_block run_b16z := exec b16 (after b15 frS)
sym_block run_b17f := exec b17 (after b14 frS)
sym_block run_b17s := exec b17 (after b16 frS)
sym_block run_b17z := exec b17 (after b16 (after b15 frS))

public theorem ok_b0 : ProOk slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 208) := by
  native_decide
public theorem ok_b1 : ProOk slots (after b1 (after b0 entryS)) = true ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 208) ∧
    (after b1 (after b0 entryS)).reg .X21 = some (.reg .X2) ∧
    (after b1 (after b0 entryS)).reg .X22 = some (.reg .X1) ∧
    (after b1 (after b0 entryS)).reg .X23 = some (.reg .X0) ∧
    (after b1 (after b0 entryS)).reg .X20 = some (.lit 0) ∧
    (after b1 (after b0 entryS)).reg .X19 = some (.lit 0) ∧
    (after b1 (after b0 entryS)).reg .X24 = some (.ptr 0 40) ∧
    (after b1 (after b0 entryS)).reg .X25 = some (.bin .add .W64 (.reg .X3) (.lit 8)) ∧
    (after b1 (after b0 entryS)).reg .X26 = some (.lit 40) := by
  native_decide

public theorem ok_b5 : MidOk slots (after b5 frS) = true ∧ (after b5 frS).mem = [] ∧
    (after b5 frS).reg .X28 = some nodeAddr ∧
    (after b5 frS).reg .X27 = some (.bin .add .W64 (.reg .X20) (.lit 1)) ∧
    Keeps (after b5 frS) (.X19 :: .X20 :: .X25 :: inv) := by
  native_decide
public theorem ok_b6 : MidOk slots (after b6 cmpS) = true ∧ (after b6 cmpS).mem = [] ∧
    (after b6 cmpS).reg .X29 = some (.load 1 0 8) ∧ (after b6 cmpS).reg .X28 = some (.ptr 1 0) ∧
    Keeps (after b6 cmpS) (.X19 :: .X20 :: .X25 :: .X27 :: inv) := by
  native_decide
public theorem ok_b7 : MidOk slots (after b7 (after b6 cmpS)) = true ∧
    WordsW 0 8 (fun i ↦ .load 2 (8 + 8 * i) 8) (after b7 (after b6 cmpS)) ∧
    (∀ w ∈ (after b7 (after b6 cmpS)).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    (after b7 (after b6 cmpS)).reg .X20 = some (.bin .add .W64 (.reg .X20) (.lit 2)) ∧
    (after b7 (after b6 cmpS)).reg .X0 = some (.ptr 0 80) ∧
    (after b7 (after b6 cmpS)).reg .X29 = some (.load 1 0 8) ∧
    (after b7 (after b6 cmpS)).reg .X28 = some (.ptr 1 0) ∧
    Keeps (after b7 (after b6 cmpS)) (.X19 :: .X25 :: inv) := by
  native_decide
public theorem ok_b8 : MidOk slots (after b8 frS) = true ∧ (after b8 frS).mem = [] ∧
    Keeps (after b8 frS) [.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X28, .X29] := by
  native_decide
public theorem ok_b9 : MidOk slots (after b9 frS) = true ∧ (after b9 frS).mem = [] ∧
    (after b9 frS).reg .X0 = some (.ptr 0 40) ∧ (after b9 frS).reg .X1 = some (.reg .X23) ∧
    Keeps (after b9 frS) cs := by
  native_decide
public theorem ok_b10 : MidOk slots (after b10 frS) = true ∧ (after b10 frS).mem = [] ∧
    Keeps (after b10 frS) cs := by
  native_decide
public theorem ok_b11 : MidOk slots (after b11 sibS) = true ∧
    WordsW 0 8 (fun i ↦ .load 0 (48 + 8 * i) 8) (after b11 sibS) ∧
    (∀ w ∈ (after b11 sibS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    (after b11 sibS).reg .X20 = some (.reg .X27) ∧ (after b11 sibS).reg .X0 = some (.ptr 0 80) ∧
    (after b11 sibS).reg .X29 = some (.load 1 0 8) ∧ (after b11 sibS).reg .X28 = some (.ptr 1 0) ∧
    (after b11 sibS).reg .X24 = some (.ptr 0 40) ∧
    Keeps (after b11 sibS) [.X19, .X25, .X21, .X22, .X23, .X26] := by
  native_decide
public theorem ok_b2 : MidOk slots (after b2 nodeS) = true ∧ (after b2 nodeS).mem = [] ∧
    (after b2 nodeS).reg .X1 = some (.ptr 1 8) ∧ (after b2 nodeS).reg .X2 = some (.ptr 0 8) ∧
    Keeps (after b2 nodeS) [.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X29] := by
  native_decide
public theorem ok_b12 : MidOk slots (after b12 nodeS) = true ∧ (after b12 nodeS).mem = [] ∧
    (after b12 nodeS).reg .X1 = some (.ptr 0 8) ∧ (after b12 nodeS).reg .X2 = some (.ptr 1 8) ∧
    Keeps (after b12 nodeS) [.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X29] := by
  native_decide
public theorem ok_b3 : MidOk slots (after b3 frS) = true ∧ (after b3 frS).mem = [] ∧
    Keeps (after b3 frS) cs := by
  native_decide
public theorem ok_b13 : MidOk slots (after b13 frS) = true ∧ (after b13 frS).mem = [] ∧
    Keeps (after b13 frS) cs := by
  native_decide
public theorem ok_b4 : MidOk slots (after b4 writeS) = true ∧
    WordW 1 0 (.un (.ubfm 1 63) .W64 (.reg .X29)) (after b4 writeS) ∧
    WordsW 1 8 (fun i ↦ .load 0 (80 + 8 * i) 8) (after b4 writeS) ∧
    (∀ w ∈ (after b4 writeS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    (after b4 writeS).reg .X19 = some (.bin .add .W64 (.reg .X19) (.lit 1)) ∧
    (after b4 writeS).reg .X25 = some (.ptr 1 48) ∧
    Keeps (after b4 writeS) (.X20 :: inv) := by
  native_decide
public theorem end_f : EndOk (after b17 (after b14 frS)) (.lit 0) (.reg .X19) := by native_decide
public theorem end_s : EndOk (after b17 (after b16 frS)) (.lit 1) (.reg .X19) := by native_decide
public theorem end_z : EndOk (after b17 (after b16 (after b15 frS))) (.lit 1) (.lit 0) := by
  native_decide

end NativeRustcVmArm.Sumcheck.ClimbLevel
