module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.TStateClimbLevel
public import Bridge.NativeRustcVmX64.Code.Vm.TStateClimbLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.HashPair.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateBackDigest.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateClimbLevel
public meta import NativeRustcVmX64.Sumcheck.Common

/-!
# `TState::climb_level`'s blocks, run by the symbolic executor (x86-64)

Region 0 the 192-byte frame (RBP to RBX pushed at offsets `184` to `144`; in the body RSP at
offset `8`: the `TState`'s address at `48`, `n` at `56`, the nodes' address at `64`, the sibling
at `16`, `hash_pair`'s output at `72`, `back_digest`'s at `104`, a callee's return address at
`0`) and the return address.

- `entryS` at the entry: `b0` (the prologue, the `TState`'s address saved, EAX = `1`, `n = 0`?),
  then `b1` (`n`, the nodes saved; R14 the next level's first digest, R15 = R13 = `0`).
- `frS`, the frame alone: the loop head `b2` (RBX node `i`'s address `nodeAddr`, RBP = `i + 1`,
  against `n`); `b9` (`call back_digest`); `b5`, `b12` (`call hash_pair`, the sibling at `16`
  left or right of the node's digest at RBX); `b6`, `b13` (the parents' count against `226`, RSI
  the nodes reloaded); the ends `b15`, `b16`, `b17`, each then `b18` (RDX = R13, the epilogue).
- `cmpS` at `b3`: region 1 node `i` (RBX), region 2 node `i + 1` (`sibAddr`): the sibling test;
  then `b4` (the sibling copied to the frame, R15 = `i + 2`, the key's low bit).
- `sibS` at `b10`: region 1 node `i` (RBX): `back_digest`'s tag; then `b11` (its digest copied to
  the frame, R15 = `i + 1`, the key's low bit).
- `writeS` at `b14`: region 1 the next level's node at R13 (R14 its digest): the parent written,
  R13, R14 advanced, R15 against `n`.
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateClimbLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(184, .rbp), (176, .r15), (168, .r14), (160, .r13), (152, .r12), (144, .rbx)]

def entryS : SState := init [200] [(.rsp, .ptr 0 192)]
def frS : SState := init [200] [(.rsp, .ptr 0 8)]

/-- `5 r`, as `lea (%r, %r, 4)` computes it. -/
def five (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.bin .mul .W64 (.reg r) (.lit 4))
/-- Node `i`'s address, `RSI + 40 R15`. -/
def nodeAddr : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (five .r15) (.lit 8))
/-- Node `i + 1`'s address, `RSI + 40 RBP`. -/
def sibAddr : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (five .rbp) (.lit 8))

def cmpS : SState :=
  init [200, 40, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] (aliases := [(sibAddr, (2, 0))])
def sibS : SState := init [200, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def writeS : SState := init [200, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 8)]

/-- `b0`'s exit: `n = 0`. -/
def c0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)
/-- `b2`'s exit: no next node. -/
def c2 : SBool := (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (.reg .rdx)).not
/-- `b3`'s exit: the next node not the sibling. -/
def c3 : SBool :=
  (SBool.cmp .eq .W64 (.bin .xor .W64 (.load 2 0 8) (.load 1 0 8)) (.lit 1)).not
/-- `b4`'s exit: the key even. -/
def c4 : SBool := .cmp .eq .W8 (.bin .and .W8 (.load 1 0 8) (.lit 1)) (.lit 0)
/-- `b10`'s exit: `back_digest`'s `None`. -/
def c10 : SBool := .cmp .eq .W8 (.load 0 104 1) (.lit 0)
/-- `b6`'s exit: below `226` parents. -/
def c6 : SBool := (SBool.cmp .eq .W64 (.reg .r13) (.lit 226)).not
/-- `b13`'s exit: `226` parents. -/
def c13 : SBool := .cmp .eq .W64 (.reg .r13) (.lit 226)
/-- `b14`'s exit: a node left. -/
def c14 : SBool := .cmp .ult .W64 (.reg .r15) (.load 0 56 8)

/-- An end's epilogue: the registers restored, nothing written, RAX's and RDX's values. -/
def EndOk (S : SState) (v w : Sym) : Prop :=
  EpiOk 192 slots S = true ∧ S.mem = [] ∧ S.reg .rax = some v ∧ S.reg .rdx = some w

instance (S : SState) (v w : Sym) : Decidable (EndOk S v w) := by unfold EndOk; infer_instance

/-- The loop's registers kept. -/
def Keeps (S : SState) (rs : List Reg64) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)

instance (S : SState) (rs : List Reg64) : Decidable (Keeps S rs) := by
  unfold Keeps; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 cmpS
sym_block run_b4 := exec b4 (after b3 cmpS)
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 sibS
sym_block run_b11 := exec b11 (after b10 sibS)
sym_block run_b5 := exec b5 frS
sym_block run_b12 := exec b12 frS
sym_block run_b6 := exec b6 frS
sym_block run_b13 := exec b13 frS
sym_block run_b14 := exec b14 writeS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frS
sym_block run_b17 := exec b17 frS
sym_block run_b18s := exec b18 (after b15 frS)
sym_block run_b18f := exec b18 (after b16 frS)
sym_block run_b18z := exec b18 (after b17 frS)

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond c0 label_1) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)
public theorem ok_b0 : ProOk 192 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 192) ∧
    (after b0 entryS).reg .rax = some (.lit 1) := by
  decide +kernel
public theorem exit_b1 : exec b1 (after b0 entryS) = some (after b1 (after b0 entryS), .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : ProOk 192 8 slots (after b1 (after b0 entryS)) = true ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 192) ∧
    WordW 0 48 (.reg .rdi) (after b1 (after b0 entryS)) ∧
    WordW 0 56 (.reg .rdx) (after b1 (after b0 entryS)) ∧
    WordW 0 64 (.reg .rsi) (after b1 (after b0 entryS)) ∧
    (after b1 (after b0 entryS)).reg .r14 = some (.bin .add .W64 (.lit 8) (.reg .rcx)) ∧
    (after b1 (after b0 entryS)).reg .r15 = some (.lit 0) ∧
    (after b1 (after b0 entryS)).reg .r13 = some (.lit 0) ∧
    Keeps (after b1 (after b0 entryS)) [.rsi, .rdx] := by
  decide +kernel

public theorem exit_b2 : exec b2 frS = some (after b2 frS, .cond c2 label_5) :=
  run_b2.trans (by rw [after_eq run_b2]; rfl)
public theorem ok_b2 : MidOk 192 8 slots (after b2 frS) = true ∧ (after b2 frS).mem = [] ∧
    (after b2 frS).reg .rbx = some nodeAddr ∧
    (after b2 frS).reg .rbp = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧
    Keeps (after b2 frS) [.rsi, .rdx, .r13, .r14, .r15] := by
  decide +kernel

public theorem exit_b3 : exec b3 cmpS = some (after b3 cmpS, .cond c3 label_5) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
public theorem ok_b3 : MidOk 192 8 slots (after b3 cmpS) = true ∧ (after b3 cmpS).mem = [] ∧
    (after b3 cmpS).reg .rbx = some (.ptr 1 0) ∧
    Keeps (after b3 cmpS) [.rsi, .rbp, .r13, .r14, .r15] := by
  decide +kernel
public theorem exit_b4 : exec b4 (after b3 cmpS) =
    some (after b4 (after b3 cmpS), .cond c4 label_11) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem ok_b4 : MidOk 192 8 slots (after b4 (after b3 cmpS)) = true ∧
    WordsW 0 16 (fun i ↦ .load 2 (8 + 8 * i) 8) (after b4 (after b3 cmpS)) ∧
    (∀ w ∈ (after b4 (after b3 cmpS)).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 48) ∧
    (after b4 (after b3 cmpS)).reg .rbx = some (.ptr 1 8) ∧
    (after b4 (after b3 cmpS)).reg .rdi = some (.ptr 0 72) ∧
    (after b4 (after b3 cmpS)).reg .r12 = some (.load 1 0 8) ∧
    (after b4 (after b3 cmpS)).reg .r15 = some (.bin .add .W64 (.lit 2) (.reg .r15)) ∧
    Keeps (after b4 (after b3 cmpS)) [.r13, .r14] := by
  decide +kernel

public theorem exit_b9 : exec b9 frS =
    some (after b9 frS, .call NativeRustcVmX64.Vm.TStateBackDigest.entryLabel) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 192 0 slots (after b9 frS) = true ∧
    (∀ w ∈ (after b9 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b9 frS).reg .rdi = some (.ptr 0 104) ∧ (after b9 frS).reg .rsi = some (.load 0 48 8) ∧
    Keeps (after b9 frS) [.rbx, .rbp, .r13, .r14, .r15] := by
  decide +kernel

public theorem exit_b10 : exec b10 sibS = some (after b10 sibS, .cond c10 label_7) :=
  run_b10.trans (by rw [after_eq run_b10]; rfl)
public theorem ok_b10 : MidOk 192 8 slots (after b10 sibS) = true ∧ (after b10 sibS).mem = [] := by
  decide +kernel
public theorem exit_b11 : exec b11 (after b10 sibS) =
    some (after b11 (after b10 sibS), .cond c4.not label_12) :=
  run_b11.trans (by rw [after_eq run_b11]; rfl)
public theorem ok_b11 : MidOk 192 8 slots (after b11 (after b10 sibS)) = true ∧
    WordsW 0 16 (fun i ↦ .load 0 (112 + 8 * i) 8) (after b11 (after b10 sibS)) ∧
    (∀ w ∈ (after b11 (after b10 sibS)).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 48) ∧
    (after b11 (after b10 sibS)).reg .rbx = some (.ptr 1 8) ∧
    (after b11 (after b10 sibS)).reg .rdi = some (.ptr 0 72) ∧
    (after b11 (after b10 sibS)).reg .r12 = some (.load 1 0 8) ∧
    (after b11 (after b10 sibS)).reg .r15 = some (.reg .rbp) ∧
    Keeps (after b11 (after b10 sibS)) [.r13, .r14] := by
  decide +kernel

public theorem exit_b5 : exec b5 frS =
    some (after b5 frS, .call NativeRustcVmX64.Vm.HashPair.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 192 0 slots (after b5 frS) = true ∧
    (∀ w ∈ (after b5 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b5 frS).reg .rsi = some (.ptr 0 16) ∧ (after b5 frS).reg .rdx = some (.reg .rbx) ∧
    Keeps (after b5 frS) [.rdi, .r12, .r13, .r14, .r15] := by
  decide +kernel
public theorem exit_b12 : exec b12 frS =
    some (after b12 frS, .call NativeRustcVmX64.Vm.HashPair.entryLabel) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 192 0 slots (after b12 frS) = true ∧
    (∀ w ∈ (after b12 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b12 frS).reg .rsi = some (.reg .rbx) ∧ (after b12 frS).reg .rdx = some (.ptr 0 16) ∧
    Keeps (after b12 frS) [.rdi, .r12, .r13, .r14, .r15] := by
  decide +kernel

public theorem exit_b6 : exec b6 frS = some (after b6 frS, .cond c6 label_14) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem ok_b6 : MidOk 192 8 slots (after b6 frS) = true ∧ (after b6 frS).mem = [] ∧
    (after b6 frS).reg .rsi = some (.load 0 64 8) ∧
    Keeps (after b6 frS) [.r12, .r13, .r14, .r15] := by
  decide +kernel
public theorem exit_b13 : exec b13 frS = some (after b13 frS, .cond c13 label_7) :=
  run_b13.trans (by rw [after_eq run_b13]; rfl)
public theorem ok_b13 : MidOk 192 8 slots (after b13 frS) = true ∧ (after b13 frS).mem = [] ∧
    (after b13 frS).reg .rsi = some (.load 0 64 8) ∧
    Keeps (after b13 frS) [.r12, .r13, .r14, .r15] := by
  decide +kernel

public theorem exit_b14 : exec b14 writeS = some (after b14 writeS, .cond c14 label_3) :=
  run_b14.trans (by rw [after_eq run_b14]; rfl)
public theorem ok_b14 : MidOk 192 8 slots (after b14 writeS) = true ∧
    WordW 1 0 (.bin .shr .W64 (.reg .r12) (.lit 1)) (after b14 writeS) ∧
    WordsW 1 8 (fun i ↦ .load 0 (72 + 8 * i) 8) (after b14 writeS) ∧
    (∀ w ∈ (after b14 writeS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    (after b14 writeS).reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    (after b14 writeS).reg .r14 = some (.ptr 1 48) ∧
    (after b14 writeS).reg .rdx = some (.load 0 56 8) ∧
    Keeps (after b14 writeS) [.rsi, .r15] := by
  decide +kernel

public theorem exit_b15 : exec b15 frS = some (after b15 frS, .jump label_8) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem exit_b16 : exec b16 frS = some (after b16 frS, .jump label_8) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem exit_b17 : exec b17 frS = some (after b17 frS, .fall) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem exit_b18s : exec b18 (after b15 frS) =
    some (after b18 (after b15 frS), .ret (.load 0 192 8)) :=
  run_b18s.trans (by rw [after_eq run_b18s])
public theorem exit_b18f : exec b18 (after b16 frS) =
    some (after b18 (after b16 frS), .ret (.load 0 192 8)) :=
  run_b18f.trans (by rw [after_eq run_b18f])
public theorem exit_b18z : exec b18 (after b17 frS) =
    some (after b18 (after b17 frS), .ret (.load 0 192 8)) :=
  run_b18z.trans (by rw [after_eq run_b18z])
public theorem end_s : EndOk (after b18 (after b15 frS)) (.lit 1) (.reg .r13) := by decide +kernel
public theorem end_f : EndOk (after b18 (after b16 frS)) (.lit 0) (.reg .r13) := by decide +kernel
public theorem end_z : EndOk (after b18 (after b17 frS)) (.reg .rax) (.lit 0) := by decide +kernel

end NativeRustcVmX64.Sumcheck.ClimbLevel
