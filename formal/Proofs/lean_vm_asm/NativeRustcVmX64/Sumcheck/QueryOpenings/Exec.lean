module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings
public import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfQueryOpenings.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateClimbLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TranscriptInsD.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings
public meta import NativeRustcVmX64.Sumcheck.Common

/-!
# `TState::query_openings`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the 192-byte frame below the entry's RSP and the return address (`F = 192`: RSP at
offset `8` in the body, a callee's return address at `0`, the pushed registers from `144`). The
body keeps in it the count of distinct positions at `8`, the output's address at `16`, the `Rows`
it builds at `24` (40 bytes), the `TState`'s address at `64`, root `i`'s height at `72`, its
digest's words `3` to `0` at `80` to `104`, and the leaf hash `keccak256_words` writes at `112`
(32 bytes).

Region 1, where a block reaches memory outside the frame, is:

- `entryS` (`b0`, the prologue): the `TState` at RSI, its root count at `720`;
- `rootS`, `root2S` (`b1`, `b2`): root `i`, 48 bytes at `RSI + 48 i + 384` (the aliases);
- `qS` (`b4`): query `j`, at `RBP + RBX`;
- `out8S`, `outS`, `out30S` (`b7`, `b31`, `b30`): the output (40 bytes);
- `tS` (`b10`, `b11`): the `TState` at R15, the proof's cursor at `368`, `376`;
- `posS` (`b14`): position `k`, at `R14 + 8 R8`;
- `nodeS` (`b15`): node `k` of the first level, 40 bytes at `R14 + 8 RBP - 8`;
- `digS` (`b25` to `b28`): node `j` of the top level, 40 bytes at `RCX + RDX - 32`.

The other blocks (`regS`) use the frame only. Each `ok_b<n>` says what a block leaves: the frame
kept (`ProOk`, `MidOk`, `EpiOk`), its writes, its registers (`RegsAre`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame's slots: the pushed registers. -/
def slots : Slots := [(184, .rbp), (176, .r15), (168, .r14), (160, .r13), (152, .r12), (144, .rbx)]

/-- `a + b`. -/
def addR (a b : Reg64) : Sym := .bin .add .W64 (.reg a) (.reg b)

/-- `a + s · b`. -/
def addM (a b : Reg64) (s : Nat) : Sym := .bin .add .W64 (.reg a) (.bin .mul .W64 (.reg b) (.lit s))

/-- `b1`'s `48 · RDX`, as `lea` then `shl` compute it. -/
def fortyEight : Sym := .bin .shl .W64 (addM .rdx .rdx 2) (.lit 4)

def entryS : SState := init [200, 728] [(.rsp, .ptr 0 192), (.rsi, .ptr 1 0)]
def regS : SState := init [200] [(.rsp, .ptr 0 8)]
def rootS : SState := init [200, 48] [(.rsp, .ptr 0 8)]
  (aliases := [(.bin .add .W64 (.reg .rsi) fortyEight, (1, -384))])
def root2S : SState := init [200, 48] [(.rsp, .ptr 0 8)] (aliases := [(addR .r15 .rax, (1, -384))])
def qS : SState := init [200, 8] [(.rsp, .ptr 0 8)] (aliases := [(addR .rbp .rbx, (1, 0))])
def out8S : SState := init [200, 40] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
def outS : SState := init [200, 40] [(.rsp, .ptr 0 8)] (aliases := [(.load 0 16 8, (1, 0))])
def tS : SState := init [200, 728] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
def posS : SState := init [200, 8] [(.rsp, .ptr 0 8)] (aliases := [(addM .r14 .r8 8, (1, 0))])
def nodeS : SState := init [200, 40] [(.rsp, .ptr 0 8)] (aliases := [(addM .r14 .rbp 8, (1, 8))])
def digS : SState := init [200, 40] [(.rsp, .ptr 0 8)] (aliases := [(addR .rcx .rdx, (1, 32))])

/-- The registers after a block: those of `known` their values, the others but `junk` their
atoms. -/
def RegsAre (S : SState) (known : List (Reg64 × Sym)) (junk : List Reg64) : Bool :=
  allRegs.all fun r ↦ junk.contains r || S.reg r == some ((known.lookup r).getD (.reg r))

/-- `x ≥ y` as `setae` leaves it in a byte. -/
def setae (x y : Sym) : Sym := .ite (.not (.cmp .ult .W64 x y)) (.lit 1) (.lit 0)

/-- The root count. -/
def nRoots : Sym := .load 1 720 8

/-- `b0`'s test: the root count at least `8`, or `i` at least the count. -/
def c0 : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 nRoots (setae (.reg .rdx) nRoots))
    (.bin .merge .W8 (.reg .rcx) (setae nRoots (.lit 8)))) (.lit 0))

/-- `b24`'s `40 · RDX`. -/
def fortyR : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.reg .rdx) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.reg .rdx) (.lit 3)) (.lit 4))

/-- `b24`'s address of the top level's nodes, `32` past their start. -/
def topR : Sym :=
  .bin .add .W64 (.lit 1816)
    (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.bin .and .W32 (.reg .rbp) (.lit 1)) (.lit 8920)))

/-- `b19`'s test of the level's parity. -/
def evenL : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r13) (.lit 1)) (.lit 0)

/-- `b9`'s byte count of the leaves. -/
def rowsN : Sym := .bin .mul .W64 (.bin .mul .W64 (.reg .r12) (.lit 8)) (.reg .rax)

end

public section

theorem RegsAre.reg {S : SState} {known : List (Reg64 × Sym)} {junk : List Reg64}
    (h : RegsAre S known junk = true) {r : Reg64} (hr : junk.contains r = false) :
    S.reg r = some ((known.lookup r).getD (.reg r)) := by
  simp only [RegsAre, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact (h r (mem_allRegs r)).resolve_left (by simp [hr])

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 192 := by decide

theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 rootS
sym_block run_b2 := exec b2 root2S
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 qS
sym_block run_b5 := exec b5 regS
sym_block run_b6 := exec b6 regS
sym_block run_b7 := exec b7 out8S
sym_block run_b8 := exec b8 regS
sym_block run_b9 := exec b9 regS
sym_block run_b10 := exec b10 tS
sym_block run_b11 := exec b11 tS
sym_block run_b12 := exec b12 regS
sym_block run_b13 := exec b13 regS
sym_block run_b14 := exec b14 posS
sym_block run_b15 := exec b15 nodeS
sym_block run_b16 := exec b16 regS
sym_block run_b17 := exec b17 regS
sym_block run_b18 := exec b18 regS
sym_block run_b19 := exec b19 regS
sym_block run_b20 := exec b20 regS
sym_block run_b21 := exec b21 regS
sym_block run_b22 := exec b22 regS
sym_block run_b23 := exec b23 regS
sym_block run_b24 := exec b24 regS
sym_block run_b25 := exec b25 digS
sym_block run_b26 := exec b26 digS
sym_block run_b27 := exec b27 digS
sym_block run_b28 := exec b28 digS
sym_block run_b29 := exec b29 regS
sym_block run_b30 := exec b30 outS
sym_block run_b31 := exec b31 outS
sym_block run_b32 := exec b32 regS

/-! ## The entry: the root's checks, the frame's words -/

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond c0 label_2) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)
public theorem ok_b0 : ProOk 192 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0) ∧
    RegsAre (after b0 entryS) [(.rsi, .ptr 1 0), (.rbp, .reg .rcx)] [.rsp, .rax, .rcx] = true := by
  decide +kernel
public theorem exit_b1 : exec b1 rootS = some (after b1 rootS, .cond (.not (.cmp .ult .W64 (.load 1 40 8) (.lit 65))) label_2) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 192 8 slots (after b1 rootS) = true ∧ (after b1 rootS).mem = [] ∧
    RegsAre (after b1 rootS) [(.r15, .reg .rsi), (.rax, fortyEight), (.r12, .load 1 40 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b2 : exec b2 root2S = some (after b2 root2S, .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)) label_4) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 192 8 slots (after b2 root2S) = true ∧
    (∀ w ∈ (after b2 root2S).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 112 ∧
      (w.off + w.n ≤ 24 ∨ 72 ≤ w.off)) ∧
    WordW 0 16 (.reg .rdi) (after b2 root2S) ∧
    WordW 0 72 (.load 1 32 8) (after b2 root2S) ∧
    WordW 0 80 (.load 1 24 8) (after b2 root2S) ∧
    WordW 0 88 (.load 1 16 8) (after b2 root2S) ∧
    WordW 0 96 (.load 1 8 8) (after b2 root2S) ∧
    WordW 0 104 (.load 1 0 8) (after b2 root2S) ∧
    RegsAre (after b2 root2S) [(.r14, .reg .r9), (.r13, .reg .r8), (.rax, .load 1 32 8),
      (.rcx, .load 1 24 8)] [.rsp] = true := by
  decide +kernel

/-! ## The distinct positions -/

public theorem exit_b3 : exec b3 regS = some (after b3 regS, .fall) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : MidOk 192 8 slots (after b3 regS) = true ∧ (after b3 regS).mem = [] ∧
    RegsAre (after b3 regS) [(.rax, .lit 0), (.rbx, .lit 0), (.r13, .bin .shl .W64 (.reg .r13) (.lit 3))] [.rsp] = true := by
  decide +kernel
public theorem exit_b4 : exec b4 qS = some (after b4 qS, .call NativeRustcVmX64.Vm.TranscriptInsD.entryLabel) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 192 0 slots (after b4 qS) = true ∧ (∀ w ∈ (after b4 qS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    RegsAre (after b4 qS) [(.rdx, .load 1 0 8), (.rsi, .reg .rax), (.rdi, .reg .r14)] [.rsp] = true := by
  decide +kernel
public theorem exit_b5 : exec b5 regS = some (after b5 regS, .cond (.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 8) (.reg .rbx)))) label_6) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 192 8 slots (after b5 regS) = true ∧ (after b5 regS).mem = [] ∧
    RegsAre (after b5 regS) [(.rbx, .bin .add .W64 (.lit 8) (.reg .rbx))] [.rsp] = true := by
  decide +kernel
public theorem exit_b6 : exec b6 regS = some (after b6 regS, .jump label_7) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : MidOk 192 8 slots (after b6 regS) = true ∧ (after b6 regS).mem = [] ∧
    RegsAre (after b6 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b8 : exec b8 regS = some (after b8 regS, .fall) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : MidOk 192 8 slots (after b8 regS) = true ∧ (after b8 regS).mem = [] ∧
    RegsAre (after b8 regS) [(.rax, .lit 0)] [.rsp] = true := by
  decide +kernel

/-! ## The exits -/

public theorem exit_b7 : exec b7 out8S = some (after b7 out8S, .jump label_28) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : MidOk 192 8 slots (after b7 out8S) = true ∧ (∀ w ∈ (after b7 out8S).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    WordW 1 0 (.lit 0) (after b7 out8S) := by
  decide +kernel
public theorem exit_b31 : exec b31 outS = some (after b31 outS, .fall) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem ok_b31 : MidOk 192 8 slots (after b31 outS) = true ∧ (∀ w ∈ (after b31 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    WordW 1 0 (.lit 0) (after b31 outS) := by
  decide +kernel
public theorem exit_b32 : exec b32 regS = some (after b32 regS, .ret (.load 0 192 8)) :=
  run_b32.trans (by rw [after_eq run_b32])
public theorem ok_b32 : EpiOk 192 slots (after b32 regS) = true ∧ (after b32 regS).mem = [] := by
  decide +kernel
public theorem exit_b30 : exec b30 outS = some (after b30 outS, .jump label_28) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem ok_b30 : MidOk 192 8 slots (after b30 outS) = true ∧ (∀ w ∈ (after b30 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    WordW 1 0 (.load 0 24 8) (after b30 outS) ∧
    WordW 1 8 (.load 0 32 8) (after b30 outS) ∧
    WordW 1 16 (.load 0 40 8) (after b30 outS) ∧
    WordW 1 24 (.load 0 48 8) (after b30 outS) ∧
    WordW 1 32 (.load 0 56 8) (after b30 outS) := by
  decide +kernel

/-! ## The leaves read from the back -/

public theorem exit_b9 : exec b9 regS = some (after b9 regS, .cond (.cmp .mulC .W64 (.bin .mul .W64 (.reg .r12) (.lit 8)) (.reg .rax)) label_26) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 192 8 slots (after b9 regS) = true ∧
    (∀ w ∈ (after b9 regS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16) ∧
    WordW 0 8 (.reg .rax) (after b9 regS) ∧
    RegsAre (after b9 regS) [(.rax, rowsN), (.r13, .bin .mul .W64 (.reg .r12) (.lit 8)),
      (.rdx, .reg .rax)] [.rsp] = true := by
  decide +kernel
public theorem exit_b10 : exec b10 tS = some (after b10 tS, .cond (.cmp .ult .W64 (.load 1 376 8) (.reg .rax)) label_26) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : MidOk 192 8 slots (after b10 tS) = true ∧ (after b10 tS).mem = [] ∧
    RegsAre (after b10 tS) [(.rcx, .load 1 376 8), (.r15, .ptr 1 0)] [.rsp] = true := by
  decide +kernel
public theorem exit_b11 : exec b11 tS = some (after b11 tS, .cond (.and (.not (.cmp .ult .W64 (.reg .rdx) (.lit 223)))
      (.not (.cmp .eq .W64 (.reg .rdx) (.lit 223)))) label_26) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem ok_b11 : MidOk 192 8 slots (after b11 tS) = true ∧
    (∀ w ∈ (after b11 tS).mem, w.r = 1 ∧ 376 ≤ w.off ∧ w.off + w.n ≤ 384) ∧
    WordW 1 376 (.bin .sub .W64 (.reg .rcx) (.reg .rax)) (after b11 tS) ∧
    RegsAre (after b11 tS) [(.rcx, .bin .sub .W64 (.reg .rcx) (.reg .rax)), (.r15, .ptr 1 0),
      (.rsi, .load 1 368 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b12 : exec b12 regS = some (after b12 regS, .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)) label_13) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 192 8 slots (after b12 regS) = true ∧
    (∀ w ∈ (after b12 regS).mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 72) ∧
    WordW 0 24 (addR .rcx .rsi) (after b12 regS) ∧
    WordW 0 32 (.reg .rax) (after b12 regS) ∧
    WordW 0 40 (.reg .r14) (after b12 regS) ∧
    WordW 0 48 (.reg .rdx) (after b12 regS) ∧
    WordW 0 56 (.reg .r12) (after b12 regS) ∧
    WordW 0 64 (.reg .r15) (after b12 regS) ∧
    RegsAre (after b12 regS) [(.rsi, addR .rcx .rsi)] [.rsp] = true := by
  decide +kernel

/-! ## The leaves -/

public theorem exit_b13 : exec b13 regS = some (after b13 regS, .fall) :=
  run_b13.trans (by rw [after_eq run_b13])
public theorem ok_b13 : MidOk 192 8 slots (after b13 regS) = true ∧ (after b13 regS).mem = [] ∧
    RegsAre (after b13 regS) [(.r15, .reg .r12), (.rbp, .lit 224), (.r8, .lit 0)] [.rsp] = true := by
  decide +kernel
public theorem exit_b14 : exec b14 posS = some (after b14 posS, .call NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.entryLabel) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 : MidOk 192 0 slots (after b14 posS) = true ∧ (∀ w ∈ (after b14 posS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    RegsAre (after b14 posS) [(.rcx, .ptr 0 24), (.rdx, .reg .r13), (.rsi, .reg .r15), (.rdi, .ptr 0 112),
      (.rbx, .bin .add .W64 (.reg .r8) (.lit 1)), (.r12, .load 1 0 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b15 : exec b15 nodeS = some (after b15 nodeS, .cond (.not (.cmp .eq .W64 (.load 0 8 8) (.reg .rbx))) label_12) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : MidOk 192 8 slots (after b15 nodeS) = true ∧
    (∀ w ∈ (after b15 nodeS).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    WordW 1 0 (.reg .r12) (after b15 nodeS) ∧
    WordW 1 8 (.load 0 112 8) (after b15 nodeS) ∧
    WordW 1 16 (.load 0 120 8) (after b15 nodeS) ∧
    WordW 1 24 (.load 0 128 8) (after b15 nodeS) ∧
    WordW 1 32 (.load 0 136 8) (after b15 nodeS) ∧
    RegsAre (after b15 nodeS) [(.rdx, .load 0 8 8), (.r8, .reg .rbx),
      (.rbp, .bin .add .W64 (.lit 5) (.reg .rbp))] [.rsp, .rax, .rcx] = true := by
  decide +kernel

/-! ## The levels -/

public theorem exit_b16 : exec b16 regS = some (after b16 regS, .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 72 8) (.load 0 72 8)) (.lit 0)) label_19) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : MidOk 192 8 slots (after b16 regS) = true ∧ (after b16 regS).mem = [] ∧
    RegsAre (after b16 regS) [(.rbp, .load 0 72 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b17 : exec b17 regS = some (after b17 regS, .fall) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : MidOk 192 8 slots (after b17 regS) = true ∧ (after b17 regS).mem = [] ∧
    RegsAre (after b17 regS) [(.rbx, .bin .add .W64 (.reg .r14) (.lit 1784)),
      (.r12, .bin .add .W64 (.reg .r14) (.lit 10704)), (.r13, .lit 0), (.r15, .load 0 64 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b18 : exec b18 regS = some (after b18 regS, .cond (.not (.cmp .ult .W64 (.reg .rdx) (.lit 224))) label_26) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : MidOk 192 8 slots (after b18 regS) = true ∧ (after b18 regS).mem = [] ∧
    RegsAre (after b18 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b19 : exec b19 regS = some (after b19 regS, .call NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel) :=
  run_b19.trans (by rw [after_eq run_b19])
public theorem ok_b19 : MidOk 192 0 slots (after b19 regS) = true ∧ (∀ w ∈ (after b19 regS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    RegsAre (after b19 regS) [(.rcx, .ite evenL (.reg .r12) (.reg .rbx)),
      (.rsi, .ite evenL (.reg .rbx) (.reg .r12)), (.rdi, .reg .r15)] [.rsp] = true := by
  decide +kernel
public theorem exit_b20 : exec b20 regS = some (after b20 regS, .cond (.not (.cmp .eq .W64 (.reg .rax) (.lit 1))) label_26) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem ok_b20 : MidOk 192 8 slots (after b20 regS) = true ∧ (after b20 regS).mem = [] ∧
    RegsAre (after b20 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b21 : exec b21 regS = some (after b21 regS, .cond (.not (.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.reg .r13) (.lit 1)))) label_15) :=
  run_b21.trans (by rw [after_eq run_b21])
public theorem ok_b21 : MidOk 192 8 slots (after b21 regS) = true ∧ (after b21 regS).mem = [] ∧
    RegsAre (after b21 regS) [(.r13, .bin .add .W64 (.reg .r13) (.lit 1))] [.rsp] = true := by
  decide +kernel
public theorem exit_b22 : exec b22 regS = some (after b22 regS, .cond (.and (.not (.cmp .ult .W64 (.reg .rdx) (.lit 223)))
      (.not (.cmp .eq .W64 (.reg .rdx) (.lit 223)))) label_26) :=
  run_b22.trans (by rw [after_eq run_b22])
public theorem ok_b22 : MidOk 192 8 slots (after b22 regS) = true ∧ (after b22 regS).mem = [] ∧
    RegsAre (after b22 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b23 : exec b23 regS = some (after b23 regS, .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)) label_27) :=
  run_b23.trans (by rw [after_eq run_b23])
public theorem ok_b23 : MidOk 192 8 slots (after b23 regS) = true ∧ (after b23 regS).mem = [] ∧
    RegsAre (after b23 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b24 : exec b24 regS = some (after b24 regS, .fall) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem ok_b24 : MidOk 192 8 slots (after b24 regS) = true ∧ (after b24 regS).mem = [] ∧
    RegsAre (after b24 regS) [(.rax, fortyR), (.rcx, topR), (.rdx, .lit 0),
      (.rbp, .bin .and .W32 (.reg .rbp) (.lit 1))] [.rsp] = true := by
  decide +kernel

/-! ## The top's check -/

public theorem exit_b25 : exec b25 digS = some (after b25 digS, .cond (.not (.cmp .eq .W64 (.load 1 8 8) (.load 0 104 8))) label_26) :=
  run_b25.trans (by rw [after_eq run_b25])
public theorem exit_b26 : exec b26 digS = some (after b26 digS, .cond (.not (.cmp .eq .W64 (.load 1 16 8) (.load 0 96 8))) label_26) :=
  run_b26.trans (by rw [after_eq run_b26])
public theorem exit_b27 : exec b27 digS = some (after b27 digS, .cond (.not (.cmp .eq .W64 (.load 1 24 8) (.load 0 88 8))) label_26) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem exit_b28 : exec b28 digS = some (after b28 digS, .cond (.not (.cmp .eq .W64 (.load 1 32 8) (.load 0 80 8))) label_26) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b25 : MidOk 192 8 slots (after b25 digS) = true ∧ (after b25 digS).mem = [] ∧
    RegsAre (after b25 digS) [] [.rsp, .rsi] = true := by
  decide +kernel
public theorem ok_b26 : MidOk 192 8 slots (after b26 digS) = true ∧ (after b26 digS).mem = [] ∧
    RegsAre (after b26 digS) [] [.rsp, .rsi] = true := by
  decide +kernel
public theorem ok_b27 : MidOk 192 8 slots (after b27 digS) = true ∧ (after b27 digS).mem = [] ∧
    RegsAre (after b27 digS) [] [.rsp, .rsi] = true := by
  decide +kernel
public theorem ok_b28 : MidOk 192 8 slots (after b28 digS) = true ∧ (after b28 digS).mem = [] ∧
    RegsAre (after b28 digS) [] [.rsp, .rsi] = true := by
  decide +kernel
public theorem exit_b29 : exec b29 regS = some (after b29 regS, .cond (.not (.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.lit 40) (.reg .rdx)))) label_22) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem ok_b29 : MidOk 192 8 slots (after b29 regS) = true ∧ (after b29 regS).mem = [] ∧
    RegsAre (after b29 regS) [(.rdx, .bin .add .W64 (.lit 40) (.reg .rdx))] [.rsp] = true := by
  decide +kernel

end NativeRustcVmX64.Sumcheck.QueryOpenings
