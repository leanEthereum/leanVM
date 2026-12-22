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

Region 0 is the 208-byte frame below the entry's RSP and the return address (`F = 208`: RSP at
offset `8` in the body, a callee's return address at `0`, the pushed registers from `160`). The
body keeps in it the output's address at `16`, the `TState`'s at `24`, the `Rows` it builds at
`32` (48 bytes), root `i`'s height at `80` and row at `88`, its digest's words `3` to `0` at `96`
to `120`, and the leaf hash `keccak256_words` writes at `128` (32 bytes).

Region 1, where a block reaches memory outside the frame, is:

- `entryS` (`b0`, the prologue): the `TState` at RSI, its root count at `720`;
- `rootS`, `root3S` (`b1`, `b3`): root `i`, 56 bytes at `RSI + 56 i + 384` (the aliases);
- `qS` (`b5`): query `j`, at `R12 + R13`;
- `outS` (`b8`, `b25`, `b34`): the output (48 bytes);
- `tS` (`b12`, `b13`): the `TState` at RDI, the proof's cursor at `368`, `376`;
- `posS` (`b16`): position `k`, at `RBX + 8 R8`;
- `nodeS` (`b17`): node `k` of the first level, 40 bytes at `RBX + 8 R14 - 8`;
- `digS` (`b29` to `b32`): node `j` of the top level, 40 bytes at `RDX + RSI - 32`.

The other blocks (`regS`) use the frame only. Each `ok_b<n>` says what a block leaves: the frame
kept (`ProOk`, `MidOk`, `EpiOk`), its writes, its registers (`RegsAre`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame's slots: the pushed registers. -/
def slots : Slots := [(200, .rbp), (192, .r15), (184, .r14), (176, .r13), (168, .r12), (160, .rbx)]

/-- `a + b`. -/
def addR (a b : Reg64) : Sym := .bin .add .W64 (.reg a) (.reg b)

/-- `a + s · b`. -/
def addM (a b : Reg64) (s : Nat) : Sym := .bin .add .W64 (.reg a) (.bin .mul .W64 (.reg b) (.lit s))

def entryS : SState := init [216, 728] [(.rsp, .ptr 0 208), (.rsi, .ptr 1 0)]
def regS : SState := init [216] [(.rsp, .ptr 0 8)]
def rootS : SState := init [216, 56] [(.rsp, .ptr 0 8)] (aliases := [(addM .rsi .rdx 56, (1, -384))])
def root3S : SState := init [216, 56] [(.rsp, .ptr 0 8)] (aliases := [(addR .rsi .rax, (1, -384))])
def qS : SState := init [216, 8] [(.rsp, .ptr 0 8)] (aliases := [(addR .r12 .r13, (1, 0))])
def out8S : SState := init [216, 48] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
def outS : SState := init [216, 48] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)]
def tS : SState := init [216, 728] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
def posS : SState := init [216, 8] [(.rsp, .ptr 0 8)] (aliases := [(addM .rbx .r8 8, (1, 0))])
def nodeS : SState := init [216, 40] [(.rsp, .ptr 0 8)] (aliases := [(addM .rbx .r14 8, (1, 8))])
def digS : SState := init [216, 40] [(.rsp, .ptr 0 8)] (aliases := [(addR .rdx .rsi, (1, 32))])

/-- The registers after a block: those of `known` their values, the others but `junk` their
atoms. -/
def RegsAre (S : SState) (known : List (Reg64 × Sym)) (junk : List Reg64) : Bool :=
  allRegs.all fun r ↦ junk.contains r || S.reg r == some ((known.lookup r).getD (.reg r))

/-- `x ≥ y` as `setae` leaves it in a byte. -/
def setae (x y : Sym) : Sym := .ite (.not (.cmp .ult .W64 x y)) (.lit 1) (.lit 0)

/-- The root count. -/
def nRoots : Sym := .load 1 720 8

/-- `b0`'s test: the root count at least `7`, or `i` at least the count. -/
def c0 : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 nRoots (setae (.reg .rdx) nRoots))
    (.bin .merge .W8 (.reg .rcx) (setae nRoots (.lit 7)))) (.lit 0))

/-- `b28`'s `40 · RDX`. -/
def fortyR : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.reg .rdx) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.reg .rdx) (.lit 3)) (.lit 4))

/-- `b28`'s address of the top level's nodes, `32` past their start. -/
def topR : Sym :=
  .bin .add .W64 (.lit 1840)
    (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.bin .and .W32 (.reg .r13) (.lit 1)) (.lit 9040)))

/-- `b21`'s test of the level's parity. -/
def evenL : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r12) (.lit 1)) (.lit 0)

/-- `b11`'s byte count of the rows. -/
def rowsN : Sym := .bin .mul .W64 (.bin .mul .W64 (.load 0 88 8) (.lit 8)) (.reg .rax)

end

public section

theorem RegsAre.reg {S : SState} {known : List (Reg64 × Sym)} {junk : List Reg64}
    (h : RegsAre S known junk = true) {r : Reg64} (hr : junk.contains r = false) :
    S.reg r = some ((known.lookup r).getD (.reg r)) := by
  simp only [RegsAre, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact (h r (mem_allRegs r)).resolve_left (by simp [hr])

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 208 := by decide

theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 rootS
sym_block run_b2 := exec b2 regS
sym_block run_b3 := exec b3 root3S
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 qS
sym_block run_b6 := exec b6 regS
sym_block run_b7 := exec b7 regS
sym_block run_b8 := exec b8 out8S
sym_block run_b9 := exec b9 regS
sym_block run_b10 := exec b10 regS
sym_block run_b11 := exec b11 regS
sym_block run_b12 := exec b12 tS
sym_block run_b13 := exec b13 tS
sym_block run_b14 := exec b14 regS
sym_block run_b15 := exec b15 regS
sym_block run_b16 := exec b16 posS
sym_block run_b17 := exec b17 nodeS
sym_block run_b18 := exec b18 regS
sym_block run_b19 := exec b19 regS
sym_block run_b20 := exec b20 regS
sym_block run_b21 := exec b21 regS
sym_block run_b22 := exec b22 regS
sym_block run_b23 := exec b23 regS
sym_block run_b24 := exec b24 regS
sym_block run_b25 := exec b25 outS
sym_block run_b26 := exec b26 regS
sym_block run_b27 := exec b27 regS
sym_block run_b28 := exec b28 regS
sym_block run_b29 := exec b29 digS
sym_block run_b30 := exec b30 digS
sym_block run_b31 := exec b31 digS
sym_block run_b32 := exec b32 digS
sym_block run_b33 := exec b33 regS
sym_block run_b34 := exec b34 outS

/-! ## The entry: the root's checks, the frame's words -/

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond c0 label_7) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)
public theorem ok_b0 : ProOk 208 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0) ∧
    RegsAre (after b0 entryS) [(.rsi, .ptr 1 0), (.r12, .reg .rcx)] [.rsp, .rax, .rcx] = true := by
  decide +kernel
public theorem exit_b1 : exec b1 rootS = some (after b1 rootS,
    .cond (.cmp .ult .W64 (.load 1 40 8) (.load 1 48 8)) label_7) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 208 8 slots (after b1 rootS) = true ∧ (after b1 rootS).mem = [] ∧
    RegsAre (after b1 rootS) [(.rax, .bin .mul .W64 (.reg .rdx) (.lit 56)), (.rcx, .load 1 48 8),
      (.rbp, .load 1 40 8), (.r14, .bin .sub .W64 (.load 1 40 8) (.load 1 48 8))] [.rsp] = true := by
  decide +kernel
public theorem exit_b2 : exec b2 regS = some (after b2 regS,
    .cond (.not (.cmp .ult .W64 (.reg .rbp) (.lit 65))) label_7) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 208 8 slots (after b2 regS) = true ∧ (after b2 regS).mem = [] ∧
    RegsAre (after b2 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b3 : exec b3 root3S = some (after b3 root3S,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)) label_8) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : MidOk 208 8 slots (after b3 root3S) = true ∧
    (∀ w ∈ (after b3 root3S).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 128 ∧
      (w.off + w.n ≤ 32 ∨ 80 ≤ w.off)) ∧
    WordW 0 16 (.reg .rdi) (after b3 root3S) ∧ WordW 0 24 (.reg .rsi) (after b3 root3S) ∧
    WordW 0 80 (.load 1 32 8) (after b3 root3S) ∧ WordW 0 88 (.reg .rcx) (after b3 root3S) ∧
    WordW 0 96 (.load 1 24 8) (after b3 root3S) ∧ WordW 0 104 (.load 1 16 8) (after b3 root3S) ∧
    WordW 0 112 (.load 1 8 8) (after b3 root3S) ∧ WordW 0 120 (.load 1 0 8) (after b3 root3S) ∧
    RegsAre (after b3 root3S) [(.rax, .load 1 32 8), (.rbx, .reg .r9), (.rcx, .load 1 24 8),
      (.r15, .reg .r8)] [.rsp] = true := by
  decide +kernel

/-! ## The distinct positions -/

public theorem exit_b4 : exec b4 regS = some (after b4 regS, .fall) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 208 8 slots (after b4 regS) = true ∧ (after b4 regS).mem = [] ∧
    RegsAre (after b4 regS) [(.rax, .lit 0), (.r13, .lit 0),
      (.r15, .bin .shl .W64 (.reg .r15) (.lit 3))] [.rsp] = true := by
  decide +kernel
public theorem exit_b5 : exec b5 qS = some (after b5 qS,
    .call NativeRustcVmX64.Vm.TranscriptInsD.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 208 0 slots (after b5 qS) = true ∧
    (∀ w ∈ (after b5 qS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    RegsAre (after b5 qS) [(.rdx, .load 1 0 8), (.rsi, .reg .rax), (.rdi, .reg .rbx)]
      [.rsp] = true := by
  decide +kernel
public theorem exit_b6 : exec b6 regS = some (after b6 regS,
    .cond (.not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .r13)))) label_5) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : MidOk 208 8 slots (after b6 regS) = true ∧ (after b6 regS).mem = [] ∧
    RegsAre (after b6 regS) [(.r13, .bin .add .W64 (.lit 8) (.reg .r13))] [.rsp] = true := by
  decide +kernel
public theorem exit_b7 : exec b7 regS = some (after b7 regS, .jump label_9) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : MidOk 208 8 slots (after b7 regS) = true ∧ (after b7 regS).mem = [] ∧
    RegsAre (after b7 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b10 : exec b10 regS = some (after b10 regS, .fall) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : MidOk 208 8 slots (after b10 regS) = true ∧ (after b10 regS).mem = [] ∧
    RegsAre (after b10 regS) [(.rax, .lit 0)] [.rsp] = true := by
  decide +kernel

/-! ## The exits -/

public theorem exit_b8 : exec b8 out8S = some (after b8 out8S, .fall) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : MidOk 208 8 slots (after b8 out8S) = true ∧
    (∀ w ∈ (after b8 out8S).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧ WordW 1 0 (.lit 0) (after b8 out8S) := by
  decide +kernel
public theorem exit_b9 : exec b9 regS = some (after b9 regS, .ret (.load 0 208 8)) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : EpiOk 208 slots (after b9 regS) = true ∧ (after b9 regS).mem = [] := by
  decide +kernel
public theorem exit_b25 : exec b25 outS = some (after b25 outS, .jump label_22) :=
  run_b25.trans (by rw [after_eq run_b25])
public theorem ok_b25 : MidOk 208 8 slots (after b25 outS) = true ∧
    (∀ w ∈ (after b25 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧ WordW 1 0 (.lit 0) (after b25 outS) := by
  decide +kernel
public theorem exit_b34 : exec b34 outS = some (after b34 outS, .jump label_22) :=
  run_b34.trans (by rw [after_eq run_b34])
public theorem ok_b34 : MidOk 208 8 slots (after b34 outS) = true ∧
    (∀ w ∈ (after b34 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 48) ∧
    WordW 1 0 (.load 0 32 8) (after b34 outS) ∧ WordW 1 8 (.load 0 40 8) (after b34 outS) ∧
    WordW 1 16 (.load 0 48 8) (after b34 outS) ∧ WordW 1 24 (.load 0 56 8) (after b34 outS) ∧
    WordW 1 32 (.load 0 64 8) (after b34 outS) ∧ WordW 1 40 (.load 0 72 8) (after b34 outS) := by
  decide +kernel

/-! ## The rows read from the back -/

public theorem exit_b11 : exec b11 regS = some (after b11 regS,
    .cond (.cmp .mulC .W64 (.bin .mul .W64 (.load 0 88 8) (.lit 8)) (.reg .rax)) label_21) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem ok_b11 : MidOk 208 8 slots (after b11 regS) = true ∧ (after b11 regS).mem = [] ∧
    RegsAre (after b11 regS) [(.rax, rowsN), (.rcx, .load 0 16 8), (.rdi, .load 0 24 8),
      (.r9, .load 0 88 8), (.r15, .reg .rax)] [.rsp, .rdx] = true := by
  decide +kernel
public theorem exit_b12 : exec b12 tS = some (after b12 tS,
    .cond (.cmp .ult .W64 (.load 1 376 8) (.reg .rax)) label_21) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 208 8 slots (after b12 tS) = true ∧ (after b12 tS).mem = [] ∧
    RegsAre (after b12 tS) [(.rsi, .load 1 376 8), (.rdi, .ptr 1 0)] [.rsp] = true := by
  decide +kernel
public theorem exit_b13 : exec b13 tS = some (after b13 tS,
    .cond (.and (.not (.cmp .ult .W64 (.reg .r15) (.lit 226)))
      (.not (.cmp .eq .W64 (.reg .r15) (.lit 226)))) label_21) :=
  run_b13.trans (by rw [after_eq run_b13])
public theorem ok_b13 : MidOk 208 8 slots (after b13 tS) = true ∧
    (∀ w ∈ (after b13 tS).mem, w.r = 1 ∧ 376 ≤ w.off ∧ w.off + w.n ≤ 384) ∧
    WordW 1 376 (.bin .sub .W64 (.reg .rsi) (.reg .rax)) (after b13 tS) ∧
    RegsAre (after b13 tS) [(.rdx, .reg .r15), (.rsi, .bin .sub .W64 (.reg .rsi) (.reg .rax)),
      (.rdi, .ptr 1 0), (.r8, .load 1 368 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b14 : exec b14 regS = some (after b14 regS,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)) label_15) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 : MidOk 208 8 slots (after b14 regS) = true ∧
    (∀ w ∈ (after b14 regS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 80) ∧
    WordW 0 32 (addR .rsi .r8) (after b14 regS) ∧ WordW 0 40 (.reg .rax) (after b14 regS) ∧
    WordW 0 48 (.reg .rbx) (after b14 regS) ∧ WordW 0 56 (.reg .rdx) (after b14 regS) ∧
    WordW 0 64 (.reg .r9) (after b14 regS) ∧ WordW 0 72 (.reg .r14) (after b14 regS) ∧
    RegsAre (after b14 regS) [(.r8, addR .rsi .r8)] [.rsp] = true := by
  decide +kernel

/-! ## The leaves -/

public theorem exit_b15 : exec b15 regS = some (after b15 regS, .fall) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : MidOk 208 8 slots (after b15 regS) = true ∧ (after b15 regS).mem = [] ∧
    RegsAre (after b15 regS) [(.r8, .lit 0), (.r14, .lit 227)] [.rsp] = true := by
  decide +kernel
public theorem exit_b16 : exec b16 posS = some (after b16 posS,
    .call NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.entryLabel) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : MidOk 208 0 slots (after b16 posS) = true ∧
    (∀ w ∈ (after b16 posS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    RegsAre (after b16 posS) [(.rcx, .ptr 0 32), (.rdx, .bin .mul .W64 (.reg .rbp) (.lit 8)),
      (.rsi, .reg .rbp), (.rdi, .ptr 0 128), (.r12, .bin .add .W64 (.reg .r8) (.lit 1)),
      (.r13, .load 1 0 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b17 : exec b17 nodeS = some (after b17 nodeS,
    .cond (.not (.cmp .eq .W64 (.reg .r15) (.reg .r12))) label_14) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : MidOk 208 8 slots (after b17 nodeS) = true ∧
    (∀ w ∈ (after b17 nodeS).mem, w.r = 1 ∧ w.off + w.n ≤ 40) ∧
    WordW 1 0 (.reg .r13) (after b17 nodeS) ∧ WordW 1 8 (.load 0 128 8) (after b17 nodeS) ∧
    WordW 1 16 (.load 0 136 8) (after b17 nodeS) ∧ WordW 1 24 (.load 0 144 8) (after b17 nodeS) ∧
    WordW 1 32 (.load 0 152 8) (after b17 nodeS) ∧
    RegsAre (after b17 nodeS) [(.rdx, .reg .r15), (.r8, .reg .r12),
      (.r14, .bin .add .W64 (.lit 5) (.reg .r14))] [.rsp, .rax, .rcx] = true := by
  decide +kernel

/-! ## The levels -/

public theorem exit_b18 : exec b18 regS = some (after b18 regS,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 80 8) (.load 0 80 8)) (.lit 0)) label_23) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : MidOk 208 8 slots (after b18 regS) = true ∧ (after b18 regS).mem = [] ∧
    RegsAre (after b18 regS) [(.r13, .load 0 80 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b19 : exec b19 regS = some (after b19 regS, .fall) :=
  run_b19.trans (by rw [after_eq run_b19])
public theorem ok_b19 : MidOk 208 8 slots (after b19 regS) = true ∧ (after b19 regS).mem = [] ∧
    RegsAre (after b19 regS) [(.rcx, .load 0 16 8), (.rdi, .load 0 24 8), (.r12, .lit 0),
      (.r14, .bin .add .W64 (.reg .rbx) (.lit 1808)),
      (.r15, .bin .add .W64 (.reg .rbx) (.lit 10848))] [.rsp] = true := by
  decide +kernel
public theorem exit_b20 : exec b20 regS = some (after b20 regS,
    .cond (.not (.cmp .ult .W64 (.reg .rdx) (.lit 227))) label_21) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem ok_b20 : MidOk 208 8 slots (after b20 regS) = true ∧ (after b20 regS).mem = [] ∧
    RegsAre (after b20 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b21 : exec b21 regS = some (after b21 regS,
    .call NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel) :=
  run_b21.trans (by rw [after_eq run_b21])
public theorem ok_b21 : MidOk 208 0 slots (after b21 regS) = true ∧
    (∀ w ∈ (after b21 regS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    RegsAre (after b21 regS) [(.rcx, .ite evenL (.reg .r15) (.reg .r14)),
      (.rsi, .ite evenL (.reg .r14) (.reg .r15))] [.rsp] = true := by
  decide +kernel
public theorem exit_b22 : exec b22 regS = some (after b22 regS,
    .cond (.not (.cmp .eq .W64 (.reg .rax) (.lit 1))) label_21) :=
  run_b22.trans (by rw [after_eq run_b22])
public theorem ok_b22 : MidOk 208 8 slots (after b22 regS) = true ∧ (after b22 regS).mem = [] ∧
    RegsAre (after b22 regS) [(.rcx, .load 0 16 8), (.rdi, .load 0 24 8)] [.rsp] = true := by
  decide +kernel
public theorem exit_b23 : exec b23 regS = some (after b23 regS,
    .cond (.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 1)))) label_17) :=
  run_b23.trans (by rw [after_eq run_b23])
public theorem ok_b23 : MidOk 208 8 slots (after b23 regS) = true ∧ (after b23 regS).mem = [] ∧
    RegsAre (after b23 regS) [(.r12, .bin .add .W64 (.reg .r12) (.lit 1))] [.rsp] = true := by
  decide +kernel
public theorem exit_b24 : exec b24 regS = some (after b24 regS,
    .cond (.or (.cmp .ult .W64 (.reg .rdx) (.lit 226)) (.cmp .eq .W64 (.reg .rdx) (.lit 226)))
      label_24) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem ok_b24 : MidOk 208 8 slots (after b24 regS) = true ∧ (after b24 regS).mem = [] ∧
    RegsAre (after b24 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b26 : exec b26 regS = some (after b26 regS, .fall) :=
  run_b26.trans (by rw [after_eq run_b26])
public theorem ok_b26 : MidOk 208 8 slots (after b26 regS) = true ∧ (after b26 regS).mem = [] ∧
    RegsAre (after b26 regS) [(.rcx, .load 0 16 8)] [.rsp] = true := by
  decide +kernel

/-! ## The top's check -/

public theorem exit_b27 : exec b27 regS = some (after b27 regS,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)) label_31) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem ok_b27 : MidOk 208 8 slots (after b27 regS) = true ∧ (after b27 regS).mem = [] ∧
    RegsAre (after b27 regS) [] [.rsp] = true := by
  decide +kernel
public theorem exit_b28 : exec b28 regS = some (after b28 regS, .fall) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b28 : MidOk 208 8 slots (after b28 regS) = true ∧ (after b28 regS).mem = [] ∧
    RegsAre (after b28 regS) [(.rax, fortyR), (.rdx, topR), (.rsi, .lit 0),
      (.r13, .bin .and .W32 (.reg .r13) (.lit 1))] [.rsp] = true := by
  decide +kernel
public theorem exit_b29 : exec b29 digS = some (after b29 digS,
    .cond (.not (.cmp .eq .W64 (.load 1 8 8) (.load 0 120 8))) label_21) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem exit_b30 : exec b30 digS = some (after b30 digS,
    .cond (.not (.cmp .eq .W64 (.load 1 16 8) (.load 0 112 8))) label_21) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem exit_b31 : exec b31 digS = some (after b31 digS,
    .cond (.not (.cmp .eq .W64 (.load 1 24 8) (.load 0 104 8))) label_21) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem exit_b32 : exec b32 digS = some (after b32 digS,
    .cond (.not (.cmp .eq .W64 (.load 1 32 8) (.load 0 96 8))) label_21) :=
  run_b32.trans (by rw [after_eq run_b32])
public theorem ok_b29 : MidOk 208 8 slots (after b29 digS) = true ∧ (after b29 digS).mem = [] ∧
    RegsAre (after b29 digS) [] [.rsp, .rdi] = true := by
  decide +kernel
public theorem ok_b30 : MidOk 208 8 slots (after b30 digS) = true ∧ (after b30 digS).mem = [] ∧
    RegsAre (after b30 digS) [] [.rsp, .rdi] = true := by
  decide +kernel
public theorem ok_b31 : MidOk 208 8 slots (after b31 digS) = true ∧ (after b31 digS).mem = [] ∧
    RegsAre (after b31 digS) [] [.rsp, .rdi] = true := by
  decide +kernel
public theorem ok_b32 : MidOk 208 8 slots (after b32 digS) = true ∧ (after b32 digS).mem = [] ∧
    RegsAre (after b32 digS) [] [.rsp, .rdi] = true := by
  decide +kernel
public theorem exit_b33 : exec b33 regS = some (after b33 regS,
    .cond (.not (.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.lit 40) (.reg .rsi)))) label_26) :=
  run_b33.trans (by rw [after_eq run_b33])
public theorem ok_b33 : MidOk 208 8 slots (after b33 regS) = true ∧ (after b33 regS).mem = [] ∧
    RegsAre (after b33 regS) [(.rsi, .bin .add .W64 (.lit 40) (.reg .rsi))] [.rsp] = true := by
  decide +kernel

end NativeRustcVmX64.Sumcheck.QueryOpenings
