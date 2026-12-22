module

public import ProverAsm.Keccak.X64.HashMany.PartStep
public meta import ProverAsm.Keccak.X64.HashMany.PartWord

/-!
# The padding: its walks and closed checks

From the padding's head (`padW w`, `.LBB203_65`, R13 the literal `32 w`) the code XORs the padding
lane into lane `w` (YMM0) and stores it, XORs the end bit into lane 16, loads the lanes into the
loop's places (`inLoc`) and their column parities into `parReg`, sets up the next group's
registers and reaches the last block's loop (`tlC`, `.LBB203_66`). The cut there has the group's
128 bytes of `out` as a new region 11 (ghost 33), which the frame's word at `424` points to: the
loop's output (`startA`'s region 6).

- `pad_ok`: each word's one-leaf walk, its edge, its lanes (`expT`) and parities;
- `tl_ren`: the loop's start renamed into `tlC`'s regions (`πT`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The regions at the last block's loop: the partial word's, then the group's 128 bytes of `out`. -/
def tlRs : List (Nat × Nat) := pwRs ++ [(33, 128)]

/-- The registers at the last block's loop: the round constants' table and counter, the next
group's `out` (RAX), index (RDI) and bytes left (R14). -/
def tlRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rax, .bin .add .W64 (.lit 128) (.var 33)),
    (.rbx, .bin .mul .W64 (.var 3) (.lit 4)), (.rcx, .lit 8), (.rdx, .label rcLabel), (.rsi, .var 4),
    (.rdi, .bin .add .W64 (.var 30) (.lit 1)), (.r8, .var 3), (.r11, .var 31),
    (.r14, .bin .add .W64 (.lit 18446744073709551488) (.var 32))]

/-- The frame's words at the last block's loop, the word at `424` the group's `out`. -/
def tlWords : List Write :=
  (frameC.words ++ slotWords ++ splatWords ++ groupWords).map fun w =>
    if w.r == 9 && w.off == 424 then ⟨9, 424, 8, .ptr 11 0⟩ else w

/-- **The last block's loop** (`.LBB203_66`). -/
def tlC : Cut2 where
  i := 1072
  rs := tlRs
  regs := tlRegs
  words := tlWords
  bounds := frameC.bounds
  aliases := [(.ptr 9 (-8), 10, 0)]
  dirty := [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]
  labels := frameC.labels
  ro := frameC.ro
  born := [10]

/-- Lane `i` of state `j` at the loop, word `w` the partial word's: the lanes `90 + j` with the
padding lane at `w`, the end bit at `16`, the tail's lanes elsewhere. -/
def expT (w i j : Nat) : Sym :=
  let b := if i = w then .bin .xor .W64 (.var (90 + j)) padS else .var (200 + 4 * i + j)
  if i = 16 then .bin .xor .W64 (.lit 9223372036854775808) b else b

/-- The padding's walk, word `w`: one leaf, at the loop. -/
def padWalk (w : Nat) : Option (List Leaf) := run code (jumpTable code) [1072] 994 (padW w).S

/-- The padding's walk `l`, word `w`: its leaf at the loop, the edge, the lanes and parities. -/
def padOk (w : Nat) (l : List Leaf) : Bool :=
  l.all (fun lf => lf.stop == .at 1072 && lf.S == leafSt l (.at 1072)) &&
    edgeOkF 18 [] (padW w) tlC 11 (leafSt l (.at 1072)) pwLim &&
    lanesChk (leafSt l (.at 1072)) (expT w) inLoc && parChk (leafSt l (.at 1072)) (expT w) parReg

/-- `startA`'s regions in `tlC`'s: the frame, the round constants, the two masks, the last two
round constants, the group's `out`. -/
def πT : List Nat := [9, 2, 3, 4, 6, 7, 11]

end

theorem tl_ren : renOk πT tlC.S (startA 0) = true := by decide +kernel

set_option maxHeartbeats 0 in
sym_walk wPad0 := run code (jumpTable code) [1072] 994 (padW 0).S

theorem pad_ok0 : ∃ l, padWalk 0 = some l ∧ padOk 0 l = true := ⟨_, wPad0, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad1 := run code (jumpTable code) [1072] 994 (padW 1).S

theorem pad_ok1 : ∃ l, padWalk 1 = some l ∧ padOk 1 l = true := ⟨_, wPad1, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad2 := run code (jumpTable code) [1072] 994 (padW 2).S

theorem pad_ok2 : ∃ l, padWalk 2 = some l ∧ padOk 2 l = true := ⟨_, wPad2, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad3 := run code (jumpTable code) [1072] 994 (padW 3).S

theorem pad_ok3 : ∃ l, padWalk 3 = some l ∧ padOk 3 l = true := ⟨_, wPad3, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad4 := run code (jumpTable code) [1072] 994 (padW 4).S

theorem pad_ok4 : ∃ l, padWalk 4 = some l ∧ padOk 4 l = true := ⟨_, wPad4, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad5 := run code (jumpTable code) [1072] 994 (padW 5).S

theorem pad_ok5 : ∃ l, padWalk 5 = some l ∧ padOk 5 l = true := ⟨_, wPad5, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad6 := run code (jumpTable code) [1072] 994 (padW 6).S

theorem pad_ok6 : ∃ l, padWalk 6 = some l ∧ padOk 6 l = true := ⟨_, wPad6, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad7 := run code (jumpTable code) [1072] 994 (padW 7).S

theorem pad_ok7 : ∃ l, padWalk 7 = some l ∧ padOk 7 l = true := ⟨_, wPad7, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad8 := run code (jumpTable code) [1072] 994 (padW 8).S

theorem pad_ok8 : ∃ l, padWalk 8 = some l ∧ padOk 8 l = true := ⟨_, wPad8, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad9 := run code (jumpTable code) [1072] 994 (padW 9).S

theorem pad_ok9 : ∃ l, padWalk 9 = some l ∧ padOk 9 l = true := ⟨_, wPad9, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad10 := run code (jumpTable code) [1072] 994 (padW 10).S

theorem pad_ok10 : ∃ l, padWalk 10 = some l ∧ padOk 10 l = true := ⟨_, wPad10, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad11 := run code (jumpTable code) [1072] 994 (padW 11).S

theorem pad_ok11 : ∃ l, padWalk 11 = some l ∧ padOk 11 l = true := ⟨_, wPad11, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad12 := run code (jumpTable code) [1072] 994 (padW 12).S

theorem pad_ok12 : ∃ l, padWalk 12 = some l ∧ padOk 12 l = true := ⟨_, wPad12, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad13 := run code (jumpTable code) [1072] 994 (padW 13).S

theorem pad_ok13 : ∃ l, padWalk 13 = some l ∧ padOk 13 l = true := ⟨_, wPad13, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad14 := run code (jumpTable code) [1072] 994 (padW 14).S

theorem pad_ok14 : ∃ l, padWalk 14 = some l ∧ padOk 14 l = true := ⟨_, wPad14, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad15 := run code (jumpTable code) [1072] 994 (padW 15).S

theorem pad_ok15 : ∃ l, padWalk 15 = some l ∧ padOk 15 l = true := ⟨_, wPad15, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad16 := run code (jumpTable code) [1072] 994 (padW 16).S

theorem pad_ok16 : ∃ l, padWalk 16 = some l ∧ padOk 16 l = true := ⟨_, wPad16, by decide +kernel⟩

/-- **The padding's checks**, each word. -/
public theorem pad_ok : ∀ w < 17, ∃ l, padWalk w = some l ∧ padOk w l = true
  | 0, _ => pad_ok0
  | 1, _ => pad_ok1
  | 2, _ => pad_ok2
  | 3, _ => pad_ok3
  | 4, _ => pad_ok4
  | 5, _ => pad_ok5
  | 6, _ => pad_ok6
  | 7, _ => pad_ok7
  | 8, _ => pad_ok8
  | 9, _ => pad_ok9
  | 10, _ => pad_ok10
  | 11, _ => pad_ok11
  | 12, _ => pad_ok12
  | 13, _ => pad_ok13
  | 14, _ => pad_ok14
  | 15, _ => pad_ok15
  | 16, _ => pad_ok16
  | w + 17, h => absurd h (by omega)

end ProverAsm.Keccak.X64.HashMany
