module

public import ProverAsm.Keccak.X64.HashMany.Head
public meta import ProverAsm.Keccak.X64.HashMany.Head
public import ProverAsm.Keccak.X64.HashMany.Bridge

/-!
# The whole blocks of a group of `hash_many_from_state_uninit`

The loop over a group's whole blocks (`.LBB203_21`): the inner loop (`.LBB203_22`, 17 words, the
walk unrolls it) XORs block `b` of the four inputs into the states' array (`1472(%rsp)`, lane `i`
of state `j` at `1472 + 32 i + 8 j`), the 4-way Keccak-f (`.LBB203_32`, `full_edge`) permutes it,
and the code stores the lanes back.

- `blockC`: the loop's head, block `b` (ghost 50) of the inputs (regions 10 to 13, 136 bytes each,
  bases ghosts 60 to 63), the states' lanes (ghosts 200 to 299);
- `fullC`: the 4-way Keccak-f's head;
- `backC`: after the 4-way Keccak-f.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The regions of a group's block: the frame's, then block `b` of each input. -/
def blockRs : List (Nat × Nat) := frameC.rs ++ [(60, 136), (61, 136), (62, 136), (63, 136)]

/-- The states' lanes: lane `i` of state `j` at `1472 + 32 i + 8 j`, ghost `200 + 4 i + j`. -/
def stWords : List Write :=
  (List.range 100).map fun q => ⟨9, 1472 + 8 * q, 8, .var (200 + q)⟩

/-- The group's words the code stores at its head. -/
def groupWords : List Write :=
  [⟨9, 1168, 8, .var 30⟩, ⟨9, 704, 8, .var 31⟩, ⟨9, 1176, 8, .var 32⟩]

/-- **The whole-block loop's head** (`.LBB203_21`), block `b`. -/
def blockC : Cut2 where
  i := 378
  rs := blockRs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rax, .ptr 13 0), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.rcx, .var 57), (.rdx, .var 50), (.rsi, .var 51), (.r9, .ptr 11 0), (.r10, .var 53),
    (.r11, .var 54), (.r12, .ptr 12 0), (.r13, .var 52), (.r14, .var 55), (.r15, .var 56)]
  words := frameC.words ++ slotWords ++ splatWords ++ groupWords ++
    [⟨9, 760, 8, .ptr 10 0⟩, ⟨9, 1248, 8, .var 58⟩] ++ stWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro ++ [10, 11, 12, 13]

/-- The loop's words the code spills at the loop's head: the next block, the bytes left. -/
def spillWords : List Write :=
  [⟨9, 1192, 8, .bin .add .W64 (.var 50) (.lit 1)⟩, ⟨9, 1200, 8, .var 57⟩, ⟨9, 1208, 8, .var 56⟩,
    ⟨9, 1216, 8, .var 55⟩, ⟨9, 1224, 8, .var 54⟩]

/-- The words of the loop outside the states' lanes. -/
def loopWords : List Write :=
  frameC.words ++ slotWords ++ splatWords ++ groupWords ++
    [⟨9, 760, 8, .ptr 10 0⟩, ⟨9, 1248, 8, .var 58⟩] ++ spillWords

/-- The registers of the 4-way Keccak-f's head and end, its counter RDI `r`. -/
def fullRegs (r : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rdi, .lit r), (.rcx, .ptr 2 0), (.rax, .ptr 13 0),
    (.rbx, .bin .mul .W64 (.var 3) (.lit 4)), (.rsi, .var 51), (.r9, .ptr 11 0), (.r10, .var 53),
    (.r12, .ptr 12 0), (.r13, .var 52)]

/-- **The 4-way Keccak-f's head** (`.LBB203_32`). -/
def fullC : Cut2 where
  i := 490
  rs := blockRs
  regs := fullRegs 8
  words := loopWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := blockC.ro

/-- **After the 4-way Keccak-f**, the lanes in the registers of `Full.inLoc` atoms. -/
def backC : Cut2 where
  i := 929
  rs := blockRs
  regs := fullRegs 200
  vregs := [.mm13, .mm14, .mm10, .mm6, .mm12, .mm7, .mm15, .mm8].map fun r => (r, mkLanes 8 (.vreg r))
  words := loopWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := blockC.ro

end

sym_walk wBlock := run code (jumpTable code) [490] blockC.i blockC.S

sym_walk wBack := run code (jumpTable code) [378, 232] backC.i backC.S

end ProverAsm.Keccak.X64.HashMany
