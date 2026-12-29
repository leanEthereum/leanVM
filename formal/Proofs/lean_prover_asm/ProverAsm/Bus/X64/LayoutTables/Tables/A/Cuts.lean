module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts

/-!
# `tables`' phase A: the cuts

Phase A (directives 0 to 258) is `keccak_columns`, inlined. It allocates `"cnt_bc"` (`malloc(6)`, ghost 103,
region 53), builds the names' chain on the frame (its sixteen words from the frame's 456, `ColumnsIterAt`; the
`"cnt_bc"` `String` at 432), asks the chain's `size_hint` (`(136, Some(136))` at the frame's 1416) and allocates the
columns' buffer of `137` `String`s (`malloc(3288)`, ghost 104, region 53), its capacity at the frame's 1176 and
pointer at 1184, then asks `size_hint` again (the same) and pushes the names: `KECCAK_HEAD`'s 18 (each `malloc` of
its length, ghost 105, region 54, and `memcpy`), the 25 `in_{lane}`, 36 `out_{w}`, 27 `inw_{v}` and 30 `cnt_{c}`
(each `format_inner`), and `"cnt_bc"`. While it pushes, the length is the frame's 1040 (the push's state at 1032:
the length's address 1192, the length, the buffer), which the last push writes to 1192.

Offsets are the frame region's (RSP is 8 into it): the code's `N(%rsp)` is the frame's `N + 8`.

Every cut of A is B's with `.LCPI1172_0` to `.LCPI1172_2` besides (regions 50 to 52, ghosts 100 to 102), which the
chain's words come from; the blocks are regions from 53 on.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A's label regions (label, ghost, bytes): B's, then `.LCPI1172_0` to `.LCPI1172_2`. -/
def labsA : List (Label × Nat × Nat) :=
  labsB ++ [(".LCPI1172_0", 100, 32), (".LCPI1172_1", 101, 32), (".LCPI1172_2", 102, 32)]

/-- A cut of phase A at `i`: G's before the result's buffer, with A's label regions. -/
def cutA (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (blks : List (Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  cutG i regs words blks ret (buf := false) (labs := labsA)

/-- `format_inner`. -/
abbrev fmtL : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-- `<usize as Display>::fmt`. -/
abbrev usizeL : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"

/-- The template `"{}_{}"`, the prefix `"in"`, the templates `"out_{}"`, `"inw_{}"`, `"cnt_{}"`. -/
abbrev tmplPair : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.39"
abbrev inL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.284"
abbrev tmplOut : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.69"
abbrev tmplInw : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.70"
abbrev tmplCnt : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.71"

/-- `"cnt_bc"`'s `String` at the frame's 432: capacity 6, its block (ghost 103), length 6. From `aH1` on, the block
is a record's (`ARecs.pend`), no longer a region. -/
def cbW : List Write := [⟨0, 432, 8, .lit 6⟩, ⟨0, 440, 8, .var 103⟩, ⟨0, 448, 8, .lit 6⟩]

/-- The chain's sixteen words from the frame's 456 (`ColumnsIterAt`, `p` the `"in"` prefix, `q` `KECCAK_HEAD`). -/
def iterW : List Write :=
  [⟨0, 456, 8, .lit 1⟩, ⟨0, 464, 8, .lit 0⟩, ⟨0, 472, 8, .lit 30⟩, ⟨0, 480, 8, .lit 1⟩, ⟨0, 488, 8, .lit 0⟩,
    ⟨0, 496, 8, .lit 27⟩, ⟨0, 504, 8, .lit 1⟩, ⟨0, 512, 8, .label inL⟩, ⟨0, 520, 8, .lit 2⟩, ⟨0, 528, 8, .lit 0⟩,
    ⟨0, 536, 8, .lit 25⟩, ⟨0, 544, 8, .label keccakHeadLabel⟩,
    ⟨0, 552, 8, .bin .add .W64 (.label keccakHeadLabel) (.lit 288)⟩, ⟨0, 560, 8, .lit 1⟩, ⟨0, 568, 8, .lit 0⟩,
    ⟨0, 576, 8, .lit 36⟩]

/-- `size_hint`'s result at the frame's 1416, `(136, Some(136))`: a walk after it starts with these words. -/
def hintW : List Write := [⟨0, 1416, 8, .lit 136⟩, ⟨0, 1424, 8, .lit 1⟩, ⟨0, 1432, 8, .lit 136⟩]

/-- The columns' capacity, `size_hint`'s upper bound plus one. -/
def capS : Sym := .lit 137

/-- The columns' header: capacity `capS` at the frame's 1176, the buffer (region 53) at 1184, length 0 at 1192. -/
def colW : List Write := [⟨0, 1176, 8, capS⟩, ⟨0, 1184, 8, .ptr 53 0⟩, ⟨0, 1192, 8, .lit 0⟩]

/-- The push's state with `n` names pushed: at the frame's 1032 the length's address (1192), the length, the buffer;
the pointers to it at 56 and 24, and to that at 280. -/
def pushW (n : Nat) : List Write :=
  [⟨0, 1032, 8, .ptr 0 1192⟩, ⟨0, 1040, 8, .lit n⟩, ⟨0, 1048, 8, .ptr 53 0⟩, ⟨0, 56, 8, .ptr 0 1032⟩,
    ⟨0, 24, 8, .ptr 0 56⟩, ⟨0, 280, 8, .ptr 0 24⟩]

/-- The words every cut of the pushes has. -/
def baseW (n : Nat) : List Write := cbW ++ colW ++ pushW n

/-- A cut of A before directive 57 stores the result's address at the frame's 1376: `cutA` without that word. -/
def cutA0 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (blks : List (Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  { cutA i regs words blks ret with words :=
      (cutA i regs words blks ret).words.filter fun w => !(w.r == 0 && w.off == 1376) }

/-! ## The entry -/

/-- The entry's label regions (label, bytes): the GOT slots, `E::ONE`, `.LCPI1172_22`, `.Lanon….106`, then A's;
region `3 + j` is the `j`th, as `cutG`'s from region 7 on. -/
def labsEnt : List (Label × Nat) :=
  gotLabs gotSyms ++ [(oneLabel, 24), (constLabel, 32), (eightLabel, 24)] ++ labsA.map fun q => (q.1, q.2.2)

/-- The entry's label regions' words: the GOT slots' (regions 3 to 6) and G's three (`labWG`, regions 7 to 9). -/
def lwEnt : List Write := gotWords 2 gotSyms ++ labWG

/-- The entry: the frame, the result (RDI, 24 bytes), an empty region at `0` (ghost 99, the cuts' result's buffer
before it is there, born), the label regions `labsEnt`, all read-only. -/
def entA0 : Cut2 := Cut2.entry 2064 [(5, 24), (99, 0)] labsEnt lwEnt 0 ((List.range labsEnt.length).map (3 + ·))

/-- `entA0` with its empty region born, as the cuts' result's buffer is. -/
def entA : Cut2 := { entA0 with born := [2] }

/-- The entry's ghosts for a cut of A: the empty region's (22 from 99), the label regions' (`E::ONE`'s, ... from
`18 + j`). -/
def σEnt : List (Nat × Sym) :=
  [(22, .var 99), (45, .var 22), (46, .var 23), (47, .var 24)] ++ labsA.zipIdx.map fun (q, j) => (q.2.1, .var (25 + j))

/-- Directive 8, after the pushes: RDI the result; `malloc(6)` returns to 11. -/
def aE : Cut2 := cutA0 8 [(.rdi, .ptr 1 0)] [] (ret := 11)

/-! ## The entry to the second `size_hint` -/

/-- After `malloc(6)`: RAX its result (ghost 103), the result's address in R15; `handle_error` returns to 4235. -/
def aM0 : Cut2 := cutA0 11 [(.r15, .ptr 1 0), (.rax, .var 103)] [] (ret := 4235)

/-- `"cnt_bc"`'s block (region 53); `size_hint` returns to 40. -/
def aB0 : Cut2 := cutA0 13 [(.r15, .ptr 1 0), (.rax, .ptr 53 0)] [] [(103, 6)] (ret := 40)

/-- After `size_hint`: its result at the frame's 1416, the chain at 456; `malloc(3288)` returns to 63. -/
def aH1 : Cut2 := cutA0 40 [(.r15, .ptr 1 0), (.r14, .ptr 0 456), (.r13, .label keccakHeadLabel)]
  (cbW ++ iterW) [] (ret := 63)

/-- After `malloc(3288)`: RAX its result (ghost 104); `handle_error` returns to 55. -/
def aM1 : Cut2 := cutA 63 [(.r14, .ptr 0 456), (.r13, .label keccakHeadLabel), (.rbp, capS),
  (.r12, .lit 3288), (.rax, .var 104)] (cbW ++ iterW) [] (ret := 55)

/-- The columns' buffer (region 53); `size_hint` returns to 79. -/
def aB1 : Cut2 := cutA 72 [(.r14, .ptr 0 456), (.r13, .label keccakHeadLabel), (.rbp, capS),
  (.r15, .ptr 53 0)] (cbW ++ iterW) [(104, 3288)] (ret := 79)

/-- After the second `size_hint`: the columns' header written. -/
def aH2 : Cut2 := cutA 79 [(.r14, .ptr 0 456), (.r13, .label keccakHeadLabel), (.rbp, capS),
  (.r15, .ptr 53 0)] (cbW ++ colW ++ iterW) [(104, 3288)]

/-! ## `KECCAK_HEAD`'s names -/

/-- Name `j`'s loop head (directive 102): RBP `8 + 16 j`, `KECCAK_HEAD` in R13, `memcpy` in R12; `malloc` returns
to 107. -/
def aN (j : Nat) : Cut2 := cutA 102 [(.rbp, .lit (8 + 16 * j)), (.r13, .label keccakHeadLabel),
  (.r12, .label "memcpy")] (baseW j) [(104, 3288)] (ret := 107)

/-- Name `j`'s length. -/
def nameLen (j : Nat) : Nat := ((keccakHeadNames.getD j ("", [])).2).length

/-- Name `j`'s label. -/
def nameLab (j : Nat) : Label := (keccakHeadNames.getD j ("", [])).1

/-- The registers of name `j`'s loop after its `malloc`. -/
def aNR (j : Nat) : List (Reg64 × Sym) :=
  [(.rbp, .lit (8 + 16 * j)), (.r13, .label keccakHeadLabel), (.r12, .label "memcpy"),
    (.r15, .label (nameLab j)), (.rbx, .lit (nameLen j))]

/-- After name `j`'s `malloc`: RAX its result (ghost 105); `handle_error` returns to 4230. -/
def aNM (j : Nat) : Cut2 := cutA 107 (aNR j ++ [(.rax, .var 105)]) (baseW j) [(104, 3288)] (ret := 4230)

/-- Name `j`'s block (region 54); `memcpy` returns to 114. -/
def aNB (j : Nat) : Cut2 := cutA 109 (aNR j ++ [(.rax, .ptr 54 0)]) (baseW j)
  [(104, 3288), (105, nameLen j)] (ret := 114)

/-- After name `j`'s `memcpy`: its block in R14. -/
def aNC (j : Nat) : Cut2 := cutA 114 (aNR j ++ [(.r14, .ptr 54 0)]) (baseW j)
  [(104, 3288), (105, nameLen j)]

/-! ## The `format!` loops -/

/-- The `in_{lane}` loop's head at lane `j` (directive 139): the frame's 920 the chain's state (280), 928 and 936 the
prefix `"in"`; `format_inner` returns to 151. -/
def aF1 (j : Nat) : Cut2 := cutA 139 [(.rbp, .lit j), (.r13, .ptr 0 200), (.r12, .label usizeL),
  (.rbx, .label tmplPair), (.r14, .ptr 0 88), (.r15, .ptr 0 1416)]
  (baseW (18 + j) ++ [⟨0, 920, 8, .ptr 0 280⟩, ⟨0, 928, 8, .label inL⟩, ⟨0, 936, 8, .lit 2⟩])
  [(104, 3288)] (ret := 151)

/-- After lane `j`'s `format_inner`: the name at the frame's 88. -/
def aF1R (j : Nat) : Cut2 := cutA 151 [(.rbp, .lit j), (.r13, .ptr 0 200), (.r12, .label usizeL),
  (.rbx, .label tmplPair), (.r14, .ptr 0 88), (.r15, .ptr 0 1416)]
  (baseW (18 + j) ++ [⟨0, 920, 8, .ptr 0 280⟩, ⟨0, 928, 8, .label inL⟩, ⟨0, 936, 8, .lit 2⟩])
  [(104, 3288)]

/-- The registers of the `out_` and `inw_` loops at index `j`: RBX `j`, the push's state's pointer `p` in RBP. -/
def aFR (j : Nat) (p : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit j), (.rbp, .ptr 0 p), (.r13, .ptr 0 920), (.r12, .label usizeL), (.r14, .ptr 0 1416),
    (.r15, .ptr 0 88)]

/-- The `out_{w}` loop's head at `j` (directive 174); `format_inner` returns to 182. -/
def aF2 (j : Nat) : Cut2 := cutA 174 (aFR j 56) (baseW (43 + j)) [(104, 3288)] (ret := 182)

/-- After word `j`'s `format_inner`: the name at the frame's 1416. -/
def aF2R (j : Nat) : Cut2 := cutA 182 (aFR j 56) (baseW (43 + j)) [(104, 3288)]

/-- The `inw_{v}` loop's head at `j` (directive 201); `format_inner` returns to 209. -/
def aF3 (j : Nat) : Cut2 := cutA 201 (aFR j 1032) (baseW (79 + j)) [(104, 3288)] (ret := 209)

/-- After word `j`'s `format_inner`: the name at the frame's 1416. -/
def aF3R (j : Nat) : Cut2 := cutA 209 (aFR j 1032) (baseW (79 + j)) [(104, 3288)]

/-- The registers of the `cnt_` loop at `j`: R15 `j`, RBX `107`, R14 the slot of name `106 + j`. -/
def aF4R (j : Nat) : List (Reg64 × Sym) :=
  [(.r15, .lit j), (.rbx, .lit 107), (.r14, .ptr 53 (24 * (106 + j))), (.rbp, .ptr 0 1032), (.r13, .ptr 0 920),
    (.r12, .label usizeL)]

/-- The `cnt_{c}` loop's head at `j` (directive 229); `format_inner` returns to 237. -/
def aF4 (j : Nat) : Cut2 := cutA 229 (aF4R j) (baseW (106 + j)) [(104, 3288)] (ret := 237)

/-- After count `j`'s `format_inner`: the name at the frame's 1416. -/
def aF4' (j : Nat) : Cut2 := cutA 237 (aF4R j) (baseW (106 + j)) [(104, 3288)]

/-- The words of `.LCPI1172_0` to `.LCPI1172_2` (regions 50 to 52), as `tabW` has them. -/
def labWA : List Write :=
  ((tablesRodataI.take 3).zipIdx.flatMap fun (t, j) => tabW (50 + j) t.2)

/-- `.LCPI1172_0` to `.LCPI1172_2` 32-aligned. -/
def alignA : List (Sym × Nat) := (List.range 3).map fun j => alignFactAt (50 + j) 0 32

/-- A cut of A for a walk that reads read-only data: the label regions' words `ws` (a part of `labWB ++ labWA`) and
`alignB`'s and `alignA`'s facts besides. -/
def withRoA (c : Cut2) (ws : List Write) : Cut2 :=
  { c with words := c.words ++ ws, bounds := c.bounds ++ alignB ++ alignA }

/-- Phase A's cut directives. -/
def cutsA : List Nat := [8, 11, 13, 40, 63, 72, 79, 102, 107, 109, 114, 139, 151, 174, 182, 201, 209, 229, 237, 258]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
