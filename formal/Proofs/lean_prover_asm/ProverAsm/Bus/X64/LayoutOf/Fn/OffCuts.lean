module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOffsetCoords
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOffsetCoords
import ProverAsm.Heavy

/-!
# `offset_coords`: its cuts and their checks

The regions: the frame of 176 bytes, the result at RDI, the argument at RDX (read only), the jump table and the spent
iterator's words; then the element that the loop moves, when it is open.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.Off

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutOffsetCoords

set_option Elab.async false

@[expose] public section

/-- The constants. -/
def cs : List (Label × Nat) := [(".LJTI469_0", 24), (".LCPI469_0", 32)]

/-- The alignment of the second one. -/
def bd : List (Sym × Nat) := [alignFactAt 4 0 32]

/-- The spent iterator's words, known. -/
def ws4 : List Write := [⟨4, 0, 8, .lit 8⟩, ⟨4, 8, 8, .lit 8⟩, ⟨4, 16, 8, .lit 0⟩, ⟨4, 24, 8, .lit 8⟩]

def e0 : Cut2 := startC 176 [(.rdi, 24), (.rdx, 24)] [] 0 [2] cs bd

def e1 : Cut2 := { e0 with words := e0.words ++ ws4 }

/-- A cut after the pushes: ghosts 30 to 32 are the argument's capacity, buffer and length. -/
def mk (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := e0.rs ++ rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 31)] ++ regs
  words := e1.words ++ [⟨0, 168, 8, .var 7⟩, ⟨0, 160, 8, .var 15⟩, ⟨0, 152, 8, .var 14⟩, ⟨0, 144, 8, .var 13⟩,
    ⟨0, 136, 8, .var 12⟩, ⟨0, 128, 8, .var 1⟩] ++ ws
  labels := e0.labels
  ro := e0.ro
  born := (List.range rs.length).map (5 + ·)
  dirty := [(0, 0, 176), (1, 0, 24)] ++ rs.mapIdx fun j r ↦ (5 + j, 0, r.2)
  ret := ret
  bounds := bd

/-- What the loop keeps in the frame: the base, the end, the capacity, the result's place. -/
def wsL : List Write := [⟨0, 8, 8, .var 4⟩, ⟨0, 16, 8, .var 33⟩, ⟨0, 24, 8, .var 30⟩, ⟨0, 32, 8, .ptr 1 0⟩]

/-- The loop's head: ghost 40 is the element, 41 the bytes that remain. -/
def c38 : Cut2 := mk 38 0 [] [(.rbx, .var 40), (.r15, .var 41), (.r12, .label ".LJTI469_0"), (.rax, .var 45),
  (.rcx, .var 46)] wsL

/-- It, the element open. -/
def g38 : Cut2 := mk 38 0 [(40, 32)] [(.rbx, .ptr 5 0), (.r15, .var 41), (.r12, .label ".LJTI469_0"),
  (.rax, .var 45), (.rcx, .var 46)] wsL

/-- Its tag `t` known. -/
def h38 (t : Nat) : Cut2 := { g38 with words := g38.words ++ [⟨5, 0, 8, .lit t⟩] }

/-- An arm: the element's words are ghosts 48 (the tag) and 42 to 44. -/
def arm (i : Nat) (rs : List (Reg64 × Sym)) : Cut2 := mk i 71 [(40, 32)] ([(.rbx, .var 47), (.r15, .var 41),
  (.r12, .label ".LJTI469_0"), (.rax, .var 45), (.rcx, .var 46), (.r13, .ptr 5 0), (.r14, .var 48), (.rdx, .var 42),
  (.rdi, .var 43), (.r8, .var 44)] ++ rs) wsL

/-- After the call of `offset_coords` on a sum: ghosts 50 to 52 are the result. -/
def c71 : Cut2 := mk 71 0 [(40, 32)] [(.rbx, .var 47), (.r15, .var 41), (.r12, .label ".LJTI469_0"),
  (.r13, .ptr 5 0), (.r14, .var 48)] (wsL ++ [⟨0, 104, 8, .var 50⟩, ⟨0, 112, 8, .var 51⟩, ⟨0, 120, 8, .var 52⟩])

/-- The loop's end: ghost 34 is the end of the elements. -/
def c79 : Cut2 := mk 79 90 [] [(.rax, .var 34), (.rdi, .ptr 1 0), (.rsi, .var 30)] []

/-- After the drop: ghost 53 is the length. -/
def c90 : Cut2 := mk 90 0 [] [] [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .var 53⟩]

abbrev J := jumpTable code

sym_walk wE := run code J [38, 79] e1.i e1.S
sym_walk h0 := run code J [60] (h38 0).i (h38 0).S
sym_walk h1 := run code J [60] (h38 1).i (h38 1).S
sym_walk h2 := run code J [60] (h38 2).i (h38 2).S
sym_walk h3 := run code J [60] (h38 3).i (h38 3).S
sym_walk h4 := run code J [60] (h38 4).i (h38 4).S
sym_walk h5 := run code J [60] (h38 5).i (h38 5).S
sym_walk h6 := run code J [60] (h38 6).i (h38 6).S
sym_walk w29 := run code J [38, 79] (arm 29 [(.rsi, .var 4)]).i (arm 29 [(.rsi, .var 4)]).S
sym_walk w52 := run code J [38, 79] (arm 52 [(.rsi, .var 4)]).i (arm 52 [(.rsi, .var 4)]).S
sym_walk w57 := run code J [38, 79] (arm 57 [(.rsi, .var 4)]).i (arm 57 [(.rsi, .var 4)]).S
sym_walk w60 := run code J [38, 79] (arm 60 []).i (arm 60 []).S
sym_walk w64 := run code J [38, 79] (arm 64 [(.rsi, .var 4)]).i (arm 64 [(.rsi, .var 4)]).S
sym_walk w71 := run code J [38, 79] c71.i c71.S
sym_walk w79 := run code J [] c79.i c79.S
sym_walk w90 := run code J [] c90.i c90.S

/-! ## The checks -/

/-- The entry's values of the ghosts at the loop's end and at its head. -/
def σE79 : List (Nat × Sym) := [(30, .load 2 0 8), (31, .load 2 8 8), (34, .load 2 8 8)]

def σE38 : List (Nat × Sym) := [(30, .load 2 0 8), (31, .load 2 8 8),
  (33, .bin .add .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 5)) (.load 2 8 8)), (40, .load 2 8 8),
  (41, .bin .shl .W64 (.load 2 16 8) (.lit 5)), (45, .load 2 8 8), (46, .load 2 16 8)]

theorem ckE : (edgeOk2 σE79 e1 c79 5 wE.S0 [(0, 0, 176)] && edgeCk 176 5 [1] e1 c79 σE79 5 [(0, 0, 176)] &&
    edgeOk2 σE38 e1 c38 5 wE.S1 [(0, 0, 176)] && edgeCk 176 5 [1] e1 c38 σE38 5 [(0, 0, 176)]) = true :=
        by decide +kernel

theorem ckO : (edgeOk2 [] c38 g38 5 c38.S [] && edgeCk 176 5 [1] c38 g38 [] 5 []) = true := by decide +kernel

/-- An arm's values: the element's words. -/
def σJ (t : Nat) : List (Nat × Sym) :=
  [(42, .load 5 8 8), (43, .load 5 16 8), (44, .load 5 24 8), (47, .ptr 5 32), (48, .lit t)]

/-- From the head to an arm. -/
def jumpCk (t : Nat) (B : Cut2) (Sy : SState) : Bool :=
  edgeOk2 (σJ t) (h38 t) B 5 Sy [] && edgeCk 176 5 [1] (h38 t) B (σJ t) 5 []

/-- The head's values after an arm, which writes `v2` and `v3`. -/
def σN (v2 v3 : Sym) : List (Nat × Sym) :=
  [(40, .var 47), (41, .bin .add .W64 (.lit 18446744073709551584) (.var 41)), (45, v3), (46, v2)]

/-- The element's words after an arm. -/
def wordsCk (A : Cut2) (Sy : SState) (v1 v2 v3 : Sym) : Bool :=
  ([⟨5, 0, 8, .var 48⟩, ⟨5, 8, 8, v1⟩, ⟨5, 16, 8, v2⟩, ⟨5, 24, 8, v3⟩] : List Write).all
      (wordOk [] [] A.toCut A.toCut Sy)

/-- From an arm to the loop's end and to its head. -/
def nextCk (A : Cut2) (S79 S38 : SState) (v1 v2 v3 : Sym) : Bool :=
  edgeOk2 [(34, .var 33)] A c79 5 S79 [(5, 0, 32)] && edgeCk 176 5 [1] A c79 [(34, .var 33)] 5 [(5, 0, 32)] &&
    edgeOk2 (σN v2 v3) A c38 5 S38 [(5, 0, 32)] && edgeCk 176 5 [1] A c38 (σN v2 v3) 5 [(5, 0, 32)] &&
    wordsCk A S79 v1 v2 v3 && wordsCk A S38 v1 v2 v3

/-- The base added to a word. -/
def addB (j : Nat) : Sym := .bin .add .W64 (.var 4) (.var j)

theorem ckJ : (jumpCk 0 (arm 60 []) h0.S0 && jumpCk 1 (arm 29 [(.rsi, .var 4)]) h1.S0 &&
    jumpCk 2 (arm 52 [(.rsi, .var 4)]) h2.S0 && jumpCk 3 (arm 57 [(.rsi, .var 4)]) h3.S0 && jumpCk 4
        (arm 60 []) h4.S0 &&
    jumpCk 5 (arm 60 []) h5.S0 && jumpCk 6 (arm 64 [(.rsi, .var 4)]) h6.S0) = true := by decide +kernel

theorem ckN : (nextCk (arm 29 [(.rsi, .var 4)]) w29.S0 w29.S1 (addB 42) (.var 46) (.var 45) &&
    nextCk (arm 52 [(.rsi, .var 4)]) w52.S0 w52.S1 (addB 42) (.var 43) (.var 45) &&
    nextCk (arm 57 [(.rsi, .var 4)]) w57.S0 w57.S1 (addB 42) (addB 43) (.var 44) &&
    nextCk (arm 60 []) w60.S0 w60.S1 (.var 42) (.var 43) (.var 44) &&
    nextCk c71 w71.S0 w71.S1 (.var 50) (.var 51) (.var 52)) = true := by decide +kernel

/-- The result of the call on a sum. -/
def resS : List (Nat × Nat × Nat) := [(0, 104, 50), (0, 112, 51), (0, 120, 52)]

theorem ok64 : callOk2 [] [] resS (arm 64 [(.rsi, .var 4)]) c71 c71.rs.length w64.S0 [(0, 0, 176)] [(0, 104, 128)] [] =
    true := by decide +kernel
theorem ck64 : callCk 176 5 [1] (arm 64 [(.rsi, .var 4)]) c71 [] [] resS w64.S0 [(0, 0, 176)] [(0, 104, 128)] = true :=
    by
  decide +kernel
theorem rg64 : w64.S0.reg .rdi = some (.ptr 0 104) ∧ w64.S0.reg .rsi = some (.var 4) ∧
    w64.S0.reg .rdx = some (.ptr 0 80) := by decide +kernel
theorem wd64 : ([⟨0, 80, 8, .var 42⟩, ⟨0, 88, 8, .var 43⟩, ⟨0, 96, 8, .var 44⟩] : List Write).all
    (wordOk [] [] (arm 64 [(.rsi, .var 4)]).toCut (arm 64 [(.rsi, .var 4)]).toCut w64.S0) = true := by decide +kernel

/-- The number of elements. -/
def σL : List (Nat × Sym) := [(53, .bin .shr .W64 (.bin .sub .W64 (.var 34) (.var 31)) (.lit 5))]

theorem ok79 : callOk2 σL [] [] c79 c90 c90.rs.length w79.S0 [(0, 0, 176), (1, 0, 24)] [] [] = true := by decide +kernel
theorem ck79 : callCk 176 5 [1] c79 c90 σL [] [] w79.S0 [(0, 0, 176), (1, 0, 24)] [] = true := by decide +kernel
theorem rg79 : w79.S0.reg .rdi = some (.ptr 0 40) := by decide +kernel
theorem wd79 : ([⟨0, 40, 8, .lit 8⟩, ⟨0, 48, 8, .lit 8⟩, ⟨0, 56, 8, .lit 0⟩, ⟨0, 64, 8, .lit 8⟩] : List Write).all
    (wordOk [] [] c79.toCut c79.toCut w79.S0) = true := by decide +kernel
theorem ckR : retCk 176 5 [1] c90 w90.S0 [] = true := by decide +kernel
theorem wd90 : ([⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .var 53⟩] : List Write).all
    (wordOk [] [] c90.toCut c90.toCut w90.S0) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Fn.Off
