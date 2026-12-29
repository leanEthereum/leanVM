module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Kit
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffStep
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockMap
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockMap
import ProverAsm.Heavy

/-!
# `extend_trusted`: its cuts and their checks

The fixed regions: 0 is the frame of 208 bytes, 1 the `Vec<Block>`, 2 the iterator with the closure's references, 3 the
GOT slot of `free`, 4 to 7 the places `taus`, `t`, `rows` and `base`. The open regions in the loop: 8 is the new
`Block`, 9 the tuple. The ghosts: 24 and 29 the iterator's two pointers to its buffer, 25 its capacity, 26 its end; 30
to 32 the `Vec`'s header; 40 the tuple, 41 the new `Block`, 42 the length.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Bus.LeafBlockMap

set_option Elab.async false

@[expose] public section

/-- The entry; the tuple's copy at 88 is aligned to 16. -/
def eS : Cut2 := startC 208 [(.rdi, 24), (.rsi, 64)] ["free"] 96 [] [] [alignFactAt 0 88 16]

/-- The iterator's words. -/
def wI : List Write := [⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 29⟩, ⟨2, 16, 8, .var 25⟩, ⟨2, 24, 8, .var 26⟩,
  ⟨2, 32, 8, .ptr 4 0⟩, ⟨2, 40, 8, .ptr 5 0⟩, ⟨2, 48, 8, .ptr 6 0⟩, ⟨2, 56, 8, .ptr 7 0⟩]

/-- The `Vec`'s words. -/
def wV (jc jp : Nat) : List Write := [⟨1, 0, 8, .var jc⟩, ⟨1, 8, 8, .var jp⟩, ⟨1, 16, 8, .var 32⟩]

/-- The entry's own words of the iterator and of the `Vec`. -/
def wK : List Write := ((List.range 8).map fun j ↦ ⟨2, 8 * j, 8, .load 2 (8 * j) 8⟩) ++
  (List.range 3).map fun j ↦ ⟨1, 8 * j, 8, .load 1 (8 * j) 8⟩

/-- They are known. -/
def eK : Cut2 := { eS with words := eS.words ++ wK }

/-- The entry, with the closure's places. -/
def e0 : Cut2 := { eS with
  rs := eS.rs ++ [(20, 48), (21, 8), (22, 48), (23, 8)]
  words := eS.words ++ wI ++ wV 30 31
  ro := [3, 4, 5, 6, 7]
  dirty := [(0, 0, 208), (1, 0, 24), (2, 0, 64)] }

/-- A cut after the pushes; `op`: the `Block` and the tuple are open. -/
def mk (i ret : Nat) (op : Bool) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := e0.rs ++ if op then [(41, 40), (40, 24)] else []
  regs := (.rsp, .ptr 0 8) :: regs
  words := eS.words ++ [⟨0, 200, 8, .var 7⟩, ⟨0, 192, 8, .var 15⟩, ⟨0, 184, 8, .var 14⟩, ⟨0, 176, 8, .var 13⟩,
    ⟨0, 168, 8, .var 12⟩, ⟨0, 160, 8, .var 1⟩] ++ ws
  labels := eS.labels
  ro := e0.ro
  born := if op then [8, 9] else []
  dirty := [(0, 0, 208), (1, 0, 24), (2, 0, 64)] ++ if op then [(8, 0, 40), (9, 0, 24)] else []
  ret := ret
  bounds := eS.bounds

/-- After `do_reserve_and_handle`. -/
def c96 : Cut2 := mk 96 0 false [(.rbx, .ptr 1 0), (.rbp, .ptr 2 0)] (wI ++ wV 33 34)

/-- There is place for all tuples. -/
def c19 : Cut2 := mk 19 0 false [(.rdi, .ptr 1 0), (.rbp, .ptr 2 0), (.r14, .var 32)] (wI ++ wV 30 31)

/-- What the loop keeps in the frame. -/
def wL : List Write := [⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 24, 8, .var 24⟩, ⟨0, 40, 8, .var 25⟩, ⟨0, 56, 8, .ptr 7 0⟩,
  ⟨0, 64, 8, .ptr 6 0⟩, ⟨0, 72, 8, .ptr 4 0⟩, ⟨0, 80, 8, .ptr 5 0⟩, ⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩]

/-- The loop's head. -/
def c39 : Cut2 := mk 39 0 false [(.rbp, .var 40), (.rbx, .var 41), (.r14, .var 42), (.r13, .var 26)] wL

/-- It, the `Block` and the tuple open. -/
def g39 : Cut2 := mk 39 59 true [(.rbp, .ptr 9 0), (.rbx, .ptr 8 0), (.r14, .var 42), (.r13, .var 26)] wL

/-- The table's index known. -/
def h39 (t : Nat) : Cut2 := { g39 with words := g39.words ++ [⟨5, 0, 8, .lit t⟩] }

/-- After `offset_coords`: ghosts 50 to 52 are the result, 45 and 46 the height and the rows. -/
def c59 : Cut2 := mk 59 0 true [(.rbp, .ptr 9 24), (.rbx, .ptr 8 0), (.r14, .var 42), (.r13, .var 26), (.r12, .var 45),
  (.r15, .var 46)] (wL ++ [⟨0, 120, 8, .var 50⟩, ⟨0, 128, 8, .var 51⟩, ⟨0, 136, 8, .var 52⟩])

/-- The loop's end. -/
def c72 : Cut2 := mk 72 78 false [(.r14, .var 42)] wL

/-- The iterator's buffer is free. -/
def c78 : Cut2 := mk 78 0 false [(.r14, .var 42)] wL

abbrev J := jumpTable code

/-! ## The walks -/

sym_walk wE := run code J [19] e0.i e0.S
sym_walk w96 := run code J [19] c96.i c96.S
sym_walk w19 := run code J [39, 72] c19.i c19.S
sym_walk w59 := run code J [39, 72] c59.i c59.S
sym_walk w72 := run code J [78] c72.i c72.S
sym_walk w78 := run code J [] c78.i c78.S

/-! ## The checks -/

/-- What the entry's memory gives. -/
def σ0 : List (Nat × Sym) := [(20, .load 2 32 8), (21, .load 2 40 8), (22, .load 2 48 8), (23, .load 2 56 8),
  (24, .load 2 0 8), (25, .load 2 16 8), (26, .load 2 24 8), (29, .load 2 8 8), (30, .load 1 0 8), (31, .load 1 8 8),
  (32, .load 1 16 8)]

theorem ckO : (edgeOk2 σ0 eK e0 4 eK.S [] && Extend.roCk 208 4 8 [1, 2] eK e0 σ0 []) = true := by decide +kernel

/-- The `Vec`'s new header. -/
def resR : List (Nat × Nat × Nat) := [(1, 0, 33), (1, 0 + 8, 34)]

theorem okR : callOk2 [] [] resR e0 c96 c96.rs.length wE.S0 [(0, 0, 208)] [(1, 0, 0 + 16)] [] = true := by
  decide +kernel
theorem ckR : callCk 208 8 [1, 2] e0 c96 [] [] resR wE.S0 [(0, 0, 208)] [(1, 0, 0 + 16)] = true := by decide +kernel
/-- The number of tuples. -/
def cnt : Sym := .bin .mul .W64 (.lit 12297829382473034411)
  (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 29)) (.lit 3))

theorem rgR : wE.S0.reg .rdi = some (.ptr 1 0) ∧ wE.S0.reg .rsi = some (.var 32) ∧ wE.S0.reg .rdx = some cnt ∧
    wE.S0.reg .rcx = some (.lit 8) ∧ wE.S0.reg .r8 = some (.lit 40) := by decide +kernel
theorem wdR : ([⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩] : List Write).all
    (wordOk [] [] e0.toCut e0.toCut wE.S0) = true := by decide +kernel
theorem lm0 : ([(0, 0, 208)] : List (Nat × Nat × Nat)).all (limOk 208 8 [1, 2] e0) = true := by decide +kernel
theorem rs0 : rsOk 208 8 e0 = true := by decide +kernel
theorem ok19 : edgeOk2 [] e0 c19 8 wE.S1 [(0, 0, 208)] = true := by decide +kernel
theorem ck19 : edgeCk 208 8 [1, 2] e0 c19 [] 8 [(0, 0, 208)] = true := by decide +kernel

def σ96 : List (Nat × Sym) := [(30, .var 33), (31, .var 34)]

theorem ok96 : edgeOk2 σ96 c96 c19 8 w96.S0 [] = true := by decide +kernel
theorem ck96 : edgeCk 208 8 [1, 2] c96 c19 σ96 8 [] = true := by decide +kernel

/-- The place of the new `Block`. -/
def slot0 : Sym :=
  .bin .add .W64 (.var 31) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 4))) (.lit 8))

def σ19 : List (Nat × Sym) := [(40, .var 29), (41, slot0), (42, .var 32)]

theorem ok1972 : edgeOk2 σ19 c19 c72 8 w19.S0 [(0, 0, 208)] = true := by decide +kernel
theorem ck1972 : edgeCk 208 8 [1, 2] c19 c72 σ19 8 [(0, 0, 208)] = true := by decide +kernel
theorem ok1939 : edgeOk2 σ19 c19 c39 8 w19.S1 [(0, 0, 208)] = true := by decide +kernel
theorem ck1939 : edgeCk 208 8 [1, 2] c19 c39 σ19 8 [(0, 0, 208)] = true := by decide +kernel

theorem okG : edgeOk2 [] c39 g39 8 c39.S [] = true := by decide +kernel
theorem ckG : edgeCk 208 8 [1, 2] c39 g39 [] 8 [] = true := by decide +kernel

/-- The table's height and rows. -/
def σG (t : Nat) : List (Nat × Sym) := [(45, .load 4 (8 * t) 8), (46, .load 6 (8 * t) 8)]

/-- The coordinates that `offset_coords` makes. -/
def resO : List (Nat × Nat × Nat) := [(0, 120, 50), (0, 128, 51), (0, 136, 52)]

/-- The leaf wrote the word `v` at `o` in the frame. -/
def wrote (Sy : SState) (o : Nat) (v : Sym) : Bool :=
  decide (o + 8 ≤ 216) && (List.range 8).all fun i ↦ findWrite 0 (o + i) Sy.mem == some (v, i)

/-- The checks of the leaf at the call of `offset_coords`. -/
def callS (t : Nat) (Sy : SState) : Bool :=
  callOk2 (σG t) [] resO (h39 t) c59 c59.rs.length Sy [(0, 0, 208)] [(0, 120, 144)] [] &&
    callCk 208 8 [1, 2] (h39 t) c59 (σG t) [] resO Sy [(0, 0, 208)] [(0, 120, 144)] &&
    decide (Sy.reg .rdi = some (.ptr 0 120) ∧ Sy.reg .rdx = some (.ptr 0 88) ∧ Sy.reg .rsi = some (.load 7 0 8)) &&
    wrote Sy 88 (.load 9 0 8) && wrote Sy 96 (.load 9 8 8) && wrote Sy 104 (.load 9 16 8)

/-- A round's walk to the call, for table `t`. -/
def callG (t : Nat) : Bool :=
  match run code J [] (h39 t).i (h39 t).S with
  | some [⟨_, Sy, .call l i⟩] => decide (l = Off.offLabel ∧ i = 59) && callS t Sy
  | _ => false

theorem ckCall : ((List.range 6).all callG) = true := by decide +kernel

/-- The ghosts after an element. -/
def σ59 : List (Nat × Sym) := [(40, .ptr 9 24), (41, .ptr 8 40), (42, .bin .add .W64 (.var 42) (.lit 1))]

/-- What an element writes. -/
def l59 : List (Nat × Nat × Nat) := [(0, 0, 208), (8, 0, 40)]

theorem ok5939 : edgeOk2 σ59 c59 c39 8 w59.S0 l59 = true := by decide +kernel
theorem ck5939 : edgeCk 208 8 [1, 2] c59 c39 σ59 8 l59 = true := by decide +kernel
theorem ok5972 : edgeOk2 σ59 c59 c72 8 w59.S0 l59 = true := by decide +kernel
theorem ck5972 : edgeCk 208 8 [1, 2] c59 c72 σ59 8 l59 = true := by decide +kernel
theorem wd59 : (([⟨8, 0, 8, .var 50⟩, ⟨8, 8, 8, .var 51⟩, ⟨8, 16, 8, .var 52⟩,
    ⟨8, 24, 8, .var 45⟩, ⟨8, 32, 8, .var 46⟩] : List Write).all (wordOk [] [] c59.toCut c59.toCut w59.S0)) = true := by
  decide +kernel

theorem ok7278 : edgeOk2 [] c72 c78 8 w72.S0 [] = true := by decide +kernel
theorem ck7278 : edgeCk 208 8 [1, 2] c72 c78 [] 8 [] = true := by decide +kernel
theorem rg72 : w72.S1.reg .rdi = some (.var 24) := by decide +kernel
theorem okF : callOk2 [] [] [] c72 c78 c78.rs.length w72.S1 [(0, 0, 208)] [] [] = true := by decide +kernel
theorem ckF : callCk 208 8 [1, 2] c72 c78 [] [] [] w72.S1 [(0, 0, 208)] [] = true := by decide +kernel

theorem ckE : retCk 208 8 [1, 2] c78 w78.S0 [(1, 0, 24)] = true := by decide +kernel
theorem wd78 : ([⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .var 42⟩] : List Write).all
    (wordOk [] [] c78.toCut c78.toCut w78.S0) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
