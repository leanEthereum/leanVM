module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.From_3aa22174
public import X86.Code.F.Vec_from_elem_global_cd222801
public import X86.Code.F.Program_g_pow_e150fc98
public import X86.Code.F.Spec_extend_4e26b190
public import X86.Code.F.Hash_keccak_hash_82f82e2e
public meta import X86.Code.F.From_3aa22174
public meta import X86.Sym

/-!
# Walks of `Program::from`

Region 0 is the frame: 464 bytes from 456 below the entry RSP (the callees' return address at 8, `out` at 72, the
next instruction at 64, the exponents' `u32`s at 84 to 120, `compiled` at 120, `prog`'s end at 128, the saved row at
136, the tuple at 144 to 248, `stacked` at 256, its copy at 296 to 400 (`fiat_shamir_iv`'s vector at 280 later),
the pushes at 408 to 456, the return address at 456). The cuts: the instruction loop's head (28), the `g_pow` loop's
(127), the store loop's (159), the IV loop's (219). The arm at tag `t` (`wA t`) runs from 28 through `.LJTI86_0`; the
`g_pow` turns (`wG c i`, `wH c i`) and the stores (`wS j`) are families over their counters.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Code.F.From_3aa22174

@[expose] public section

def feL : Label := X86.Code.F.Vec_from_elem_global_cd222801.sym
def gpL : Label := X86.Code.F.Program_g_pow_e150fc98.sym
def seL : Label := X86.Code.F.Spec_extend_4e26b190.sym
def khL : Label := X86.Code.F.Hash_keccak_hash_82f82e2e.sym

def cuts : List Nat := [28, 127, 159, 219]

def keepL (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pushes, from region 0. -/
def pops : List (Reg64 × Nat) := [(.rbx, 408), (.r12, 416), (.r13, 424), (.r14, 432), (.r15, 440), (.rbp, 448)]

/-! ## The entry -/

def S0 : SState := (init [464, 24] [(.rsp, .ptr 0 456), (.rsi, .ptr 1 0)]).withAlign 0 4
def S19 : SState := (init [464, 24] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r15, .ptr 0 256)]).withAlign 0 4

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w19 := run code jumps cuts 19 S19

/-- `n` is not a power of two. -/
def pc0 : SBool := .not (.cmp .eq .W32 (.un .popcnt .W64 (.load 1 16 8)) (.lit 1))

/-! ## The arms -/

/-- `.LJTI86_0`'s entry `t`: the arm of `Op`'s variant `t`. -/
def armLab (t : Nat) : Label :=
  if t = 0 then ".LFrom_3aa22174_3" else if t = 1 then ".LFrom_3aa22174_4" else if t = 2 then ".LFrom_3aa22174_8" else if t = 3 then ".LFrom_3aa22174_9"
  else if t = 4 then ".LFrom_3aa22174_10" else ".LFrom_3aa22174_11"

def armDir (t : Nat) : Nat :=
  if t = 0 then 32 else if t = 1 then 89 else if t = 2 then 50 else if t = 3 then 67 else if t = 4 then 45 else 172

/-- How many exponents arm `t` uses. -/
def cnt (t : Nat) : Nat := if t = 2 then 2 else if t = 5 then 9 else 4

/-- The words' slots in the frame, in tuple order. -/
def wOff (k : Nat) : Nat := if k = 0 then 56 else if k = 1 then 40 else if k = 2 then 32 else 24

/-- Exponent `s` as arm `t` stores it. -/
def expS (t s : Nat) : Sym := if s = 0 then .lit t else if s < cnt t then .load 1 (4 * s) 4 else .lit 0

/-- `DEREF`'s and `KECCAK`'s flag bytes as the arms test them. -/
def mdS : Sym := .bin .merge .W8 (.reg .rdx) (.un .trunc .W8 (.load 1 1 1))
def ocS : Sym := .bin .merge .W8 (.un (.zext .W8) .W32 (.load 1 3 1)) (.un .trunc .W8 (.load 1 1 1))
def setS (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))

/-- Word `k` as arm `t` stores it. -/
def wdS (t k : Nat) : Sym :=
  if t = 2 then (if k = 0 then .load 1 8 8 else if k = 1 then .load 1 16 8 else .lit 0)
  else if t = 3 then (if k = 0 then setS (.cmp .eq .W8 mdS (.lit 1)) else if k = 1 then setS (.cmp .eq .W8 mdS (.lit 2))
    else .lit 0)
  else if t = 5 then (if k = 0 then .un (.zext .W8) .W32 (.load 1 2 1)
    else if k = 1 then .un (.zext .W8) .W32 (.load 1 3 1)
    else if k = 2 then setS (.not (.cmp .eq .W8 (.bin .and .W8 ocS ocS) (.lit 0)))
    else setS (.cmp .eq .W8 ocS (.lit 2)))
  else .lit 0

/-- The head at tag `t`: the instruction (region 1), the table (region 2). -/
def SA (t : Nat) : SState :=
  (((init [464, 40, 48] [(.rsp, .ptr 0 16), (.r13, .ptr 1 0)] [(".LJTI86_0", 2)]).withAlign 0 4).withKnownBytes 1 0 1
    (.lit t)).withKnownBytes 2 (8 * t) 8 (.label (armLab t))

def wA (t : Nat) : Option (List Leaf) := run code ((31, armDir t) :: jumps) cuts 28 (SA t)

/-- Arm `t`'s leaf: the `g_pow` loop's head with the counter zero, the count `cnt t`, the row saved, the next
instruction, the words' slot, the exponents, the words and a zero tuple. -/
def aLeaf (t : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 127 && lf.conds == [] && lf.S.reg .rsp == some (.ptr 0 16) && lf.S.reg .r13 == some (.lit 0) &&
    lf.S.reg .rbx == some (.lit (cnt t)) && keepL lf.S [.r12, .r14, .r15, .rbp] &&
    loadSym lf.S.mem 0 136 8 == .reg .rsi && loadSym lf.S.mem 0 64 8 == .ptr 1 40 &&
    loadSym lf.S.mem 0 48 8 == .ptr 0 (144 + 8 * cnt t) &&
    (List.range 9).all (fun s => loadSym lf.S.mem 0 (84 + 4 * s) 4 == expS t s) &&
    (List.range 4).all (fun k => loadSym lf.S.mem 0 (wOff k) 8 == wdS t k) &&
    (List.range 13).all (fun s => loadSym lf.S.mem 0 (144 + 8 * s) 8 == .lit 0) &&
    writesWithin lf.S [(0, 24, 72), (0, 84, 120), (0, 136, 248)] && lf.S.regions == [464, 40, 48]

def aOk (t : Nat) : Bool :=
  match wA t with
  | some [lf] => aLeaf t lf
  | _ => false

/-! ## The `g_pow` loop -/

def SG (c i : Nat) : SState := (init [464] [(.rsp, .ptr 0 16), (.r13, .lit i), (.rbx, .lit c)]).withAlign 0 4

def wG (c i : Nat) : Option (List Leaf) := run code jumps cuts 127 (SG c i)

def gLeaf (c i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call gpL 132 && lf.conds == [] && lf.S.reg .rdi == some (.load 0 (84 + 4 * i) 4) &&
    lf.S.reg .rbp == some (.lit (i + 1)) && lf.S.reg .r13 == some (.lit i) && lf.S.reg .rbx == some (.lit c) &&
    lf.S.reg .rsp == some (.ptr 0 8) && keepL lf.S [.r12, .r14, .r15] && writesWithin lf.S [(0, 8, 16)] &&
    lf.S.regions == [464]

/-- The counts the arms give. -/
def cntOk (c : Nat) : Bool := c == 2 || c == 4 || c == 9

def gOk (c i : Nat) : Bool :=
  match wG c i with
  | some [lf] => gLeaf c i lf
  | _ => false

/-- Back from `g_pow`: the counter `i`, `i + 1` in RBP, the words' slot known. -/
def SH (c i : Nat) : SState :=
  ((init [464] [(.rsp, .ptr 0 16), (.r13, .lit i), (.rbx, .lit c), (.rbp, .lit (i + 1))]).withAlign 0 4).withKnownBytes
    0 48 8 (.ptr 0 (144 + 8 * c))

def wH (c i : Nat) : Option (List Leaf) := run code jumps cuts 132 (SH c i)

/-- A middle turn: the result stored, the next head. -/
def hLeaf (c i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 127 && lf.conds == [] && lf.S.reg .r13 == some (.lit (i + 1)) && lf.S.reg .rbx == some (.lit c) &&
    lf.S.reg .rsp == some (.ptr 0 16) && keepL lf.S [.r12, .r14, .r15] &&
    loadSym lf.S.mem 0 (144 + 8 * i) 8 == .reg .rax && writesWithin lf.S [(0, 144 + 8 * i, 152 + 8 * i)] &&
    lf.S.regions == [464]

/-- Slot `s` of the tuple's copy after the last turn. -/
def tS (c s : Nat) : Sym :=
  if s + 1 < c then .load 0 (144 + 8 * s) 8 else if s + 1 = c then .reg .rax
  else if s < c + 4 then .load 0 (wOff (s - c)) 8 else .load 0 (144 + 8 * s) 8

/-- The last turn: the result and the words stored, the tuple copied, the store loop's head. -/
def eLeaf (c : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 159 && lf.conds == [] && lf.S.reg .rax == some (.lit 2) && lf.S.reg .rcx == some (.load 0 136 8) &&
    lf.S.reg .rsi == some (.load 0 136 8) && lf.S.reg .r13 == some (.load 0 64 8) &&
    lf.S.reg .rsp == some (.ptr 0 16) && keepL lf.S [.r12, .r14, .r15] &&
    (List.range 13).all (fun s => loadSym lf.S.mem 0 (296 + 8 * s) 8 == tS c s) &&
    writesWithin lf.S [(0, 144, 248), (0, 296, 408)] && lf.S.regions == [464]

def hOk (c i : Nat) : Bool :=
  match wH c i with
  | some [lf] => if i + 1 < c then hLeaf c i lf else eLeaf c lf
  | _ => false

/-! ## The stores -/

/-- The row's slot `j - 2` (region 1, the element at `r14 + 8 rcx`). -/
def SS (j : Nat) : SState :=
  ((init [464, 8] [(.rsp, .ptr 0 16), (.rax, .lit j)]).withAlign 0 4).withAlias
    (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0

def wS (j : Nat) : Option (List Leaf) := run code jumps cuts 159 (SS j)

/-- The bounds check fails. -/
def bC : SBool := .not (.cmp .ult .W64 (.reg .rcx) (.reg .r15))
/-- The instruction is not the last. -/
def eC : SBool := .not (.cmp .eq .W64 (.reg .r13) (.load 0 128 8))

/-- A store: the copy's slot `j - 2` at the element, the next column. -/
def sCommon (j : Nat) (S : SState) : Bool :=
  loadSym S.mem 1 0 8 == .load 0 (280 + 8 * j) 8 && S.reg .rax == some (.lit (j + 1)) &&
    S.reg .rcx == some (.bin .add .W64 (.reg .r12) (.reg .rcx)) && keepL S [.r12, .r13, .r14, .r15] &&
    S.regions == [464, 8]

def sOk (j : Nat) : Bool :=
  match wS j with
  | some [lf0, lf1] => lf0.stop == .stuck 265 && lf0.conds == [(bC, true)] && lf1.stop == .at 159 &&
      lf1.conds == [(bC, false)] && sCommon j lf1.S && lf1.S.reg .rsp == some (.ptr 0 16) &&
      keepL lf1.S [.rsi] && writesWithin lf1.S [(1, 0, 8)]
  | _ => false

/-! ## The IV -/

/-- Back from `malloc`: the buffer (region 1). -/
def S203 : SState := ((init [464, 9] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- The IV loop's head: the word (region 1, at `r14 + rbx`). -/
def S219 : SState := ((init [464, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r14)
  (.reg .rbx)) 1 0
def SF : SState := (init [464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Back from `free`: `out` (region 1), `compiled` (region 2). -/
def SE : SState := (((init [464, 228, 104] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 72 8) 1 0).withAlias
  (.load 0 120 8) 2 0

def zC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)
def lC : SBool := .not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .rbx)))
def cC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)

end

end X86.Pilot.IsaFrom
