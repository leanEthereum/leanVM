module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.From
public import X86.Code.F.Vec_from_elem_global_4
public import X86.Code.F.Program_g_pow
public import X86.Code.F.Spec_extend_3
public import X86.Code.F.Hash_keccak_hash
public meta import X86.Code.F.From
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

open X86.Sym X86.Code.F.From

@[expose] public section

def feL : Label := X86.Code.F.Vec_from_elem_global_4.sym
def gpL : Label := X86.Code.F.Program_g_pow.sym
def seL : Label := X86.Code.F.Spec_extend_3.sym
def khL : Label := X86.Code.F.Hash_keccak_hash.sym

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

theorem w0' : run code jumps cuts 0 S0 = some [⟨[(pc0, true)], w0.S0, .stuck 265⟩,
    ⟨[(pc0, false)], w0.S1, .call feL 19⟩] := w0

theorem w0_ok : (w0.S1.reg .rdi == some (.ptr 0 256) && w0.S1.reg .rsi == some (.bin .shl .W64 (.load 1 16 8)
    (.lit 4)) && w0.S1.reg .rbx == some (.ptr 1 0) && w0.S1.reg .r12 == some (.load 1 16 8) &&
    w0.S1.reg .r15 == some (.ptr 0 256) && w0.S1.reg .rsp == some (.ptr 0 8) &&
    keepL w0.S1 [.r13, .r14, .rbp] && loadSym w0.S1.mem 0 72 8 == .reg .rdi &&
    pops.all (fun q => loadSym w0.S1.mem 0 q.2 8 == .reg q.1) && loadSym w0.S1.mem 0 456 8 == .load 0 456 8 &&
    writesWithin w0.S1 [(0, 8, 16), (0, 72, 80), (0, 408, 456)] && w0.S1.regions == [464, 24]) = true := by
  decide +kernel

theorem w19' : run code jumps cuts 19 S19 = some [⟨[], w19.S0, .at 28⟩] := w19

theorem w19_ok : (w19.S0.reg .r13 == some (.load 1 8 8) && w19.S0.reg .r14 == some (.load 0 264 8) &&
    w19.S0.reg .r15 == some (.load 0 272 8) &&
    w19.S0.reg .rsi == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) &&
    w19.S0.reg .rsp == some (.ptr 0 16) && keepL w19.S0 [.r12, .rbp] &&
    loadSym w19.S0.mem 0 120 8 == .ptr 1 0 &&
    loadSym w19.S0.mem 0 128 8 == .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r12)
      (.bin .mul .W64 (.reg .r12) (.lit 4))) (.lit 8)) &&
    writesWithin w19.S0 [(0, 120, 136)] && w19.S0.regions == [464, 24]) = true := by
  decide +kernel

/-! ## The arms -/

/-- `.LJTI86_0`'s entry `t`: the arm of `Op`'s variant `t`. -/
def armLab (t : Nat) : Label :=
  if t = 0 then ".LFrom_3" else if t = 1 then ".LFrom_4" else if t = 2 then ".LFrom_8" else if t = 3 then ".LFrom_9"
  else if t = 4 then ".LFrom_10" else ".LFrom_11"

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

theorem a_ok : ∀ t < 6, aOk t = true := by decide +kernel

theorem a_some {t : Nat} (ht : t < 6) : ∃ lf, wA t = some [lf] ∧ aLeaf t lf = true := by
  have h := a_ok t ht
  unfold aOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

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

theorem g_ok : ∀ c < 10, ∀ i < c, cntOk c = true → gOk c i = true := by decide +kernel

theorem g_some {c i : Nat} (hc : cntOk c = true) (hi : i < c) : ∃ lf, wG c i = some [lf] ∧ gLeaf c i lf = true := by
  have hc10 : c < 10 := by
    simp only [cntOk, Bool.or_eq_true, beq_iff_eq] at hc
    omega
  have h := g_ok c hc10 i hi hc
  unfold gOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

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

theorem h_ok : ∀ c < 10, ∀ i < c, cntOk c = true → hOk c i = true := by decide +kernel

theorem h_some {c i : Nat} (hc : cntOk c = true) (hi : i < c) :
    ∃ lf, wH c i = some [lf] ∧ (i + 1 < c → hLeaf c i lf = true) ∧ (i + 1 = c → eLeaf c lf = true) := by
  have hc10 : c < 10 := by
    simp only [cntOk, Bool.or_eq_true, beq_iff_eq] at hc
    omega
  have h := h_ok c hc10 i hi hc
  unfold hOk at h
  split at h
  next lf hlf =>
    refine ⟨lf, hlf, fun hl => ?_, fun he => ?_⟩
    · simp only [hl, ↓reduceIte] at h
      exact h
    · simp only [show ¬i + 1 < c by omega, ↓reduceIte] at h
      exact h
  next => exact absurd h Bool.false_ne_true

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

theorem s_ok : ∀ j < 14, 2 ≤ j → sOk j = true := by decide +kernel

theorem s_some {j : Nat} (h2 : 2 ≤ j) (hj : j < 14) : ∃ S0 S1, wS j = some [⟨[(bC, true)], S0, .stuck 265⟩,
    ⟨[(bC, false)], S1, .at 159⟩] ∧ sCommon j S1 = true ∧ S1.reg .rsp = some (.ptr 0 16) ∧
    keepL S1 [.rsi] = true ∧ writesWithin S1 [(1, 0, 8)] = true := by
  have h := s_ok j hj h2
  unfold sOk at h
  split at h
  next lf0 lf1 hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨c0, S0, s0⟩ := lf0
    obtain ⟨c1, S1, s1⟩ := lf1
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h3 h4
    exact ⟨S0, S1, hlf, h5, h6, h7, h8⟩
  next => exact absurd h Bool.false_ne_true

-- The last store: then the next instruction's head, or `malloc(9)` after the last.
sym_walk w14 := run code jumps cuts 159 (SS 14)

theorem w14' : run code jumps cuts 159 (SS 14) = some [⟨[(bC, true)], w14.S0, .stuck 265⟩,
    ⟨[(eC, true), (bC, false)], w14.S1, .at 28⟩,
    ⟨[(eC, false), (bC, false)], w14.S2, .call "malloc" 203⟩] := w14

theorem w14_ok : (loadSym w14.S1.mem 1 0 8 == .load 0 392 8 && w14.S1.reg .rcx == some (.bin .add .W64 (.reg .r12)
    (.reg .rcx)) && keepL w14.S1 [.r12, .r13, .r14, .r15] && w14.S1.regions == [464, 8] &&
    w14.S1.reg .rsp == some (.ptr 0 16) && w14.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    writesWithin w14.S1 [(1, 0, 8)] && loadSym w14.S2.mem 1 0 8 == .load 0 392 8 &&
    keepL w14.S2 [.r12, .r13, .r14, .r15] && w14.S2.regions == [464, 8] && w14.S2.reg .rsp == some (.ptr 0 8) &&
    w14.S2.reg .rdi == some (.lit 9) && w14.S2.reg .rbx == some (.lit 9) &&
    writesWithin w14.S2 [(0, 8, 16), (1, 0, 8)]) = true := by
  decide +kernel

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

sym_walk w203 := run code jumps cuts 203 S203
sym_walk w219 := run code jumps cuts 219 S219
sym_walk w226 := run code jumps cuts 226 SF
sym_walk w235 := run code jumps cuts 235 SF
sym_walk w239 := run code jumps cuts 239 SE

def zC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)
def lC : SBool := .not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .rbx)))
def cC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)

theorem w203' : run code jumps cuts 203 S203 = some [⟨[(zC, true)], w203.S0, .stuck 265⟩,
    ⟨[(zC, false)], w203.S1, .at 219⟩] := w203

theorem w203_ok : (w203.S1.reg .rbx == some (.lit 0) && w203.S1.reg .rbp == some (.ptr 0 144) &&
    w203.S1.reg .r12 == some (.ptr 0 280) && w203.S1.reg .r13 == some (.ptr 0 152) &&
    w203.S1.reg .r15 == some (.bin .shl .W64 (.reg .r15) (.lit 3)) && w203.S1.reg .rsp == some (.ptr 0 16) &&
    keepL w203.S1 [.r14] && loadSym w203.S1.mem 0 280 8 == .reg .rbx && loadSym w203.S1.mem 0 288 8 == .reg .rax &&
    loadSym w203.S1.mem 0 296 8 == .reg .rbx &&
    loadSym w203.S1.mem 0 64 8 == .bin .add .W64 (.lit 128) (.load 0 72 8) &&
    loadSym w203.S1.mem 1 0 8 == .lit 8515582825852921196 && loadSym w203.S1.mem 1 8 1 == .lit 49 &&
    writesWithin w203.S1 [(0, 64, 72), (0, 280, 304), (1, 0, 9)] && w203.S1.regions == [464, 9]) = true := by
  decide +kernel

theorem w219' : run code jumps cuts 219 S219 = some [⟨[], w219.S0, .call seL 226⟩] := w219

theorem w219_ok : (w219.S0.reg .rdi == some (.reg .r12) && w219.S0.reg .rsi == some (.reg .rbp) &&
    w219.S0.reg .rdx == some (.reg .r13) && w219.S0.reg .rsp == some (.ptr 0 8) &&
    keepL w219.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w219.S0.mem 0 144 8 == .load 1 0 8 &&
    writesWithin w219.S0 [(0, 8, 16), (0, 144, 152)] && w219.S0.regions == [464, 8]) = true := by
  decide +kernel

theorem w226' : run code jumps cuts 226 SF = some [⟨[(lC, true)], w226.S0, .at 219⟩,
    ⟨[(lC, false)], w226.S1, .call khL 235⟩] := w226

theorem w226_ok : (w226.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) &&
    w226.S0.reg .rsp == some (.ptr 0 16) && keepL w226.S0 [.rbp, .r12, .r13, .r14, .r15] && w226.S0.mem == [] &&
    w226.S0.regions == [464] && w226.S1.reg .rdi == some (.load 0 64 8) &&
    w226.S1.reg .rsi == some (.load 0 288 8) && w226.S1.reg .rdx == some (.load 0 296 8) &&
    w226.S1.reg .rbx == some (.load 0 280 8) && w226.S1.reg .r12 == some (.load 0 288 8) &&
    w226.S1.reg .rsp == some (.ptr 0 8) && writesWithin w226.S1 [(0, 8, 16)] && w226.S1.regions == [464]) = true := by
  decide +kernel

theorem w235' : run code jumps cuts 235 SF = some [⟨[(cC, true)], w235.S0, .stuck 242⟩,
    ⟨[(cC, false)], w235.S1, .call "free" 239⟩] := w235

theorem w235_ok : (w235.S1.reg .rdi == some (.reg .r12) && w235.S1.reg .rsp == some (.ptr 0 8) &&
    writesWithin w235.S1 [(0, 8, 16)] && w235.S1.regions == [464]) = true := by
  decide +kernel

theorem w239' : run code jumps cuts 239 SE = some [⟨[], w239.S0, .ret (.load 0 456 8)⟩] := w239

theorem w239_ok : (w239.S0.reg .rsp == some (.ptr 0 464) && popsOk w239.S0 0 pops &&
    (List.range 13).all (fun j => loadSym w239.S0.mem 1 (8 * j) 8 == .load 2 (8 * j) 8) &&
    loadSym w239.S0.mem 1 104 8 == .load 0 256 8 && loadSym w239.S0.mem 1 112 8 == .load 0 264 8 &&
    loadSym w239.S0.mem 1 120 8 == .load 0 272 8 && loadSym w239.S0.mem 1 224 4 == .lit 3 &&
    writesWithin w239.S0 [(1, 0, 128), (1, 224, 228)] && w239.S0.regions == [464, 228, 104]) = true := by
  decide +kernel

end

end X86.Pilot.IsaFrom
