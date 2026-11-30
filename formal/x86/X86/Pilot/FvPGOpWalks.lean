module

public import X86.Spec.Kit
public import X86.Pilot.FvPGOpModel
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym
public meta import X86.Pilot.FvPTail

/-!
# `leanvm_fv_prove`: the walks of the instructions' loop

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16. `w49`: the record's buffer zeroed, `fill` of
twelve words to 1920. The dispatch from 58 (`wd t v`, one walk per case): regions 1 and 2 `.LJTI79_0` and the enum
bytes `[0, 1, 2]`; the tag `t < 6` known (its table entry the label it holds), for tags 3 and 5 the enum's index
`v < 3` known (`v = 3`: unknown, cut at the load), `t = 6` nothing known (cut at the indirect jump). Its leaves
(`dLeaf`): the error (-1 at 11792, to 1094) under a failing condition, the record's fields in registers at 92, or a
cut refuted by its conditions. `w92`: `grow_one` if the vector is full (the fields saved), `w107` the fields restored;
`w119`: the store at RBP + R12 - 32 (region 1), the length, then 49 or 157. `w1094`: the instructions' buffer's
`free`.
-/

namespace X86.Pilot.FvPGOpWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove X86.Pilot.FvPGuest

@[expose] public section

def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

sym_walk w49 := run code jumps [] 49 S0
sym_walk w92 := run code jumps [119] 92 S0
sym_walk w107 := run code jumps [119] 107 S0
sym_walk w1094 := run code jumps [1100] 1094 S0

/-- At 119: the record's slot, RBP + R12 - 32, region 1. -/
def S119 : SState := (init [19680, 40] [(.rsp, .ptr 0 16)]).withAlias (.bin .add .W64 (.reg .rbp) (.reg .r12)) 1 32

sym_walk w119 := run code jumps [49, 157] 119 S119

/-! ## The dispatch -/

/-- No fact known: the frame, the table, the enum's bytes. -/
def SB : SState := init [19680, 48, 3] [(.rsp, .ptr 0 16)] [(jt0L, 1), (anonL, 2)]
/-- The tag `t` known, its table entry the label. -/
def SD (t : Nat) : SState := (SB.withKnownBytes 0 1936 4 (.lit t)).withKnownBytes 1 (8 * t) 8 (.label (opLab t))
/-- The enum's index word: the mode (tag 3) or the output cells (tag 5). -/
def vOff (t : Nat) : Nat := if t = 3 then 1952 else 1980
/-- ... and the enum's index `v` known, its byte. -/
def SV (t v : Nat) : SState := ((SD t).withKnownBytes 0 (vOff t) 4 (.lit v)).withKnownBytes 2 v 1 (.lit v)

/-- Where `.LJTI79_0` sends tag `t`. -/
def tgt (t : Nat) : Nat :=
  if t = 0 then 68 else if t = 1 then 85 else if t = 2 then 75 else if t = 3 then 78 else if t = 4 then 72 else 139

def dS (t v : Nat) : SState := if t = 6 then SB else if (t = 3 ∨ t = 5) ∧ v < 3 then SV t v else SD t
def dCuts (t v : Nat) : List Nat :=
  if t = 6 then [67, 92, 1094] else if t = 3 ∧ v = 3 then [81, 92, 1094] else if t = 5 ∧ v = 3 then [154, 92, 1094]
  else [92, 1094]
def dJumps (t : Nat) : List (Nat × Nat) := if t = 6 then jumps else (67, tgt t) :: jumps

/-- The dispatch's walk in case `(t, v)`. -/
def wd (t v : Nat) : Option (List Leaf) := run code (dJumps t) (dCuts t v) 58 (dS t v)

/-- `fill`'s AL zero. -/
def alZS : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
/-- The `u32` at `o` above `k` (`ja`). -/
def bigS (w : Width) (o k : Nat) : SBool :=
  .and (.not (.cmp .ult w (.load 0 o 4) (.lit k))) (.not (.cmp .eq w (.load 0 o 4) (.lit k)))
/-- A flag's byte (`sete`). -/
def flagS (r : Reg64) (o : Nat) : Sym :=
  .bin .merge .W8 (.reg r) (.ite (.cmp .eq .W32 (.load 0 o 4) (.lit 1)) (.lit 1) (.lit 0))

def rcxS (t : Nat) : Sym := if t = 0 then .lit 0 else if t = 5 then .lit 5 else .bin .merge .W8 (.reg .rcx) (.lit t)

/-- The record's fields at 92 in case `(t, v)`. -/
def regsS (t v : Nat) (S : SState) : Bool :=
  S.reg .rdx == some (.load 0 1940 4) && S.reg .rsi == some (.load 0 1944 8) && S.reg .rcx == some (rcxS t) &&
    S.reg .rdi == some (if t = 3 then .lit v else .load 0 1952 4) &&
    S.reg .r8 == some (if t = 2 ∨ t = 5 then .load 0 1956 4 else .lit 0) &&
    (!(t = 3 ∨ t = 5) || S.reg .r15 == some (.bin .merge .W8 (.reg .r15) (.lit v))) &&
    (!(t = 5) || (S.reg .r11 == some (flagS .r11 1972) && S.reg .r14 == some (flagS .r14 1976) &&
      S.reg .rbx == some (.load 0 1960 4) && S.reg .r10 == some (.load 0 1964 4) &&
      S.reg .r9 == some (.load 0 1968 4)))

/-- A failing check in case `(t, v)`. -/
def fails (t : Nat) (cs : List (SBool × Bool)) : Bool :=
  cs.contains (alZS, true) || (t == 6 && cs.contains (bigS .W64 1936 5, true)) ||
    (t == 3 && cs.contains (bigS .W32 1952 2, true)) ||
    (t == 5 && (cs.contains (bigS .W32 1972 1, true) || cs.contains (bigS .W32 1976 1, true) ||
      cs.contains (bigS .W32 1980 2, true)))

/-- A dispatch leaf in case `(t, v)`. -/
def dLeaf (t v : Nat) (lf : Leaf) : Bool :=
  lf.S.reg .rsp == some (.ptr 0 16) && lf.S.regions == [19680, 48, 3] &&
  if lf.stop = .at 1094 then
    writesWithin lf.S [(0, 11808, 11816)] && loadSym lf.S.mem 0 11808 8 == .lit 18446744073709551615 &&
      fails t lf.conds
  else if lf.stop = .at 92 then
    lf.S.mem == [] && lf.S.reg .rbp == some (.reg .rbp) && lf.S.reg .r12 == some (.reg .r12) &&
      lf.S.reg .r13 == some (.reg .r13) && regsS t v lf.S && lf.conds.contains (alZS, false) &&
      (!(t = 5) || (lf.conds.contains (bigS .W32 1972 1, false) && lf.conds.contains (bigS .W32 1976 1, false))) &&
      t != 6 && (!(t = 3 ∨ t = 5) || v < 3)
  else
    (lf.stop = .at 67 && t == 6 && lf.conds.contains (alZS, false) && lf.conds.contains (bigS .W64 1936 5, false)) ||
      (lf.stop = .at 81 && t == 3 && v == 3 && lf.conds.contains (bigS .W32 1952 2, false)) ||
      (lf.stop = .at 154 && t == 5 && v == 3 && lf.conds.contains (bigS .W32 1980 2, false))

theorem wd_ok : ∀ t < 7, ∀ v < 4, (t = 3 ∨ t = 5 ∨ v = 0) →
    (match wd t v with | some lv => lv.all (dLeaf t v) | none => false) = true := by
  decide +kernel

/-! ## The other walks' facts -/

/-- Registers unchanged. -/
def keepR (S : SState) (rs : List Reg64) : Bool := rs.all fun r => S.reg r == some (.reg r)

/-- The record's registers. -/
def recRs : List Reg64 := [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14, .r15, .rbx]

theorem f49 : (w49.S0.reg .rsp == some (.ptr 0 8) && w49.S0.regions == [19680] &&
    w49.S0.reg .rdi == some (.ptr 0 10624) && w49.S0.reg .rsi == some (.ptr 0 1936) &&
    w49.S0.reg .rdx == some (.lit 12) && keepR w49.S0 [.rbp, .r12, .r13] &&
    writesWithin w49.S0 [(0, 8, 16), (0, 1936, 1984)]) = true := by decide +kernel

/-- `w92`'s writes before `grow_one`: the call slot and the saved fields. -/
def lim92 : List (Nat × Nat × Nat) :=
  [(0, 8, 16), (0, 32, 33), (0, 40, 41), (0, 56, 57), (0, 72, 84), (0, 96, 100), (0, 112, 116)]

/-- `r13` against the capacity. -/
def fullS : SBool := .not (.cmp .eq .W64 (.reg .r13) (.load 0 496 8))

/-- `trunc` of a register. -/
def tr (w : Width) (r : Reg64) : Sym := .un .trunc w (.reg r)

theorem f92 : (w92.S0.reg .rsp == some (.ptr 0 16) && w92.S0.mem == [] && w92.S0.regions == [19680] &&
    keepR w92.S0 (.rbp :: .r12 :: .r13 :: recRs) &&
    w92.S1.reg .rsp == some (.ptr 0 8) && w92.S1.regions == [19680] && w92.S1.reg .rdi == some (.ptr 0 496) &&
    keepR w92.S1 [.r12, .r13] && w92.S1.reg .rbx == some (tr .W32 .r10) && w92.S1.reg .rbp == some (tr .W32 .rdx) &&
    w92.S1.reg .r14 == some (.reg .r8) && w92.S1.reg .r15 == some (.reg .rsi) &&
    writesWithin w92.S1 lim92 &&
    loadSym w92.S1.mem 0 40 1 == .un (.bytes 0 1) .W64 (tr .W8 .r11) &&
    loadSym w92.S1.mem 0 32 1 == .un (.bytes 0 1) .W64 (tr .W8 .r14) &&
    loadSym w92.S1.mem 0 56 1 == .un (.bytes 0 1) .W64 (tr .W8 .r15) &&
    loadSym w92.S1.mem 0 96 4 == tr .W32 .rbx && loadSym w92.S1.mem 0 112 4 == tr .W32 .r9 &&
    loadSym w92.S1.mem 0 80 4 == tr .W32 .rcx && loadSym w92.S1.mem 0 72 8 == .reg .rdi) = true := by
  decide +kernel

/-- A byte restored. -/
def rb (r : Reg64) (o : Nat) : Sym := .bin .merge .W8 (.reg r) (.un .trunc .W8 (.load 0 o 1))

theorem f107 : (w107.S0.reg .rsp == some (.ptr 0 16) && w107.S0.mem == [] && w107.S0.regions == [19680] &&
    keepR w107.S0 [.r12, .r13] && w107.S0.reg .rbp == some (.load 0 504 8) &&
    w107.S0.reg .rbx == some (.load 0 96 4) && w107.S0.reg .rcx == some (.load 0 80 4) &&
    w107.S0.reg .rdx == some (tr .W32 .rbp) && w107.S0.reg .rsi == some (.reg .r15) &&
    w107.S0.reg .rdi == some (.load 0 72 8) && w107.S0.reg .r8 == some (.reg .r14) &&
    w107.S0.reg .r9 == some (.load 0 112 4) && w107.S0.reg .r10 == some (tr .W32 .rbx) &&
    w107.S0.reg .r11 == some (rb .r11 40) && w107.S0.reg .r14 == some (rb .r14 32) &&
    w107.S0.reg .r15 == some (rb .r15 56)) = true := by decide +kernel

/-- `n` against the length after the push. -/
def moreS : SBool := .not (.cmp .eq .W64 (.load 0 48 8) (.bin .add .W64 (.reg .r13) (.lit 1)))

/-- The immediate's second word: EDI, then R8D above it. -/
def raxS : Sym := .bin .or .W64 (tr .W32 .rdi) (.bin .shl .W64 (.reg .r8) (.lit 32))

/-- The store's and the counters' facts. -/
def stOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 16) && S.regions == [19680, 40] &&
    S.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    S.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    S.reg .rbp == some (.reg .rbp) && writesWithin S [(0, 512, 520), (1, 0, 40)] &&
    loadSym S.mem 0 512 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    loadSym S.mem 1 0 1 == .un (.bytes 0 1) .W64 (tr .W8 .rcx) &&
    loadSym S.mem 1 1 1 == .un (.bytes 0 1) .W64 (tr .W8 .r15) &&
    loadSym S.mem 1 2 1 == .un (.bytes 0 1) .W64 (tr .W8 .r11) &&
    loadSym S.mem 1 3 1 == .un (.bytes 0 1) .W64 (tr .W8 .r14) &&
    loadSym S.mem 1 4 4 == tr .W32 .rdx && loadSym S.mem 1 8 8 == .reg .rsi &&
    loadSym S.mem 1 16 8 == raxS && loadSym S.mem 1 8 4 == .un (.bytes 0 4) .W64 (.reg .rsi) &&
    loadSym S.mem 1 12 4 == .un (.bytes 4 4) .W64 (.reg .rsi) && loadSym S.mem 1 16 4 == .un (.bytes 0 4) .W64 raxS &&
    loadSym S.mem 1 20 4 == .un (.bytes 4 4) .W64 raxS &&
    loadSym S.mem 1 24 4 == tr .W32 .rbx && loadSym S.mem 1 28 4 == tr .W32 .r10 &&
    loadSym S.mem 1 32 4 == tr .W32 .r9

theorem f119 : stOk w119.S0 = true := by decide +kernel

/-- The capacity's test. -/
def capZS : SBool := .cmp .eq .W64 (.load 0 496 8) (.lit 0)

theorem f1094 : (w1094.S0.reg .rsp == some (.ptr 0 16) && w1094.S0.mem == [] && w1094.S0.regions == [19680] &&
    w1094.S1.reg .rsp == some (.ptr 0 8) && w1094.S1.regions == [19680] &&
    writesWithin w1094.S1 [(0, 8, 16)] && w1094.S1.reg .rdi == some (.load 0 504 8)) = true := by decide +kernel

end

end X86.Pilot.FvPGOpWalks
