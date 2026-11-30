module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-!
# The walks of `skip::sums`' fold body (`New_call_4`), stage 5: the sums at the mixed points

From 367 (`w367`: the closure, region 2, at frame word 32; `at`, region 3, at closure word 16) to the loop's head
381. Turn `t` (`wT t`, R8 known, `MIXED_POINTS` a known table): row `t`'s two sums stored as `AtS::eval`'s three words
at frame 6752 (`evS`, the row's words as the binary reads them back from its `vinserti128`/`vperm2i128` pairs,
`lnS`), on to the byte loop (442) or, with no tables, to the product (460). Byte `b` of the byte loop (`wB b`, table
`b` region 2, the byte's entry bounded): one entry per limb XORed in. The product (`wX t`, `tasks[j]` region 2) into
the accumulator's slot, on to the next turn, or after the last to the next task (48) or the fold's end (495). A
`ud2` leaf is the check `j < tasks.len` failing (`trapC`).
-/

namespace X86.Pilot.NC4BodyWalks5

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyWalks4
open X86.Pilot.EmbedRunModel (knownOf)

@[expose] public section

/-! ## Into the loop -/

def S367 : SState := ((fr [40, 48]).withAlias (.load 0 32 8) 2 0).withAlias (.load 2 16 8) 3 0
sym_walk w367 := run code jumps [381] 367 S367

def rsiS : Sym := .ite (.cmp .ult .W64 (.load 3 40 8) (.lit 24)) (.load 3 40 8) (.lit 24)
def rdiS : Sym := .bin .add .W64 (.load 2 24 8) (.bin .shl .W64 (.load 0 72 8) (.lit 4))

theorem w367_ok : (frOk w367.S0 && w367.S0.reg .rax == some (.load 2 32 8) &&
    w367.S0.reg .rcx == some (.load 3 32 8) && w367.S0.reg .rdx == some (.load 3 40 8) &&
    w367.S0.reg .rsi == some rsiS && w367.S0.reg .rdi == some rdiS && w367.S0.reg .r8 == some (.lit 0) &&
    w367.S0.reg .r13 == some (.load 0 72 8) && kp w367.S0 [.r12] && writesWithin w367.S0 [] &&
    w367.S0.regions == [92032, 56, 40, 48]) = true := by decide +kernel

/-! ## A turn -/

/-- The order the binary XORs a half's even (or odd) words in. -/
def pe (u : Nat) : Nat := [0, 4, 2, 6, 8, 12, 10, 14].getD u 0

def ST (t : Nat) : SState := ((init [92032, 56, 2080] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r8, .lit t)]
  [(lab2, 2)]).withAlign 0 5).withKnownList (knownOf 2 mixB)
def wT (t : Nat) : Option (List Leaf) := run code jumps [442, 460] 381 (ST t)

/-- Row `t`'s word `w`, its four words from `4 g`. -/
def rowL (t w : Nat) : Sym := .load 0 (58592 + 256 * t + 8 * w) 8
def rowV (t g : Nat) : VSym := .lanes4 (rowL t (4 * g)) (rowL t (4 * g + 1)) (rowL t (4 * g + 2)) (rowL t (4 * g + 3))
/-- Lane `i` of `vinserti128 $1` (`s = 0`) or `vperm2i128 $49` of `A`, `B`. -/
def vl (s : Nat) (A B : VSym) (i : Nat) : Sym :=
  .vlane (.un .low .W256 (.bin (if s = 0 then .insert128 1 else .permute128 49) .W256 A B)) i
/-- Row `t`'s word `w` as the binary reads it back. -/
def lnS (t w : Nat) : Sym :=
  vl (w % 8 / 2 % 2) (rowV t (2 * (w / 8))) (rowV t (2 * (w / 8) + 1)) (w % 2 + 2 * (w % 8 / 4))
/-- The XOR of words `b + pe u`, `u < n`, from zero. -/
def chS (t b : Nat) : Nat → Sym
  | 0 => .lit 0
  | n + 1 => .bin .xor .W64 (chS t b n) (lnS t (b + pe n))
/-- `AtS::eval`'s word `q`. -/
def evS (t q : Nat) : Sym :=
  if q = 0 then chS t 0 8 else if q = 1 then .bin .xor .W64 (chS t 16 8) (chS t 1 8) else chS t 17 8

/-- A stop that is not a call. -/
def noCall : Stop → Bool
  | .call _ _ => false
  | _ => true

/-- `j < tasks.len` failing. -/
def cU : SBool := .cmp .ult .W64 (.reg .r13) (.reg .rax)
def trapC (p : SBool × Bool) : Bool := p == (.not cU, true) || p == (cU, false)
/-- No tables. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)

/-- A turn's state at its leaves. -/
def tMem (t : Nat) (S : SState) : Bool :=
  S.regions == [92032, 56, 2080] && frOk S && kp S [.rax, .rcx, .rdx, .rsi, .rdi, .r12, .r13] &&
    S.reg .r8 == some (.lit t) && S.reg .r9 == some (.lit (mpP t)) && S.reg .r10 == some (.lit 0) &&
    S.reg .r11 == some (.lit 0) && writesWithin S [(0, 6752, 6896)] &&
    (List.range 3).all fun q => loadSym S.mem 0 (6752 + 8 * q) 8 == evS t q

def tLeaf (t : Nat) (lf : Leaf) : Bool :=
  noCall lf.stop && ((lf.stop == .stuck 526 && lf.conds.any trapC) ||
    (tMem t lf.S && ((lf.stop == .at 442 && lf.S.reg .rbx == some (.reg .rcx) && lf.S.reg .r14 == some (.lit 0) &&
      lf.conds.any (fun p => p == (zC, false) || p == (.not zC, true))) ||
      (lf.stop == .at 460 && lf.conds.any (fun p => p == (zC, true))))))

def tOk (t : Nat) : Bool :=
  match wT t with
  | some lv => lv.all (tLeaf t)
  | none => false

/-! ## The byte loop -/

/-- Byte `b`'s entry offset in its table: the byte, zero-extended, times 16. -/
def idxS (b : Nat) : Sym := .bin .shl .W32 (.un (.zext .W8) .W32 (.load 0 (6752 + b) 1)) (.lit 4)
def SB (b : Nat) : SState := ((init [92032, 56, 4096] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r14, .lit b),
  (.rbx, .ptr 2 0)]).withAlign 0 5).withBound (idxS b) 4081
def wB (b : Nat) : Option (List Leaf) := run code jumps [442, 460] 442 (SB b)

/-- The last byte. -/
def eqS (b : Nat) : SBool := .cmp .eq .W64 (.reg .rsi) (.lit (b + 1))

def bMem (b : Nat) (S : SState) : Bool :=
  S.regions == [92032, 56, 4096] && frOk S && kp S [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r12, .r13] &&
    writesWithin S [] && S.reg .r10 == some (.bin .xor .W64 (.reg .r10) (.loadx 2 8 (idxS b) 8)) &&
    S.reg .r11 == some (.bin .xor .W64 (.reg .r11) (.loadx 2 0 (idxS b) 8))

def bLeaf (b : Nat) (lf : Leaf) : Bool :=
  noCall lf.stop && ((lf.stop == .stuck 526 && lf.conds.any trapC) ||
    (bMem b lf.S && ((lf.stop == .at 442 && lf.S.reg .rbx == some (.ptr 2 4096) &&
      lf.S.reg .r14 == some (.lit (b + 1)) && lf.conds.any (fun p => p == (.not (eqS b), true))) ||
      (lf.stop == .at 460 && lf.conds.any (fun p => p == (.not (eqS b), false))))))

def bOk (b : Nat) : Bool :=
  match wB b with
  | some lv => lv.all (bLeaf b)
  | none => false

/-! ## The product -/

def SX (t : Nat) : SState := (init [92032, 56, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r8, .lit t),
  (.r9, .lit (mpP t)), (.rdi, .ptr 2 0)]).withAlign 0 5
def wX (t : Nat) : Option (List Leaf) := run code jumps [381, 48, 495] 460 (SX t)

/-- A carry-less product of R10 or R11 by `tasks[j]`'s limb at `o`. -/
def clV (r : Reg64) (o : Nat) : VSym :=
  .bin (.clmul 0) .W128 (.lanes4 (.reg r) (.lit 0) (.lit 0) (.lit 0)) (.lanes4 (.load 2 o 8) (.lit 0) (.lit 0) (.lit 0))
/-- `e1 = a1 b0 ^ a0 b1`. -/
def midV : VSym := .bin .xor .W128 (clV .r10 0) (clV .r11 8)
/-- The slot's word `e` after the product, the slot at `o`. -/
def prS (o e : Nat) : Sym :=
  if e < 2 then .vlane (.un .low .W128 (.bin .xor .W128 (.bin .xor .W128 (clV .r10 8) (clV .r11 0))
    (.lanes4 (.load 0 o 8) (.load 0 (o + 8) 8) (.lit 0) (.lit 0)))) e
  else if e = 2 then .bin .xor .W64 (.load 0 (o + 16) 8) (.bin .xor .W64
    (.bin .add .W64 (.vlane (clV .r10 8) 0) (.vlane (clV .r10 8) 0)) (.vlane midV 0))
  else .bin .xor .W64 (.load 0 (o + 24) 8) (.bin .xor .W64
    (.tern .shld .W64 (.vlane (clV .r10 8) 1) (.vlane (clV .r10 8) 0) (.lit 1)) (.vlane midV 1))

/-- The slot of turn `t`'s point. -/
def slO (t : Nat) : Nat := 1568 + 32 * mpP t

def xMem (t : Nat) (S : SState) : Bool :=
  S.regions == [92032, 56, 16] && frOk S && kp S (if t < 129 then [.rax, .rcx, .rdx, .rsi, .r12, .r13] else [.r12]) &&
    S.reg .rdi == some (.ptr 2 0) && writesWithin S [(0, slO t, slO t + 32)] &&
    (List.range 4).all fun e => loadSym S.mem 0 (slO t + 8 * e) 8 == prS (slO t) e

/-- The task's last: `j + 1` against the block's end. -/
def cE : SBool := .cmp .eq .W64 (.load 0 64 8) (.load 0 40 8)

def xLeaf (t : Nat) (lf : Leaf) : Bool :=
  noCall lf.stop && xMem t lf.S && if t < 129 then lf.stop == .at 381 && lf.S.reg .r8 == some (.lit (t + 1))
    else (lf.stop == .at 48 && lf.S.reg .r8 == some (.load 0 64 8) && lf.conds.any (fun p => p == (.not cE, true))) ||
      (lf.stop == .at 495 && lf.S.reg .rbx == some (.load 0 56 8) && lf.S.reg .r14 == some (.load 0 48 8) &&
        lf.conds.any (fun p => p == (.not cE, false)))

def xOk (t : Nat) : Bool :=
  match wX t with
  | some lv => lv.all (xLeaf t)
  | none => false

theorem bOk_all : ∀ b < 24, bOk b = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks5
