module

public import ProverAsm.Runtime.X64.Fmt.Disp
public meta import ProverAsm.Runtime.X64.Fmt.Disp
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32

/-!
# `<usize as Display>::fmt` and `<u32 as Display>::fmt`: their cuts and walks

The two functions are one, on other registers (`Fn`). They write a number's digits from the right into a buffer that
ends 32 bytes into the frame: four at a time while the rest is at least 1000, then two, then one, each pair from the
table `fmtDigits`; then they call `Formatter::pad_integral`.

The counter `a` is 20 less the digits written, so the text starts at the frame's byte `12 + a`; each cut that has it is
a family over `a`. The cuts: `cL` the loop's head, `cQ` in it after the division by 10000, `cM` before its two loads
from the table, `cT` after the loop, `cU` before the load of its pair, `cV` before the last digit's tests, `cW` before
its load, `cX` before the call, `cY` after it. A loaded pair is a region of its own, that an alias finds.

Ghosts: 20 the number, 21 the rest, 22 to 24 indices and quotients, 25 and 26 the loaded pairs' addresses.
-/

namespace ProverAsm.Runtime.X64.Fmt.Num

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.Fmt.Disp (padIntSym)

set_option Elab.async false

@[expose] public section

/-- One of the two functions: its code; the argument's width and bytes; what its counter register is below `a`; the
registers of the counter, of the counter in the loop, the table, the number, the rest at the loop's head, the rest
after the loop, the loop's multiplier, the first pair's index and the rest after the last pair; the quotients by 10000
and by 100 of ghost 21; a move of a value of its width; the two branch conditions on ghost 21; the cuts. -/
structure Fn where
  code : List Directive
  label : Label
  w : Width
  lo : Nat
  off : Nat
  rA : Reg64
  rAM : Reg64
  rD : Reg64
  rN : Reg64
  rL : Reg64
  rT : Reg64
  rC : Reg64
  rI : Reg64
  rQ : Reg64
  c : Nat
  qE : Sym
  uQ : Sym
  mv : Sym → Sym
  loopC : SBool
  tC : SBool
  iL : Nat
  iQ : Nat
  iM : Nat
  iT : Nat
  iU : Nat
  iV : Nat
  iW : Nat
  iX : Nat
  ret : Nat

/-- A value's low 32 bits. -/
def t32 (x : Sym) : Sym := .un .trunc .W32 x

/-- A value's low 16 bits. -/
def z16 (x : Sym) : Sym := .un (.zext .W16) .W32 x

/-- The number's `Display::fmt` for `usize` (`u64`'s). -/
def fUsize : Fn where
  code := ProverX64V3Clmul.Runtime.FmtUsize.code
  label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"
  w := .W64
  lo := 8
  off := 0
  rA := .rax
  rAM := .r10
  rD := .rdi
  rN := .r8
  rL := .rcx
  rT := .rdx
  rC := .r9
  rI := .rax
  rQ := .rcx
  c := 3777893186295716171
  qE := .bin .shr .W64 (.bin .mulhi .W64 (.var 21) (.lit 3777893186295716171)) (.lit 11)
  uQ := .bin .shr .W32 (.bin .mul .W32 (z16 (.bin .shr .W32 (t32 (.var 21)) (.lit 2))) (.lit 5243)) (.lit 17)
  mv := id
  loopC := .and (.not (.cmp .ult .W64 (.var 21) (.lit 9999999))) (.not (.cmp .eq .W64 (.var 21) (.lit 9999999)))
  tC := .cmp .ult .W64 (.var 21) (.lit 10)
  iL := 14
  iQ := 22
  iM := 26
  iT := 35
  iU := 46
  iV := 50
  iW := 57
  iX := 60
  ret := 70

/-- The number's `Display::fmt` for `u32`. -/
def fU32 : Fn where
  code := ProverX64V3Clmul.Runtime.FmtU32.code
  label := "_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt"
  w := .W32
  lo := 4
  off := 10
  rA := .rdx
  rAM := .rdx
  rD := .rax
  rN := .rcx
  rL := .r9
  rT := .rdi
  rC := .r8
  rI := .r10
  rQ := .r8
  c := 3518437209
  qE := .bin .shr .W64 (.bin .mul .W64 (t32 (.var 21)) (.lit 3518437209)) (.lit 45)
  uQ := .bin .shr .W32 (.bin .mul .W32 (.bin .shr .W32 (z16 (.var 21)) (.lit 2)) (.lit 5243)) (.lit 17)
  mv := t32
  loopC := .and (.not (.cmp .ult .W32 (.var 21) (.lit 9999999))) (.not (.cmp .eq .W32 (.var 21) (.lit 9999999)))
  tC := .or (.cmp .ult .W32 (.var 21) (.lit 9)) (.cmp .eq .W32 (.var 21) (.lit 9))
  iL := 14
  iQ := 21
  iM := 25
  iT := 34
  iU := 44
  iV := 48
  iW := 55
  iX := 58
  ret := 68

/-! ## The cuts -/

/-- The entry: region 1 the number. -/
def cE (f : Fn) : Cut2 := Cut2.entry 48 [(5, f.lo)] [] [] 0 [1]

/-- A cut after the entry, at `i`: a call returns to `ret`; the regions `rs` besides the frame, with the aliases `al`;
the registers `regs` besides the frame's, the saved ones, the `Formatter`, the table and the number. -/
def mid (f : Fn) (i ret : Nat) (rs : List (Nat × Nat)) (al : List (Sym × Nat × Int)) (regs : List (Reg64 × Sym)) :
    Cut2 where
  i := i
  rs := (17, 56) :: rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.rsi, .var 4), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
    (.r15, .var 15), (f.rD, .label fmtDigitsLabel), (f.rN, .var 20)] ++ regs
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 1⟩]
  aliases := al
  dirty := [(0, 0, 48)]
  ret := ret
  ro := (List.range rs.length).map (· + 1)

/-- The counter's value. -/
def cnt (f : Fn) (a : Nat) : Sym := .lit (a - f.off)

/-- The address of the pair `x`. -/
def pairAt (x : Sym) : Sym := .bin .add .W64 (.label fmtDigitsLabel) (.bin .mul .W64 x (.lit 2))

/-- The loop's head. -/
def cL (f : Fn) (a : Nat) : Cut2 := mid f f.iL 0 [] [] [(f.rA, cnt f a), (f.rL, .var 21), (f.rC, .lit f.c)]

/-- In the loop, after the division by 10000. -/
def cQ (f : Fn) (a : Nat) : Cut2 :=
  mid f f.iQ 0 [] [] [(f.rAM, cnt f a), (f.rL, .var 21), (f.rC, .lit f.c), (f.rT, .var 24), (.r11, .var 23)]

/-- In the loop, before its two loads from the table. -/
def cM (f : Fn) (a : Nat) : Cut2 :=
  mid f f.iM 0 [(25, 2), (26, 2)] [(pairAt (.var 22), 1, 0), (pairAt (z16 (.var 23)), 2, 0)]
    [(f.rAM, cnt f a), (f.rL, .var 21), (f.rC, .lit f.c), (f.rT, .var 24), (f.rI, .var 22), (.r11, .var 23)]

/-- After the loop. -/
def cT (f : Fn) (a : Nat) : Cut2 := mid f f.iT 0 [] [] [(f.rA, cnt f a), (f.rT, .var 21)]

/-- Before the load of the last pair. -/
def cU (f : Fn) (a : Nat) : Cut2 :=
  mid f f.iU 0 [(25, 2)] [(pairAt (.var 22), 1, 0)] [(f.rA, cnt f a), (f.rT, .var 22), (f.rQ, .var 21)]

/-- Before the last digit's tests. -/
def cV (f : Fn) (a : Nat) : Cut2 := mid f f.iV 0 [] [] [(f.rA, cnt f a), (f.rT, .var 21)]

/-- Before the load of the last digit. -/
def cW (f : Fn) (a : Nat) : Cut2 :=
  mid f f.iW 0 [(25, 2)] [(pairAt (.var 22), 1, 0)] [(f.rA, cnt f a), (f.rT, .var 22)]

/-- Before the call: the last digit may be in the table's register. -/
def cX (f : Fn) (a : Nat) : Cut2 :=
  let c := mid f f.iX f.ret [] [] [(f.rA, cnt f a)]
  { c with regs := c.regs.filter fun p ↦ decide (p.1 ≠ f.rD) }

/-- After the call: RAX its result (ghost 30). -/
def cY (f : Fn) : Cut2 where
  i := f.ret
  rs := [(17, 56)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.rax, .var 30), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
    (.r15, .var 15)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 1⟩]
  dirty := [(0, 0, 48)]

/-! ## The edges' ghosts -/

/-- The rest modulo 10000, after its division. -/
def rE (f : Fn) : Sym := .bin .sub .W32 (t32 (.var 21)) (.bin .mul .W32 f.qE (.lit 10000))

/-- The first pair. -/
def i1E : Sym := .bin .shr .W32 (.bin .mul .W32 (.var 23) (.lit 5243)) (.lit 19)

/-- The second pair. -/
def i2E : Sym := .bin .sub .W32 (.var 23) (.bin .mul .W32 i1E (.lit 100))

/-- The last pair. -/
def iUE (f : Fn) : Sym := z16 (.bin .sub .W32 (.var 21) (.bin .mul .W32 f.uQ (.lit 100)))

/-- The last digit. -/
def iWE : Sym := .bin .and .W32 (.var 21) (.lit 15)

def sE (f : Fn) : List (Nat × Sym) := [(20, .load 1 0 f.lo), (21, .load 1 0 f.lo)]
def sQ (f : Fn) : List (Nat × Sym) := [(23, rE f), (24, f.qE)]
def sM : List (Nat × Sym) := [(22, i1E), (23, i2E), (25, pairAt i1E), (26, pairAt (z16 i2E))]
def sL (f : Fn) : List (Nat × Sym) := [(21, f.mv (.var 24))]
def sT : List (Nat × Sym) := [(21, .var 24)]
def sU (f : Fn) : List (Nat × Sym) := [(21, f.uQ), (22, iUE f), (25, pairAt (iUE f))]
def sV (f : Fn) : List (Nat × Sym) := [(21, f.mv (.var 21))]
def sW : List (Nat × Sym) := [(22, iWE), (25, pairAt iWE)]

/-- The pair that a store of 16 bits takes from region `r`. -/
def w2 (r : Nat) : Sym := .un .trunc .W16 (z16 (.load r 0 2))

/-- The digit that a store of 8 bits takes from region 1: the pair's second. -/
def w1 : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 1 1))

/-- A register's test against `0`. -/
def isZ (f : Fn) (j : Nat) : SBool := .cmp .eq f.w (.bin .and f.w (.var j) (.var j)) (.lit 0)

/-- The number's test against 1000. -/
def ltK (f : Fn) : SBool := .cmp .ult f.w (.load 1 0 f.lo) (.lit 1000)

/-! ## The walks' checks -/

/-- A walk from the cut `A` ends in one leaf, with `φ`. -/
def one (f : Fn) (A : Cut2) (cuts : List Nat) (φ : Leaf → Bool) : Bool :=
  match run f.code (jumpTable f.code) cuts A.i A.S with
  | some [l] => φ l
  | _ => false

/-- In two leaves. -/
def two (f : Fn) (A : Cut2) (cuts : List Nat) (φ ψ : Leaf → Bool) : Bool :=
  match run f.code (jumpTable f.code) cuts A.i A.S with
  | some [l, l'] => φ l && ψ l'
  | _ => false

/-- In three leaves. -/
def three (f : Fn) (A : Cut2) (cuts : List Nat) (φ ψ χ : Leaf → Bool) : Bool :=
  match run f.code (jumpTable f.code) cuts A.i A.S with
  | some [l, l', l''] => φ l && (ψ l' && χ l'')
  | _ => false

/-- A leaf under the conditions `cs` at the cut `B`, whose regions from 1 on are new, by the ghosts `σ`; it wrote the
frame's bytes from `lo` to `hi`. -/
def edge (cs : List (SBool × Bool)) (A B : Cut2) (σ : List (Nat × Sym)) (lo hi : Nat) (l : Leaf) : Bool :=
  decide (l.conds = cs) && (decide (l.stop = .at B.i) && (edgeOk2 σ A B 1 l.S [(0, 0, 48)] &&
    ((A.dirty ++ [(0, 0, 48)]).all (covered σ [] A B) && writesWithin l.S [(0, lo, hi)])))

/-- The leaf wrote the `n` bytes of `v` at the frame's byte `o`. -/
def wrote (o n : Nat) (v : Sym) (l : Leaf) : Bool :=
  decide (∀ t < n, findWrite 0 (o + t) l.S.mem = some (v, t))

/-- The two pairs of the loop. -/
def pairs (a : Nat) (l : Leaf) : Bool := wrote (8 + a) 2 (w2 1) l && wrote (10 + a) 2 (w2 2) l

def ckE (f : Fn) : Bool :=
  two f (cE f) [f.iL, f.iT] (edge [(ltK f, true)] (cE f) (cT f 20) (sE f) 0 48)
    (edge [(ltK f, false)] (cE f) (cL f 20) (sE f) 0 48)

def ckL (f : Fn) (a : Nat) : Bool := one f (cL f a) [f.iQ] (edge [] (cL f a) (cQ f a) (sQ f) 0 0)

def ckQ (f : Fn) (a : Nat) : Bool := one f (cQ f a) [f.iM] (edge [] (cQ f a) (cM f a) sM 0 0)

def ckM (f : Fn) (a : Nat) : Bool :=
  two f (cM f a) [f.iL, f.iT]
    (fun l ↦ edge [(f.loopC, true)] (cM f a) (cL f (a - 4)) (sL f) (8 + a) (12 + a) l && pairs a l)
    (fun l ↦ edge [(f.loopC, false)] (cM f a) (cT f (a - 4)) sT (8 + a) (12 + a) l && pairs a l)

def ckT (f : Fn) (a : Nat) : Bool :=
  two f (cT f a) [f.iU, f.iV] (edge [(f.tC, true)] (cT f a) (cV f a) [] 0 0)
    (edge [(f.tC, false)] (cT f a) (cU f a) (sU f) 0 0)

def ckU (f : Fn) (a : Nat) : Bool :=
  one f (cU f a) [f.iV] fun l ↦ edge [] (cU f a) (cV f (a - 2)) (sV f) (10 + a) (12 + a) l && wrote (10 + a) 2 (w2 1) l

def ckV (f : Fn) (a : Nat) : Bool :=
  three f (cV f a) [f.iW, f.iX] (edge [(isZ f 20, true)] (cV f a) (cW f a) sW 0 0)
    (edge [(isZ f 21, true), (isZ f 20, false)] (cV f a) (cX f a) [] 0 0)
    (edge [(isZ f 21, false), (isZ f 20, false)] (cV f a) (cW f a) sW 0 0)

def ckW (f : Fn) (a : Nat) : Bool :=
  one f (cW f a) [f.iX] fun l ↦ edge [] (cW f a) (cX f (a - 1)) [] (11 + a) (12 + a) l && wrote (11 + a) 1 w1 l

/-- The call: `pad_integral(f, true, "", digits)`. -/
def ckX (f : Fn) (a : Nat) : Bool :=
  one f (cX f a) [] fun l ↦ decide (l.conds = []) && (decide (l.stop = .call padIntSym f.ret) &&
    (callOk2 [] [(.rax, 30)] [] (cX f a) (cY f) 1 l.S [(0, 0, 48)] [] [] &&
      (((cX f a).dirty ++ [(0, 0, 48)]).all (covered [] (exOf [(.rax, 30)] []) (cX f a) (cY f)) &&
        (writesWithin l.S [(0, 0, 8)] && (decide (l.S.reg .rsp = some (.ptr 0 0)) &&
          (decide (l.S.reg .rdi = some (.var 4)) && (decide (l.S.reg .rsi = some (.lit 1)) &&
            (decide (l.S.reg .r8 = some (.ptr 0 (12 + a : Nat))) && decide (l.S.reg .r9 = some (.lit (20 - a)))))))))))

def ckY (f : Fn) : Bool :=
  one f (cY f) [] fun l ↦ decide (l.conds = []) && (decide (l.stop = .ret (.var 16)) &&
    (exitOk 48 (cY f).toCut l.S (.var 16) [(0, 0, 48)] && decide (l.S.reg .rax = some (.var 30))))

/-- **The walks of a function.** -/
structure Fn.Ok (f : Fn) : Prop where
  lo : 0 < f.lo ∧ f.off ≤ 10
  e : ckE f = true
  l : ∀ a < 21, f.off + 4 ≤ a → ckL f a = true
  q : ∀ a < 21, f.off + 4 ≤ a → ckQ f a = true
  m : ∀ a < 21, f.off + 4 ≤ a → ckM f a = true
  t : ∀ a < 21, f.off ≤ a → ckT f a = true
  u : ∀ a < 21, f.off + 2 ≤ a → ckU f a = true
  v : ∀ a < 21, f.off ≤ a → ckV f a = true
  w : ∀ a < 21, f.off + 1 ≤ a → ckW f a = true
  x : ∀ a < 21, f.off ≤ a → ckX f a = true
  y : ckY f = true

end

public section

theorem usize_ok : fUsize.Ok where
  lo := by decide
  e := by decide +kernel
  l := by decide +kernel
  q := by decide +kernel
  m := by decide +kernel
  t := by decide +kernel
  u := by decide +kernel
  v := by decide +kernel
  w := by decide +kernel
  x := by decide +kernel
  y := by decide +kernel

theorem u32_ok : fU32.Ok where
  lo := by decide
  e := by decide +kernel
  l := by decide +kernel
  q := by decide +kernel
  m := by decide +kernel
  t := by decide +kernel
  u := by decide +kernel
  v := by decide +kernel
  w := by decide +kernel
  x := by decide +kernel
  y := by decide +kernel

end

end ProverAsm.Runtime.X64.Fmt.Num
