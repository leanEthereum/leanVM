module

public import X86.Pilot.Drop4
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Drop_41d1754b
public meta import X86.Code.F.Drop_41d1754b
public meta import X86.Sym

/-!
# `<Vec<(u32, Vec<RHint>)> as Drop>::drop`: the walks

Region 0 is the frame (72 bytes from 64 below the return address: the pushes at 8 to 64, a call's return address at
0). The outer head (13) and the outer buffer (42) see the element (region 1, at the alias of R14 plus 32 R15). The
inner head (21) dispatches through `.LJTI92_0` on the tag: one walk per tag (`wI t`), the `RHint` region 1 (RBP 16
into it), its tag known bytes, the table region 2 and its entry a known word, the label it holds; all decided at once
(`wI_ok`). Cuts: the outer head (13), the inner head (21), after an `RHint` (24, reached from `free`'s return at 41),
after the inner loop (42), after the outer buffer (48).
-/

namespace X86.Pilot.Drop4

open X86.Sym X86.Code.F.Drop_41d1754b
open X86.Pilot.DropSeq (saves com savesOk mid cl)

@[expose] public section

def cuts : List Nat := [13, 21, 24, 42, 48]

/-- The element's address as the binary computes it at the outer head. -/
def eT : Sym := .bin .add .W64 (.reg .r14) (.bin .shl .W64 (.reg .r15) (.lit 5))
/-- ... and after the inner loop. -/
def tT : Sym := .bin .add .W64 (.reg .r14) (.reg .r12)

def eS : SState := init [72] [(.rsp, .ptr 0 64)]
def hS : SState := init [72, 32] [(.rsp, .ptr 0 8)] [] [] [(eT, 1, 0)]
def uS : SState := init [72] [(.rsp, .ptr 0 8)]
def tS : SState := init [72, 32] [(.rsp, .ptr 0 8)] [] [] [(tT, 1, 0)]

/-- The inner head at tag `t`. -/
def SI (t : Nat) : SState :=
  ((init [72, 40, 128] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 16)] [(jtL, 2)]).withKnownBytes 1 0 4 (.lit t)).withKnownBytes
    2 (8 * t) 8 (.label (jtLab t))

/-- Where the indirect jump lands at tag `t`. -/
def tgt (t : Nat) : Nat :=
  match cls t with
  | some 16 => 29
  | some _ => 34
  | none => 24

/-- The inner head's walk at tag `t`. -/
def wI (t : Nat) : Option (List Leaf) := run code ((23, tgt t) :: jumps) cuts 21 (SI t)

sym_walk wE := run code jumps cuts 0 eS
sym_walk wH := run code jumps cuts 13 hS
sym_walk wJ := run code jumps cuts 41 uS
sym_walk wB := run code jumps cuts 24 uS
sym_walk wT := run code jumps cuts 42 tS
sym_walk wU := run code jumps cuts 48 uS

/-- The inner loop's registers kept. -/
def keeps (S : SState) : Bool :=
  S.reg .r12 == some (.reg .r12) && S.reg .r13 == some (.reg .r13) && S.reg .r15 == some (.reg .r15)

/-- A capacity's test. -/
def zc (o : Nat) : SBool := .cmp .eq .W64 (.load 1 o 8) (.lit 0)

/-- An inner head's leaf, the owned vector at `c`: after the `RHint` (its capacity zero), or `free` on its buffer. -/
def iLeaf (c : Option Nat) (lf : Leaf) : Bool :=
  lf.S.reg .rbp == some (.ptr 1 16) && keeps lf.S && lf.S.regions == [72, 40, 128] &&
  if lf.stop = .at 24 then mid lf.S && c.all fun o => lf.conds.contains (zc o, true)
  else decide (lf.stop = .call "free" 41) && cl lf.S &&
    c.any fun o => lf.conds.contains (zc o, false) && lf.S.reg .rdi == some (.load 1 (o + 8) 8)

theorem wI_ok : ∀ t < 16, (match wI t with | some lv => lv.all (iLeaf (cls t)) | none => false) = true := by
  decide +kernel

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 72) && wE.S0.mem == [] && popsOk wE.S0 0 [] &&
    wE.S1.reg .rsp == some (.ptr 0 8) && wE.S1.reg .rbx == some (.reg .rsi) && wE.S1.reg .r14 == some (.reg .rdi) &&
    wE.S1.reg .r15 == some (.lit 0) && writesWithin wE.S1 [(0, 8, 64)] && savesOk wE.S1 &&
    wE.S0.regions == [72] && wE.S1.regions == [72]) = true := by decide +kernel

/-- `32 i` as the binary computes it. -/
def r12S : Sym := .bin .shl .W64 (.reg .r15) (.lit 5)

theorem wH_ok : (mid wH.S0 && mid wH.S1 && wH.S0.reg .r15 == some (.reg .r15) && wH.S1.reg .r15 == some (.reg .r15) &&
    wH.S0.reg .r12 == some r12S && wH.S1.reg .r12 == some r12S && wH.S1.reg .r13 == some (.load 1 24 8) &&
    wH.S1.reg .rbp == some (.bin .add .W64 (.lit 16) (.load 1 16 8)) &&
    wH.S0.regions == [72, 32] && wH.S1.regions == [72, 32]) = true := by decide +kernel

theorem wJ_ok : (mid wJ.S0 && keeps wJ.S0 && wJ.S0.reg .rbp == some (.reg .rbp) && wJ.S0.regions == [72]) = true := by
  decide +kernel

theorem wB_ok : (mid wB.S0 && wB.S0.reg .r12 == some (.reg .r12) && wB.S0.reg .r15 == some (.reg .r15) &&
    wB.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    wB.S0.reg .rbp == some (.bin .add .W64 (.lit 40) (.reg .rbp)) && wB.S0.regions == [72]) = true := by
  decide +kernel

theorem wT_ok : (mid wT.S0 && cl wT.S1 && wT.S0.reg .r15 == some (.reg .r15) && wT.S1.reg .r15 == some (.reg .r15) &&
    wT.S1.reg .rdi == some (.load 1 16 8) && wT.S0.regions == [72, 32] && wT.S1.regions == [72, 32]) = true := by
  decide +kernel

theorem wU_ok : (mid wU.S0 && wU.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    wU.S1.reg .rsp == some (.ptr 0 72) && wU.S1.mem == [] && popsOk wU.S1 0 saves &&
    wU.S0.regions == [72] && wU.S1.regions == [72]) = true := by decide +kernel

end

end X86.Pilot.Drop4
