module

public import X86.Pilot.DropPgmModel
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Ptr_drop_glue_5d7b6841
public meta import X86.Code.F.Ptr_drop_glue_5d7b6841
public meta import X86.Sym

/-!
# The drop glue of `Program`: the walks

Region 0 is the frame (72 bytes from 64 below the return address: the pushes at 8 to 64, a call's return address at
0); region 1 the `Program` (`sS`, R12 at it), an element (`eltS`, RBX into it), a vector of the vector at 160 (`oS`, at
the binary's address term) or, after the tag, the `Program` again at its pointer saved at 8 in the frame (`xS`). A
walk that tests a capacity and frees a buffer is decided by `capLeaf`; the others by their own checks. The tag is
known bytes, one walk per tag (`tS`).
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Code.F.Ptr_drop_glue_5d7b6841
open X86.Pilot.DropSeq (saves savesOk)
open X86.Pilot.DropSeq2 (mid cl)

@[expose] public section

def cuts : List Nat := [13, 18, 22, 28, 33, 37, 42, 47, 52, 75, 82, 87, 91, 97, 101]

/-- `3 i` as the binary computes it from R12. -/
def r13S : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))
/-- A vector of the vector at 160, at the outer head. -/
def a75 : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 r13S (.lit 8))
/-- ... and after its elements. -/
def a91 : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r13) (.lit 8))

def eS : SState := init [72, 232] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]
def sS : SState := init [72, 232] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
def fS : SState := init [72] [(.rsp, .ptr 0 8)]
def eltS (o : Nat) : SState := init [72, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 o)]
def tS (t : Nat) : SState := sS.withKnownBytes 1 224 4 (.lit t)
def oS (a : Sym) : SState := init [72, 24] [(.rsp, .ptr 0 8)] [] [] [(a, 1, 0)]
def xS : SState := init [72, 232] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0)]

/-- Every leaf of a walk satisfies `P`. -/
def allL (w : Option (List Leaf)) (P : Leaf → Bool) : Bool :=
  match w with
  | some lv => lv.all P
  | none => false

/-- A capacity's test. -/
def zc (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The registers `ks` as at the start `S0`. -/
def keepsAll (S0 : SState) (ks : List Reg64) (S : SState) : Bool :=
  ks.all fun q => S.reg q == S0.reg q && (S0.reg q).isSome

/-- A leaf of a walk from `S0` freeing the buffer whose capacity is at `o` in region `r`: at `c` with the capacity
zero, or `free` on `rdi` returning to `c`; the registers `ks` kept. -/
def capLeaf (S0 : SState) (c r o : Nat) (rdi : Sym) (ks : List Reg64) (lf : Leaf) : Bool :=
  keepsAll S0 ks lf.S &&
  if lf.stop = .at c then mid lf.S && lf.conds.contains (zc r o, true)
  else decide (lf.stop = .call "free" c) && cl lf.S && lf.conds.contains (zc r o, false) && lf.S.reg .rdi == some rdi

theorem c18_ok : allL (run code jumps cuts 18 sS) (capLeaf sS 22 1 24 (.reg .r14) [.r12, .r14]) = true := by
  decide +kernel
theorem c28_ok :
    allL (run code jumps cuts 28 (eltS 8)) (capLeaf (eltS 8) 33 1 0 (.load 1 8 8) [.r12, .r14, .r15, .rbx]) = true := by
  decide +kernel
theorem c37_ok : allL (run code jumps cuts 37 sS) (capLeaf sS 42 1 48 (.reg .r14) [.r12, .r14]) = true := by
  decide +kernel
theorem c42_ok : allL (run code jumps cuts 42 sS) (capLeaf sS 47 1 72 (.load 1 80 8) [.r12, .r14]) = true := by
  decide +kernel
theorem c47_ok : allL (run code jumps cuts 47 sS) (capLeaf sS 52 1 104 (.load 1 112 8) [.r12, .r14]) = true := by
  decide +kernel
theorem c82_ok : allL (run code jumps cuts 82 (eltS 16))
    (capLeaf (eltS 16) 87 1 8 (.load 1 16 8) [.r12, .r13, .r14, .r15, .rbx, .rbp]) = true := by
  decide +kernel
theorem c91_ok : allL (run code jumps cuts 91 (oS a91))
    (capLeaf (oS a91) 97 1 0 (.load 1 8 8) [.r12, .r13, .r14, .r15]) = true := by
  decide +kernel

sym_walk wE := run code jumps cuts 0 eS
sym_walk w13 := run code jumps cuts 13 sS
sym_walk w22 := run code jumps cuts 22 sS
sym_walk w33 := run code jumps cuts 33 fS
sym_walk w52a := run code jumps cuts 52 (tS 0)
sym_walk w52b := run code jumps cuts 52 (tS 2)
sym_walk w52c := run code jumps cuts 52 (tS 3)
sym_walk w75 := run code jumps cuts 75 (oS a75)
sym_walk w87 := run code jumps cuts 87 fS
sym_walk w97 := run code jumps cuts 97 fS
sym_walk wX := run code jumps cuts 101 xS

/-- The registers `ks` unchanged. -/
def same (ks : List Reg64) (S : SState) : Bool := ks.all fun q => S.reg q == some (.reg q)

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 8) && wE.S0.reg .r12 == some (.ptr 1 0) &&
    writesWithin wE.S0 [(0, 0, 64)] && savesOk wE.S0 && wE.S1.reg .rsp == some (.ptr 0 0) &&
    wE.S1.reg .r12 == some (.ptr 1 0) && wE.S1.reg .rdi == some (.load 1 8 8) && writesWithin wE.S1 [(0, 0, 64)] &&
    savesOk wE.S1 && wE.S0.regions == [72, 232] && wE.S1.regions == [72, 232]) = true := by decide +kernel

theorem w13_ok : (cl w13.S0 && w13.S0.reg .rdi == some (.load 1 32 8) && w13.S0.reg .rsi == some (.load 1 40 8) &&
    w13.S0.reg .r12 == some (.ptr 1 0) && w13.S0.reg .r14 == some (.load 1 32 8) &&
    w13.S0.regions == [72, 232]) = true := by decide +kernel

theorem w22_ok : (mid w22.S0 && mid w22.S1 && w22.S0.reg .r12 == some (.ptr 1 0) &&
    w22.S1.reg .r12 == some (.ptr 1 0) && w22.S0.reg .r14 == some (.load 1 56 8) &&
    w22.S1.reg .r14 == some (.load 1 56 8) && w22.S1.reg .r15 == some (.load 1 64 8) &&
    w22.S1.reg .rbx == some (.bin .add .W64 (.load 1 56 8) (.lit 8)) && w22.S0.regions == [72, 232] &&
    w22.S1.regions == [72, 232]) = true := by decide +kernel

theorem w33_ok : (mid w33.S0 && same [.r12, .r14] w33.S0 &&
    w33.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    w33.S0.reg .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w33.S0.regions == [72]) = true := by
  decide +kernel

theorem w52a_ok : (w52a.S0.reg .rsp == some (.ptr 0 8) && w52a.S1.reg .rsp == some (.ptr 0 8) &&
    writesWithin w52a.S0 [(0, 0, 16)] && writesWithin w52a.S1 [(0, 0, 16)] &&
    loadSym w52a.S0.mem 0 8 8 == .ptr 1 0 && loadSym w52a.S1.mem 0 8 8 == .ptr 1 0 &&
    w52a.S0.reg .r14 == some (.load 1 168 8) && w52a.S1.reg .r14 == some (.load 1 168 8) &&
    w52a.S1.reg .r15 == some (.load 1 176 8) && w52a.S1.reg .r12 == some (.lit 0) &&
    w52a.S0.regions == [72, 232] && w52a.S1.regions == [72, 232]) = true := by decide +kernel

theorem w52b_ok : (w52b.S0.reg .rsp == some (.ptr 0 72) && w52b.S0.mem == [] && popsOk w52b.S0 0 saves &&
    w52b.S0.regions == [72, 232]) = true := by decide +kernel

theorem w52c_ok : (w52c.S0.reg .rsp == some (.ptr 0 72) && w52c.S0.mem == [] && popsOk w52c.S0 0 saves &&
    w52c.S0.regions == [72, 232]) = true := by decide +kernel

theorem w75_ok : (mid w75.S0 && mid w75.S1 && same [.r12, .r14, .r15] w75.S0 && same [.r12, .r14, .r15] w75.S1 &&
    w75.S0.reg .r13 == some r13S && w75.S1.reg .r13 == some r13S && w75.S1.reg .rbp == some (.load 1 16 8) &&
    w75.S1.reg .rbx == some (.bin .add .W64 (.lit 16) (.load 1 8 8)) && w75.S0.regions == [72, 24] &&
    w75.S1.regions == [72, 24]) = true := by decide +kernel

theorem w87_ok : (mid w87.S0 && same [.r12, .r13, .r14, .r15] w87.S0 &&
    w87.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) &&
    w87.S0.reg .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w87.S0.regions == [72]) = true := by
  decide +kernel

theorem w97_ok : (mid w97.S0 && same [.r14, .r15] w97.S0 &&
    w97.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w97.S0.regions == [72]) = true := by
  decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 72) && wX.S0.mem == [] && popsOk wX.S0 0 saves &&
    wX.S1.reg .rsp == some (.ptr 0 64) && wX.S1.mem == [] && popsOk wX.S1 0 saves &&
    wX.S1.reg .rdi == some (.reg .r14) && wX.S0.regions == [72, 232] && wX.S1.regions == [72, 232]) = true := by
  decide +kernel

end

end X86.Pilot.DropPgm
