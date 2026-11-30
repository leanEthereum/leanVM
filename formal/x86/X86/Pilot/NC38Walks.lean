module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Spec.CallFrame
public import X86.Pilot.NC38Mul
public import X86.Code.F.New_call_38
public meta import X86.Code.F.New_call_38
public meta import X86.Sym
public meta import X86.Sym.Div
public meta import X86.Sym.Facts
public meta import X86.Pilot.NC38Mul

/-!
# The walks of `New_call_38` (`eq_table`'s pool task)

Region 0 is the stack, 24 bytes from RSP after the two pushes (RBX's, R14's, the return address). The entry `wE`
(region 1 the reduction table, region 2 the closure); the head `wH` (region 1 `A`'s header, 2 `B`'s, 3 `A`'s element
at `i >> 10`) to the `DIV` at 64 bits (19) or at 32 bits (73); the product from 20 or 74 (`wP j`: region 1 `B`'s
element, region 2 the output element), to the next head or the return.
-/

namespace X86.Pilot.NC38Walks

open X86 X86.Sym X86.Code.F.New_call_38
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def tblL : Label := ".LCPI290_0"

/-- The entry: the stack (0), the table (1, 16-byte aligned, its words known), the closure (2). -/
def SE : SState := (((init [24, 16, 24] [(.rsp, .ptr 0 16)] [(tblL, 1)]).withAlign 1 4).withKnownList
  [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]).withAlias (.reg .rdi) 2 0
/-- `A`'s element at `i >> 10`. -/
def aElS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .shr .W64 (.reg .rsi) (.lit 10)) (.lit 4))
/-- The head: the stack (0), `A`'s header (1), `B`'s header (2), `A`'s element (3). -/
def SH0 : SState :=
  (((init [24, 24, 24, 16] [(.rsp, .ptr 0 0)]).withAlias (.reg .r8) 1 0).withAlias (.reg .rdi) 2 0).withAlias aElS 3 0
def SH : SState := SH0.setVReg .mm0 (some tV)
/-- `B`'s element. -/
def bElS : Sym := .bin .add .W64 (.reg .r10) (.bin .shl .W64 (.reg .rdx) (.lit 4))
/-- The product: the stack (0), `B`'s element (1), the output element (2, 8 below R9). -/
def SP0 : SState := ((init [24, 16, 16] [(.rsp, .ptr 0 0)]).withAlias bElS 1 0).withAlias (.reg .r9) 2 8
def SP : SState := SP0.setVReg .mm0 (some tV)

sym_walk wE := run code jumps [54] 0 SE
sym_walk wH := run code jumps [19, 54, 73] 54 SH
/-- The product from 20 (after the `DIV` at 64 bits) or 74 (at 32 bits). -/
def wP (j : Nat) : Option (List Leaf) := run code jumps [54] j SP

/-- R9 at the head: the output element's address plus 8. -/
def r9E : Sym := .bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.lit 4)) (.load 2 16 8))

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 24) && writesWithin wE.S0 [(0, 0, 16)] &&
    wE.S0.regions == [24, 16, 24] &&
    keeps wE.S1 [.rsi, .rbp, .r12, .r13, .r15] && wE.S1.reg .rcx == some (.reg .rdx) &&
    wE.S1.reg .rdi == some (.load 2 8 8) && wE.S1.reg .r8 == some (.load 2 0 8) && wE.S1.reg .r9 == some r9E &&
    wE.S1.reg .rsp == some (.ptr 0 0) && wE.S1.vreg .mm0 == some tV &&
    loadSym wE.S1.mem 0 0 8 == .reg .rbx && loadSym wE.S1.mem 0 8 8 == .reg .r14 &&
    loadSym wE.S1.mem 0 16 8 == .load 0 16 8 && writesWithin wE.S1 [(0, 0, 16)] &&
    wE.S1.regions == [24, 16, 24]) = true := by
  decide +kernel

/-- The registers the head and its `DIV` keep. -/
def kH : List Reg64 := [.rcx, .rsi, .rdi, .r8, .r9, .rbp, .r12, .r13, .r15]

/-- Past a `DIV`: the remainder in RDX, `B`'s pointer, `A`'s element's words. -/
def atOk (D : SState) (rdxS : Sym) : Bool :=
  keeps D kH && D.reg .rdx == some rdxS && D.reg .r10 == some (.load 2 8 8) && D.reg .r11 == some (.load 3 0 8) &&
    D.reg .rbx == some (.load 3 8 8) && D.reg .rsp == some (.ptr 0 0) && D.vreg .mm0 == some tV && D.mem == []

/-- The remainders at 64 and 32 bits. -/
def m64S : Sym := .bin .umod .W64 (.reg .rsi) (.load 2 16 8)
def m32S : Sym := .bin .umod .W32 (.un .trunc .W32 (.reg .rsi)) (.load 2 16 8)

/-- The head's leaves at the `DIV`s: RDX zero, the states past them. -/
theorem wH_ok : (wH.S2.getR (.low .rdx .W64) == some (.lit 0) && wH.S3.getR (.low .rdx .W32) == some (.lit 0) &&
    wH.S2.reg .r14 == some (.load 2 16 8) && wH.S3.reg .r14 == some (.load 2 16 8) &&
    (divState .W64 .r14 wH.S2).isSome && (divState .W32 .r14 wH.S3).isSome &&
    atOk ((divState .W64 .r14 wH.S2).getD SH) m64S && atOk ((divState .W32 .r14 wH.S3).getD SH) m32S) = true := by
  decide +kernel

/-- The last element against the end. -/
def cE : SBool := .cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.reg .rsi) (.lit 1))

/-- The product's two words stored at the output element. -/
def stores (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .vlane X86.Pilot.NC38Mul.SV 0 && loadSym S.mem 2 8 8 == .vlane X86.Pilot.NC38Mul.SV 1 &&
    writesWithin S [(2, 0, 16)] && S.regions == [24, 16, 16]

/-- The pushes' slots. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r14, 8)]

/-- The return. -/
def pLeaf0 (lf : Leaf) : Bool :=
  lf.stop == .ret (.load 0 16 8) && lf.conds == [(cE, true)] && stores lf.S && lf.S.reg .rsp == some (.ptr 0 24) &&
    popsOk lf.S 0 pops

/-- The next head. -/
def pLeaf1 (lf : Leaf) : Bool :=
  lf.stop == .at 54 && lf.conds == [(cE, false)] && stores lf.S && lf.S.reg .rsp == some (.ptr 0 0) &&
    keeps lf.S [.rcx, .rdi, .r8, .rbp, .r12, .r13, .r15] &&
    lf.S.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    lf.S.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && lf.S.vreg .mm0 == some tV

def wPOk (j : Nat) : Bool :=
  match wP j with
  | some [a, b] => pLeaf0 a && pLeaf1 b
  | _ => false

theorem wP_ok20 : wPOk 20 = true := by decide +kernel
theorem wP_ok74 : wPOk 74 = true := by decide +kernel

theorem wP_some {j : Nat} (hj : j = 20 ∨ j = 74) :
    ∃ a b, wP j = some [a, b] ∧ pLeaf0 a = true ∧ pLeaf1 b = true := by
  have h : wPOk j = true := by
    rcases hj with rfl | rfl
    · exact wP_ok20
    · exact wP_ok74
  unfold wPOk at h
  split at h
  next a b he =>
    simp only [Bool.and_eq_true] at h
    exact ⟨a, b, he, h.1, h.2⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC38Walks
