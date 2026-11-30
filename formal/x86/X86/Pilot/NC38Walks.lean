module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Spec.CallFrame
public import X86.Pilot.NC38Mul
public import X86.Code.F.New_call_4da59e2b
public meta import X86.Code.F.New_call_4da59e2b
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

open X86 X86.Sym X86.Code.F.New_call_4da59e2b
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def tblL : Label := ".LCPI.Leaves_4f5325c5.5"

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

/-- The registers the head and its `DIV` keep. -/
def kH : List Reg64 := [.rcx, .rsi, .rdi, .r8, .r9, .rbp, .r12, .r13, .r15]

/-- Past a `DIV`: the remainder in RDX, `B`'s pointer, `A`'s element's words. -/
def atOk (D : SState) (rdxS : Sym) : Bool :=
  keeps D kH && D.reg .rdx == some rdxS && D.reg .r10 == some (.load 2 8 8) && D.reg .r11 == some (.load 3 0 8) &&
    D.reg .rbx == some (.load 3 8 8) && D.reg .rsp == some (.ptr 0 0) && D.vreg .mm0 == some tV && D.mem == []

/-- The remainders at 64 and 32 bits. -/
def m64S : Sym := .bin .umod .W64 (.reg .rsi) (.load 2 16 8)
def m32S : Sym := .bin .umod .W32 (.un .trunc .W32 (.reg .rsi)) (.load 2 16 8)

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

end

end X86.Pilot.NC38Walks
