module

public import X86.Spec.Kit
public import X86.Code.F.New_call_77bcc9ac
public meta import X86.Code.F.New_call_77bcc9ac
public import X86.Code.F.From_elem_7ea7f35c
public meta import X86.Sym
public import X86.Sym.Div
public meta import X86.Sym.Div

/-!
# `Terms::project`'s pool task (`New_call_35`): the body's prelude walks

`Projection::new` from the task head (32) to the `h` loop's head (134): the division and `from_elem` for `q`
(`w32`, `w40`), the rings' allocation (`w61`, `w73`), their initialization loop (`w91`, `w97`, cut at 91), the
`Projection`'s fields and `words` zeroed (`w104`, cut at 104), the range test (`w121`). Region 0 is the frame from 32
below RSP (5920 bytes), so RSP-relative `n` is region offset `n + 32`.
-/

namespace X86.Pilot.NC35BodyWalks

open X86.Sym X86.Code.F.New_call_77bcc9ac

@[expose] public section

def cuts : List Nat := [32, 91, 104, 134, 600, 852, 865]

/-- `from_elem`'s label. -/
def feL : Label := X86.Code.F.From_elem_7ea7f35c.sym

/-- The head: `n_ranges` (1), `per` (2), `n_blocks` (3), `Terms` (4); the walk stops at the `DIV`. -/
def S32 : SState := (((((init [5920, 8, 8, 8, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rax) 1 0)
  |>.withAlias (.load 0 384 8) 2 0).withAlias (.load 0 376 8) 3 0).withAlias (.reg .r8) 4 0
def r32 : Option (List Leaf) := run code jumps cuts 32 S32
/-- Past the `DIV`, from `w32`'s leaf. -/
def S40 : SState := (divState .W64 .rcx (leafState r32 1 S32)).getD S32
/-- Back from `from_elem`: `Terms` (1). -/
def S61 : SState := ((init [5920, 72] [(.rsp, .ptr 0 32), (.r14, .ptr 0 1728)]).withAlign 0 5).withAlias
  (.load 0 48 8) 1 0
def SF : SState := (init [5920] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- The initialization loop's head: the run (1). -/
def S91 : SState := ((init [5920, 3136] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1 0

/-- `task % n_ranges`, `per * k`, `(k + 1) * per`, `min` with `n_blocks` (`cmovae`), the length saturated
(`cmovb`), as the walks have them (`n_ranges`, `per`, `n_blocks` regions 1 to 3). -/
def kS : Sym := .bin .umod .W64 (.reg .rbx) (.load 1 0 8)
def bsS : Sym := .bin .mul .W64 (.load 2 0 8) kS
def e1S : Sym := .bin .mul .W64 (.bin .add .W64 kS (.lit 1)) (.load 2 0 8)
def beS : Sym := .ite (SBool.cmp .ult .W64 e1S (.load 3 0 8)).not (.load 3 0 8) e1S
def lenS : Sym := .ite (SBool.cmp .ult .W64 beS bsS) (.lit 0) (.bin .sub .W64 beS bsS)
def nqS : Sym := .bin .mul .W64 (.load 4 40 8) lenS

sym_walk w32 := run code jumps cuts 32 S32
sym_walk w40 := run code jumps cuts 40 S40
sym_walk w61 := run code jumps cuts 61 S61
sym_walk w73 := run code jumps cuts 73 SF
sym_walk w91 := run code jumps cuts 91 S91
sym_walk w97 := run code jumps cuts 97 SF
/-- The registers a state leaves as they were. -/
def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

end

end X86.Pilot.NC35BodyWalks
