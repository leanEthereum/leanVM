module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public import X86.Code.F.From_elem_2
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

open X86.Sym X86.Code.F.New_call_35

@[expose] public section

def cuts : List Nat := [32, 91, 104, 134, 600, 852, 865]

/-- `from_elem`'s label. -/
def feL : Label := X86.Code.F.From_elem_2.sym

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
sym_walk w104 := run code jumps cuts 104 SF
sym_walk w121 := run code jumps cuts 121 SF

/-- The registers a state leaves as they were. -/
def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem w61_ok : (w61.S1.reg .rbx == some (.lit 0) && w61.S1.reg .rcx == some (.load 0 48 8) &&
    w61.S1.reg .rsp == some (.ptr 0 32) && kps w61.S1 [.rbp, .r12, .r13, .r15] &&
    loadSym w61.S1.mem 0 1728 8 == .lit 0 && loadSym w61.S1.mem 0 1736 8 == .lit 32 &&
    loadSym w61.S1.mem 0 1744 8 == .lit 0 && writesWithin w61.S1 [(0, 1728, 1752)] &&
    w61.S1.regions == [5920, 72] &&
    w61.S3.reg .rdi == some (.ptr 0 1728) && w61.S3.reg .rsi == some (.lit 32) &&
    w61.S3.reg .rdx == some (.bin .mul .W64 (.load 1 64 8) (.lit 3136)) && w61.S3.reg .rsp == some (.ptr 0 24) &&
    w61.S3.reg .rbx == some (.load 1 64 8) && kps w61.S3 [.rbp, .r12, .r13, .r15] &&
    w61.S3.reg .r14 == some (.ptr 0 1728) &&
    writesWithin w61.S3 [(0, 24, 32), (0, 1728, 1736)] && w61.S3.regions == [5920, 72]) = true := by
  decide +kernel

theorem w73_ok : (w73.S3.reg .rcx == some (.load 0 48 8) && w73.S3.reg .r12 == some (.reg .rbx) &&
    w73.S3.reg .r14 == some (.load 0 1728 8) && w73.S3.reg .rsp == some (.ptr 0 32) &&
    kps w73.S3 [.rbx, .rbp, .r13, .r15] && loadSym w73.S3.mem 0 1728 8 == .reg .rbx &&
    loadSym w73.S3.mem 0 1736 8 == .load 0 1728 8 && loadSym w73.S3.mem 0 1744 8 == .lit 0 &&
    writesWithin w73.S3 [(0, 1728, 1752)] && w73.S3.regions == [5920]) = true := by
  decide +kernel

theorem w91_ok : (w91.S0.reg .rdi == some (.bin .add .W64 (.reg .r14) (.lit 1056)) &&
    w91.S0.reg .rdx == some (.lit 2064) && w91.S0.reg .rsi == some (.lit 0) && w91.S0.reg .rsp == some (.ptr 0 24) &&
    csOk w91.S0 && findWrite 1 0 w91.S0.mem == some (.lit 0, 0) &&
    writesWithin w91.S0 [(0, 24, 32), (1, 0, 1)] && w91.S0.regions == [5920, 3136]) = true := by
  decide +kernel

theorem w97_ok : (w97.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w97.S0.reg .r14 == some (.bin .add .W64 (.lit 3136) (.reg .r14)) && w97.S0.reg .rsp == some (.ptr 0 32) &&
    kps w97.S0 [.rbx, .rbp, .r13, .r15] && w97.S0.mem == [] &&
    w97.S1.reg .rcx == some (.load 0 48 8) && w97.S1.reg .rsp == some (.ptr 0 32) &&
    kps w97.S1 [.rbx, .rbp, .r13, .r15] && w97.S1.mem == []) = true := by
  decide +kernel

theorem w104_ok : (w104.S0.reg .rbx == some (.reg .rcx) && w104.S0.reg .rdx == some (.lit 512) &&
    w104.S0.reg .rsi == some (.lit 0) && w104.S0.reg .rdi == some (.ptr 0 1216) &&
    w104.S0.reg .rsp == some (.ptr 0 24) && w104.S0.reg .r12 == some (.load 0 96 8) &&
    w104.S0.reg .r14 == some (.load 0 104 8) && kps w104.S0 [.rbp, .r13, .r15] &&
    loadSym w104.S0.mem 0 624 8 == .lit 0 && loadSym w104.S0.mem 0 1208 8 == .load 0 104 8 &&
    loadSym w104.S0.mem 0 1200 8 == .load 0 96 8 && loadSym w104.S0.mem 0 1192 8 == .reg .rcx &&
    loadSym w104.S0.mem 0 1176 8 == .load 0 1736 8 && loadSym w104.S0.mem 0 1168 8 == .load 0 1728 8 &&
    loadSym w104.S0.mem 0 1184 8 == .reg .rbx &&
    writesWithin w104.S0 [(0, 24, 32), (0, 624, 632), (0, 1168, 1216), (0, 1744, 1752)] &&
    w104.S0.regions == [5920]) = true := by
  decide +kernel

theorem w121_ok : (w121.S1.reg .r8 == some (.lit 0) && w121.S1.reg .rsp == some (.ptr 0 32) &&
    kps w121.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w121.S1.mem 0 200 8 == .lit 0 &&
    loadSym w121.S1.mem 0 344 8 == .reg .r13 && loadSym w121.S1.mem 0 64 8 == .load 0 1184 8 &&
    loadSym w121.S1.mem 0 56 8 == .load 0 1176 8 && loadSym w121.S1.mem 0 120 8 == .load 0 1160 8 &&
    loadSym w121.S1.mem 0 88 8 == .load 0 1152 8 &&
    writesWithin w121.S1 [(0, 56, 72), (0, 88, 96), (0, 120, 128), (0, 200, 208), (0, 344, 352)] &&
    w121.S1.regions == [5920]) = true := by
  decide +kernel

theorem w32_ok : (w32.S1.getR (.low .rdx .W64) == some (.lit 0) && w32.S1.reg .rcx == some (.load 1 0 8) &&
    (divState .W64 .rcx w32.S1).isSome) = true := by decide +kernel

theorem l32 : leafState r32 1 S32 = w32.S1 := by rw [r32, w32]; rfl

theorem w40_ok : (w40.S0.reg .rdi == some (.ptr 0 1144) && w40.S0.reg .rsi == some nqS &&
    w40.S0.reg .rsp == some (.ptr 0 24) && csOk w40.S0 && loadSym w40.S0.mem 0 96 8 == bsS &&
    loadSym w40.S0.mem 0 104 8 == beS && loadSym w40.S0.mem 0 112 8 == lenS &&
    loadSym w40.S0.mem 0 400 8 == .bin .udiv .W64 (.reg .rbx) (.load 1 0 8) &&
    loadSym w40.S0.mem 0 368 8 == .reg .rbx &&
    writesWithin w40.S0 [(0, 24, 32), (0, 96, 120), (0, 368, 376), (0, 400, 408)] &&
    w40.S0.regions == [5920, 8, 8, 8, 72]) = true := by decide +kernel

end

end X86.Pilot.NC35BodyWalks
