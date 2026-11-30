module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# The walks of `Open_slot_weights`, generated

Written by `scripts/walkgen.py Open_slot_weights`: a draft for a pilot's walks module. Walk `wI` starts at directive
`I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 152 bytes up
to the return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses
need.
-/

namespace X86.Pilot.OSWWalks

open X86 X86.Sym X86.Cfg X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rcx`. -/
def T0 : SState := (init [152, 24] [(.rsp, .ptr 0 144)]).withAlias (.reg .rcx) 1 0
/-- Walk `w21` from directive 21, `leaq (%r14,%r14,4), %rax`. -/
def T21 : SState := init [152] [(.rsp, .ptr 0 8)]
/-- Walk `w28` from directive 28, `xorl %ecx, %ecx`; regions 1 at `.reg .r13`, 2 at `.reg .rbp`. -/
def T28 : SState := ((init [152, 24, 48] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0).withAlias (.reg .rbp) 2 0
/-- Walk `w54` from directive 54, `movq %rax, %r14`; regions 1 at `.reg .r13`, 2 at `.reg .rbp`. -/
def T54 : SState := ((init [152, 24, 48] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0).withAlias (.reg .rbp) 2 0
/-- Walk `w78` from directive 78, `.LOpen_slot_weights_a7fa06b0_8:`. -/
def T78 : SState := init [152] [(.rsp, .ptr 0 8)]
/-- Walk `w100` from directive 100, `.LOpen_slot_weights_a7fa06b0_10:`; regions 1 at `.reg .rbp`, 2 at `.bin .add .W64
(.reg .r12) (.reg .rbx)` -8. -/
def T100 : SState := ((init [152, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0).withAlias (.bin .add .W64
    (.reg .r12) (.reg .rbx)) 2 8
/-- Walk `w110` from directive 110, `movq %rax, -8(%r14,%rbx)`; regions 1 at `.bin .add .W64 (.reg .r14) (.reg
.rbx)` -8. -/
def T110 : SState := (init [152, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r14) (.reg .rbx)) 1 8

sym_walk w0 := run code jumps [28, 78, 100] 0 T0
sym_walk w21 := run code jumps [28, 78, 100] 21 T21
sym_walk w28 := run code jumps [28, 78, 100] 28 T28
sym_walk w54 := run code jumps [28, 78, 100] 54 T54
sym_walk w78 := run code jumps [28, 78, 100] 78 T78
sym_walk w100 := run code jumps [28, 78, 100] 100 T100
sym_walk w110 := run code jumps [28, 78, 100] 110 T110

/-- `pack_vars`, `n_log - 4`. -/
def pvS : Sym := .bin .add .W64 (.lit 18446744073709551612) (.reg .rsi)
/-- `eq_table`'s arguments: the point's tail and its length. -/
def rsiS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 pvS (.lit 4))
def rdxS : Sym := .bin .sub .W64 (.load 1 16 8) pvS

/-- The entry's walk to the call of `eq_table`. -/
theorem w0_call : (w0.S1.reg .rdi == some (.ptr 0 72) && w0.S1.reg .rsp == some (.ptr 0 0) &&
    w0.S1.reg .rbp == some (.reg .rcx) && w0.S1.reg .r13 == some (.reg .rdi) && w0.S1.reg .r14 == some (.reg .rdx) &&
    w0.S1.reg .r15 == some (.reg .r8) && keeps w0.S1 [.rbx, .r12] && w0.S1.reg .rdx == some rdxS &&
    w0.S1.reg .rsi == some rsiS &&
    symsAt w0.S1 0 152 [(8, .reg .r9), (96, .reg .rbx), (104, .reg .r12), (112, .reg .r13), (120, .reg .r14),
      (128, .reg .r15), (136, .reg .rbp), (144, .load 0 144 8)] &&
    writesWithin w0.S1 [(0, 0, 16), (0, 96, 144)] && w0.S1.regions == [152, 24]) = true := by decide +kernel

/-- `25 segments`, `slots`. -/
def r5S : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))
def y25S : Sym := .bin .add .W64 r5S (.bin .mul .W64 r5S (.lit 4))
/-- `slots - 1`, saturating. -/
def xS : Sym := .ite (.not (.cmp .ult .W64 y25S (.lit 1))) (.bin .sub .W64 y25S (.lit 1)) (.lit 0)

/-- To the size computation (28): `slots - 1` in RAX, nothing written. -/
theorem w21_ok : (w21.S0.reg .rax == some xS && keeps w21.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w21.S0.reg .rsp == some (.ptr 0 8) && w21.S0.mem == [] && w21.S0.regions == [152]) = true := by decide +kernel

/-- The shift `slot_log` (`-lzcnt(slots - 1)`), the capacity `64 << slot_log`, the bytes `1024 << slot_log`. -/
def czS : Sym := .un .lzcnt .W64 (.reg .rax)
def shS : Sym := .bin .merge .W8 czS (.un .neg .W8 czS)
def capS : Sym := .bin .shl .W64 (.lit 64) shS
def bytS : Sym := .bin .shl .W64 (.lit 1024) shS
/-- The capacity's and the size's checks. -/
def c4S : SBool := .not (.cmp .eq .W8 (.bin .and .W8
  (.bin .merge .W8 (.bin .shr .W64 capS (.lit 60)) (.ite (.cmp .eq .W64 (.bin .shr .W64 capS (.lit 60)) (.lit 0))
    (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 bytS (.lit 9223372036854775801)) (.lit 1)
    (.lit 0)))) (.lit 0))

/-- The call of `calloc(1, 1024 << slot_log)`. -/
theorem w28_call : (w28.S0.reg .rdi == some (.lit 1) && w28.S0.reg .rsi == some bytS &&
    w28.S0.reg .rbx == some capS && w28.S0.reg .rsp == some (.ptr 0 0) &&
    keeps w28.S0 [.rbp, .r12, .r13, .r14, .r15] && loadSym w28.S0.mem 0 0 8 == .retAddr &&
    writesWithin w28.S0 [(0, 0, 8)] && w28.S0.regions == [152, 24, 48]) = true := by decide +kernel

end

end X86.Pilot.OSWWalks
