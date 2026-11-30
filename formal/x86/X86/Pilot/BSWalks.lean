module

public import X86.Spec.Kit
public import X86.Code.F.Deferred_bytecode_sums_ccb8c562
public import X86.Code.F.New_call_28e09140
public meta import X86.Code.F.Deferred_bytecode_sums_ccb8c562
public meta import X86.Sym

/-!
# The walks of `Deferred_bytecode_sums`, generated

Written by `scripts/walkgen.py Deferred_bytecode_sums --cuts 17,22,154,133,137,189,229,235` (each walk reaches at most
one call): a draft for a pilot's walks module. Walk `wI` starts at directive `I`; the cuts are the loop heads, the
divisions, the frame's restores and joins. Region 0 is the stack: 240 bytes up to the return address's end, RSP at its
offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.BSWalks

open X86.Sym X86.Code.F.Deferred_bytecode_sums_ccb8c562

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [240] [(.rsp, .ptr 0 232)]).withAlign 0 4
/-- Walk `w14` from directive 14, `.LDeferred_bytecode_sums_ccb8c562_1:`. -/
def S14 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w17` from directive 17, `movq 8(%rdx), %rsi`; regions 1 at `.reg .rdx`. -/
def S17 : SState := ((init [240, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rdx) 1 0
/-- Walk `w22` from directive 22, `testl $114688, %r12d`. -/
def S22 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w38` from directive 38, `cmpq 16(%r13), %r14`. -/
def S38 : SState := (init [240] [(.r13, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w50` from directive 50, `cmpq $0, (%rsp)`. -/
def S50 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w54` from directive 54, `.LDeferred_bytecode_sums_ccb8c562_8:`. -/
def S54 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w69` from directive 69, `leaq 160(%rsp), %rdx`. -/
def S69 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w88` from directive 88, `testq %rax, %rax`. -/
def S88 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w104` from directive 104, `addq %rbp, %r13`; `.load 0 96 8` (the init closure's `&width`) is the frame's 176
(set by hand: walkgen gave it a region of its own, which overlaps the frame). -/
def S104 : SState := ((init [240] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 96 8) 0
    176
/-- Walk `w110` from directive 110, `movq 8(%r12), %r15`. -/
def S110 : SState := (init [240] [(.r12, .ptr 0 16), (.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w113` from directive 113, `.LDeferred_bytecode_sums_ccb8c562_11:`; regions 1 at `.reg .r14`. -/
def S113 : SState := ((init [240, 24] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w123` from directive 123, `.LDeferred_bytecode_sums_ccb8c562_13:`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg
.rdx)`, 2 at `.bin .add .W64 (.reg .rdi) (.reg .rdx)`. -/
def S123 : SState := ((((init [240, 32, 32] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r15) (.reg .rdx)) 1 0).withAlign 1 4).withAlias (.bin .add .W64 (.reg .rdi) (.reg .rdx)) 2 0
/-- Walk `w133` from directive 133, `.LDeferred_bytecode_sums_ccb8c562_14:`. -/
def S133 : SState := (init [240] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w137` from directive 137, `.LDeferred_bytecode_sums_ccb8c562_16:`. -/
def S137 : SState := (init [240] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w143` from directive 143, `movq (%rsp), %rbx`. -/
def S143 : SState := (init [240] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w150` from directive 150, `movq %r12, %rcx`. -/
def S150 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w154` from directive 154, `.LDeferred_bytecode_sums_ccb8c562_28:`. -/
def S154 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w159` from directive 159, `testq %rax, %rax`. -/
def S159 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w169` from directive 169, `movq 8(%r14), %rcx`. -/
def S169 : SState := (init [240] [(.r14, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w177` from directive 177, `.LDeferred_bytecode_sums_ccb8c562_31:`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg
.rdx)`, 2 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 2))` -8, 3 at `.reg .r13`. -/
def S177 : SState := ((((init [240, 8, 16, 24] [(.r14, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r15) (.reg .rdx)) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit
    2))) 2 8).withAlias (.reg .r13) 3 0
/-- Walk `w189` from directive 189, `.LDeferred_bytecode_sums_ccb8c562_18:`. -/
def S189 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w200` from directive 200, `movq 8(%r13), %r14`. -/
def S200 : SState := (init [240] [(.r13, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w217` from directive 217, `.LDeferred_bytecode_sums_ccb8c562_22:`. -/
def S217 : SState := (init [240] [(.r13, .ptr 0 112), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w221` from directive 221, `vmovups 96(%rsp), %xmm0`; regions 1 at `.reg .rbx` -8. -/
def S221 : SState := ((init [240, 16] [(.r13, .ptr 0 112), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1
    8
/-- Walk `w229` from directive 229, `.LDeferred_bytecode_sums_ccb8c562_24:`. -/
def S229 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w235` from directive 235, `.LDeferred_bytecode_sums_ccb8c562_26:`; regions 1 at `.reg .rbx`. -/
def S235 : SState := ((init [240, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w244` from directive 244, `.LDeferred_bytecode_sums_ccb8c562_33:`. -/
def S244 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w0 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 0 S0
sym_walk w14 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 14 S14
sym_walk w17 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 17 S17
sym_walk w22 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 22 S22
sym_walk w38 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 38 S38
sym_walk w50 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 50 S50
sym_walk w54 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 54 S54
sym_walk w69 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 69 S69
sym_walk w88 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 88 S88
sym_walk w104 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 104 S104
sym_walk w110 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 110 S110
sym_walk w113 := run code jumps [14, 17, 22, 68, 113, 123, 133, 137, 154, 177, 189, 217, 229, 235] 113 S113
theorem w14_ok : (csOk w14.S0 && keeps w14.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w14.S0.reg .rsp == some (.ptr 0 16) && w14.S0.mem == [] && w14.S0.regions == [240]) = true := by
  decide +kernel

theorem w17_ok : (csOk w17.S0 && keeps w17.S0 [.rcx, .rdi, .r8, .r9, .r10, .r11] &&
    w17.S0.reg .rax == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) &&
    w17.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 16)) &&
    w17.S0.reg .rsi == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w17.S0.reg .rsp == some (.ptr 0 16) &&
    w17.S0.mem == [] && w17.S0.regions == [240, 16]) = true := by
  decide +kernel

/-! ## Facts the checks above leave out -/

/-- `(len & mask) - 3 (ps << 10)`: `w54`'s RAX and R12 at the division. -/
def q54 : Sym := .bin .sub .W64 (.bin .and .W64 (.reg .r12) (.lit 1152921504606715904))
  (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10))
    (.lit 2)))

/-- `8 min(n, 128)` truncated to 32 bits. -/
def t69 : Sym := .un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rcx) (.lit 128)) (.reg .rcx) (.lit 128))
  (.lit 8))

end

end X86.Pilot.BSWalks
