module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.LaneSimp
public import X86.Code.F.Fold_afc4dabb
public import X86.Code.F.New_call_e2812849
public meta import X86.Code.F.Fold_afc4dabb
public meta import X86.Sym

/-!
# The walks of `Lanes::fold` (`Fold`)

The entry `wE` pushes and aligns (region 0 the saves and the return address, 56 bytes from RSP - 48). From there region
0 is the frame, 384 bytes from 32 below the 32-aligned RSP: the calls' return slot at 24, `stride` at 48, the result's
place at 56, `alpha` at 64 and `beta` at 192 (eight copies each), the closure at 320. `wP` to `Lanes::count`; `w25` to
the variant's length read; `w31` (the variant's index `RCX < 2`) to `__rust_alloc`, to the join (a zero size) or to the
capacity trap; `w56` after `__rust_alloc` to the join or the null trap; `w63` from the join to `dispatch`; `w78`
after it to the return (region 1 the result, region 2 the saves).
-/

namespace X86.Pilot.FoldDispWalks

open X86 X86.Sym X86.Code.F.Fold_afc4dabb

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def countL : Label := "_RNvMs_NtCs7AEUeLLfiuW_10stable_pcs10whir_lanesNtB4_5Lanes5count"
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_e2812849.sym

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
sym_walk wE := run code jumps [10] 0 SE
def SP : SState := (init [384, 32] [(.rsp, .ptr 0 32), (.rdx, .ptr 1 0)]).withAlign 0 5
sym_walk wP := run code jumps [] 10 SP
def S25 : SState := (init [384, 40] [(.rsp, .ptr 0 32), (.r14, .ptr 1 0)]).withAlign 0 5
sym_walk w25 := run code jumps [31] 25 S25
def S31 : SState := ((init [384, 40] [(.rsp, .ptr 0 32), (.r14, .ptr 1 0)]).withBound (.reg .rcx) 2).withAlign 0 5
sym_walk w31 := run code jumps [63] 31 S31
def S56 : SState := (init [384] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w56 := run code jumps [63] 56 S56
def S63 : SState := (init [384] [(.rsp, .ptr 0 32)]).withAlign 0 5
sym_walk w63 := run code jumps [] 63 S63
def S78 : SState :=
  ((init [384, 40, 56] [(.rsp, .ptr 0 32), (.rbp, .ptr 2 40)]).withAlias (.load 0 56 8) 1 0).withAlign 0 5
/-- The aligned RSP after the prologue. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 352)

/-- Lane `k` of the 128-bit value at `o` in region 1, broadcast to 256 bits. -/
def bcS (o k : Nat) : Sym :=
  .vlane (.un .low .W256 (.un .broadcast128 .W256 (.lanes4 (.load 1 o 8) (.load 1 (o + 8) 8) (.lit 0) (.lit 0)))) k

/-- `n_pairs`, the length read, `stride`, `n_pairs * stride`, its bytes, the chunks. -/
def npS : Sym := .bin .sub .W64 (.reg .rax) (.bin .shr .W64 (.reg .rax) (.lit 1))
def tagS : Sym := .bin .merge .W8 (.lit 0)
  (.ite (.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)) (.lit 1) (.lit 0))
def lnS : Sym := .loadx 1 24 (.bin .mul .W64 (.reg .rcx) (.lit 8)) 8
def strS : Sym := .bin .add .W64 (.lit 8) (.bin .and .W64 lnS (.lit 18446744073709551608))
def totS : Sym := .bin .mul .W64 strS (.reg .rax)
def byS : Sym := .bin .shl .W64 totS (.lit 4)
def chS : Sym := .bin .shr .W64 totS (.lit 3)
/-- `x > c`, from `seta`. -/
def gtC (x : Sym) (c : Nat) : SBool := .and (.not (.cmp .ult .W64 x (.lit c))) (.not (.cmp .eq .W64 x (.lit c)))
/-- The capacity check's flag byte zero. -/
def capC : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (gtC byS 9223372036854775800) (.lit 1)
    (.lit 0))) (.bin .merge .W8 (.lit 1152921504606846968) (.ite (gtC totS 1152921504606846968) (.lit 1) (.lit 0))))
    (.lit 0)
/-- The size zero. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 byS byS) (.lit 0)

/-- The callee-saved registers but RBX, R14 (RBX, R12 to R15 for `wE`'s successors). -/
def cs4 : List Reg64 := [.r12, .r13, .r15, .rbp]

/-- The pops: each callee-saved register from its push. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

end

end X86.Pilot.FoldDispWalks
