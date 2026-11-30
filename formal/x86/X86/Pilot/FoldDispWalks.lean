module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.LaneSimp
public import X86.Code.F.Fold
public import X86.Code.F.New_call_33
public meta import X86.Code.F.Fold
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

open X86 X86.Sym X86.Code.F.Fold

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def countL : Label := "_RNvMs_NtCs0YqWd25m9hN_10stable_pcs10whir_lanesNtB4_5Lanes5count"
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_33.sym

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
sym_walk w78 := run code jumps [] 78 S78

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

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    keeps wE.S0 [.rdi, .rsi, .rdx, .rbx, .r12, .r13, .r14, .r15] &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wP_ok : (wP.S0.reg .rdi == some (.reg .rsi) && wP.S0.reg .r14 == some (.reg .rsi) &&
    wP.S0.reg .rsp == some (.ptr 0 24) && keeps wP.S0 [.rbx, .r12, .r13, .r15, .rbp] &&
    loadSym wP.S0.mem 0 56 8 == .reg .rdi &&
    (List.range 16).all (fun j => loadSym wP.S0.mem 0 (64 + 8 * j) 8 == bcS 0 (j % 4) &&
      loadSym wP.S0.mem 0 (192 + 8 * j) 8 == bcS 16 (j % 4)) &&
    writesWithin wP.S0 [(0, 24, 320)] && wP.S0.regions == [384, 32]) = true := by decide +kernel

theorem w25_ok : (w25.S0.reg .rax == some npS && w25.S0.reg .rcx == some tagS && w25.S0.reg .rsp == some (.ptr 0 32) &&
    w25.S0.reg .r14 == some (.ptr 1 0) && keeps w25.S0 [.rbx, .r12, .r13, .r15, .rbp] && w25.S0.mem == [] &&
    w25.S0.regions == [384, 40]) = true := by decide +kernel

theorem w31_ok : (w31.S0.reg .rax == some (.lit 8) && w31.S0.reg .rbx == some lnS && w31.S0.reg .r12 == some chS &&
    w31.S0.reg .r13 == some totS && w31.S0.reg .r15 == some (.lit 0) && w31.S0.reg .r14 == some (.ptr 1 0) &&
    w31.S0.reg .rsp == some (.ptr 0 32) && keeps w31.S0 [.rbp] && loadSym w31.S0.mem 0 48 8 == strS &&
    writesWithin w31.S0 [(0, 48, 56)] && w31.S0.regions == [384, 40] &&
    w31.S1.reg .rdi == some byS && w31.S1.reg .rsi == some (.lit 8) && w31.S1.reg .rbx == some lnS &&
    w31.S1.reg .r12 == some chS && w31.S1.reg .r13 == some totS && w31.S1.reg .r14 == some (.ptr 1 0) &&
    w31.S1.reg .rsp == some (.ptr 0 24) && keeps w31.S1 [.rbp] && loadSym w31.S1.mem 0 48 8 == strS &&
    writesWithin w31.S1 [(0, 24, 32), (0, 48, 56)] && w31.S1.regions == [384, 40]) = true := by decide +kernel

theorem w56_ok : (w56.S0.reg .r15 == some (.reg .r12) && w56.S0.reg .rsp == some (.ptr 0 32) &&
    keeps w56.S0 [.rax, .rbx, .r12, .r13, .r14, .rbp] && w56.S0.mem == [] && w56.S0.regions == [384]) = true := by
  decide +kernel

theorem w63_ok : (w63.S0.reg .rdi == some (.reg .r12) && w63.S0.reg .rsi == some (.un .trunc .W32 (.label taskL)) &&
    w63.S0.reg .rdx == some (.ptr 0 320) && w63.S0.reg .rsp == some (.ptr 0 24) &&
    w63.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w63.S0.reg .r14 == some (.reg .rax) &&
    keeps w63.S0 [.r12, .r13, .r15, .rbp] && loadSym w63.S0.mem 0 320 8 == .ptr 0 48 &&
    loadSym w63.S0.mem 0 328 8 == .reg .r14 && loadSym w63.S0.mem 0 336 8 == .ptr 0 64 &&
    loadSym w63.S0.mem 0 344 8 == .ptr 0 192 && loadSym w63.S0.mem 0 352 8 == .reg .rax &&
    writesWithin w63.S0 [(0, 24, 32), (0, 320, 360)] && w63.S0.regions == [384]) = true := by
  decide +kernel

/-- The pops: each callee-saved register from its push. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

theorem w78_ok : (w78.S0.reg .rsp == some (.ptr 2 56) && popsOk w78.S0 2 pops &&
    loadSym w78.S0.mem 1 0 8 == .bin .shl .W64 (.reg .r15) (.lit 3) && loadSym w78.S0.mem 1 8 8 == .reg .r14 &&
    loadSym w78.S0.mem 1 16 8 == .reg .r13 && loadSym w78.S0.mem 1 24 8 == .reg .rbx &&
    loadSym w78.S0.mem 1 32 8 == .load 0 48 8 && writesWithin w78.S0 [(1, 0, 40)] &&
    w78.S0.regions == [384, 40, 56]) = true := by
  decide +kernel

end

end X86.Pilot.FoldDispWalks
