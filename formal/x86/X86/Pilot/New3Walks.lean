module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_308451b4
public meta import X86.Code.F.New_308451b4
public meta import X86.Sym

/-!
# The walks of `BitFold::new`

Region 0 is the stack from the calls' return slot: 4200 bytes up to the return address's end (the return slot, the
locals `n / 8, out, weights` at 16 to 40, the table at 40 to 4136, the pushes at 4144, the return address at 4192),
or its first 40 bytes where a walk touches the table. Cuts: the chunk loop's head (46) and the inner loop's (57).
-/

namespace X86.Pilot.New3Walks

open X86 X86.Sym X86.Code.F.New_308451b4

@[expose] public section

def cuts : List Nat := [46, 57]

/-- The entry: `out` (region 1). -/
def S0 : SState := (init [4200, 24] [(.rsp, .ptr 0 4192)]).withAlias (.reg .rdi) 1 0
/-- Back from `malloc`: `out` (region 1). -/
def S33 : SState := (init [4200, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
/-- The chunk loop's head. -/
def S46 : SState := init [40] [(.rsp, .ptr 0 8)]
/-- Back from `memset`. -/
def S54 : SState := init [40] [(.rsp, .ptr 0 8)]
/-- The weight read at entry `v = rax + 1`: `rbx + 16 tz(v)`. -/
def T1 : Sym := .bin .add .W64 (.reg .rbx) (.bin .shl .W32 (.un .tzcnt .W64 (.bin .add .W64 (.reg .rax) (.lit 1)))
  (.lit 4))
/-- The table entry read, `v & (v - 1)`, less 32: `rsp + 16 (v & (v - 1))`. -/
def T2 : Sym := .bin .add .W64 (.ptr 0 8) (.bin .shl .W64 (.bin .and .W64 (.bin .add .W64 (.lit 16)
  (.bin .add .W64 (.reg .rax) (.reg .r13))) (.bin .add .W64 (.reg .rax) (.lit 1))) (.lit 4))
/-- The inner loop's head: the weight (region 1), the entry read (region 2), the entry written (region 3). -/
def S57 : SState :=
  (((init [40, 16, 16, 16] [(.rsp, .ptr 0 8)]).withAlias T1 1 0).withAlias T2 2 (-32)).withAlias (.reg .rcx) 3 0
/-- Back from `memcpy`: `out` (region 1). -/
def S81 : SState := (init [4200, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 24 8) 1 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w33 := run code jumps cuts 33 S33
sym_walk w46 := run code jumps cuts 46 S46
sym_walk w54 := run code jumps cuts 54 S54
sym_walk w57 := run code jumps cuts 57 S57
sym_walk w81 := run code jumps cuts 81 S81

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The exit's pops. -/
def pops : List (Reg64 × Nat) := [(.rbx, 4144), (.r12, 4152), (.r13, 4160), (.r14, 4168), (.r15, 4176), (.rbp, 4184)]

/-- The size test's three branches, as the executor builds them. -/
def lo7 : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.reg .rdx) (.lit 7)) (.lit 0))
def szC : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.lit 36028797018963961)
  (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 36028797018963961)) (.lit 1) (.lit 0))) (.bin .merge .W8 (.reg .rcx)
  (.ite (.or (.cmp .ult .W64 (.bin .shl .W64 (.reg .rdx) (.lit 9)) (.lit 9223372036854775792))
    (.cmp .eq .W64 (.bin .shl .W64 (.reg .rdx) (.lit 9)) (.lit 9223372036854775792))) (.lit 1) (.lit 0)))) (.lit 0))
def z9 : SBool := .cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.reg .rdx) (.lit 9))
  (.bin .shl .W64 (.reg .rdx) (.lit 9))) (.lit 0)
def zR (r : Reg64) : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)

theorem w0_ok : (w0.S2.reg .rsp == some (.ptr 0 4200) && popsOk w0.S2 0 [] &&
    loadSym w0.S2.mem 1 0 8 == .lit 0 && loadSym w0.S2.mem 1 8 8 == .lit 16 && loadSym w0.S2.mem 1 16 8 == .lit 0 &&
    writesWithin w0.S2 [(0, 32, 56), (0, 4144, 4192), (1, 0, 24)] && w0.S2.regions == [4200, 24] &&
    w0.S3.reg .rsp == some (.ptr 0 0) && w0.S3.reg .rdi == some (.bin .shl .W64 (.reg .rdx) (.lit 9)) &&
    w0.S3.reg .rbx == some (.reg .rdx) && w0.S3.reg .rbp == some (.bin .shr .W64 (.reg .rdx) (.lit 3)) &&
    w0.S3.reg .r13 == some (.lit 9223372036854775792) && w0.S3.reg .r14 == some (.reg .rdi) &&
    keeps w0.S3 [.r12, .r15] && loadSym w0.S3.mem 0 4144 8 == .reg .rbx &&
    loadSym w0.S3.mem 0 4152 8 == .reg .r12 && loadSym w0.S3.mem 0 4160 8 == .reg .r13 &&
    loadSym w0.S3.mem 0 4168 8 == .reg .r14 && loadSym w0.S3.mem 0 4176 8 == .reg .r15 &&
    loadSym w0.S3.mem 0 4184 8 == .reg .rbp && loadSym w0.S3.mem 0 4192 8 == .load 0 4192 8 &&
    loadSym w0.S3.mem 0 32 8 == .reg .rsi && writesWithin w0.S3 [(0, 0, 8), (0, 32, 56), (0, 4144, 4192)] &&
    w0.S3.regions == [4200, 24]) = true := by
  decide +kernel

theorem w33_ok : (w33.S2.reg .rsp == some (.ptr 0 8) && w33.S2.reg .rax == some (.reg .rbp) &&
    w33.S2.reg .r12 == some (.ptr 0 40) && w33.S2.reg .r14 == some (.lit 0) && w33.S2.reg .r15 == some (.reg .rax) &&
    keeps w33.S2 [.rbp, .r13] && loadSym w33.S2.mem 0 16 8 == .reg .rbp && loadSym w33.S2.mem 0 24 8 == .reg .r14 &&
    writesWithin w33.S2 [(0, 16, 32)] && w33.S2.regions == [4200, 24]) = true := by
  decide +kernel

theorem w46_ok : (w46.S0.reg .rsp == some (.ptr 0 0) &&
    w46.S0.reg .rbx == some (.bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (.reg .r14) (.lit 7))) &&
    w46.S0.reg .rdx == some (.lit 4096) && w46.S0.reg .rsi == some (.lit 0) && w46.S0.reg .rdi == some (.reg .r12) &&
    keeps w46.S0 [.rbp, .r12, .r13, .r14, .r15] && writesWithin w46.S0 [(0, 0, 8)] &&
    w46.S0.regions == [40]) = true := by
  decide +kernel

theorem w54_ok : (w54.S0.reg .rsp == some (.ptr 0 8) && w54.S0.reg .rax == some (.lit 0) &&
    w54.S0.reg .rcx == some (.ptr 0 56) && keeps w54.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w54.S0.mem == [] && w54.S0.regions == [40]) = true := by
  decide +kernel

/-- The entry's new limbs: the weight's XOR the entry read. -/
def x0 : Sym := .bin .xor .W64 (.load 1 0 8) (.load 2 0 8)
def x8 : Sym := .bin .xor .W64 (.load 1 8 8) (.load 2 8 8)
/-- The inner loop's test, `v = 255`. -/
def c255 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 255))

theorem w57_ok : (w57.S0.reg .rsp == some (.ptr 0 8) && w57.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w57.S0.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) &&
    keeps w57.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w57.S0.mem 3 0 8 == x0 &&
    loadSym w57.S0.mem 3 8 8 == x8 && writesWithin w57.S0 [(3, 0, 16)] && w57.S0.regions == [40, 16, 16, 16] &&
    w57.S1.reg .rsp == some (.ptr 0 0) &&
    w57.S1.reg .rdi == some (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .r14) (.lit 12))) &&
    w57.S1.reg .rsi == some (.reg .r12) && w57.S1.reg .rdx == some (.lit 4096) &&
    keeps w57.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w57.S1.mem 3 0 8 == x0 &&
    loadSym w57.S1.mem 3 8 8 == x8 && writesWithin w57.S1 [(0, 0, 8), (3, 0, 16)] &&
    w57.S1.regions == [40, 16, 16, 16]) = true := by
  decide +kernel

/-- The chunk loop's test. -/
def cT : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rbp))

theorem w81_ok : (w81.S0.reg .rsp == some (.ptr 0 8) && w81.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    keeps w81.S0 [.rbx, .rbp, .r12, .r13, .r15] && w81.S0.mem == [] && w81.S0.regions == [4200, 24] &&
    w81.S1.reg .rsp == some (.ptr 0 4200) && popsOk w81.S1 0 pops && loadSym w81.S1.mem 1 0 8 == .load 0 16 8 &&
    loadSym w81.S1.mem 1 8 8 == .reg .r15 && loadSym w81.S1.mem 1 16 8 == .reg .rbp &&
    writesWithin w81.S1 [(1, 0, 24)] && w81.S1.regions == [4200, 24]) = true := by
  decide +kernel

end

end X86.Pilot.New3Walks
