module

public import X86.Spec.Kit
public import X86.Code.F.Whir_sample_queries_4a2092a6
public meta import X86.Code.F.Whir_sample_queries_4a2092a6
public meta import X86.Sym

/-!
# The walks of `Whir_sample_queries`, generated

Written by `scripts/walkgen.py Whir_sample_queries`: a draft for a pilot's walks module. Walk `wI` starts at directive
`I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 152 bytes up
to the return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses
need.
-/

namespace X86.Pilot.WsqWalks

open X86.Sym X86.Code.F.Whir_sample_queries_4a2092a6

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [152, 16] [(.rsp, .ptr 0 144)]).withAlias (.reg .rdi) 1 0
/-- Walk `w19` from directive 19, `movl %eax, %ebx`; regions 1 at `.load 0 56 8`. -/
def S19 : SState := (init [152, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 56 8) 1 0
/-- Walk `w42` from directive 42, `movq %r15, %rdx`; regions 1 at `.load 0 56 8`. -/
def S42 : SState := (init [152, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 56 8) 1 0
/-- Walk `w63` from directive 63, `.LWhir_sample_queries_4a2092a6_9:`. -/
def S63 : SState := init [152] [(.rsp, .ptr 0 8)]
/-- Walk `w68` from directive 68, `movq 40(%rsp), %rsi`; regions 1 at `.load 0 56 8`. -/
def S68 : SState := (init [152, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 56 8) 1 0
/-- Walk `w84` from directive 84, `.LWhir_sample_queries_4a2092a6_11:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.bin .mul
.W64 (.reg .rbp) (.lit 8))`, 2 at `.load 0 56 8`. -/
def S84 : SState := ((init [152, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rdi) (.bin .mul .W64
    (.reg .rbp) (.lit 8))) 1 0).withAlias (.load 0 56 8) 2 0
/-- The element pushed: `word >> r14` as a `u64` (a double shift below 64, a shift of the high word above), masked by
RDX. -/
def elemS : Sym := .bin .and .W64 (.ite (.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 64)) (.lit 0))
  (.tern .shrd .W64 (.reg .r13) (.reg .r11) (.un .trunc .W32 (.reg .r14))) (.bin .shr .W64 (.reg .r11) (.reg .r14)))
  (.reg .rdx)

sym_walk w0 := run code jumps [18, 63, 84] 0 S0
sym_walk w19 := run code jumps [18, 63, 84] 19 S19
sym_walk w42 := run code jumps [18, 63, 84] 42 S42
sym_walk w63 := run code jumps [18, 63, 84] 63 S63
sym_walk w68 := run code jumps [18, 63, 84] 68 S68
sym_walk w84 := run code jumps [18, 63, 84] 84 S84

theorem w0_ok0 : (csOk w0.S0 && keeps w0.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]
    && w0.S0.reg .rax == some (.bin .and .W64 (.reg .rdx) (.bin .sub .W64 (.reg .rdx) (.lit 1)))
    && w0.S0.reg .rsp == some (.ptr 0 152) && loadSym w0.S0.mem 1 0 8 == .lit 18446744073709551615
    && loadSym w0.S0.mem 1 8 8 == .lit 1 && loadSym w0.S0.mem 0 80 8 == .reg .rsi
    && loadSym w0.S0.mem 0 96 8 == .reg .rbx && loadSym w0.S0.mem 0 104 8 == .reg .r12
    && loadSym w0.S0.mem 0 112 8 == .reg .r13 && loadSym w0.S0.mem 0 120 8 == .reg .r14
    && loadSym w0.S0.mem 0 128 8 == .reg .r15 && loadSym w0.S0.mem 0 136 8 == .reg .rbp
    && writesWithin w0.S0 [(0, 80, 88), (0, 96, 144), (1, 0, 16)] && w0.S0.regions == [152, 16]) = true := by
  decide +kernel

theorem w0_ok1 : (csOk w0.S1 && keeps w0.S1 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11]
    && w0.S1.reg .rax == some (.bin .and .W64 (.reg .rdx) (.bin .sub .W64 (.reg .rdx) (.lit 1)))
    && w0.S1.reg .rsi == some (.un .tzcnt .W64 (.reg .rdx)) && w0.S1.reg .rsp == some (.ptr 0 8)
    && loadSym w0.S1.mem 0 56 8 == .reg .rdi && loadSym w0.S1.mem 0 80 8 == .reg .rsi
    && loadSym w0.S1.mem 0 96 8 == .reg .rbx && loadSym w0.S1.mem 0 104 8 == .reg .r12
    && loadSym w0.S1.mem 0 112 8 == .reg .r13 && loadSym w0.S1.mem 0 120 8 == .reg .r14
    && loadSym w0.S1.mem 0 128 8 == .reg .r15 && loadSym w0.S1.mem 0 136 8 == .reg .rbp
    && writesWithin w0.S1 [(0, 56, 64), (0, 80, 88), (0, 96, 144)] && w0.S1.regions == [152, 16]) = true := by
  decide +kernel

theorem w0_ok2 : (keeps w0.S2 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15]
    && w0.S2.reg .rax == some (.un (.zext .W8) .W32 (.bin .merge .W8 (.bin .and .W64 (.reg .rdx)
      (.bin .sub .W64 (.reg .rdx) (.lit 1))) (.lit 128)))
    && w0.S2.reg .rsi == some (.un .tzcnt .W64 (.reg .rdx)) && w0.S2.reg .rsp == some (.ptr 0 8)
    && w0.S2.reg .r14 == some (.reg .rcx) && loadSym w0.S2.mem 0 56 8 == .reg .rdi
    && loadSym w0.S2.mem 0 80 8 == .reg .rsi && loadSym w0.S2.mem 0 96 8 == .reg .rbx
    && loadSym w0.S2.mem 0 104 8 == .reg .r12 && loadSym w0.S2.mem 0 112 8 == .reg .r13
    && loadSym w0.S2.mem 0 120 8 == .reg .r14 && loadSym w0.S2.mem 0 128 8 == .reg .r15
    && loadSym w0.S2.mem 0 136 8 == .reg .rbp && writesWithin w0.S2 [(0, 56, 64), (0, 80, 88), (0, 96, 144)]
    && w0.S2.regions == [152, 16]) = true := by
  decide +kernel

theorem w19_ok0 : (keeps w19.S0 [.rdx, .rsi, .r9, .r10, .r11] && w19.S0.reg .rax == some (.lit 8)
    && w19.S0.reg .rbx == some (.load 0 96 8) && w19.S0.reg .rcx == some (.load 0 56 8)
    && w19.S0.reg .rdi == some (.lit 8) && w19.S0.reg .rbp == some (.load 0 136 8)
    && w19.S0.reg .rsp == some (.ptr 0 152) && w19.S0.reg .r8 == some (.lit 0)
    && w19.S0.reg .r12 == some (.load 0 104 8) && w19.S0.reg .r13 == some (.load 0 112 8)
    && w19.S0.reg .r14 == some (.load 0 120 8) && w19.S0.reg .r15 == some (.load 0 128 8)
    && loadSym w19.S0.mem 1 8 8 == .lit 8 && loadSym w19.S0.mem 1 0 8 == .lit 0
    && loadSym w19.S0.mem 1 16 8 == .lit 0 && loadSym w19.S0.mem 0 32 8 == .lit 0
    && loadSym w19.S0.mem 0 24 8 == .lit 8 && loadSym w19.S0.mem 0 16 8 == .lit 0
    && loadSym w19.S0.mem 0 48 8 == .reg .rsi && writesWithin w19.S0 [(0, 16, 40), (0, 48, 56), (1, 0, 24)]
    && w19.S0.regions == [152, 24]) = true := by
  decide +kernel

theorem w19_ok1 : (keeps w19.S1 [.rsi, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w19.S1.reg .rax == some (.un (.zext .W8) .W32 (.un .trunc .W32 (.reg .rax)))
    && w19.S1.reg .rbx == some (.un .trunc .W32 (.reg .rax))
    && w19.S1.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) && w19.S1.reg .rdi == some (.lit 8)
    && w19.S1.reg .rbp == some (.lit 0) && w19.S1.reg .rsp == some (.ptr 0 8) && w19.S1.reg .r8 == some (.lit 0)
    && loadSym w19.S1.mem 0 40 8 == .bin .sub .W64 (.reg .rdx) (.lit 1) && loadSym w19.S1.mem 0 64 8 == .reg .r14
    && loadSym w19.S1.mem 0 72 8 == .un (.zext .W8) .W32 (.un .trunc .W32 (.reg .rax))
    && loadSym w19.S1.mem 0 32 8 == .lit 0 && loadSym w19.S1.mem 0 24 8 == .lit 8
    && loadSym w19.S1.mem 0 16 8 == .lit 0 && loadSym w19.S1.mem 0 48 8 == .reg .rsi
    && writesWithin w19.S1 [(0, 16, 56), (0, 64, 80)] && w19.S1.regions == [152, 24]) = true := by
  decide +kernel

theorem w19_ok2 : (keeps w19.S2 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14]
    && w19.S2.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.reg .rcx) (.lit 61)) (.ite (.not
      (.cmp .eq .W64 (.bin .shr .W64 (.reg .rcx) (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))
    && w19.S2.reg .rbx == some (.un .trunc .W32 (.reg .rax)) && w19.S2.reg .rsi == some (.lit 8)
    && w19.S2.reg .rdi == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) && w19.S2.reg .rsp == some (.ptr 0 0)
    && w19.S2.reg .r15 == some (.reg .rdx) && loadSym w19.S2.mem 0 0 8 == .retAddr
    && loadSym w19.S2.mem 0 48 8 == .reg .rsi && writesWithin w19.S2 [(0, 0, 8), (0, 48, 56)]
    && w19.S2.regions == [152, 24]) = true := by
  decide +kernel

theorem w19_ok3 : (keeps w19.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w19.S3.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.reg .rcx) (.lit 61)) (.ite (.not
      (.cmp .eq .W64 (.bin .shr .W64 (.reg .rcx) (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))
    && w19.S3.reg .rbx == some (.un .trunc .W32 (.reg .rax))
    && w19.S3.reg .rdi == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) && w19.S3.reg .rsp == some (.ptr 0 8)
    && w19.S3.mem == [] && w19.S3.regions == [152, 24]) = true := by
  decide +kernel

theorem w42_ok0 : (csOk w42.S0 && keeps w42.S0 [.rax, .rcx, .rsi, .r9, .r10, .r11] && w42.S0.reg .rdx == some
      (.reg .r15)
    && w42.S0.reg .rdi == some (.reg .rax) && w42.S0.reg .rsp == some (.ptr 0 8)
    && w42.S0.reg .r8 == some (.reg .r14) && w42.S0.mem == [] && w42.S0.regions == [152, 24]) = true := by
  decide +kernel

theorem w42_ok1 : (keeps w42.S1 [.rax, .rsi, .r9, .r10, .r11] && w42.S1.reg .rbx == some (.load 0 96 8)
    && w42.S1.reg .rcx == some (.load 0 56 8) && w42.S1.reg .rdx == some (.reg .r15)
    && w42.S1.reg .rdi == some (.reg .rax) && w42.S1.reg .rbp == some (.load 0 136 8)
    && w42.S1.reg .rsp == some (.ptr 0 152) && w42.S1.reg .r8 == some (.reg .r14)
    && w42.S1.reg .r12 == some (.load 0 104 8) && w42.S1.reg .r13 == some (.load 0 112 8)
    && w42.S1.reg .r14 == some (.load 0 120 8) && w42.S1.reg .r15 == some (.load 0 128 8)
    && loadSym w42.S1.mem 1 8 8 == .reg .rax && loadSym w42.S1.mem 1 0 8 == .reg .r14
    && loadSym w42.S1.mem 1 16 8 == .lit 0 && loadSym w42.S1.mem 0 32 8 == .lit 0
    && loadSym w42.S1.mem 0 24 8 == .reg .rax && loadSym w42.S1.mem 0 16 8 == .reg .r14
    && writesWithin w42.S1 [(0, 16, 40), (1, 0, 24)] && w42.S1.regions == [152, 24]) = true := by
  decide +kernel

theorem w42_ok2 : (keeps w42.S2 [.rbx, .rcx, .rsi, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w42.S2.reg .rax == some (.un (.zext .W8) .W32 (.reg .rbx))
    && w42.S2.reg .rdx == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && w42.S2.reg .rdi == some (.reg .rax)
    && w42.S2.reg .rbp == some (.lit 0) && w42.S2.reg .rsp == some (.ptr 0 8) && w42.S2.reg .r8 == some (.reg .r14)
    && loadSym w42.S2.mem 0 40 8 == .bin .sub .W64 (.reg .r15) (.lit 1) && loadSym w42.S2.mem 0 64 8 == .reg .r14
    && loadSym w42.S2.mem 0 72 8 == .un (.zext .W8) .W32 (.reg .rbx) && loadSym w42.S2.mem 0 32 8 == .lit 0
    && loadSym w42.S2.mem 0 24 8 == .reg .rax && loadSym w42.S2.mem 0 16 8 == .reg .r14
    && writesWithin w42.S2 [(0, 16, 48), (0, 64, 80)] && w42.S2.regions == [152, 24]) = true := by
  decide +kernel

theorem w63_ok0 : (keeps w63.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14]
    && w63.S0.reg .rbx == some (.reg .rdi) && w63.S0.reg .rdi == some (.load 0 80 8)
    && w63.S0.reg .rsp == some (.ptr 0 0) && w63.S0.reg .r15 == some (.reg .r8)
    && loadSym w63.S0.mem 0 0 8 == .retAddr && writesWithin w63.S0 [(0, 0, 8)] && w63.S0.regions == [152]) = true := by
  decide +kernel

theorem w68_ok0 : (keeps w68.S0 [.rdi, .r8, .r9, .r10] && w68.S0.reg .rax == some (.load 0 24 8)
    && w68.S0.reg .rbx == some (.load 0 96 8) && w68.S0.reg .rcx == some (.load 0 56 8)
    && w68.S0.reg .rdx == some (.load 0 40 8) && w68.S0.reg .rsi == some (.load 0 48 8)
    && w68.S0.reg .rbp == some (.load 0 136 8) && w68.S0.reg .rsp == some (.ptr 0 152)
    && w68.S0.reg .r11 == some (.reg .rdx) && w68.S0.reg .r12 == some (.load 0 104 8)
    && w68.S0.reg .r13 == some (.load 0 112 8) && w68.S0.reg .r14 == some (.load 0 120 8)
    && w68.S0.reg .r15 == some (.load 0 128 8) && loadSym w68.S0.mem 1 8 8 == .load 0 24 8
    && loadSym w68.S0.mem 1 0 8 == .load 0 16 8 && loadSym w68.S0.mem 1 16 8 == .load 0 32 8
    && writesWithin w68.S0 [(1, 0, 24)] && w68.S0.regions == [152, 24]) = true := by
  decide +kernel

theorem w68_ok1 : (keeps w68.S1 [.rbx, .rcx, .rbp, .r9, .r10] && w68.S1.reg .rax == some (.load 0 72 8)
    && w68.S1.reg .rdx == some (.load 0 40 8) && w68.S1.reg .rsi == some (.load 0 48 8)
    && w68.S1.reg .rdi == some (.reg .rbx) && w68.S1.reg .rsp == some (.ptr 0 8)
    && w68.S1.reg .r8 == some (.reg .r15) && w68.S1.reg .r11 == some (.reg .rdx)
    && w68.S1.reg .r12 == some (.ite (.cmp .ult .W64 (.load 0 72 8) (.bin .sub .W64 (.reg .r14) (.reg .rbp)))
      (.load 0 72 8) (.bin .sub .W64 (.reg .r14) (.reg .rbp)))
    && w68.S1.reg .r13 == some (.reg .rax) && w68.S1.reg .r14 == some (.lit 0) && w68.S1.reg .r15 == some (.lit 0)
    && loadSym w68.S1.mem 0 88 8 == .reg .rdx && writesWithin w68.S1 [(0, 88, 96)] && w68.S1.regions == [152,
      24]) = true := by
  decide +kernel

theorem w84_ok0 : (loadSym w84.S0.mem 1 0 8 == elemS &&
    keeps w84.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13]
    && w84.S0.reg .rax == some (.tern .shrd .W64 (.reg .r13) (.reg .r11) (.un .trunc .W32 (.reg .r14)))
    && w84.S0.reg .rcx == some (.un .trunc .W32 (.reg .r14))
    && w84.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w84.S0.reg .rsp == some (.ptr 0 8)
    && w84.S0.reg .r14 == some (.bin .add .W64 (.reg .rsi) (.reg .r14))
    && w84.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1))
    && loadSym w84.S0.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1)
    && writesWithin w84.S0 [(0, 32, 40), (1, 0, 8)] && w84.S0.regions == [152, 8, 24]) = true := by
  decide +kernel

theorem w84_ok1 : (loadSym w84.S1.mem 1 0 8 == elemS &&
    keeps w84.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13]
    && w84.S1.reg .rax == some (.tern .shrd .W64 (.reg .r13) (.reg .r11) (.un .trunc .W32 (.reg .r14)))
    && w84.S1.reg .rcx == some (.un .trunc .W32 (.reg .r14))
    && w84.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w84.S1.reg .rsp == some (.ptr 0 8)
    && w84.S1.reg .r14 == some (.load 0 64 8) && w84.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1))
    && loadSym w84.S1.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1)
    && writesWithin w84.S1 [(0, 32, 40), (1, 0, 8)] && w84.S1.regions == [152, 8, 24]) = true := by
  decide +kernel

theorem w84_ok2 : (loadSym w84.S2.mem 1 0 8 == elemS &&
    keeps w84.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w84.S2.reg .rax == some (.load 0 24 8)
    && w84.S2.reg .rbx == some (.load 0 96 8) && w84.S2.reg .rcx == some (.load 0 56 8)
    && w84.S2.reg .rbp == some (.load 0 136 8) && w84.S2.reg .rsp == some (.ptr 0 152)
    && w84.S2.reg .r12 == some (.load 0 104 8) && w84.S2.reg .r13 == some (.load 0 112 8)
    && w84.S2.reg .r14 == some (.load 0 120 8) && w84.S2.reg .r15 == some (.load 0 128 8)
    && loadSym w84.S2.mem 2 8 8 == .load 0 24 8 && loadSym w84.S2.mem 2 0 8 == .load 0 16 8
    && loadSym w84.S2.mem 2 16 8 == .bin .add .W64 (.reg .rbp) (.lit 1)
    && loadSym w84.S2.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1)
    && writesWithin w84.S2 [(0, 32, 40), (1, 0, 8), (2, 0, 24)] && w84.S2.regions == [152, 8, 24]) = true := by
  decide +kernel

theorem w84_ok3 : (keeps w84.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w84.S3.reg .rax == some (.tern .shrd .W64 (.reg .r13) (.reg .r11) (.un .trunc .W32 (.reg .r14)))
    && w84.S3.reg .rcx == some (.un .trunc .W32 (.reg .r14)) && w84.S3.reg .rdi == some (.ptr 0 16)
    && w84.S3.reg .rsp == some (.ptr 0 0) && loadSym w84.S3.mem 0 0 8 == .retAddr
    && writesWithin w84.S3 [(0, 0, 8)] && w84.S3.regions == [152, 8, 24]) = true := by
  decide +kernel

end

end X86.Pilot.WsqWalks
