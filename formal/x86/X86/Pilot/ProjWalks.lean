module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Project_97fe86b2
public import X86.Code.F.New_call_77bcc9ac
public meta import X86.Code.F.Project_97fe86b2
public meta import X86.Sym

/-!
# The walks of `stack_open::basis::Terms::project` (`Project`)

Drafted by `scripts/walkgen.py Project --cuts 72,160`. Walk `wI` starts at directive `I`; the cuts are the three
divisions (25, 34, 43; the walks after them start one past), the join before the closure (72), the summing loop's
heads (99, its division 105, the inner loop 122), the frees' loop (144) and the join before the last `free` (160).
Region 0 is the stack: 168 bytes up to the return address's end, RSP at its offset in each walk (the calls' return slot
at 0, the parts' capacity at 8, the result's pointer at 16, `n_ranges` at 24, `s` at 32, `n_blocks` at 40, `per` at 48,
the closure and then the rows' `Vec` at 56, the pushes from 112, the return address at 160).
-/

namespace X86.Pilot.ProjWalks

open X86.Sym X86.Cfg X86.Code.F.Project_97fe86b2

@[expose] public section

/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_77bcc9ac.sym

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := (init [168, 73] [(.rsp, .ptr 0 160)]).withAlias (.reg .rsi) 1 0
/-- Walk `w26` from directive 26, `xorl %ecx, %ecx`. -/
def S26 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w35` from directive 35, `xorl %ecx, %ecx`. -/
def S35 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w44` from directive 44, `movq %rax, %r14`. -/
def S44 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w63` from directive 63, `movq %r15, %r8`. -/
def S63 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w72` from directive 72, `.LProject_97fe86b2_6:`. -/
def S72 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w88` from directive 88, `imulq %rbp, %r13`. -/
def S88 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w92` from directive 92, `testq %r14, %r14`; regions 1 at `.load 0 16 8`. -/
def S92 : SState := (init [168, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 16 8) 1 0
/-- Walk `w99` from directive 99, `.LProject_97fe86b2_9:`. -/
def S99 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w106` from directive 106, `imulq %rbp, %rax`; regions 1 at `.reg .r8`, 2 at `.load 0 16 8`. -/
def S106 : SState := ((init [168, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r8) 1 0).withAlias (.load 0 16 8) 2 0
/-- Walk `w122` from directive 122, `.LProject_97fe86b2_14:`; regions 1 at `.reg .r9` -8, 2 at `.bin .add .W64 (.reg .rax)
(.bin .shl .W64 (.reg .r10) (.lit 4))`, 3 at `.load 0 16 8`. -/
def S122 : SState := (((init [168, 16, 16, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r9) 1 8).withAlias (.bin .add .W64
    (.reg .rax) (.bin .shl .W64 (.reg .r10) (.lit 4))) 2 0).withAlias (.load 0 16 8) 3 0
/-- Walk `w144` from directive 144, `.LProject_97fe86b2_17:`; regions 1 at `.reg .rbx` -8. -/
def S144 : SState := (init [168, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 8
/-- Walk `w149` from directive 149, `.LProject_97fe86b2_19:`. -/
def S149 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w160` from directive 160, `.LProject_97fe86b2_20:`. -/
def S160 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w165` from directive 165, `.LProject_97fe86b2_22:`. -/
def S165 : SState := init [168] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 0 S0
sym_walk w26 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 26 S26
sym_walk w35 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 35 S35
sym_walk w44 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 44 S44
sym_walk w63 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 63 S63
sym_walk w72 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 72 S72
sym_walk w88 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 88 S88
sym_walk w92 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 92 S92
sym_walk w99 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 99 S99
sym_walk w106 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 106 S106
sym_walk w122 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 122 S122
sym_walk w144 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 144 S144
sym_walk w149 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 149 S149
/-! ## The entry's values -/

/-- `lane_vars`' byte. -/
def bS : Sym := .un .trunc .W8 (.load 1 72 1)
/-- `n_blocks`: `1 << (lane_vars + 58)` (`SHLX`). -/
def nBS : Sym := .bin .shl .W64 (.lit 1) (.bin .merge .W8 (.bin .merge .W8 (.reg .rax) bS)
  (.bin .add .W8 (.lit 58) (.bin .merge .W8 (.reg .rax) bS)))
/-- `n s`. -/
def nsS : Sym := .bin .mul .W64 (.reg .rdx) (.reg .rcx)
/-- `max(n s, 1)` (`CMP`, `ADC`). -/
def mxS : Sym := .bin .add .W64 nsS (.ite (.cmp .ult .W64 nsS (.lit 1)) (.lit 1) (.lit 0))
/-- `row`. -/
def rowS : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.load 1 64 8) (.lit 7))
/-- The entry's stores. -/
def wsE0 : List (Nat × Sym) := [(32, .reg .rcx), (40, nBS), (112, .reg .rbx), (120, .reg .r12), (128, .reg .r13),
  (136, .reg .r14), (144, .reg .r15), (152, .reg .rbp)]

/-! ## After the divisions -/

/-- `q + (r != 0)`, the quotient RAX and remainder RDX of a division (`div_ceil`). -/
def cdS : Sym := .bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and .W64
  (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))

/-! ## `n_ranges`, the tasks, the parts' bytes -/

/-- `n_ranges`: the quotient plus one, less one for a zero remainder (`CMP`, `SBB`). -/
def nRS : Sym := .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))
/-- The tasks, `n_ranges n_sequences`. -/
def totS : Sym := .bin .mul .W64 nRS (.reg .r13)
/-- The parts' bytes, `24 tasks`. -/
def szS : Sym := .bin .add .W64 (.bin .mul .W64 totS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 totS (.lit 8)) (.lit 2))

/-! ## The stores from the join on -/

/-- The closure's words. -/
def clS : List (Nat × Sym) := [(56, .ptr 0 24), (64, .ptr 0 48), (72, .ptr 0 40), (80, .reg .rbx), (88, .reg .r8),
  (96, .ptr 0 32), (104, .reg .r15)]

/-- The rows' `Vec` moved to the result. -/
def resS : List (Nat × Sym) := [(0, .load 0 56 8), (8, .load 0 64 8), (16, .load 0 72 8)]

theorem s106_ok : symsAt w106.S3 2 24 resS = true := by
  decide +kernel

/-- An element's two words added. -/
def xS : List (Nat × Sym) := [(0, .bin .xor .W64 (.load 2 0 8) (.load 1 0 8)), (8, .bin .xor .W64 (.load 2 8 8)
  (.load 1 8 8))]

/-! ## The epilogue -/

/-- The epilogue's pops: each callee-saved register from its push. -/
def popL : List (Reg64 × Nat) := [(.rbx, 112), (.r12, 120), (.r13, 128), (.r14, 136), (.r15, 144), (.rbp, 152)]

end

end X86.Pilot.ProjWalks
