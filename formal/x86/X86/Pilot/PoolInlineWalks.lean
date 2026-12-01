module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# The walks of `stable_parallel::dispatch`'s inline path

Region 0 is the stack: 152 bytes from the task's return slot (`B`, 144 below the entry RSP) to the end of the return
address; region 1 is `NUM_THREADS` (8 bytes). The executor stops at the `%fs:` instructions (directives 8, 13, 197)
and at the indirect call `callq *%rbx` (26); `X86.Sym.FsOps` and the task's contract carry the proof over them.

* `w0`: the pushes and `subq $88, %rsp`, to the `cmpb $0, %fs:IN_TASK` (8).
* `w10`: the arguments saved (R13 `data`, RBX `call`, R14 `n`), to the `movb $1, %fs:IN_TASK` (13).
* `w14`: `NUM_THREADS` read, the inline test (`T < 2 || n < 2`); to the multithreaded path (cut 28), to the
  `movb $0` with no task (`n = 0`, 197), or to the call `call(data, 0, n)` (26).
* `w27`: after the call, the jump to the `movb $0` (197).
* `w198`: the pops and the return.
-/

namespace X86.Pilot.PoolInlineWalks

open X86 X86.Sym X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `stable_parallel::NUM_THREADS`. -/
def ntL : Label := "_RNvCs6Asrera4wPK_15stable_parallel11NUM_THREADS"

def S0 : SState := init [152] [(.rsp, .ptr 0 144)]
def S8 : SState := init [152] [(.rsp, .ptr 0 8)]
def S14 : SState := init [152, 8] [(.rsp, .ptr 0 8)] [(ntL, 1)]

sym_walk w0 := runU code jumps [] 0 S0
sym_walk w10 := runU code jumps [] 10 S8
sym_walk w14 := runU code jumps [28] 14 S14
sym_walk w27 := runU code jumps [] 27 S8
sym_walk w198 := runU code jumps [] 198 S8

/-- The inline test's value: `(T < 2) | (n < 2)` as `orb %al, %cl` leaves it. -/
def inl : Sym := .bin .or .W8
  (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .ult .W64 (.reg .rdi) (.lit 2)) (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.reg .rax) (.ite (.cmp .ult .W64 (.load 1 0 8) (.lit 2)) (.lit 1) (.lit 0)))

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w0.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w0.S0.mem 0 96 8 == .reg .rbx && loadSym w0.S0.mem 0 104 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 112 8 == .reg .r13 && loadSym w0.S0.mem 0 120 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 128 8 == .reg .r15 && loadSym w0.S0.mem 0 136 8 == .reg .rbp &&
    loadSym w0.S0.mem 0 144 8 == .load 0 144 8 && writesWithin w0.S0 [(0, 96, 144)] &&
    w0.S0.regions == [152]) = true := by
  decide +kernel

theorem w10_ok : (keeps w10.S0 [.rdx, .rsi, .rdi, .rbp, .r12, .r15] && w10.S0.reg .r13 == some (.reg .rdx) &&
    w10.S0.reg .rbx == some (.reg .rsi) && w10.S0.reg .r14 == some (.reg .rdi) &&
    w10.S0.reg .rsp == some (.ptr 0 8) && w10.S0.mem == [] && w10.S0.regions == [152]) = true := by
  decide +kernel

theorem w14_ok : (keeps w14.S1 [.rbx, .rbp, .r12, .r13, .r14] && w14.S1.reg .rsp == some (.ptr 0 8) &&
    w14.S1.mem == [] && w14.S1.regions == [152, 8] &&
    keeps w14.S2 [.rbx, .rbp, .r12, .r13, .r14] && w14.S2.reg .rsp == some (.ptr 0 8) &&
    w14.S2.reg .rdi == some (.reg .r13) && w14.S2.reg .rsi == some (.lit 0) && w14.S2.reg .rdx == some (.reg .r14) &&
    w14.S2.mem == [] && w14.S2.regions == [152, 8]) = true := by
  decide +kernel

theorem w27_ok : (keeps w27.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w27.S0.reg .rsp == some (.ptr 0 8) &&
    w27.S0.mem == []) = true := by
  decide +kernel

theorem w198_ok : (popsOk w198.S0 0 [(.rbx, 96), (.r12, 104), (.r13, 112), (.r14, 120), (.r15, 128), (.rbp, 136)] &&
    w198.S0.reg .rsp == some (.ptr 0 152) && w198.S0.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.PoolInlineWalks
