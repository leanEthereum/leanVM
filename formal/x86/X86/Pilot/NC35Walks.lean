module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public meta import X86.Sym

/-!
# `Terms::project`'s pool task (`New_call_35`): the outer walks

`New_call_35`: `map_collect`'s task over the tasks `s..e` of `Terms::project`
(`crates/stable_prover/pcs/src/stack_open/basis.rs`), each task one `Projection` over a range of blocks, its
`finish()` vector stored at output slot `task` (24 bytes each). Region 0 is the frame aligned to 32 bytes, 5888
bytes from RSP (so RSP is `.ptr 0 0` and RSP-relative `n` is frame offset `n`); the entry and exit walks see the
pushes and the return address instead. Cuts: after the alignment (9), the task head (32), the task's end (852,
after its frees), the exit (865). The task's body (32 to 852) is `NC35Model.TaskOk`.
-/

namespace X86.Pilot.NC35Walks

open X86.Sym X86.Code.F.New_call_35

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [9, 32, 852, 865]

/-- Output slot `task`'s address, as the store forms it from RBX. -/
def outS : Sym := .bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
  (.reg .rbx) (.lit 2))) (.lit 8))

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
def SP : SState := ((init [5888, 56] [(.rsp, .ptr 0 5888)]).withAlign 0 5).withAlias (.reg .rdi) 1 0
def SS : SState := ((init [5888, 24] [(.rsp, .ptr 0 0)]).withAlign 0 5).withAlias outS 1 0
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wP := run code jumps cuts 9 SP
sym_walk wS := run code jumps cuts 852 SS
sym_walk wX := run code jumps cuts 865 SX

theorem wE_ok : (keeps wE.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wE.S0.reg .rbp == some (.ptr 0 40) &&
    wE.S0.reg .rsp == some (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by
  decide +kernel

theorem wP_ok : (csOk wP.S0 && keeps wP.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wP.S0.reg .rsp == some (.ptr 0 0) && writesWithin wP.S0 [(0, 1824, 1832)] && wP.S0.regions == [5888, 56] &&
    keeps wP.S1 [.rdx, .rsi, .rdi, .rbp, .r12] && wP.S1.reg .rbx == some (.reg .rsi) &&
    wP.S1.reg .r13 == some (.reg .rdx) && wP.S1.reg .rax == some (.load 1 0 8) &&
    wP.S1.reg .r8 == some (.load 1 24 8) && wP.S1.reg .r14 == some (.ptr 0 1696) &&
    wP.S1.reg .r15 == some (.ptr 0 544) && wP.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym wP.S1.mem 0 16 8 == .load 1 24 8 && loadSym wP.S1.mem 0 48 8 == .load 1 32 8 &&
    loadSym wP.S1.mem 0 320 8 == .load 1 0 8 && loadSym wP.S1.mem 0 328 8 == .load 1 48 8 &&
    loadSym wP.S1.mem 0 344 8 == .load 1 16 8 && loadSym wP.S1.mem 0 352 8 == .load 1 8 8 &&
    loadSym wP.S1.mem 0 360 8 == .load 1 40 8 &&
    writesWithin wP.S1 [(0, 16, 24), (0, 48, 56), (0, 320, 368), (0, 1824, 1832)] &&
    wP.S1.regions == [5888, 56]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rdx, .rsi, .rdi, .rbp, .r12, .r13, .r14, .r15] &&
    wS.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && wS.S0.reg .rax == some (.load 0 320 8) &&
    wS.S0.reg .r8 == some (.load 0 16 8) && wS.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wS.S0.mem 1 0 8 == .load 0 1696 8 && loadSym wS.S0.mem 1 8 8 == .load 0 1704 8 &&
    loadSym wS.S0.mem 1 16 8 == .load 0 1712 8 && writesWithin wS.S0 [(1, 0, 24)] &&
    wS.S0.regions == [5888, 24]) = true := by
  decide +kernel

theorem wX_ok : (keeps wX.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wX.S0.reg .rbx == some (.load 0 0 8) && wX.S0.reg .rbp == some (.load 0 40 8) &&
    wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .r12 == some (.load 0 8 8) &&
    wX.S0.reg .r13 == some (.load 0 16 8) && wX.S0.reg .r14 == some (.load 0 24 8) &&
    wX.S0.reg .r15 == some (.load 0 32 8) && wX.S0.mem == [] && wX.S0.regions == [56]) = true := by
  decide +kernel

end

end X86.Pilot.NC35Walks
