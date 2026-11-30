module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Stable_parallel_fold_reduce
public import X86.Code.F.New_call_29
public meta import X86.Code.F.Stable_parallel_fold_reduce
public meta import X86.Sym

/-!
# The walks of `stable_parallel::fold_reduce` for `find_first` (`Stable_parallel_fold_reduce`)

Region 0 is the stack, 120 bytes from 112 below the entry's RSP: the calls' return slot at 0, `n` at 16, the
predicate's captures at 24, `blocks = min(n, 128)` at 32, the closure at 40 (`&init` 15, `&n`, `&blocks`, `&captures`,
the slots), the pushes from 80, the return address at 112. `wA` the entry to `__rust_alloc(16 blocks, 8)`; `wB` after
it to `dispatch` or the null trap; `wC` after `dispatch` to the loop's head (36); `wL` a turn of `Option::or` over slot
`RAX` (region 0 the slot, region 1 the stack; the first slot with a set tag gives the index), back to the head or to
`free`; `wE` after `free` to the return, `(RAX, RDX)` the `Option<usize>`.
-/

namespace X86.Pilot.FoldReduceWalks

open X86 X86.Sym X86.Code.F.Stable_parallel_fold_reduce

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_29.sym

def SA : SState := init [120] [(.rsp, .ptr 0 112)]
sym_walk wA := run code jumps [] 0 SA
def S17 : SState := init [120] [(.rsp, .ptr 0 8)]
sym_walk wB := run code jumps [36] 17 S17
def S33 : SState := init [120] [(.rsp, .ptr 0 8)]
sym_walk wC := run code jumps [36] 33 S33
def S36 : SState := (init [16, 120] [(.rsp, .ptr 1 8)]).withAlias (.reg .rax) 0 0
sym_walk wL := run code jumps [36] 36 S36
def S47 : SState := init [120] [(.rsp, .ptr 0 8)]
sym_walk wE := run code jumps [] 47 S47

/-- `blocks = min(n, 128)`, from `cmovb`. -/
def blS : Sym := .ite (.cmp .ult .W64 (.reg .rdi) (.lit 128)) (.reg .rdi) (.lit 128)
/-- `16 blocks`, in 32 bits. -/
def szS : Sym := .bin .shl .W32 (.un .trunc .W32 blS) (.lit 4)

/-- The pushes' slots, from 80. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r14, 96), (.r15, 104)]

theorem wA_ok : (wA.S0.reg .rdi == some szS && wA.S0.reg .rbx == some szS && wA.S0.reg .rsi == some (.lit 8) &&
    wA.S0.reg .r15 == some blS && wA.S0.reg .rsp == some (.ptr 0 0) && keeps wA.S0 [.r12, .r14, .rbp] &&
    loadSym wA.S0.mem 0 16 8 == .reg .rdi && loadSym wA.S0.mem 0 24 8 == .reg .rsi &&
    loadSym wA.S0.mem 0 32 8 == blS && pushL.all (fun p => loadSym wA.S0.mem 0 p.2 8 == .reg p.1) &&
    writesWithin wA.S0 [(0, 0, 8), (0, 16, 40), (0, 80, 112)] && wA.S0.regions == [120]) = true := by
  decide +kernel

theorem wB_ok : (wB.S1.reg .rdi == some (.reg .r15) && wB.S1.reg .rsi == some (.un .trunc .W32 (.label taskL)) &&
    wB.S1.reg .rdx == some (.ptr 0 40) && wB.S1.reg .rsp == some (.ptr 0 0) && wB.S1.reg .r14 == some (.reg .rax) &&
    keeps wB.S1 [.rbx, .r12, .r15, .rbp] && loadSym wB.S1.mem 0 40 8 == .ptr 0 15 &&
    loadSym wB.S1.mem 0 48 8 == .ptr 0 16 && loadSym wB.S1.mem 0 56 8 == .ptr 0 32 &&
    loadSym wB.S1.mem 0 64 8 == .ptr 0 24 && loadSym wB.S1.mem 0 72 8 == .reg .rax &&
    writesWithin wB.S1 [(0, 0, 8), (0, 40, 80)] && wB.S1.regions == [120]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rax == some (.reg .r14) && wC.S0.reg .r15 == some (.lit 0) &&
    wC.S0.reg .rbx == some (.bin .add .W64 (.reg .r14) (.reg .rbx)) && wC.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wC.S0 [.r12, .r14, .rbp] && wC.S0.mem == [] && wC.S0.regions == [120]) = true := by
  decide +kernel

/-- The next slot, the tag accumulated. -/
def nxS : Sym := .bin .add .W64 (.lit 16) (.reg .rax)
def orS : Sym := .bin .or .W64 (.reg .r15) (.load 0 0 8)

/-- A turn's leaves: with the tag set (`S0` back, `S1` to `free`), clear (`S2` back, `S3` to `free`, the slot's
index into R12). -/
theorem wL_ok : (wL.S0.reg .rax == some nxS && wL.S0.reg .r15 == some orS && wL.S0.reg .rsp == some (.ptr 1 8) &&
    keeps wL.S0 [.rbx, .r12, .r14, .rbp] && wL.S0.mem == [] &&
    wL.S1.reg .rdi == some (.reg .r14) && wL.S1.reg .r15 == some orS && wL.S1.reg .rsp == some (.ptr 1 0) &&
    keeps wL.S1 [.rbx, .r12, .r14, .rbp] && writesWithin wL.S1 [(1, 0, 8)] &&
    wL.S2.reg .rax == some nxS && wL.S2.reg .r15 == some orS && wL.S2.reg .r12 == some (.load 0 8 8) &&
    wL.S2.reg .rsp == some (.ptr 1 8) && keeps wL.S2 [.rbx, .r14, .rbp] && wL.S2.mem == [] &&
    wL.S3.reg .rdi == some (.reg .r14) && wL.S3.reg .r15 == some orS && wL.S3.reg .r12 == some (.load 0 8 8) &&
    wL.S3.reg .rsp == some (.ptr 1 0) && keeps wL.S3 [.rbx, .r14, .rbp] && writesWithin wL.S3 [(1, 0, 8)]) = true := by
  decide +kernel

theorem wE_ok : (wE.S0.reg .rax == some (.reg .r15) && wE.S0.reg .rdx == some (.reg .r12) &&
    wE.S0.reg .rsp == some (.ptr 0 120) &&
    popsOk wE.S0 0 [(.rbx, 80), (.r12, 88), (.r14, 96), (.r15, 104)] && wE.S0.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.FoldReduceWalks
