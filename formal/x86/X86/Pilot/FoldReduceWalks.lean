module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
public import X86.Code.F.New_call_6d209e4f
public meta import X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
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

open X86 X86.Sym X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_6d209e4f.sym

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

/-- The next slot, the tag accumulated. -/
def nxS : Sym := .bin .add .W64 (.lit 16) (.reg .rax)
def orS : Sym := .bin .or .W64 (.reg .r15) (.load 0 0 8)

end

end X86.Pilot.FoldReduceWalks
