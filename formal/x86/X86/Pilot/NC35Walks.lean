module

public import X86.Spec.Kit
public import X86.Code.F.New_call_77bcc9ac
public meta import X86.Code.F.New_call_77bcc9ac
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

open X86.Sym X86.Code.F.New_call_77bcc9ac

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
end

end X86.Pilot.NC35Walks
