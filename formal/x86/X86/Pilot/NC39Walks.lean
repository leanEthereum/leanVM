module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_08289a04
public meta import X86.Code.F.New_call_08289a04
public meta import X86.Sym

/-!
# `eq_sums`' fold block task: the walks

`New_call_39`, the pool task of `fold_reduce`'s `map_collect` in `multilinear::eq_sums`. Region 0 is the frame, 336
bytes up to the return address's end (`G`, 328 below the entry's RSP; RSP at `G + 16` in the body). Cuts: the block
head (22), back from `memset` or past it (60), a fold index's end (79), a fold index's head (83), a row's head (109),
a column's test (132) and turn (135), a low-table term's turn (160), the store of `out[b]` (254). Walks start there
and after `malloc` (40), `block` (68) and `field::mul` (244). Each step's module runs its own walk
(`sym_walk wI := run code jumps cuts I SI`) and decides its leaves' facts there.
-/

namespace X86.Pilot.NC39Walks

open X86.Sym X86.Code.F.New_call_08289a04

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"
def mulL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field3mul"

def cuts : List Nat := [22, 60, 79, 83, 109, 132, 135, 160, 254]

/-- The frame pointers every walk past the entry keeps. -/
def ptrs : List (Reg64 × Sym) := [(.r12, .ptr 0 264), (.r13, .ptr 0 80), (.rsp, .ptr 0 16)]

/-- A body state: the frame and its pointers. -/
def SB (rs : List Nat) : SState := (init (336 :: rs) ptrs).withAlign 0 4

/-- The entry: the frame, the closure (1). -/
def S0 : SState := ((init [336, 40] [(.rsp, .ptr 0 328)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
/-- The block head: the init closure's captured slice (1). -/
def S22 : SState := (SB [16]).withAlias (.reg .rsi) 1 0
/-- Back from `malloc`. -/
def S40 : SState := SB []
/-- The vector zeroed: `&n_tasks` (1), `&blocks` (2). -/
def S60 : SState := ((SB [8, 8]).withAlias (.load 0 144 8) 1 0).withAlias (.load 0 136 8) 2 0
/-- Back from `block`: the fold closure (1). -/
def S68 : SState := (SB [16]).withAlias (.load 0 40 8) 1 0
/-- A fold index's end. -/
def S79 : SState := SB []
/-- A fold index's head: `&rows`'s cell (1), `hi` (2), the fold closure (3). -/
def S83 : SState := (((SB [8, 24, 40]).withAlias (.load 0 152 8) 1 0).withAlias (.reg .r14) 2 0).withAlias
  (.load 0 40 8) 3 0
/-- A row's head: `lo_bits`'s byte (1), `columns` (2). -/
def S109 : SState := ((SB [1, 16]).withAlias (.load 0 200 8) 1 0).withAlias (.load 0 192 8) 2 0
/-- `hi[h]`'s address. -/
def hiES (r : Nat) (h : Sym) : Sym := .bin .add .W64 (.load r 8 8) (.bin .shl .W64 h (.lit 4))
/-- A column's test. -/
def S132 : SState := SB []
/-- A column's turn: column `t`'s entry (1, RAX 16 below it), `lo` (2), `hi` (3), `hi[h]` (4). -/
def S135 : SState := (((((SB [16, 24, 24, 16]).withAlias (.reg .rax) 1 (-16)).withAlias (.bin .add .W64 (.lit 16)
  (.reg .rax)) 1 0).withAlias (.reg .r8) 2 0).withAlias (.load 0 176 8) 3 0).withAlias (hiES 3 (.reg .rbp)) 4 0
/-- A term's turn: `lo[j]` (1), the column's word (2), `hi` (3), `hi[h]` (4). -/
def S160 : SState := ((((SB [16, 8, 24, 16]).withAlias (.bin .add .W64 (.load 0 256 8) (.bin .shl .W64 (.reg .r10)
  (.lit 4))) 1 0).withAlias (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r10) (.lit 8))) 2 0).withAlias
  (.load 0 176 8) 3 0).withAlias (hiES 3 (.load 0 248 8)) 4 0
/-- Back from `field::mul`: slot `t` (1). -/
def S244 : SState := (SB [16]).withAlias (.reg .r15) 1 0
/-- `out[b]`'s address. -/
def outS : Sym := .bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 112 8) (.bin .mul .W64
  (.load 0 112 8) (.lit 2))) (.lit 8))
/-- The store: `out[b]` (1). -/
def S254 : SState := (SB [24]).withAlias outS 1 0


end

end X86.Pilot.NC39Walks
