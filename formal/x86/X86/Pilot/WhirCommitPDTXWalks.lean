module

public import X86.Pilot.WhirCommitPDTWalks
public import X86.Code.F.New_call_5cc2dc65
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Code.F.New_call_5cc2dc65
public meta import X86.Sym

/-!
# `commit_words`: the walks of `transform`'s blocks

`x421`: the blocks' count `out.len() >> (log_d - split)` to the division `len / slab` (434, `SD434`); `x435`: the
blocks' `Vec` (`__rust_alloc`, its size tests); `x456`: to the fill loop (474); `x474`: a turn of the fill loop
(region 1 the element), its exit (490); `x490`: the closure and `dispatch`; `x507`: the blocks' `free`; `x511`: the
rows' `free`; `x516`: the levels' `malloc`; `x521`: level 0, to the tree's loop (538, region 1 the levels' block).
-/

namespace X86.Pilot.WhirCommitPDTWalks

open X86.Sym X86.Code.F.Whir_commit_words_41efdcb8
open X86.Pilot.WhirCommitWalks (keeps)

@[expose] public section

/-- `transform`'s pool task. -/
def t27L : Label := X86.Code.F.New_call_5cc2dc65.sym

/-- The blocks' cuts. -/
def cx : List Nat := [434, 474, 490, 511, 516, 538]

/-- The frame, a walk's start. -/
def V0 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The frame and region 1 at RAX `- 24` (32 bytes). -/
def V1 : SState := ((init [1168, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 24
/-- The frame and region 1 at RAX (24 bytes). -/
def V2 : SState := ((init [1168, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0

/-- `(-2^58 - (1 << (log_d - split))) & out.len()`. -/
def nbS : Sym := .bin .and .W64 (.bin .sub .W64 (.lit 18158513697557839872) (.bin .shl .W64 (.lit 1) (.reg .rdi)))
  (.load 0 200 8)

end

end X86.Pilot.WhirCommitPDTWalks
