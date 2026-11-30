module

public import X86.Pilot.WhirCommitPDWalks
public import X86.Sym.Div
public import X86.Code.F.New_call_7e7516b8
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Code.F.New_call_7e7516b8
public meta import X86.Sym

/-!
# `commit_words`: the walks of `top_layers`

`z328`: `top_layers`' constants (`g`, `run`, `n_runs`) to the division `len / slab` (351, `SD351`); `z352`: the runs'
`Vec` (`__rust_alloc`, its size tests); `z368`: the runs' header, to the division `len / (slab << g)` (385, `SD385`);
`z386`: to the division `(slab << g) / slab` (610, `SD610`); `z611`: the block loop's constants; `z626`: a block's
head, the slabs' `__rust_alloc`; `z636`: to the fill loop (657); `z657`: a turn of the fill loop (region 1 the slab's
`ChunksMut`), its exit to run 0 (678); `z678`: to slab 0 (686); `z686`: a slab's next chunk (region 1 the slab's
`ChunksMut`, region 2 the runs' slot), its push; `z718`: the next run (678) or the slabs' `free`; `z730`: the next
block (626) or the closure and `dispatch` (392); `z392`: `dispatch`; `z413`: the runs' `free`; `z417`: to 421.
-/

namespace X86.Pilot.WhirCommitPDTWalks

open X86.Sym X86.Code.F.Whir_commit_words_41efdcb8
open X86.Pilot.WhirCommitWalks (keeps)

@[expose] public section

/-- `New_call_26`. -/
def t26L : Label := X86.Code.F.New_call_7e7516b8.sym

/-- The frame, a walk's start. -/
def U0 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

/-- The cuts. -/
def cs : List Nat := [351, 385, 392, 421, 610, 626, 657, 678, 686, 718]

/-- `g = (split - log_inv_rate) & 63` at 32 bits. -/
def tgS : Sym := .bin .and .W32 (.bin .sub .W32 (.reg .rdx) (.reg .rsi)) (.lit 63)
/-- `CHUNK >> g`. -/
def shS : Sym := .bin .shr .W64 (.lit 16384) tgS
/-- `run = max(CHUNK >> g, 64)`. -/
def runS : Sym := .ite (.not (.cmp .ult .W64 shS (.lit 65))) shS (.lit 64)
/-- `run - 1`. -/
def rm1S : Sym := .ite (.not (.cmp .ult .W64 shS (.lit 65))) (.bin .add .W64 shS (.lit 18446744073709551615))
  (.bin .add .W64 (.lit 64) (.lit 18446744073709551615))
/-- `n_runs = (slab >> tz(run)) + (slab & (run - 1) != 0)`. -/
def nrS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.reg .r8) (.un .tzcnt .W64 runS))
  (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W64 rm1S (.reg .r8)) (.lit 1)) (.lit 1) (.lit 0))

/-- A fill turn: region 1 the slab's `ChunksMut` at `R10 - 16`. -/
def U657 : SState := ((init [1168, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r10) 1 16

/-- A slab's chunk: region 1 its `ChunksMut` at `RAX + R12`, region 2 the runs' slot at `R8 + R13 - 8`. -/
def U686 : SState := (((init [1168, 24, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .r12)) 1 0).withAlias (.bin .add .W64 (.reg .r8) (.reg .r13)) 2 8

end

end X86.Pilot.WhirCommitPDTWalks
