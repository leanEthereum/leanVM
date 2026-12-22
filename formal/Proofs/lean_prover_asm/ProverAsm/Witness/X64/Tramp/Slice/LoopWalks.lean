module

public import ProverAsm.Witness.X64.Tramp.Slice.Walks
public meta import ProverAsm.Witness.X64.Tramp.Slice.Walks

/-!
# The walks of the slice's loops

Besides the gather (`ProverAsm.Witness.X64.Tramp.Slice.GatherWalks`) and the transpose
(`ProverAsm.Witness.X64.Tramp.Slice.Walks`), `block`'s first loop in `run`'s trampoline runs:

- `wPre` (`98 → 119`): the rows' bytes zeroed, R14 the block's inputs (`+= [RSP + 104]`), RAX the
  state plus `192`, RCX `0`;
- `wLane` (`119 → 126`), the lane loop's head (`.LBB213_13`): RCX incremented, RDX the lane's first
  word plus `192`, RSI `0`, R8 the lane's first row, R9 `0`;
- `wWord` (`126 → 141`), the word loop's head (`.LBB213_14`): RDI the word's first row, R10 its
  lane, R11 `0`;
- `wScatter` (`484 → 126, 119, 507`): the 64 transposed words stored into the state, `8 w` from
  the lane's `64 z`-th word (region 1, `RDX − 192`), then the word loop's and the lane loop's
  counters, by R9 (ghost 50) and RCX (ghost 51).
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The frame alone, from RSP, 32-aligned; YMM0's lanes the machine's (for `vpxor`). -/
def frameT : Tpl where
  sizes := [frameBytes]
  regs := [(.rsp, .ptr 0 0)]
  bounds := [alignFact 0 16, alignFact 0 32]
  vregs := [(.mm0, (List.range 8).map (.vreg .mm0 ·))]

/-- No region. -/
def noneT : Tpl where
  sizes := []

/-- The scatter's template: the frame, read only, and the lane's words of the state from
`RDX − 192` (4040 bytes); R9 and RCX the ghosts 50 and 51. -/
def scatterT : Tpl where
  sizes := [frameBytes, 4040]
  ro := [0]
  regs := [(.rsp, .ptr 0 0), (.rdx, .ptr 1 192), (.r9, .var 50), (.rcx, .var 51)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wPre := run runT.code (jumpTable runT.code) [119] 98 frameT.S

sym_walk wLane := run runT.code (jumpTable runT.code) [126] 119 noneT.S

sym_walk wWord := run runT.code (jumpTable runT.code) [141] 126 noneT.S

sym_walk wScatter := run runT.code (jumpTable runT.code) [126, 119, 507] 484 scatterT.S

end

end ProverAsm.Witness.X64.Tramp.Slice
