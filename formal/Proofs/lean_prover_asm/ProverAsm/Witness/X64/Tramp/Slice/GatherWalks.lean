module

public import ProverAsm.Witness.X64.Tramp.Slice.Walks
public meta import ProverAsm.Witness.X64.Tramp.Slice.Walks

/-!
# The walks of the slice's gather

The gather loop of `block`'s first loop (`.LBB213_17`, directive `141`) reads two rows a turn: row
`RDI` at `R10` and row `RDI + 1` at `R10 + 200` (the next instance's lane), each `0` past the
inputs' count `RBX`, into the frame's 16 bytes at `RSP + R11 + 256`; then `R11 += 16`,
`R10 += 400`, `RDI += 2`, until `R11 = 512`.

A turn's template has the frame's 16 bytes as region 0 (an alias of `RSP + R11`, ghosts 40 and 41)
and as region 1 the rows' bytes that are inputs: both rows (`gT 208`, 208 bytes from `R10`), the
first (`gT 8`) or none (`gT 0`, `R10` the ghost 44). The walks (`wA`, `wB`, `wC`) run the turn to
the loop's head (`141`) or its end (`161`), both sides of each bound check; a path that reads past
the region stops (`stuck`), and its conditions contradict the template's case.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The registers of a gather turn: RSP, R11, RDI, RBX the ghosts 40 to 43, R10 `r10`. -/
def gRegs (r10 : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .var 40), (.r11, .var 41), (.rdi, .var 42), (.rbx, .var 43), (.r10, r10)]

/-- The frame's 16 bytes of the turn: `RSP + R11 = base − 256`. -/
def gAlias : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 40) (.var 41), 0, -256)]

/-- **A gather turn's template**, `n` bytes of rows from `R10` inputs: both rows (`n = 208`), the
first (`n = 8`) or none (`n = 0`, R10 the ghost 44). -/
def gT (n : Nat) : Tpl where
  sizes := 16 :: if n = 0 then [] else [n]
  ro := if n = 0 then [] else [1]
  regs := gRegs (if n = 0 then .var 44 else .ptr 1 0)
  aliases := gAlias

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wA := run runT.code (jumpTable runT.code) [141, 161] 141 (gT 208).S

sym_walk wB := run runT.code (jumpTable runT.code) [141, 161] 141 (gT 8).S

sym_walk wC := run runT.code (jumpTable runT.code) [141, 161] 141 (gT 0).S

end

end ProverAsm.Witness.X64.Tramp.Slice
