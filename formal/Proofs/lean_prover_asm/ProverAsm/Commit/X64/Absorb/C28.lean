module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the cut tree's chunks

The walk from `c28` (`w28`): no whole chunk (`complete` of the tops), which the shape rules out, or the
chunks' loop (`cH`), its locals set.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk w28 := run code (jumpTable code) cuts c28.i c28.S

/-- The bytes left past the whole chunks: the rows' bytes less their remainder by the chunk's. -/
def leftSym : Sym := .bin .sub .W64 (.var 21) (.var 41)

/-- The test of a whole chunk left, `C ≤ left` (`cmpq; ja`), on the chunk's bytes `c` and the bytes left `l`. -/
def chunkTest (c l : Sym) : SBool := .and (.not (.cmp .ult .W64 c l)) (.not (.cmp .eq .W64 c l))


/-- The ghosts at the loop's head: the chunk's index `0` (33), the rows (34), the bytes left (35), the tops'
count `n >> cut` (36), the chunk's digests' bytes (37). -/
def σH0 : List (Nat × Sym) :=
  [(33, .lit 0), (34, .var 3), (35, leftSym), (36, .bin .shr .W64 (.var 20) (.var 30)),
    (37, .bin .shl .W64 (.var 23) (.lit 5))]
theorem eH0_ok : edgeOkF 18 σH0 c28 cH 3 w28.S1 limF = true := by decide +kernel
theorem eH0_ww : writesWithin w28.S1 limF = true := by decide +kernel
theorem eH0_cov : (c28.dirty ++ limF).all (covered σH0 [] c28 cH) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
