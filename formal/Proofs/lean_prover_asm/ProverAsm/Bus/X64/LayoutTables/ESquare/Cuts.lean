module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare

/-!
# `<verifier::field::E>::square`'s entry cut

`square(out, x)` of the pinned assembly (`ProverX64V3Clmul.Verifier.ESquare.code`): no branch, no call, its
memory writes the six pushes and the 24 bytes of `out`. One walk runs from the entry to `ret`. The entry's
regions: the frame (region 0, the pushes, 48 bytes below the return address), `out` (region 1, RDI), `x`
(region 2, RSI, read-only) and the constant `.LCPI1161_0` (region 3, base ghost 18, read-only) with its words,
16-byte aligned (`alignW`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The constant: its label and size. -/
def labs : List (Label × Nat) := [(".LCPI1161_0", 16)]

/-- The constant's words. -/
def labW : List Write := [⟨3, 0, 8, .lit 0x5555555555555555⟩, ⟨3, 8, 8, .lit 0x5555555555555555⟩]

/-- `vmovdqa` loads the constant (region 3): it is 16-byte aligned. -/
def alignW : List (Sym × Nat) := [alignFactAt 3 0 16]

/-- The entry: the frame, `out`, `x` and the constant. -/
def entry : Cut2 := Cut2.entry 48 [(5, 24), (4, 24)] labs labW 0 [2, 3] alignW

end

end ProverAsm.Bus.X64.LayoutTables.ESquare
