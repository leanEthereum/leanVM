module

public import ProverAsm.Bus.X64.Sort.Sort8K.RangeCuts
public import ProverAsm.Bus.X64.Sort.Sort8K.Code
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure03
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverAsm.Contract.Sort.Unstable
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.Sort8K.RangeCuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure03

/-!
# `sort8_stable<Range<usize>>`

As the ingested code `ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code`: 16-byte elements compared by their start
(`RangeCuts`).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K.Range

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Bus.Closure10Closure2Closure03

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) (cuts shape) 0 entry.S

sym_walk wA1 := run code (jumpTable code) (cuts shape) shape.iA1 (a1 shape).S

sym_walk wB1 := run code (jumpTable code) (cuts shape) shape.iB1 (b1 shape).S

sym_walk wA2 := run code (jumpTable code) (cuts shape) shape.iA2 (a2 shape).S

sym_walk wB2 := run code (jumpTable code) (cuts shape) shape.iB2 (b2 shape).S

sym_walk wM1 := run code (jumpTable code) (cuts shape) (shape.iM 1) (cm shape 1).S

sym_walk wM2 := run code (jumpTable code) (cuts shape) (shape.iM 2) (cm shape 2).S

sym_walk wM3 := run code (jumpTable code) (cuts shape) (shape.iM 3) (cm shape 3).S

/-! ## The checks, by the kernel on the walks' states -/

theorem okE : edgeOkF 18 (σA 0) entry (a1 shape) 4 wE.S0 (frW ++ []) = true := by decide +kernel
theorem okA1 : edgeOkF 18 (σB 0) (a1 shape) (b1 shape) 4 wA1.S0 (frW ++ []) = true := by decide +kernel
theorem okB1 : edgeOkF 18 (σA 64) (b1 shape) (a2 shape) 4 wB1.S0 (frW ++ [(3, 0, 64)]) = true := by
  decide +kernel
theorem okA2 : edgeOkF 18 (σB 64) (a2 shape) (b2 shape) 4 wA2.S0 (frW ++ []) = true := by decide +kernel
theorem okB2 : edgeOkF 18 σM1 (b2 shape) (cm shape 1) 3 wB2.S0
    (frW ++ [(3, 64, 128), (2, 0, 16), (2, 112, 128)]) = true := by decide +kernel
theorem okM1 : edgeOkF 18 σM12 (cm shape 1) (cm shape 2) 3 wM1.S0 (frW ++ [(1, 16, 32), (1, 96, 112)]) = true := by
  decide +kernel
theorem okM2 : edgeOkF 18 σM23 (cm shape 2) (cm shape 3) 3 wM2.S0 (frW ++ [(1, 32, 48), (1, 80, 96)]) = true := by
  decide +kernel
/-- **The code**, by its walks. -/
def W : Walks shape where
  code := code
  jt := jumpTable code
  l := sort8RangeLabel
  σA := σA
  σB := σB
  σM1 := σM1
  σM12 := σM12
  σM23 := σM23
  sE := wE.S0
  sA1 := wA1.S0
  sB1 := wB1.S0
  sA2 := wA2.S0
  sB2 := wB2.S0
  sM1 := wM1.S0
  sM2 := wM2.S0
  wE := ⟨wE, okE⟩
  wA1 := ⟨wA1, okA1⟩
  wB1 := ⟨wB1, okB1⟩
  wA2 := ⟨wA2, okA2⟩
  wB2 := ⟨wB2, okB2⟩
  wM1 := ⟨wM1, okM1⟩
  wM2 := ⟨wM2, okM2⟩
  wM3 := ⟨_, wM3, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.Sort8K.Range
