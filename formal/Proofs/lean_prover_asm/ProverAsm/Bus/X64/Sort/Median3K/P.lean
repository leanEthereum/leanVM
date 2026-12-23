module

public import ProverAsm.Bus.X64.Sort.Median3K.Spec
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure02
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.Median3K.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure02

/-!
# `median3_rec<(usize, Placement)>`

`split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the ingested code
`ProverX64V3Clmul.Witness.SplitStackClosure1Closure02.code`: 24-byte elements compared by `index`, the word at `16`;
`b` and the second result in RBX, `c` in R14; the run's offsets `3 (n / 8 << 5)` and `168 (n / 8)`.
-/

namespace ProverAsm.Bus.X64.Sort.Median3K.P

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure02

set_option Elab.async false

@[expose] public section

/-- The shape. -/
def shape : Shape := ⟨24, .rbx, .r14, 21, 27, 35, 37⟩

/-- The second run's offset. -/
def o4 : Sym := .bin .add .W64 (.bin .shl .W64 q8 (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 q8 (.lit 5)) (.lit 2))

/-- The third run's offset. -/
def o7 : Sym := .bin .mul .W64 q8 (.lit 168)

sym_walk wE := run code (jumpTable code) (cuts shape) 0 (entry shape).S

sym_walk wK1 := run code (jumpTable code) (cuts shape) shape.i1 (k1 shape).S

sym_walk wK2 := run code (jumpTable code) (cuts shape) shape.i2 (k2 shape).S

sym_walk wK3 := run code (jumpTable code) (cuts shape) shape.i3 (k3 shape).S

sym_walk wMd := run code (jumpTable code) (cuts shape) shape.im (md shape).S

/-! ## The checks, by the kernel on the walks' states -/

theorem okE0 : edgeOkF 18 (σM (.var 5) (.var 4) (.var 3)) (entry shape) (md shape) 1 wE.S0 frW = true := by
  decide +kernel
theorem wwE0 : writesWithin wE.S0 frW = true := by decide +kernel
theorem covE0 : ((entry shape).dirty ++ frW).all
    (covered (σM (.var 5) (.var 4) (.var 3)) [] (entry shape) (md shape)) = true := by decide +kernel
theorem okE1 : callOk2 (σK1 o4 o7) [(.rax, 25)] [] (entry shape) (k1 shape) 1 wE.S1 frW [] [] = true := by
  decide +kernel
theorem wwE1 : writesWithin wE.S1 frW = true := by decide +kernel
theorem covE1 : ((entry shape).dirty ++ frW ++ []).all
    (covered (σK1 o4 o7) (exOf [(.rax, 25)] []) (entry shape) (k1 shape)) = true := by decide +kernel
theorem regsE1 : wE.S1.reg .rsp = some (.ptr 0 0) ∧ wE.S1.reg .rdi = some (.var 5) ∧
    wE.S1.reg .rsi = some (.bin .add .W64 (.var 5) o4) ∧ wE.S1.reg .rdx = some (.bin .add .W64 (.var 5) o7) ∧
    wE.S1.reg .rcx = some q8 := by decide +kernel

theorem okK1 : callOk2 σK2 [(.rax, 29)] [] (k1 shape) (k2 shape) 1 wK1.S0 frW [] [] = true := by decide +kernel
theorem wwK1 : writesWithin wK1.S0 frW = true := by decide +kernel
theorem covK1 : ((k1 shape).dirty ++ frW ++ []).all (covered σK2 (exOf [(.rax, 29)] []) (k1 shape) (k2 shape)) =
    true := by decide +kernel
theorem regsK1 : wK1.S0.reg .rsp = some (.ptr 0 0) ∧ wK1.S0.reg .rdi = some (.var 4) ∧
    wK1.S0.reg .rsi = some (.bin .add .W64 (.var 4) (.var 27)) ∧
    wK1.S0.reg .rdx = some (.bin .add .W64 (.var 4) (.var 28)) ∧ wK1.S0.reg .rcx = some (.var 26) := by
  decide +kernel

theorem okK2 : callOk2 σK3 [(.rax, 30)] [] (k2 shape) (k3 shape) 1 wK2.S0 frW [] [] = true := by decide +kernel
theorem wwK2 : writesWithin wK2.S0 frW = true := by decide +kernel
theorem covK2 : ((k2 shape).dirty ++ frW ++ []).all (covered σK3 (exOf [(.rax, 30)] []) (k2 shape) (k3 shape)) =
    true := by decide +kernel
theorem regsK2 : wK2.S0.reg .rsp = some (.ptr 0 0) ∧ wK2.S0.reg .rdi = some (.var 3) ∧
    wK2.S0.reg .rsi = some (.bin .add .W64 (.var 3) (.var 27)) ∧
    wK2.S0.reg .rdx = some (.bin .add .W64 (.var 3) (.var 28)) ∧ wK2.S0.reg .rcx = some (.var 26) := by
  decide +kernel

theorem okK3 : edgeOkF 18 (σM (.var 25) (.var 29) (.var 30)) (k3 shape) (md shape) 1 wK3.S0 frW = true := by
  decide +kernel
theorem wwK3 : writesWithin wK3.S0 frW = true := by decide +kernel
theorem covK3 : ((k3 shape).dirty ++ frW).all
    (covered (σM (.var 25) (.var 29) (.var 30)) [] (k3 shape) (md shape)) = true := by decide +kernel

/-- **The code**, by its walks. -/
def C : Code shape where
  code := code
  jt := jumpTable code
  l := median3Label
  o4 := o4
  o7 := o7
  sz_pos := by decide
  ho4 E := by
    show BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (E.vars 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 5))
      (BinOp.apply .mul .W64
        (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (E.vars 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 5))
        (BitVec.ofNat 64 2)) = _
    rw [shr3, shl_ofNat _ _ 32 (by decide) rfl, mul_ofNat, Coarsen.add64, ← BitVec.ofNat_add]
    congr 1; show _ = 24 * _; omega
  ho7 E := by
    show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (E.vars 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 168) = _
    rw [shr3, mul_ofNat]
    congr 1; show 168 * _ = 24 * _; omega
  wE := ⟨_, _, wE, okE0, wwE0, covE0, okE1, wwE1, covE1, regsE1⟩
  wK1 := ⟨_, wK1, okK1, wwK1, covK1, regsK1⟩
  wK2 := ⟨_, wK2, okK2, wwK2, covK2, regsK2⟩
  wK3 := ⟨_, wK3, okK3, wwK3, covK3⟩
  wMd := ⟨_, wMd, by decide +kernel⟩

/-- **`median3_rec<(usize, Placement)>` meets its contract**, with `1408` bytes of stack. -/
theorem median3_spec [Host] {rt : Runtime} {S k : Nat} (hp : Placed code k) (hS : 1408 ≤ S) :
    Median3Spec median3Label rt S TripleAt 24 :=
  Median3K.median3_spec C tripleAt_local tripleAt_mapped hp (hp.label (j := 0) rfl) hS

end

#guard_axioms median3_spec

end ProverAsm.Bus.X64.Sort.Median3K.P
