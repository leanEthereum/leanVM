module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03
import ProverAsm.Heavy

/-!
# The cuts of `drift::sort` for the pairs

The frame has 784 bytes: six pushes, 728 bytes of locals, and 8 bytes for a return address. Region 1 is the slice of
108 pairs. The walk stops at the only division, which finds the merge tree's scale factor; `cD` is the cut after it.
From there, `ckD` follows the scan for a run over the 108 keys, the two steps of the merge loop and the return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Drift

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Verifier.SortByClosure03

set_option Elab.async false

@[expose] public section

def e0 : Cut2 := startC 784 [(.rdi, 1728)] [] 0 [1]

/-- The length known. -/
def e1 : Cut2 := { e0 with regs := (.rsi, .lit 108) :: e0.regs }

/-- After the division: ghost 40 is the quotient, 41 the remainder. -/
def cD : Cut2 where
  i := 20
  rs := e0.rs
  regs := [(.rsp, .ptr 0 8), (.rsi, .lit 108), (.rax, .var 40), (.rdx, .var 41)]
  words := [⟨0, 784, 8, .var 16⟩, ⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 736, 8, .var 1⟩, ⟨0, 744, 8, .var 12⟩, ⟨0, 752, 8, .var 13⟩,
    ⟨0, 760, 8, .var 14⟩, ⟨0, 768, 8, .var 15⟩, ⟨0, 776, 8, .var 7⟩]
  ro := [1]
  dirty := [(0, 0, 784)]

/-- A condition that says that a key is less than the one before it. -/
def desc : SBool × Bool → Bool
  | (.cmp .ult .W64 (.load 1 a 8) (.load 1 b 8), true) => decide (a = b + 16 ∧ b % 16 = 0 ∧ a < 1728)
  | (.not (.cmp .ult .W64 (.load 1 a 8) (.load 1 b 8)), false) => decide (a = b + 16 ∧ b % 16 = 0 ∧ a < 1728)
  | _ => false

/-- A leaf after the division: the return, or a place that the walk reaches only for keys out of order. -/
def chk (lf : Leaf) : Bool :=
  match lf.stop with
  | .ret t => decide (t = .var 16) && retCk 784 2 [] cD lf.S [(0, 0, 784)]
  | .at _ => lf.conds.any desc
  | _ => false

/-- Each leaf of the walk from the cut `A` passes `chk`. -/
def leavesOk (cuts : List Nat) (A : Cut2) (chk : Leaf → Bool) : Bool :=
  match run code (jumpTable code) cuts A.i A.S with
  | some lv => lv.all chk
  | none => false

sym_walk wE := run code (jumpTable code) [] e1.i e1.S

theorem rgE : wE.S0.reg .rax = some (.lit 4611686018427388011) ∧ wE.S0.reg .rsi = some (.lit 108) ∧
    wE.S0.reg .rdx = some (.lit 0) := by decide +kernel

theorem okE : edgeOk2 [] e1 cD 2 (afterDiv 40 41 wE.S0) [(0, 0, 784)] = true := by decide +kernel

theorem ckE : edgeCk 784 2 [] e1 cD [] 2 [(0, 0, 784)] = true := by decide +kernel

theorem freeE : stFree (some 40) e1.S = true ∧ stFree (some 41) e1.S = true := by decide +kernel

/-- **From the division to the return**, for 108 keys: the walk stops at the other places where a key is less than the
one before it. -/
theorem ckD : leavesOk [164, 187, 195] cD chk = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Drift
