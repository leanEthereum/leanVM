module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public import ProverAsm.Bus.X64.LayoutOf.Bytecode
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOfClosure2
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOfClosure2
import ProverAsm.Heavy

/-!
# `bytecode_block`: its cuts and their checks

The regions: the frame of 64 bytes, the `Block` at RDI, the count at RDX (read only), `malloc`'s GOT slot.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.Bc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutOfClosure2

set_option Elab.async false

@[expose] public section

/-- The entry. -/
def e0 : Cut2 := startC 64 [(.rdi, 40), (.rdx, 32)] ["malloc"] 10 [2]

/-- A cut after the pushes: the open ranges `rs`, the registers `regs`, the words `ws`. -/
def mk (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := e0.rs ++ rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13)] ++ regs
  words := e0.words ++ [⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 1⟩] ++ ws
  labels := e0.labels
  ro := e0.ro
  born := (List.range rs.length).map (4 + ·)
  dirty := [(0, 0, 64), (1, 0, 40)] ++ rs.mapIdx fun j r ↦ (4 + j, 0, r.2)
  ret := ret

/-- After `malloc`. -/
def c10 : Cut2 := mk 10 75 [] [(.r15, .ptr 2 0), (.rax, .var 19)] []

/-- Its block open. -/
def c12 : Cut2 := mk 12 0 [(19, 96)] [(.r15, .ptr 2 0), (.rax, .ptr 4 0)] []

/-- At the call of `do_reserve_and_handle`, the block closed. -/
def c26 : Cut2 := mk 26 27 [] [(.rdi, .ptr 0 16), (.rsi, .lit 3), (.rdx, .lit 13), (.rcx, .lit 8), (.r8, .lit 32)]
  [⟨0, 16, 8, .lit 3⟩, ⟨0, 24, 8, .var 19⟩, ⟨0, 32, 8, .lit 3⟩]

/-- After it: the new capacity (ghost 20) and block (ghost 21). -/
def c27 : Cut2 := mk 27 0 [] [] [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .var 21⟩, ⟨0, 32, 8, .lit 3⟩]

/-- The first 512 bytes of its block open. -/
def d27 : Cut2 := mk 27 0 [(21, 512)] [] [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .ptr 4 0⟩, ⟨0, 32, 8, .lit 3⟩]

sym_walk wE := run code (jumpTable code) [12, 26] e0.i e0.S
sym_walk w10 := run code (jumpTable code) [12, 26] c10.i c10.S
sym_walk w12 := run code (jumpTable code) [26] c12.i c12.S
sym_walk w26 := run code (jumpTable code) [12] c26.i c26.S
sym_walk w27 := run code (jumpTable code) [12, 26] d27.i d27.S

/-- The first three coordinates in region 4, the count's bytes last. -/
def ws3 : List Write := [⟨4, 0, 8, .lit 0⟩, ⟨4, 8, 8, .lit 4⟩, ⟨4, 32, 8, .lit 4⟩, ⟨4, 64, 8, .load 2 0 8⟩,
  ⟨4, 72, 8, .load 2 8 8⟩, ⟨4, 80, 8, .load 2 16 8⟩, ⟨4, 88, 8, .load 2 24 8⟩]

/-- The bytecode's columns 3 to 15. -/
def wsP : List Write := (List.range 13).flatMap fun s ↦
    [⟨4, 96 + 32 * s, 8, .lit 5⟩, ⟨4, 104 + 32 * s, 8, .lit (3 + s)⟩]

/-- The `Block`. -/
def wsB : List Write := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .ptr 4 0⟩, ⟨1, 16, 8, .lit 16⟩, ⟨1, 24, 8, .var 4⟩,
  ⟨1, 32, 8, .bin .shl .W64 (.lit 1) (.var 4)⟩]

/-- What the last part writes. -/
def lR : List (Nat × Nat × Nat) := [(0, 0, 64), (1, 0, 40), (4, 96, 512)]

theorem okE : callOk2 [] [(.rax, 19)] [] e0 c10 c10.rs.length wE.S0 [(0, 0, 64)] [] [] = true := by decide +kernel
theorem ckE : callCk 64 4 [1] e0 c10 [] [(.rax, 19)] [] wE.S0 [(0, 0, 64)] [] = true := by decide +kernel
theorem rE : wE.S0.reg .rdi = some (.lit 96) := by decide +kernel
theorem ok10 : edgeOk2 [] c10 c12 4 w10.S1 [] = true := by decide +kernel
theorem ck10 : edgeCk 64 4 [1] c10 c12 [] 4 [] = true := by decide +kernel
theorem ok12 : edgeOk2 [(19, .ptr 4 0)] c12 c26 4 w12.S0 [(0, 0, 64), (4, 0, 96)] = true := by decide +kernel
theorem ck12 : edgeCk 64 4 [1] c12 c26 [(19, .ptr 4 0)] 4 [(0, 0, 64), (4, 0, 96)] = true := by decide +kernel
theorem wd12 : ws3.all (fun w ↦ decide (w.r = 4 ∧ w.off + 8 ≤ 96) && (List.range 8).all fun t ↦
    findWrite w.r (w.off + t) w12.S0.mem == some (w.v, t)) = true := by decide +kernel
theorem ok26 : callOk2 [] [] [(0, 16, 20), (0, 16 + 8, 21)] c26 c27 c27.rs.length w26.S0 [(0, 0, 64)]
    [(0, 16, 16 + 16)] [] = true := by decide +kernel
theorem ck26 : callCk 64 4 [1] c26 c27 [] [] [(0, 16, 20), (0, 16 + 8, 21)] w26.S0 [(0, 0, 64)] [(0, 16, 16 + 16)] =
    true := by decide +kernel
theorem rg26 : w26.S0.reg .rdi = some (.ptr 0 16) ∧ w26.S0.reg .rsi = some (.lit 3) ∧
    w26.S0.reg .rdx = some (.lit 13) ∧ w26.S0.reg .rcx = some (.lit 8) ∧ w26.S0.reg .r8 = some (.lit 32) := by
  decide +kernel
theorem wd26 : ([⟨0, 16, 8, .lit 3⟩, ⟨0, 24, 8, .var 19⟩] : List Write).all
    (wordOk [] [] c26.toCut c26.toCut w26.S0) = true := by decide +kernel
theorem ok27 : edgeOk2 [] c27 d27 4 c27.S [] = true := by decide +kernel
theorem ck27 : edgeCk 64 4 [1] c27 d27 [] 4 [] = true := by decide +kernel
theorem ckR : retCk 64 4 [1] d27 w27.S0 lR = true := by decide +kernel
theorem wd27 : (wsP ++ wsB).all (wordOk [] [] d27.toCut d27.toCut w27.S0) = true := by decide +kernel

theorem lm26 : ([(0, 0, 64)] : List (Nat × Nat × Nat)).all (limOk 64 4 [1] c26) = true := by decide +kernel
theorem rs27 : rsOk 64 4 d27 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Fn.Bc
