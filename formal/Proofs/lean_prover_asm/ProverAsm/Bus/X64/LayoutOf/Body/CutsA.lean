module

public import ProverAsm.Bus.X64.LayoutOf.Body.Entry
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
public meta import ProverAsm.Bus.X64.LayoutOf.Body.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the cuts from the entry to the framework's blocks
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Contract.Prove.EntryImage (layoutOfConsts)

set_option Elab.async false

@[expose] public section

/-- The constants of this part. -/
def csA : List (Label × List UInt8) := layoutOfConsts.take 6

/-- The aligned ones. -/
def alsA : List (Nat × Nat) := [(2, 32), (5, 16)]

/-- The entry. -/
def cE : Cut2 := entryC csA alsA 14

/-- A cut after the entry: the open blocks `rs`, the registers `regs`, the words `ws` of the frame's slots and of the
open blocks. -/
def mkA (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (ws : List Write) : Cut2 where
  i := i
  rs := cE.rs ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := cE.words ++ [⟨0, 864, 8, .var 1⟩, ⟨0, 872, 8, .var 12⟩, ⟨0, 880, 8, .var 13⟩, ⟨0, 888, 8, .var 14⟩,
    ⟨0, 896, 8, .var 15⟩, ⟨0, 904, 8, .var 7⟩, ⟨0, 536, 8, .var 3⟩, ⟨0, 16, 8, .var 4⟩, ⟨0, 768, 8, .ptr 1 0⟩] ++ ws
  labels := cE.labels
  ro := cE.ro
  bounds := cE.bounds
  born := (List.range rs.length).map (13 + ·)
  dirty := [(0, 0, 912), (1, 0, 208)] ++ rs.mapIdx fun j r ↦ (13 + j, 0, r.2)
  ret := ret

/-- After the first `malloc`. -/
def a14 : Cut2 := mkA 14 2012 [] [(.rbx, .ptr 2 0), (.rax, .var 40)] [] []

/-- The heights' buffer. -/
def a16 : Cut2 := mkA 16 0 [(40, 48)] [(.rbx, .ptr 2 0), (.rax, .ptr 13 0)] [] []

/-- The sign bit in four lanes at `672(%rsp)`, which the filter of the columns reads. -/
def sgW : List Write := [⟨0, 680, 8, .lit (2 ^ 63)⟩, ⟨0, 688, 8, .lit (2 ^ 63)⟩, ⟨0, 696, 8, .lit (2 ^ 63)⟩,
  ⟨0, 704, 8, .lit (2 ^ 63)⟩]

/-- The first four row counts, less one. -/
def a26 : Cut2 := mkA 26 0 [(40, 48)] [(.rbx, .ptr 2 0), (.rax, .ptr 13 0)]
  [(.mm0, [.var 50, .var 51, .var 52, .var 53]),
    (.mm1, [.lit 0x0101010102020304, .lit 0, .lit 0x0101010102020304, .lit 0])] sgW

/-- Past the vector part, the vector registers forgotten. -/
def b48 : Cut2 := mkA 48 88 [(40, 48)] [(.rbx, .ptr 2 0), (.rax, .ptr 13 0)] [] sgW

/-- Their leading zeros, in two parts, and the registers' upper lanes. -/
def a48 : Cut2 := mkA 48 88 [(40, 48)] [(.rbx, .ptr 2 0), (.rax, .ptr 13 0)]
  [(.mm0, [.var 54, .var 55, .var 56, .var 57, .var 62, .var 63, .var 64, .var 65]),
    (.mm1, [.var 58, .var 59, .var 60, .var 61, .var 66, .var 67, .var 68, .var 69])] sgW

/-- The frame's words from the second `malloc` on: the row counts' address, the heights' buffer (ghost 42), `taus`
(ghosts 70 to 75), the sign bits. -/
def wsT : List Write := [⟨0, 328, 8, .ptr 2 0⟩, ⟨0, 584, 8, .var 42⟩, ⟨0, 776, 8, .var 70⟩, ⟨0, 784, 8, .var 71⟩,
  ⟨0, 792, 8, .var 72⟩, ⟨0, 800, 8, .var 73⟩, ⟨0, 808, 8, .var 74⟩, ⟨0, 816, 8, .var 75⟩] ++ sgW

/-- `push` and `pull` empty. -/
def wsV : List Write := [⟨0, 136, 8, .lit 0⟩, ⟨0, 144, 8, .lit 8⟩, ⟨0, 152, 8, .lit 0⟩, ⟨0, 160, 8, .lit 0⟩,
  ⟨0, 168, 8, .lit 8⟩, ⟨0, 176, 8, .lit 0⟩]

/-- After the second `malloc`; the heights' buffer is still open. -/
def a88 : Cut2 := mkA 88 1902 [(40, 48)] [(.rax, .var 41)] [] (wsT ++ wsV)

/-- The first block's coordinates. -/
def a90 : Cut2 := mkA 90 103 [(41, 96)] [(.rax, .ptr 13 0)] [] (wsT ++ wsV)

sym_walk wE := run code (jumpTable code) [16, 26, 48, 90] cE.i cE.S
sym_walk w14 := run code (jumpTable code) [16, 26, 48, 90] a14.i a14.S
sym_walk w16 := run code (jumpTable code) [16, 26, 48, 90] a16.i a16.S
sym_walk w48 := run code (jumpTable code) [16, 26, 48, 90] a48.i a48.S
sym_walk w88 := run code (jumpTable code) [16, 26, 48, 90] a88.i a88.S
sym_walk w90 := run code (jumpTable code) [16, 26, 48] a90.i a90.S
/-! ## The checks -/

/-- The lane of `vpaddq` and `vpcmpgtq` on the row count at `o`. -/
def subE (o : Nat) : Sym := .bin .and .W64 (.ite (.cmp .ult .W64 (.lit 1) (.bin .add .W64
  (.bin .xor .W64 (.load 2 o 8) (.lit 9223372036854775808)) (.lit 9223372036854775808))) (.lit 18446744073709551615)
  (.lit 0)) (.bin .add .W64 (.load 2 o 8) (.lit 18446744073709551615))

/-- `64 - lzcnt(rows - 1)` of the row count at `o`. -/
def lenE (o : Nat) : Sym := .bin .sub .W64 (.lit 64)
    (.un .clz .W64 (.ite (.cmp .ult .W64 (.load 2 o 8) (.lit 1)) (.lit 0)
  (.bin .sub .W64 (.load 2 o 8) (.lit 1))))

/-- `64` less the leading zeros of lane `j`. -/
def tauE (j : Nat) : Sym := .bin .sub .W64 (.lit 64) (.bin .add .W64 (.var (58 + j)) (.var (54 + j)))

def σ16 : List (Nat × Sym) := [(50, subE 0), (51, subE 8), (52, subE 16), (53, subE 24)]

def σvec : List (Nat × Sym) := (List.range 4).map (fun j ↦ (54 + j, .vreg .mm0 j)) ++
  (List.range 4).map (fun j ↦ (62 + j, .vreg .mm0 (4 + j))) ++ (List.range 4).map (fun j ↦ (58 + j, .vreg .mm1 j)) ++
  (List.range 4).map (fun j ↦ (66 + j, .vreg .mm1 (4 + j)))

def σ48 : List (Nat × Sym) := [(42, .ptr 13 0), (70, tauE 0), (71, tauE 1), (72, tauE 2), (73, tauE 3), (74, lenE 32),
  (75, .ite (.not (.cmp .ult .W64 (lenE 40) (.lit 10))) (lenE 40) (.lit 9))]

theorem csA_ok : constsOk csA alsA = true := by decide +kernel
theorem okE : callOk2 [] [(.rax, 40)] [] cE a14 a14.rs.length wE.S0 [(0, 0, 912)] [] [] = true := by decide +kernel
theorem ckE : callCk 13 cE a14 [] [(.rax, 40)] [] wE.S0 [(0, 0, 912)] [] = true := by decide +kernel
theorem ok14 : edgeOk2 [] a14 a16 13 w14.S1 [] = true := by decide +kernel
theorem ck14 : edgeCk 13 a14 a16 [] 13 [] = true := by decide +kernel
theorem ok16 : edgeOk2 σ16 a16 a26 14 w16.S0 [(0, 0, 912)] = true := by decide +kernel
theorem ck16 : edgeCk 13 a16 a26 σ16 14 [(0, 0, 912)] = true := by decide +kernel
theorem ok26 : edgeOk2 [] a26 b48 14 { a26.S with vregs := [] } [] = true := by decide +kernel
theorem ck26 : edgeCk 13 a26 b48 [] 14 [] = true := by decide +kernel
theorem okV : edgeOk2 σvec b48 a48 14
    { b48.S with vregs := [(.mm1, mkLanes 8 (.vreg .mm1)), (.mm0, mkLanes 8 (.vreg .mm0))] } [] = true := by
  decide +kernel
theorem ckV : edgeCk 13 b48 a48 σvec 14 [] = true := by decide +kernel
theorem ok48 : callOk2 σ48 [(.rax, 41)] [] a48 a88 a88.rs.length w48.S0 [(0, 0, 912), (13, 0, 48)] [] [] = true := by
  decide +kernel
theorem ck48 : callCk 13 a48 a88 σ48 [(.rax, 41)] [] w48.S0 [(0, 0, 912), (13, 0, 48)] [] = true := by decide +kernel
theorem ok88 : edgeOk2 [] a88 a90 13 w88.S1 [] = true := by decide +kernel
theorem ck88 : edgeCk 13 a88 a90 [] 13 [] = true := by decide +kernel

theorem rE : wE.S0.reg .rdi = some (.lit 48) := by decide +kernel
theorem r14 : w14.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem r48 : w48.S0.reg .rdi = some (.lit 96) := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Body
