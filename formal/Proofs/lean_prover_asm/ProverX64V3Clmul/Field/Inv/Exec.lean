module

public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public meta import Bridge.ProverX64V3Clmul.Code.Field.F64Inv

/-!
# `F64::inv`'s cuts and walks (x86-64)

`F64::inv` is straight-line code with four calls of `frobenius`. Each inlined square or product
would copy its inputs' symbolic values several times over, so a cut follows each one: its result
is a ghost (`20` to `39`), as are the values the code keeps on its stack. Region 0 is the frame
(the call's return slot at offset 0, 72 bytes of locals from offset 8, the pushed RBX and R14 at
80 and 88, the return address at 96), region 1 `FROBENIUS`, region 2 the lookup `.LCPI747_0`,
both read-only label regions; the bounds say the locals and the lookup are 16-aligned
(`invBounds`), for `vmovdqa`.

The cuts (directive, live value): `entryC` (0, RDI), `c1` to `c7` (the chain up to `t6`), the
call of `frobenius` on `t6`; `p1` to `p3` after the first three calls (each a product, then a
call), `p4` after the fourth, `c8` to `c12` (up to `t63`); `w12` squares `t63` and returns.
Each `σ…` is the edge's new ghosts, each `w…` the walk from a cut.
-/

namespace ProverX64V3Clmul.Field.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Field.F64Inv

set_option Elab.async false

@[expose] public section

def spillWords : List Write := [⟨2, 0, 8, .lit spillLo⟩, ⟨2, 8, 8, .lit spillHi⟩]

def invBounds : List (Sym × Nat) :=
  [alignFact 2 16, alignFactAt 0 8 16, alignFactAt 0 24 16, alignFactAt 0 40 16, alignFactAt 0 56 16]

/-- The entry: the 96-byte frame below the return address, `FROBENIUS`, the lookup. -/
def entryC : Cut2 := Cut2.entry 96 [] [(frobLabel, 6144), (spillLabel, 16)] spillWords 0 [1, 2]

/-- The regions of every cut. -/
def invRs : List (Nat × Nat) := [(17, 104), (18, 6144), (19, 16)]

/-- The frame's range a walk writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, 96)]

end

@[expose] public section

/-- The cuts' registers besides the live ones: RSP below the locals, R14 the mask, RBX `rbx`, the
other callee-saved registers as at the entry. -/
def baseRegs (rbx : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, evenLit), (.rbx, rbx)] ++
    [Reg64.rbp, .r12, .r13, .r15].map fun r => (r, .var r.idx)

/-- The words every cut knows: the return address, the pushed RBX and R14, the lookup. -/
def baseWords : List Write :=
  [⟨0, 96, 8, .var 16⟩, ⟨0, 80, 8, .var Reg64.rbx.idx⟩, ⟨0, 88, 8, .var Reg64.r14.idx⟩] ++ spillWords

/-- A cut at directive `i`: the frame, `FROBENIUS` and the lookup; live registers `live`, vector
registers `vr`, further words `ws`; its walks' call returns to `ret`. -/
def mkCut (i : Nat) (rbx : Sym) (live : List (Reg64 × Sym)) (vr : List (RegMm × List Sym))
    (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := invRs
  regs := live ++ baseRegs rbx
  vregs := vr
  words := ws ++ baseWords
  bounds := invBounds
  ret := ret
  ro := [1, 2]
  dirty := [(0, 0, 96)]
  labels := [(frobLabel, 1), (spillLabel, 2)]

/-- RBX after `leaq FROBENIUS+2048(%rip), %rbx`. -/
def rbx2 : Sym := .bin .add .W64 (.label frobLabel) (.lit 2048)

def rbx0 : Sym := .var Reg64.rbx.idx
def x0 : Sym := .var Reg64.rdi.idx
def lit27 : List Sym := [.lit 27]

/-- The words of the constant `27` (XMM5) at `16(%rsp)`, of `t3` at `48(%rsp)`. -/
def w27 : List Write := [⟨0, 24, 8, .lit 27⟩, ⟨0, 32, 8, .lit 0⟩]
def wT3 : Write := ⟨0, 56, 8, .var 23⟩

def c1 : Cut2 := mkCut 23 rbx0 [(.rdx, .var 20)] [(.mm0, [x0])] []
def c2 : Cut2 := mkCut 34 rbx0 [(.rax, .var 21)] [(.mm0, [x0]), (.mm4, spillLanes), (.mm5, lit27)] []
def c3 : Cut2 := mkCut 51 rbx0 [(.rdx, .var 22)] [(.mm0, [x0]), (.mm4, spillLanes), (.mm5, lit27)] []
def c4 : Cut2 := mkCut 61 rbx0 [(.rax, .var 23)]
  [(.mm1, [.var 23, .var 24]), (.mm4, spillLanes), (.mm5, lit27)] (wT3 :: w27)
def c5 : Cut2 := mkCut 78 rbx0 [(.rdx, .var 25)]
  [(.mm1, [.var 23, .var 24]), (.mm4, spillLanes), (.mm5, lit27)] (wT3 :: w27)
def c6 : Cut2 := mkCut 95 rbx0 [(.rdx, .var 26)]
  [(.mm1, [.var 23, .var 24]), (.mm4, spillLanes), (.mm5, lit27)] (wT3 :: w27)
def c7 : Cut2 := mkCut 112 rbx0 [(.rdx, .var 27)]
  [(.mm1, [.var 23, .var 24]), (.mm4, spillLanes), (.mm5, lit27)] (wT3 :: w27) 123
def p1 : Cut2 := mkCut 123 rbx0 [(.rax, .var 28)] [] (⟨0, 8, 8, .var 29⟩ :: wT3 :: w27) 136
def p2 : Cut2 := mkCut 136 rbx2 [(.rax, .var 30)] [] (⟨0, 8, 8, .var 31⟩ :: wT3 :: w27) 148
def p3 : Cut2 := mkCut 148 rbx2 [(.rax, .var 32)] []
  (⟨0, 8, 8, .var 31⟩ :: ⟨0, 40, 8, .var 33⟩ :: wT3 :: w27) 159
def p4 : Cut2 := mkCut 159 rbx2 [(.rax, .var 34)] [] (⟨0, 8, 8, .var 31⟩ :: wT3 :: w27)
def c8 : Cut2 := mkCut 169 rbx2 [(.rax, .var 35)] [(.mm3, [.lit 27, .lit 0]), (.mm4, spillLanes)] [wT3]
def c9 : Cut2 := mkCut 186 rbx2 [(.rdx, .var 36)] [(.mm3, [.lit 27, .lit 0]), (.mm4, spillLanes)] [wT3]
def c10 : Cut2 := mkCut 203 rbx2 [(.rdx, .var 37)] [(.mm3, [.lit 27, .lit 0]), (.mm4, spillLanes)] [wT3]
def c11 : Cut2 := mkCut 220 rbx2 [(.rdx, .var 38)] [(.mm3, [.lit 27, .lit 0]), (.mm4, spillLanes)] [wT3]
def c12 : Cut2 := mkCut 228 rbx2 [(.rax, .var 39)] [] []

end

sym_walk wEntry := run code (jumpTable code) [23] entryC.i entryC.S
sym_walk w1 := run code (jumpTable code) [34] c1.i c1.S
sym_walk w2 := run code (jumpTable code) [51] c2.i c2.S
sym_walk w3 := run code (jumpTable code) [61] c3.i c3.S
sym_walk w4 := run code (jumpTable code) [78] c4.i c4.S
sym_walk w5 := run code (jumpTable code) [95] c5.i c5.S
sym_walk w6 := run code (jumpTable code) [112] c6.i c6.S
sym_walk w7 := run code (jumpTable code) [] c7.i c7.S
sym_walk wp1 := run code (jumpTable code) [] p1.i p1.S
sym_walk wp2 := run code (jumpTable code) [] p2.i p2.S
sym_walk wp3 := run code (jumpTable code) [] p3.i p3.S
sym_walk wp4 := run code (jumpTable code) [169] p4.i p4.S
sym_walk w8 := run code (jumpTable code) [186] c8.i c8.S
sym_walk w9 := run code (jumpTable code) [203] c9.i c9.S
sym_walk w10 := run code (jumpTable code) [220] c10.i c10.S
sym_walk w11 := run code (jumpTable code) [228] c11.i c11.S
sym_walk w12 := run code (jumpTable code) [] c12.i c12.S

@[expose] public section

def σ0 : List (Nat × Sym) := [(20, sqT x0)]
def σ1 : List (Nat × Sym) := [(21, mulT (.var 20) x0)]
def σ2 : List (Nat × Sym) := [(22, sqT (.var 21))]
def σ3 : List (Nat × Sym) := [(23, mulT (.var 22) x0), (24, vlaneAt ((w3.S0.vreg .mm1).getD []) 1)]
def σ4 : List (Nat × Sym) := [(25, sqT (.var 23))]
def σ5 : List (Nat × Sym) := [(26, sqT (.var 25))]
def σ6 : List (Nat × Sym) := [(27, sqT (.var 26))]
def σ7 : List (Nat × Sym) := [(29, mulT (.var 27) (.var 23))]
def σp1 : List (Nat × Sym) := [(31, mulT (.var 28) (.var 29))]
def σp2 : List (Nat × Sym) := [(33, mulT (.var 30) (.var 31))]
def σp4 : List (Nat × Sym) := [(35, mulT (.var 34) (.var 31))]
def σ8 : List (Nat × Sym) := [(36, sqT (.var 35))]
def σ9 : List (Nat × Sym) := [(37, sqT (.var 36))]
def σ10 : List (Nat × Sym) := [(38, sqT (.var 37))]
def σ11 : List (Nat × Sym) := [(39, mulT (.var 38) (.var 23))]

end


@[expose] public section

/-- `RSI` at a call of `frobenius` on table `j` of `FROBENIUS`. -/
def frobAt : Nat → Sym
  | 0 => .label frobLabel
  | j => .bin .add .W64 (.label frobLabel) (.lit (2048 * j))

end

/-! ## The walks' leaves at the next cut

Each walk's leaf state is a definition of this module (`sym_walk`), so the checks on it are here. -/

public section

theorem ok_wEntry : edgeOk2 σ0 entryC c1 3 wEntry.S0 lim0 = true ∧
    (entryC.dirty ++ lim0).all (covered σ0 [] entryC c1) = true := by heavy_decide

theorem ok_w1 : edgeOk2 σ1 c1 c2 3 w1.S0 lim0 = true ∧
    (c1.dirty ++ lim0).all (covered σ1 [] c1 c2) = true := by heavy_decide

theorem ok_w2 : edgeOk2 σ2 c2 c3 3 w2.S0 lim0 = true ∧
    (c2.dirty ++ lim0).all (covered σ2 [] c2 c3) = true := by heavy_decide

theorem ok_w3 : edgeOk2 σ3 c3 c4 3 w3.S0 lim0 = true ∧
    (c3.dirty ++ lim0).all (covered σ3 [] c3 c4) = true := by heavy_decide

theorem ok_w4 : edgeOk2 σ4 c4 c5 3 w4.S0 lim0 = true ∧
    (c4.dirty ++ lim0).all (covered σ4 [] c4 c5) = true := by heavy_decide

theorem ok_w5 : edgeOk2 σ5 c5 c6 3 w5.S0 lim0 = true ∧
    (c5.dirty ++ lim0).all (covered σ5 [] c5 c6) = true := by heavy_decide

theorem ok_w6 : edgeOk2 σ6 c6 c7 3 w6.S0 lim0 = true ∧
    (c6.dirty ++ lim0).all (covered σ6 [] c6 c7) = true := by heavy_decide

theorem ok_wp4 : edgeOk2 σp4 p4 c8 3 wp4.S0 lim0 = true ∧
    (p4.dirty ++ lim0).all (covered σp4 [] p4 c8) = true := by heavy_decide

theorem ok_w8 : edgeOk2 σ8 c8 c9 3 w8.S0 lim0 = true ∧
    (c8.dirty ++ lim0).all (covered σ8 [] c8 c9) = true := by heavy_decide

theorem ok_w9 : edgeOk2 σ9 c9 c10 3 w9.S0 lim0 = true ∧
    (c9.dirty ++ lim0).all (covered σ9 [] c9 c10) = true := by heavy_decide

theorem ok_w10 : edgeOk2 σ10 c10 c11 3 w10.S0 lim0 = true ∧
    (c10.dirty ++ lim0).all (covered σ10 [] c10 c11) = true := by heavy_decide

theorem ok_w11 : edgeOk2 σ11 c11 c12 3 w11.S0 lim0 = true ∧
    (c11.dirty ++ lim0).all (covered σ11 [] c11 c12) = true := by heavy_decide

theorem ok_w7 : callOk2 σ7 [(.rax, 28)] [] c7 p1 3 w7.S0 lim0 [] [] = true ∧
    writesWithin w7.S0 lim0 = true ∧
    (c7.dirty ++ lim0 ++ []).all (covered σ7 (exOf [(.rax, 28)] []) c7 p1) = true ∧
    w7.S0.reg .rsp = some (.ptr 0 0) ∧ w7.S0.reg .rsi = some (frobAt 0) ∧
    w7.S0.reg .rdi = some (mulT (.var 27) (.var 23)) := by heavy_decide

theorem ok_wp1 : callOk2 σp1 [(.rax, 30)] [] p1 p2 3 wp1.S0 lim0 [] [] = true ∧
    writesWithin wp1.S0 lim0 = true ∧
    (p1.dirty ++ lim0 ++ []).all (covered σp1 (exOf [(.rax, 30)] []) p1 p2) = true ∧
    wp1.S0.reg .rsp = some (.ptr 0 0) ∧ wp1.S0.reg .rsi = some (frobAt 1) ∧
    wp1.S0.reg .rdi = some (mulT (.var 28) (.var 29)) := by heavy_decide

theorem ok_wp2 : callOk2 σp2 [(.rax, 32)] [] p2 p3 3 wp2.S0 lim0 [] [] = true ∧
    writesWithin wp2.S0 lim0 = true ∧
    (p2.dirty ++ lim0 ++ []).all (covered σp2 (exOf [(.rax, 32)] []) p2 p3) = true ∧
    wp2.S0.reg .rsp = some (.ptr 0 0) ∧ wp2.S0.reg .rsi = some (frobAt 2) ∧
    wp2.S0.reg .rdi = some (mulT (.var 30) (.var 31)) := by heavy_decide

theorem ok_wp3 : callOk2 ([] : List (Nat × Sym)) [(.rax, 34)] [] p3 p4 3 wp3.S0 lim0 [] [] = true ∧
    writesWithin wp3.S0 lim0 = true ∧
    (p3.dirty ++ lim0 ++ []).all (covered ([] : List (Nat × Sym)) (exOf [(.rax, 34)] []) p3 p4) = true ∧
    wp3.S0.reg .rsp = some (.ptr 0 0) ∧ wp3.S0.reg .rsi = some (frobAt 1) ∧
    wp3.S0.reg .rdi = some (mulT (.var 32) (.var 33)) := by heavy_decide

theorem ok_w12 : exitOk 96 c12.toCut w12.S0 (.var 16) lim0 = true ∧
    w12.S0.reg .rax = some (sqT (.var 39)) := by heavy_decide

end

end ProverX64V3Clmul.Field.Inv
