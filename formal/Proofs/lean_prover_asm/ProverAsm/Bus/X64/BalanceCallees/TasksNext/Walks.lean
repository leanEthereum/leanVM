module

public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Callees.Frame
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockNext
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockNext

/-!
# `FlatMap<…build_leaves…>::next`: the cuts and the walks

The function keeps a frame of 104 bytes (six pushes, 56 bytes), the cuts' frame region 112 bytes (and the return
address) so that a panic's call pushes inside it; the result at RDI (32 bytes) is region 1, the
iterator at RSI (152 bytes) region 2. The cuts:

- `entry`: the walk from it (`wE`) returns `None` when no group is left, yields from the front iterator at `.LBB378_30`
  (directive 147, cut `C`), or reaches the load of the next group's size (directive 34, cut `B`);
- `B`: the group's size word and its shape's `κ` word are regions 3 and 4 (read only), placed by aliases at the
  addresses the code computes. Its walk (`wB`) stops at the 16-bit `div` (directive 46, which the executor does not
  follow), at `C` for a group of more than 16384 blocks, at the panics (directives 202, `κ < 4`, and 216, an empty
  group) or at the loop's head (directive 104, unreachable: a new front iterator has a step);
- after the `div` (`wD`, from directive 47, RAX and RDX the ghosts 32 and 33): at `C` or the panics;
- `C`: the front iterator's next run, written to the result (`wC`), and the return.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Shim.Callees
open ProverAsm.Bus.X64.LayoutTables (untouched wrote)
open ProverX64V3Clmul.Bus.LeafLeafBlockNext (code)

set_option Elab.async false

@[expose] public section

/-- The objects: the result at RDI, the iterator at RSI. -/
def objs : List (Reg64 × Nat) := [(.rdi, 32), (.rsi, 152)]

/-- The entry: the frame of 104 bytes. -/
def entry : Cut2 := entryC 112 objs 0

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) :=
  [(13, 142), (22, 26), (24, 147), (28, 164), (36, 216), (43, 53), (57, 202), (75, 147), (85, 104), (103, 147),
    (108, 164), (114, 216), (118, 127), (131, 202), (134, 136), (139, 87), (141, 87), (144, 164), (146, 162),
    (161, 193), (166, 169), (168, 193), (172, 185), (184, 188)]

/-- The words of the frame: the return address and the six saved registers. -/
def frameWords : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var 7⟩, ⟨0, 96, 8, .var 15⟩, ⟨0, 88, 8, .var 14⟩, ⟨0, 80, 8, .var 13⟩,
    ⟨0, 72, 8, .var 12⟩, ⟨0, 64, 8, .var 1⟩]

/-- `3 idx`, the group's offset in words. -/
def rbxS : Sym := .bin .add .W64 (.var 23) (.bin .mul .W64 (.var 23) (.lit 2))

/-- The address of the group's size: `gp + 24 idx + 16`. -/
def addrG : Sym := .bin .add .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 rbxS (.lit 8))) (.lit 16)

/-- The address of the shape's `κ`: `sp + 16 idx`. -/
def addrS : Sym := .bin .add .W64 (.var 24) (.bin .shl .W64 (.var 23) (.lit 4))

/-- **The load of the next group's size**: the group's size word (region 3, ghost 20) and the shape's `κ` word
(region 4, ghost 21); RAX `idx + 1` (ghost 27), RCX `idx` (23), R9 `gp` (22), R10 `sp` (24), R11 the count `idx`
(25), R14 the larger of `idx` and the length (29). -/
def B : Cut2 where
  i := 34
  rs := [(17, 120), (Reg64.rdi.idx, 32), (Reg64.rsi.idx, 152), (20, 8), (21, 8)]
  regs := [(.rax, .var 27), (.rbx, rbxS), (.rcx, .var 23), (.rsi, .ptr 2 0), (.rdi, .ptr 1 0), (.rsp, .ptr 0 8),
    (.r9, .var 22), (.r10, .var 24), (.r11, .var 25), (.r14, .var 29)]
  words := frameWords
  aliases := [(addrG, 3, 0), (addrS, 4, 0)]
  ro := [3, 4]
  dirty := [(0, 0, 112), (2, 0, 152)]

/-- **The front iterator's next run** (`.LBB378_30`): RDX `rows - 1` (ghost 40), RAX the steps left (41). -/
def C : Cut2 where
  i := 147
  rs := [(17, 120), (Reg64.rdi.idx, 32), (Reg64.rsi.idx, 152)]
  regs := [(.rsi, .ptr 2 0), (.rdi, .ptr 1 0), (.rsp, .ptr 0 8), (.rdx, .var 40), (.rax, .var 41)]
  words := frameWords
  dirty := [(0, 0, 112), (2, 0, 152)]

/-- `!0`, a register's `- 1`. -/
abbrev ones : Nat := 18446744073709551615

/-- `κ & 63`, the shape's `κ` (region 4). -/
def kS : Sym := .bin .and .W32 (.load 4 0 8) (.lit 63)

/-- The group's height `1 << κ`. -/
def hS : Sym := .bin .shl .W64 (.lit 1) kS

/-- `(!0 >> lzcnt(q - 1)) + 1`, the power of two of the quotient `q` (the low word of ghost 32). -/
def pS : Sym :=
  .bin .add .W64 (.bin .shr .W64 (.lit ones) (.un .clz .W64 (.bin .sub .W64 (.un (.zext .W16) .W32 (.var 32))
    (.lit 1)))) (.lit 1)

/-- `min(p, 1 << κ)`. -/
def minS : Sym := .ite (.cmp .ult .W64 pS hS) pS hS

/-- The rows: `16` for `p` below sixteen, else `min(p, 1 << κ)`. -/
def rowsS : Sym := .ite (.not (.cmp .ult .W64 pS (.lit 16))) minS (.lit 16)

/-- The rows less one. -/
def rows1S : Sym :=
  .ite (.not (.cmp .ult .W64 pS (.lit 16))) (.bin .add .W64 minS (.lit ones)) (.bin .add .W64 (.lit 16) (.lit ones))

/-- The steps: `(1 << κ) >> tzcnt(rows)` plus bit `κ` of `rows - 1`. -/
def stepsS : Sym :=
  .bin .add .W64 (.bin .shr .W64 hS (.un .ctz .W64 rowsS)) (.ite (.cmp .bit .W64 rows1S kS) (.lit 1) (.lit 0))

/-- The steps of a group of more than 16384 blocks, sixteen rows. -/
def steps16S : Sym :=
  .bin .add .W64 (.bin .shr .W64 hS (.lit 4)) (.ite (.cmp .bit .W64 (.lit 15) kS) (.lit 1) (.lit 0))

/-- RAX at the `div`: its low word `32768`. -/
def raxDiv : Sym := .bin .merge .W16 (.var 27) (.lit 32768)

/-- `3 idx` at the entry. -/
def rbxE : Sym := .bin .add .W64 (.load 2 32 8) (.bin .mul .W64 (.load 2 32 8) (.lit 2))

/-- The ghosts of `B` from the entry's walk. -/
def σB : List (Nat × Sym) :=
  [(20, .bin .add .W64 (.bin .add .W64 (.load 2 16 8) (.bin .mul .W64 rbxE (.lit 8))) (.lit 16)),
    (21, .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.load 2 32 8) (.lit 4))),
    (22, .load 2 16 8), (23, .load 2 32 8), (24, .load 2 0 8), (25, .load 2 48 8),
    (27, .bin .add .W64 (.load 2 32 8) (.lit 1)),
    (29, .ite (.and (.not (.cmp .ult .W64 (.load 2 32 8) (.load 2 40 8)))
      (.not (.cmp .eq .W64 (.load 2 32 8) (.load 2 40 8)))) (.load 2 32 8) (.load 2 40 8))]

/-- The ghosts of `C` from the entry's walk: the front iterator's `rows - 1` and steps left. -/
def σCE : List (Nat × Sym) := [(40, .load 2 88 8), (41, .load 2 80 8)]

/-- The ghosts of `C` for a new front iterator of sixteen rows. -/
def σC16 : List (Nat × Sym) := [(40, .lit 15), (41, steps16S)]

/-- The ghosts of `C` for a new front iterator after the `div`. -/
def σCD : List (Nat × Sym) := [(40, rows1S), (41, stepsS)]

/-- The ranges a return writes: the frame, the result and the iterator. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 112), (1, 0, 32), (2, 0, 152)]

/-- The ranges of `B` and `C`. -/
def limI : List (Nat × Nat × Nat) := [(0, 0, 112), (2, 0, 152)]

end

sym_walk wE := run code jt [34, 147] entry.i entry.S
sym_walk wB := run code jt [104, 147, 202, 216] B.i B.S
sym_walk wD := run code jt [104, 147, 202, 216] 47 (afterDiv 32 33 wB.S4)
sym_walk wC := run code jt [] C.i C.S
sym_walk wPE := run code jt [] 216 wB.S0
sym_walk wPK := run code jt [] 202 wB.S1
sym_walk wPD := run code jt [] 202 wD.S0

/-! ## The checks -/

public section

/-- The `div`: `divw %bp`. -/
theorem code46 : ProverX64V3Clmul.Bus.LeafLeafBlockNext.code[46]? = some (divDir .W16 .rbp) := by decide +kernel

theorem wB_div : wB.S4.reg .rax = some raxDiv ∧ wB.S4.reg .rdx = some (.lit 0) ∧
    wB.S4.reg .rbp = some (.load 3 0 8) := by decide +kernel

theorem B_free : stFree (some 32) B.S = true ∧ stFree (some 33) B.S = true := by decide +kernel

theorem panics_free : stFree none wB.S0 = true ∧ stFree none wB.S1 = true ∧ stFree none wD.S0 = true := by
  decide +kernel

/-- The entry's two leaves at `B`. -/
theorem eB : edgeOk2 σB entry B 3 wE.S10 limI = true ∧ edgeOk2 σB entry B 3 wE.S15 limI = true := by
  heavy_decide

theorem eB_cov : (entry.dirty ++ limI).all (covered σB [] entry B) = true := by decide +kernel

/-- The entry's leaf at `C`. -/
theorem eCE : edgeOk2 σCE entry C 3 wE.S11 limI = true := by heavy_decide

theorem eCE_cov : (entry.dirty ++ limI).all (covered σCE [] entry C) = true := by decide +kernel

/-- `B`'s leaf at `C`. -/
theorem eC16 : edgeOk2 σC16 B C 3 wB.S2 limI = true := by heavy_decide

theorem eC16_cov : (B.dirty ++ limI).all (covered σC16 [] B C) = true := by decide +kernel

/-- The leaf after the `div` at `C`. -/
theorem eCD : edgeOk2 σCD B C 3 wD.S1 limI = true := by heavy_decide

theorem eCD_cov : (B.dirty ++ limI).all (covered σCD [] B C) = true := by decide +kernel

/-- The entry's returns of `None`. -/
theorem exE : exitOk 112 entry.toCut wE.S9 (.var 16) limR = true ∧
    exitOk 112 entry.toCut wE.S14 (.var 16) limR = true := by heavy_decide

theorem exC : exitOk 112 C.toCut wC.S0 (.var 16) limR = true := by heavy_decide

theorem limE_ok : (entry.dirty ++ limR).all (okq 112 objs [1, 2]) = true ∧
    (entry.dirty ++ limR).all (fun q => q.1 != 0 || decide (q.2.2 ≤ 112)) = true := by decide +kernel

theorem limC_ok : (C.dirty ++ limR).all (okq 112 objs [1, 2]) = true ∧
    (C.dirty ++ limR).all (fun q => q.1 != 0 || decide (q.2.2 ≤ 112)) = true := by decide +kernel

/-- What the leaves write of the result and the iterator. -/
theorem wE_none : wrote wE.S9 1 0 (.lit 0) = true ∧ untouched wE.S9 2 0 152 = true ∧
    wrote wE.S14 1 0 (.lit 0) = true ∧ untouched wE.S14 2 0 96 = true ∧ untouched wE.S14 2 97 55 = true ∧
    findWrite 2 96 wE.S14.mem = some (.lit 2, 0) := by decide +kernel

theorem wE_B : untouched wE.S10 2 0 32 = true ∧ untouched wE.S10 2 96 1 = true ∧
    findWrite 2 96 wE.S15.mem = some (.lit 2, 0) ∧ untouched wE.S10 2 40 8 = true ∧
    untouched wE.S10 2 144 8 = true ∧ wrote wE.S10 2 32 (.bin .add .W64 (.load 2 32 8) (.lit 1)) = true ∧
    wrote wE.S10 2 48 (.bin .add .W64 (.load 2 48 8) (.lit 1)) = true ∧
    untouched wE.S15 2 0 32 = true ∧ untouched wE.S15 2 40 8 = true ∧
    untouched wE.S15 2 144 8 = true ∧ wrote wE.S15 2 32 (.bin .add .W64 (.load 2 32 8) (.lit 1)) = true ∧
    wrote wE.S15 2 48 (.bin .add .W64 (.load 2 48 8) (.lit 1)) = true := by decide +kernel

theorem wE_C : untouched wE.S11 2 0 152 = true := by decide +kernel

theorem wB_C : untouched wB.S2 2 0 56 = true ∧ untouched wB.S2 2 97 55 = true ∧
    wrote wB.S2 2 56 (.var 25) = true ∧ wrote wB.S2 2 64 (.lit 16) = true ∧ wrote wB.S2 2 72 (.lit 0) = true ∧
    wrote wB.S2 2 80 steps16S = true ∧ wrote wB.S2 2 88 (.lit 15) = true ∧
    findWrite 2 96 wB.S2.mem = some (.lit 1, 0) := by decide +kernel

theorem wD_C : untouched wD.S1 2 0 56 = true ∧ untouched wD.S1 2 97 55 = true ∧
    wrote wD.S1 2 56 (.var 25) = true ∧ wrote wD.S1 2 64 rowsS = true ∧ wrote wD.S1 2 72 (.lit 0) = true ∧
    wrote wD.S1 2 80 stepsS = true ∧ wrote wD.S1 2 88 rows1S = true ∧
    findWrite 2 96 wD.S1.mem = some (.lit 1, 0) := by decide +kernel

theorem wC_ret : wrote wC.S0 1 0 (.lit 1) = true ∧ wrote wC.S0 1 8 (.load 2 56 8) = true ∧
    wrote wC.S0 1 16 (.load 2 72 8) = true ∧
    wrote wC.S0 1 24 (.bin .add .W64 (.load 2 72 8) (.load 2 64 8)) = true ∧
    wrote wC.S0 2 72 (.bin .add .W64 (.bin .add .W64 (.load 2 72 8) (.var 40)) (.lit 1)) = true ∧
    wrote wC.S0 2 80 (.bin .sub .W64 (.var 41) (.lit 1)) = true ∧
    untouched wC.S0 2 0 72 = true ∧ untouched wC.S0 2 88 64 = true := by decide +kernel

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
