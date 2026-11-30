module

public import X86.Pilot.CovFill2Walks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovFill2Walks

/-!
# `coverage::sorted_firsts`: the merge passes' cuts

The heap of every pass cut: the source order (ghost 25), the destination (ghost 26), each `8 n` bytes, the claims
(`64 n` bytes at the entry's RSI) and `out`. The frame holds the source `Vec` at offsets 32, 40, 48 (capacity ghost
27, pointer 25, length 28), the destination's at 56, 64, 72 (29, 26, 30), `n - 1` at 88 (31) and, inside a pass,
`2 w` at 96 (35), the destination pointer at 104, `w` at 112 (ghost 32), the destination length at 120.

Cuts: 46 (a pass), 64 (a block), 84 (a slot), 90 (a slot from the left run: `src[i]` and the slot are element
regions), 101 (both runs: `src[i]`, `src[j]`), 122 (a byte of the comparison: the two claims' bytes), 136 (a slot from
the right run: `src[j]`, the slot), 143 (a block done).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill

@[expose] public section

/-- `64 n`, the claims' bytes. -/
def n64S : Sym := .bin .mul .W64 (.var Reg64.rdx.idx) (.lit 64)

/-- The heap of the passes. -/
def hpP : List (Sym × Sym) :=
  [(.var 25, n8S), (.var 26, n8S), (.var Reg64.rsi.idx, n64S), (.var Reg64.rdi.idx, .lit 24)]

/-- The two `Vec`s and `n - 1`. -/
def vw : List Write := [⟨0, 32, 8, .var 27⟩, ⟨0, 40, 8, .var 25⟩, ⟨0, 48, 8, .var 28⟩, ⟨0, 56, 8, .var 29⟩,
  ⟨0, 64, 8, .var 26⟩, ⟨0, 72, 8, .var 30⟩, ⟨0, 88, 8, .var 31⟩]

/-- Inside a pass: `2 w`, the destination pointer, `w`, the destination length. -/
def bw : List Write := [⟨0, 96, 8, .var 35⟩, ⟨0, 104, 8, .var 26⟩, ⟨0, 112, 8, .var 32⟩, ⟨0, 120, 8, .var 30⟩]

/-- The pass's head: width `w` in R8. -/
def c46 : Cut2H where
  i := 46
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .var Reg64.rdx.idx), (.r8, .var 32)]
  words := fw ++ vw
  dirty := [(0, 0, 176)]
  heap := hpP
  ret := 171

/-- A block's head: the blocks left (RSI), its start `lo` (R11). -/
def c64 : Cut2H where
  i := 64
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .var Reg64.rdx.idx), (.r8, .var 32), (.rsi, .var 33), (.r9, .var 25),
    (.r10, .var 28), (.r11, .var 34)]
  words := fw ++ vw ++ bw
  dirty := [(0, 0, 176)]
  heap := hpP
  ret := 171

/-- The slot state's registers: R11 the next block, RAX the slot, RBX the block's end, RDI `mid`, RBP `hi`, R12 `i`,
R13 `j`. -/
def sr : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rsi, .var 33), (.r9, .var 25), (.r10, .var 28), (.r11, .var 34),
  (.rax, .var 39), (.rbx, .var 40), (.rdi, .var 41), (.rbp, .var 42), (.r12, .var 43), (.r13, .var 44)]

/-- `src[i]`'s address. -/
def srcI : Sym := .bin .add .W64 (.var 25) (.bin .mul .W64 (.var 43) (.lit 8))

/-- `src[j]`'s address. -/
def srcJ : Sym := .bin .add .W64 (.var 25) (.bin .mul .W64 (.var 44) (.lit 8))

/-- A slot's head. -/
def c84 : Cut2H where
  i := 84
  rs := [(17, 184)]
  regs := sr
  words := fw ++ vw ++ bw
  dirty := [(0, 0, 176)]
  heap := hpP
  ret := 171

/-- A slot from the left run: `src[i]` (region 1) and the slot (region 2). -/
def c90 : Cut2H where
  i := 90
  rs := [(17, 184), (45, 8), (46, 8)]
  regs := sr
  words := fw ++ vw ++ bw
  aliases := [(srcI, 1, 0), (.var 39, 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpP
  hregs := [(1, 0), (2, 1)]
  ret := 171

/-- Both runs: `src[i]` (region 1), `src[j]` (region 2). -/
def c101 : Cut2H where
  i := 101
  rs := [(17, 184), (45, 8), (46, 8)]
  regs := sr
  words := fw ++ vw ++ bw
  aliases := [(srcI, 1, 0), (srcJ, 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpP
  hregs := [(1, 0), (2, 0)]
  ret := 171

/-- A byte of the comparison: R8 and RCX the two claims' current halves, R15 the byte, RDX the halves begun; the two
bytes regions 1 and 2. -/
def c122 : Cut2H where
  i := 122
  rs := [(17, 184), (47, 1), (48, 1)]
  regs := sr ++ [(.r8, .var 50), (.rcx, .var 51), (.r15, .var 52), (.rdx, .var 53)]
  words := fw ++ vw ++ bw
  aliases := [(.bin .add .W64 (.var 50) (.var 52), 1, 0), (.bin .add .W64 (.var 51) (.var 52), 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpP
  hregs := [(1, 2), (2, 2)]
  ret := 171

/-- A slot from the right run: `src[j]` (region 1), the slot (region 2). -/
def c136 : Cut2H where
  i := 136
  rs := [(17, 184), (45, 8), (46, 8)]
  regs := sr
  words := fw ++ vw ++ bw
  aliases := [(srcJ, 1, 0), (.var 39, 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpP
  hregs := [(1, 0), (2, 1)]
  ret := 171

/-- A block done. -/
def c143 : Cut2H where
  i := 143
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 33), (.r9, .var 25), (.r10, .var 28), (.r11, .var 34)]
  words := fw ++ vw ++ bw
  dirty := [(0, 0, 176)]
  heap := hpP
  ret := 171

/-- The cuts of every walk of the passes and the dedup. -/
def cutsP : List Nat := [46, 64, 84, 90, 101, 122, 136, 143, 180, 197, 210, 228, 238]

/-- The heap of the dedup. -/
def hpD : List (Sym × Sym) := [(.var 18, n8S), (.var Reg64.rsi.idx, n64S), (.var Reg64.rdi.idx, .lit 24)]

/-- Back from `free`. -/
def c171 : Cut2H where
  i := 171
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.r13, .var 19), (.rbp, .var 20)]
  words := fw
  dirty := [(0, 0, 176)]
  heap := hpD

/-- `c40` with the claims and `out` heap ranges. -/
def c40n : Cut2H := { c40 with heap := [(.var 18, n8S), (.var 22, n8S), (.var Reg64.rsi.idx, n64S),
  (.var Reg64.rdi.idx, .lit 24)] }

/-- `c143`, the source and destination swapped in the heap (the edge to the next pass). -/
def c143s : Cut2H := { c143 with heap := [(.var 26, n8S), (.var 25, n8S), (.var Reg64.rsi.idx, n64S),
  (.var Reg64.rdi.idx, .lit 24)] }

-- `CovFill`'s walk from 40 again, its leaves visible here.
sym_walk w40 := run code jumps cutsP 40 c40.toCut2.S
sym_walk w46 := run code jumps cutsP 46 c46.toCut2.S
sym_walk w64 := run code jumps cutsP 64 c64.toCut2.S
sym_walk w143 := run code jumps cutsP 143 c143.toCut2.S

theorem ok40 : edgeOk2H ([]) c40n c46 1 w40.S3 [(0, 88, 96)] = true := by decide +kernel
theorem i40 : infer ([]) [] c40n.toCut c46.toCut w40.S3 =
    [(32, X86.Sym.lit 1), (27, X86.Sym.var 3), (25, X86.Sym.var 18), (28, X86.Sym.var 3), (29, X86.Sym.var 23), (26,
        X86.Sym.var 22), (30, X86.Sym.var 24), (31,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 3) (X86.Sym.lit
        18446744073709551615))] := by decide +kernel
theorem lim40 : writesWithin w40.S3 [(0, 88, 96)] = true := by decide +kernel
theorem fit40 : fits c40n.toCut [(0, 88, 96)] = true := by decide +kernel

theorem ok46 : edgeOk2H ([]) c46 c64 1 w46.S4 [(0, 96, 128)] = true := by decide +kernel
theorem i46 : infer ([]) [] c46.toCut c64.toCut w46.S4 =
    [(32, X86.Sym.var 32), (33,
        X86.Sym.bin (X86.BinOp.shr) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 31) (X86.Sym.bin
        (X86.BinOp.mul) (Width.W64) (X86.Sym.var 32) (X86.Sym.lit 2))) (X86.Sym.un (X86.UnOp.tzcnt) (Width.W64)
        (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var 32)))), (25, X86.Sym.var 25), (28,
        X86.Sym.var 28), (34, X86.Sym.lit 0), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26, X86.Sym.var 26), (30,
        X86.Sym.var 30), (31, X86.Sym.var 31), (35,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var 32)), (26, X86.Sym.var 26), (30,
        X86.Sym.var 30)] := by decide +kernel
theorem lim46 : writesWithin w46.S4 [(0, 96, 128)] = true := by decide +kernel
theorem fit46 : fits c46.toCut [(0, 96, 128)] = true := by decide +kernel

theorem ok64 : edgeOk2H ([]) c64 c84 1 w64.S3 [] = true := by decide +kernel
theorem i64 : infer ([]) [] c64.toCut c84.toCut w64.S3 =
    [(33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var
        32)) (X86.Sym.var 34)), (39,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 26) (X86.Sym.bin (X86.BinOp.mul) (Width.W64) (X86.Sym.var
        34) (X86.Sym.lit 8))), (40,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 26) (X86.Sym.bin (X86.BinOp.mul) (Width.W64) (X86.Sym.ite
        (X86.SBool.cmp (X86.CmpOp.ult) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin
        (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var 32)) (X86.Sym.var 34)) (X86.Sym.var 3)) (X86.Sym.bin
        (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var 32))
        (X86.Sym.var 34)) (X86.Sym.var 3)) (X86.Sym.lit 8))), (41,
        X86.Sym.ite (X86.SBool.not (X86.SBool.cmp (X86.CmpOp.ult) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 34) (X86.Sym.var 32)) (X86.Sym.var 3))) (X86.Sym.var 3) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 34) (X86.Sym.var 32))), (42,
        X86.Sym.ite (X86.SBool.cmp (X86.CmpOp.ult) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin
        (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var 32)) (X86.Sym.var 34)) (X86.Sym.var 3)) (X86.Sym.bin
        (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 32) (X86.Sym.var 32))
        (X86.Sym.var 34)) (X86.Sym.var 3)), (43, X86.Sym.var 34), (44,
        X86.Sym.ite (X86.SBool.not (X86.SBool.cmp (X86.CmpOp.ult) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 34) (X86.Sym.var 32)) (X86.Sym.var 3))) (X86.Sym.var 3) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 34) (X86.Sym.var 32))), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26, X86.Sym.var 26), (30,
        X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32, X86.Sym.var 32), (30,
        X86.Sym.var 30)] := by decide +kernel
theorem lim64 : writesWithin w64.S3 [] = true := by decide +kernel
theorem fit64 : fits c64.toCut [] = true := by decide +kernel

theorem ok143a : edgeOk2H ([]) c143 c64 1 w143.S0 [] = true := by decide +kernel
theorem i143a : infer ([]) [] c143.toCut c64.toCut w143.S0 =
    [(32, X86.Sym.var 32), (33, X86.Sym.bin (X86.BinOp.sub) (Width.W64) (X86.Sym.var 33) (X86.Sym.lit 1)), (25,
        X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26,
        X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (30,
        X86.Sym.var 30)] := by decide +kernel
theorem lim143a : writesWithin w143.S0 [] = true := by decide +kernel
theorem fit143a : fits c143.toCut [] = true := by decide +kernel

theorem ok143b : edgeOk2H ([]) c143s c46 1 w143.S1 [(0, 32, 80)] = true := by decide +kernel
theorem i143b : infer ([]) [] c143s.toCut c46.toCut w143.S1 =
    [(32, X86.Sym.var 35), (27, X86.Sym.var 29), (25, X86.Sym.var 26), (28, X86.Sym.var 30), (29, X86.Sym.var 27), (26,
        X86.Sym.var 25), (30, X86.Sym.var 28), (31, X86.Sym.var 31)] := by decide +kernel
theorem lim143b : writesWithin w143.S1 [(0, 32, 80)] = true := by decide +kernel
theorem fit143b : fits c143s.toCut [(0, 32, 80)] = true := by decide +kernel

theorem okF : freeOk2H [] [] [] c143 c171 w143.S4 [(0, 0, 8), (0, 32, 80)] [] = true := by decide +kernel
theorem fcF : frameCall c143.toCut w143.S4 176 = true := by decide +kernel
theorem diF : w143.S4.reg .rdi = some (.var 25) := by decide +kernel
theorem limF : writesWithin w143.S4 [(0, 0, 8), (0, 32, 80)] = true := by decide +kernel
theorem fitF : fits c143.toCut [(0, 0, 8), (0, 32, 80)] = true := by decide +kernel
theorem iF : infer [] (exOf [] []) c143.toCut c171.toCut w143.S4 = [(18, .var 26), (19, .var 29), (20, .var 30)] := by
  decide +kernel

end

end X86.Pilot.CovPass
