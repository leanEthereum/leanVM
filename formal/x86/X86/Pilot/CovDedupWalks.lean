module

public import X86.Pilot.CovPassWalks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovPassWalks

/-!
# `coverage::sorted_firsts`: the dedup's cuts

After `free`, the heap is the sorted order (ghost 18, `8 n` bytes), the claims and `out`; R12 the order, R13 its
capacity (ghost 19), RBP its length (ghost 20). Phase one (180, 197) reads `order[r]` and `order[r - 1]` (RAX `r`)
until two claims agree; phase two (210, 228) moves each `order[c]` (RCX `c`) whose claim differs from the last one
kept (`order[a - 1]`, RAX `a`) to `order[a]`. At 197 and 228 the two claims' bytes are element regions.
-/

namespace X86.Pilot.CovDedup

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill X86.Pilot.CovPass

@[expose] public section

/-- The registers of the dedup: R12 the order, R13 its capacity, RBP `n`, RAX the index. -/
def dr : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rax, .var 54), (.rbp, .var 20), (.r12, .var 18), (.r13, .var 19)]

/-- `order[x]`'s address. -/
def ordAt (x : Sym) : Sym := .bin .add .W64 (.var 18) (.bin .mul .W64 x (.lit 8))

/-- `order[a - 1]`'s address, `a` in RAX. -/
def ordPrev : Sym := .bin .add .W64 (ordAt (.var 54)) (.lit 18446744073709551608)

/-- Phase one: `order[r]` (region 1), `order[r - 1]` (region 2). -/
def c180 : Cut2H where
  i := 180
  rs := [(17, 184), (55, 8), (56, 8)]
  regs := dr ++ [(.rdx, .var Reg64.rdx.idx)]
  words := fw
  aliases := [(ordAt (.var 54), 1, 0), (ordPrev, 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpD
  hregs := [(1, 0), (2, 0)]

/-- Phase one's comparison: RCX `order[r]`'s claim, RDX `order[r - 1]`'s, RSI the byte. -/
def c197 : Cut2H where
  i := 197
  rs := [(17, 184), (47, 1), (48, 1)]
  regs := dr ++ [(.rcx, .var 57), (.rdx, .var 58), (.rsi, .var 59)]
  words := fw
  aliases := [(.bin .add .W64 (.var 57) (.var 59), 1, 0), (.bin .add .W64 (.var 58) (.var 59), 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpD
  hregs := [(1, 1), (2, 1)]

/-- Phase two: `order[c]` (region 1), `order[a - 1]` (region 2); RCX `c`, RAX `a`. -/
def c210 : Cut2H where
  i := 210
  rs := [(17, 184), (55, 8), (56, 8)]
  regs := dr ++ [(.rcx, .var 60)]
  words := fw
  aliases := [(ordAt (.var 60), 1, 0), (ordPrev, 2, 0)]
  dirty := [(0, 0, 176)]
  heap := hpD
  hregs := [(1, 0), (2, 0)]

/-- Phase two's comparison: RDX `order[c]`, RDI its claim, RSI the last kept one's, R8 the byte; `order[a]`
region 3. -/
def c228 : Cut2H where
  i := 228
  rs := [(17, 184), (47, 1), (48, 1), (55, 8)]
  regs := dr ++ [(.rcx, .var 60), (.rdx, .var 61), (.rdi, .var 62), (.rsi, .var 63), (.r8, .var 64)]
  words := fw
  aliases := [(.bin .add .W64 (.var 62) (.var 64), 1, 0), (.bin .add .W64 (.var 63) (.var 64), 2, 0),
    (ordAt (.var 54), 3, 0)]
  dirty := [(0, 0, 176)]
  heap := hpD
  hregs := [(1, 1), (2, 1), (3, 0)]

/-- The exit's cut of `n >= 2`: `CovExit.c238` without the callee-saved registers the passes overwrote. -/
def c238 : Cut2H where
  i := 238
  rs := [(17, 184), (21, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r12, .var 18), (.r13, .var 19)]
  words := fw
  aliases := [(.var Reg64.rdi.idx, 1, 0)]
  dirty := [(0, 0, 176)]
  heap := hpD
  hregs := [(1, 2)]

/-- `out`'s region at the exit. -/
def σX : List (Nat × Sym) := [(21, .var Reg64.rdi.idx)]

sym_walk w171 := run code jumps cutsP 171 c171.toCut2.S
sym_walk w180 := run code jumps cutsP 180 c180.toCut2.S
sym_walk w197 := run code jumps cutsP 197 c197.toCut2.S
sym_walk w210 := run code jumps cutsP 210 c210.toCut2.S
sym_walk w228 := run code jumps cutsP 228 c228.toCut2.S
sym_walk w238 := run code jumps [] 238 c238.toCut2.S

theorem okX : exitOk 176 c238.toCut w238.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel
theorem limX : writesWithin w238.S0 [(1, 0, 24)] = true := by decide +kernel
theorem fitX : fits c238.toCut [(1, 0, 24)] = true := by decide +kernel
theorem ldX0 : loadSym w238.S0.mem 1 0 8 = .var 19 := by decide +kernel
theorem ldX8 : loadSym w238.S0.mem 1 8 8 = .var 18 := by decide +kernel
theorem ldX16 : loadSym w238.S0.mem 1 16 8 = .var 20 := by decide +kernel

theorem okd171 : edgeOk2H ([(55, ordAt (.lit 1)), (56,
    .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]) c171 c180 1 w171.S0 [] = true := by decide +kernel
theorem ald171 : c180.aliases.all (aliasOk (infer ([(55, ordAt (.lit 1)), (56,
    .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]) [] c171.toCut c180.toCut w171.S0) [] c171.toCut
    c180.toCut) = true := by
  decide +kernel
theorem id171 : infer ([(55, ordAt (.lit 1)), (56,
    .bin .add .W64 (ordAt (.lit 1)) (.lit 18446744073709551608))]) [] c171.toCut c180.toCut w171.S0 =
    [(55, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.lit 1) (X86.Sym.lit 8))), (56,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin
        (X86.BinOp.mul) (Width.W64) (X86.Sym.lit 1) (X86.Sym.lit 8))) (X86.Sym.lit 18446744073709551608)), (54,
        X86.Sym.lit 1), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19)] := by decide +kernel
theorem limd171 : writesWithin w171.S0 [] = true := by decide +kernel
theorem fitd171 : fits c171.toCut [] = true := by decide +kernel

theorem okd180 : edgeOk2H ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit
    0))]) c180 c197 1 w180.S2 [] = true := by decide +kernel
theorem ald180 : c197.aliases.all (aliasOk (infer ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit 0))]) []
    c180.toCut c197.toCut w180.S2) [] c180.toCut c197.toCut) = true := by
  decide +kernel
theorem id180 : infer ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit
    0))]) [] c180.toCut c197.toCut w180.S2 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4)
        (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load 1 0 8) (X86.Sym.lit 6))) (X86.Sym.lit 0)), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin
        (X86.BinOp.shl) (Width.W64) (X86.Sym.load 2 0 8) (X86.Sym.lit 6))) (X86.Sym.lit 0)), (54, X86.Sym.var 54), (20,
        X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19), (57,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load
        1 0 8) (X86.Sym.lit 6))), (58,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load
        2 0 8) (X86.Sym.lit 6))), (59, X86.Sym.lit 0)] := by decide +kernel
theorem limd180 : writesWithin w180.S2 [] = true := by decide +kernel
theorem fitd180 : fits c180.toCut [] = true := by decide +kernel

theorem okd197a : edgeOk2H (σX) c197 c238 1 w197.S0 [] = true := by decide +kernel
theorem ald197a : c238.aliases.all (aliasOk (infer (σX) [] c197.toCut c238.toCut w197.S0) [] c197.toCut
    c238.toCut) = true := by
  decide +kernel
theorem id197a : infer (σX) [] c197.toCut c238.toCut w197.S0 =
    [(21, X86.Sym.var 5), (20, X86.Sym.var 54), (18, X86.Sym.var 18), (19, X86.Sym.var 19)] := by decide +kernel
theorem limd197a : writesWithin w197.S0 [] = true := by decide +kernel
theorem fitd197a : fits c197.toCut [] = true := by decide +kernel

theorem okd197b : edgeOk2H ([(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56,
    ordPrev)]) c197 c210 1 w197.S0 [] = true := by decide +kernel
theorem ald197b : c210.aliases.all (aliasOk (infer ([(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56,
    ordPrev)]) [] c197.toCut c210.toCut w197.S0) [] c197.toCut c210.toCut) = true := by
  decide +kernel
theorem id197b : infer ([(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56,
    ordPrev)]) [] c197.toCut c210.toCut w197.S0 =
    [(55, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1)) (X86.Sym.lit 8))), (56,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin
        (X86.BinOp.mul) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 8))) (X86.Sym.lit 18446744073709551608)), (54,
        X86.Sym.var 54), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19), (60,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1))] := by decide +kernel
theorem limd197b : writesWithin w197.S0 [] = true := by decide +kernel
theorem fitd197b : fits c197.toCut [] = true := by decide +kernel

theorem okd197c : edgeOk2H ([(47, .bin .add .W64 (.var 57) (.bin .add .W64 (.var 59) (.lit 1))), (48,
    .bin .add .W64 (.var 58) (.bin .add .W64 (.var 59) (.lit 1)))]) c197 c197 1 w197.S1 [] = true := by decide +kernel
theorem ald197c : c197.aliases.all (aliasOk (infer ([(47,
    .bin .add .W64 (.var 57) (.bin .add .W64 (.var 59) (.lit 1))), (48,
    .bin .add .W64 (.var 58) (.bin .add .W64 (.var 59) (.lit 1)))]) [] c197.toCut c197.toCut w197.S1) [] c197.toCut
    c197.toCut) = true := by
  decide +kernel
theorem id197c : infer ([(47, .bin .add .W64 (.var 57) (.bin .add .W64 (.var 59) (.lit 1))), (48,
    .bin .add .W64 (.var 58) (.bin .add .W64 (.var 59) (.lit 1)))]) [] c197.toCut c197.toCut w197.S1 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 57) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 59) (X86.Sym.lit 1))), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 58) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var
        59) (X86.Sym.lit 1))), (54, X86.Sym.var 54), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19),
        (57, X86.Sym.var 57), (58, X86.Sym.var 58), (59,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 59) (X86.Sym.lit 1))] := by decide +kernel
theorem limd197c : writesWithin w197.S1 [] = true := by decide +kernel
theorem fitd197c : fits c197.toCut [] = true := by decide +kernel

theorem okd197d : edgeOk2H (σX) c197 c238 1 w197.S2 [] = true := by decide +kernel
theorem ald197d : c238.aliases.all (aliasOk (infer (σX) [] c197.toCut c238.toCut w197.S2) [] c197.toCut
    c238.toCut) = true := by
  decide +kernel
theorem id197d : infer (σX) [] c197.toCut c238.toCut w197.S2 =
    [(21, X86.Sym.var 5), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19)] := by decide +kernel
theorem limd197d : writesWithin w197.S2 [] = true := by decide +kernel
theorem fitd197d : fits c197.toCut [] = true := by decide +kernel

theorem okd197e : edgeOk2H ([(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56,
    .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit
    18446744073709551608))]) c197 c180 1 w197.S3 [] = true := by decide +kernel
theorem ald197e : c180.aliases.all (aliasOk (infer ([(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56,
    .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]) [] c197.toCut c180.toCut
    w197.S3) [] c197.toCut c180.toCut) = true := by
  decide +kernel
theorem id197e : infer ([(55, ordAt (.bin .add .W64 (.var 54) (.lit 1))), (56,
    .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit
    18446744073709551608))]) [] c197.toCut c180.toCut w197.S3 =
    [(55, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1)) (X86.Sym.lit 8))), (56,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin
        (X86.BinOp.mul) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1))
        (X86.Sym.lit 8))) (X86.Sym.lit 18446744073709551608)), (54,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1)), (20, X86.Sym.var 20), (18,
        X86.Sym.var 18), (19, X86.Sym.var 19)] := by decide +kernel
theorem limd197e : writesWithin w197.S3 [] = true := by decide +kernel
theorem fitd197e : fits c197.toCut [] = true := by decide +kernel

theorem okd210 : edgeOk2H ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit 0)), (55,
    ordAt (.var 54))]) c210 c228 1 w210.S2 [] = true := by decide +kernel
theorem ald210 : c228.aliases.all (aliasOk (infer ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit 0)), (55,
    ordAt (.var 54))]) [] c210.toCut c228.toCut w210.S2) [] c210.toCut c228.toCut) = true := by
  decide +kernel
theorem id210 : infer ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit 0)), (55,
    ordAt (.var 54))]) [] c210.toCut c228.toCut w210.S2 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4)
        (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load 1 0 8) (X86.Sym.lit 6))) (X86.Sym.lit 0)), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin
        (X86.BinOp.shl) (Width.W64) (X86.Sym.load 2 0 8) (X86.Sym.lit 6))) (X86.Sym.lit 0)), (55,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64) (X86.Sym.var
        54) (X86.Sym.lit 8))), (54, X86.Sym.var 54), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19),
        (60, X86.Sym.var 60), (61, X86.Sym.load 1 0 8), (62,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load
        1 0 8) (X86.Sym.lit 6))), (63,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load
        2 0 8) (X86.Sym.lit 6))), (64, X86.Sym.lit 0)] := by decide +kernel
theorem limd210 : writesWithin w210.S2 [] = true := by decide +kernel
theorem fitd210 : fits c210.toCut [] = true := by decide +kernel

theorem okd228a : edgeOk2H ([(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56,
    ordPrev)]) c228 c210 1 w228.S0 [] = true := by decide +kernel
theorem ald228a : c210.aliases.all (aliasOk (infer ([(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56,
    ordPrev)]) [] c228.toCut c210.toCut w228.S0) [] c228.toCut c210.toCut) = true := by
  decide +kernel
theorem id228a : infer ([(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56,
    ordPrev)]) [] c228.toCut c210.toCut w228.S0 =
    [(55, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 60) (X86.Sym.lit 1)) (X86.Sym.lit 8))), (56,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin
        (X86.BinOp.mul) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 8))) (X86.Sym.lit 18446744073709551608)), (54,
        X86.Sym.var 54), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19), (60,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 60) (X86.Sym.lit 1))] := by decide +kernel
theorem limd228a : writesWithin w228.S0 [] = true := by decide +kernel
theorem fitd228a : fits c228.toCut [] = true := by decide +kernel

theorem okd228b : edgeOk2H (σX) c228 c238 1 w228.S0 [] = true := by decide +kernel
theorem ald228b : c238.aliases.all (aliasOk (infer (σX) [] c228.toCut c238.toCut w228.S0) [] c228.toCut
    c238.toCut) = true := by
  decide +kernel
theorem id228b : infer (σX) [] c228.toCut c238.toCut w228.S0 =
    [(21, X86.Sym.var 5), (20, X86.Sym.var 54), (18, X86.Sym.var 18), (19, X86.Sym.var 19)] := by decide +kernel
theorem limd228b : writesWithin w228.S0 [] = true := by decide +kernel
theorem fitd228b : fits c228.toCut [] = true := by decide +kernel

theorem okd228c : edgeOk2H ([(47, .bin .add .W64 (.var 62) (.bin .add .W64 (.var 64) (.lit 1))), (48,
    .bin .add .W64 (.var 63) (.bin .add .W64 (.var 64) (.lit 1))), (55,
    ordAt (.var 54))]) c228 c228 1 w228.S1 [] = true := by decide +kernel
theorem ald228c : c228.aliases.all (aliasOk (infer ([(47,
    .bin .add .W64 (.var 62) (.bin .add .W64 (.var 64) (.lit 1))), (48,
    .bin .add .W64 (.var 63) (.bin .add .W64 (.var 64) (.lit 1))), (55,
    ordAt (.var 54))]) [] c228.toCut c228.toCut w228.S1) [] c228.toCut c228.toCut) = true := by
  decide +kernel
theorem id228c : infer ([(47, .bin .add .W64 (.var 62) (.bin .add .W64 (.var 64) (.lit 1))), (48,
    .bin .add .W64 (.var 63) (.bin .add .W64 (.var 64) (.lit 1))), (55,
    ordAt (.var 54))]) [] c228.toCut c228.toCut w228.S1 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 62) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 64) (X86.Sym.lit 1))), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 63) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var
        64) (X86.Sym.lit 1))), (55,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64) (X86.Sym.var
        54) (X86.Sym.lit 8))), (54, X86.Sym.var 54), (20, X86.Sym.var 20), (18, X86.Sym.var 18), (19, X86.Sym.var 19),
        (60, X86.Sym.var 60), (61, X86.Sym.var 61), (62, X86.Sym.var 62), (63, X86.Sym.var 63), (64,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 64) (X86.Sym.lit 1))] := by decide +kernel
theorem limd228c : writesWithin w228.S1 [] = true := by decide +kernel
theorem fitd228c : fits c228.toCut [] = true := by decide +kernel

theorem okd228d : edgeOk2H ([(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56,
    .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]) c228 c210 1 w228.S2 [(3,
    0, 8)] = true := by decide +kernel
theorem ald228d : c210.aliases.all (aliasOk (infer ([(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56,
    .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]) [] c228.toCut c210.toCut
    w228.S2) [] c228.toCut c210.toCut) = true := by
  decide +kernel
theorem id228d : infer ([(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56,
    .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit
    18446744073709551608))]) [] c228.toCut c210.toCut w228.S2 =
    [(55, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 60) (X86.Sym.lit 1)) (X86.Sym.lit 8))), (56,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 18) (X86.Sym.bin
        (X86.BinOp.mul) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1))
        (X86.Sym.lit 8))) (X86.Sym.lit 18446744073709551608)), (54,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1)), (20, X86.Sym.var 20), (18,
        X86.Sym.var 18), (19, X86.Sym.var 19), (60,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 60) (X86.Sym.lit 1))] := by decide +kernel
theorem limd228d : writesWithin w228.S2 [(3, 0, 8)] = true := by decide +kernel
theorem fitd228d : fits c228.toCut [(3, 0, 8)] = true := by decide +kernel

theorem okd228e : edgeOk2H (σX) c228 c238 1 w228.S2 [(3, 0, 8)] = true := by decide +kernel
theorem ald228e : c238.aliases.all (aliasOk (infer (σX) [] c228.toCut c238.toCut w228.S2) [] c228.toCut
    c238.toCut) = true := by
  decide +kernel
theorem id228e : infer (σX) [] c228.toCut c238.toCut w228.S2 =
    [(21, X86.Sym.var 5), (20, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 54) (X86.Sym.lit 1)), (18,
        X86.Sym.var 18), (19, X86.Sym.var 19)] := by decide +kernel
theorem limd228e : writesWithin w228.S2 [(3, 0, 8)] = true := by decide +kernel
theorem fitd228e : fits c228.toCut [(3, 0, 8)] = true := by decide +kernel

theorem ld228 : loadSym w228.S2.mem 3 0 8 = .var 61 := by decide +kernel

end

end X86.Pilot.CovDedup
