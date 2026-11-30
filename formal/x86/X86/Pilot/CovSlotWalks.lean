module

public import X86.Pilot.CovPassWalks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovPassWalks

/-!
# `coverage::sorted_firsts`: the slot's walks (84, 90, 101, 136), and their edges' decisions
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill

@[expose] public section

sym_walk w84 := run code jumps cutsP 84 c84.toCut2.S
sym_walk w90 := run code jumps cutsP 90 c90.toCut2.S
sym_walk w101 := run code jumps cutsP 101 c101.toCut2.S
sym_walk w136 := run code jumps cutsP 136 c136.toCut2.S

theorem ok84a : edgeOk2H ([(45, srcI), (46, .var 39)]) c84 c90 1 w84.S1 [] = true := by decide +kernel
theorem al84a : c90.aliases.all (aliasOk (infer ([(45, srcI), (46,
    .var 39)]) [] c84.toCut c90.toCut w84.S1) [] c84.toCut c90.toCut) = true := by
  decide +kernel
theorem i84a : infer ([(45, srcI), (46, .var 39)]) [] c84.toCut c90.toCut w84.S1 =
    [(45, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.var 43) (X86.Sym.lit 8))), (46, X86.Sym.var 39), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28,
        X86.Sym.var 28), (34, X86.Sym.var 34), (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42,
        X86.Sym.var 42), (43, X86.Sym.var 43), (44, X86.Sym.var 44), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26,
        X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32,
        X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim84a : writesWithin w84.S1 [] = true := by decide +kernel
theorem fit84a : fits c84.toCut [] = true := by decide +kernel

theorem ok84b : edgeOk2H ([(45, srcI), (46, srcJ)]) c84 c101 1 w84.S0 [] = true := by decide +kernel
theorem al84b : c101.aliases.all (aliasOk (infer ([(45, srcI), (46,
    srcJ)]) [] c84.toCut c101.toCut w84.S0) [] c84.toCut c101.toCut) = true := by
  decide +kernel
theorem i84b : infer ([(45, srcI), (46, srcJ)]) [] c84.toCut c101.toCut w84.S0 =
    [(45, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.var 43) (X86.Sym.lit 8))), (46,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64) (X86.Sym.var
        44) (X86.Sym.lit 8))), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34),
        (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42, X86.Sym.var 42), (43, X86.Sym.var 43),
        (44, X86.Sym.var 44), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30),
        (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32, X86.Sym.var 32), (30,
        X86.Sym.var 30)] := by decide +kernel
theorem lim84b : writesWithin w84.S0 [] = true := by decide +kernel
theorem fit84b : fits c84.toCut [] = true := by decide +kernel

theorem ok84c : edgeOk2H ([(45, srcJ), (46, .var 39)]) c84 c136 1 w84.S0 [] = true := by decide +kernel
theorem al84c : c136.aliases.all (aliasOk (infer ([(45, srcJ), (46,
    .var 39)]) [] c84.toCut c136.toCut w84.S0) [] c84.toCut c136.toCut) = true := by
  decide +kernel
theorem i84c : infer ([(45, srcJ), (46, .var 39)]) [] c84.toCut c136.toCut w84.S0 =
    [(45, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.var 44) (X86.Sym.lit 8))), (46, X86.Sym.var 39), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28,
        X86.Sym.var 28), (34, X86.Sym.var 34), (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42,
        X86.Sym.var 42), (43, X86.Sym.var 43), (44, X86.Sym.var 44), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26,
        X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32,
        X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim84c : writesWithin w84.S0 [] = true := by decide +kernel
theorem fit84c : fits c84.toCut [] = true := by decide +kernel

theorem ok90a : edgeOk2H ([]) c90 c84 1 w90.S0 [(2, 0, 8)] = true := by decide +kernel
theorem i90a : infer ([]) [] c90.toCut c84.toCut w90.S0 =
    [(33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34), (39,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.lit 8) (X86.Sym.var 39)), (40, X86.Sym.var 40), (41,
        X86.Sym.var 41), (42, X86.Sym.var 42), (43,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 43) (X86.Sym.lit 1)), (44, X86.Sym.var 44), (27,
        X86.Sym.var 27), (29, X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35,
        X86.Sym.var 35), (26, X86.Sym.var 26), (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim90a : writesWithin w90.S0 [(2, 0, 8)] = true := by decide +kernel
theorem fit90a : fits c90.toCut [(2, 0, 8)] = true := by decide +kernel

theorem ok90b : edgeOk2H ([]) c90 c143 1 w90.S0 [(2, 0, 8)] = true := by decide +kernel
theorem i90b : infer ([]) [] c90.toCut c143.toCut w90.S0 =
    [(33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34), (27, X86.Sym.var 27), (29,
        X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26,
        X86.Sym.var 26), (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim90b : writesWithin w90.S0 [(2, 0, 8)] = true := by decide +kernel
theorem fit90b : fits c90.toCut [(2, 0, 8)] = true := by decide +kernel

theorem ok101 : edgeOk2H ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit
    0))]) c101 c122 1 w101.S2 [] = true := by decide +kernel
theorem al101 : c122.aliases.all (aliasOk (infer ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit 0))]) []
    c101.toCut c122.toCut w101.S2) [] c101.toCut c122.toCut) = true := by
  decide +kernel
theorem i101 : infer ([(47,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load 2 0 8) (.lit 6))) (.lit
    0))]) [] c101.toCut c122.toCut w101.S2 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4)
        (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load 1 0 8) (X86.Sym.lit 6))) (X86.Sym.lit 0)), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin
        (X86.BinOp.shl) (Width.W64) (X86.Sym.load 2 0 8) (X86.Sym.lit 6))) (X86.Sym.lit 0)), (33, X86.Sym.var 33), (25,
        X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34), (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41,
        X86.Sym.var 41), (42, X86.Sym.var 42), (43, X86.Sym.var 43), (44, X86.Sym.var 44), (50,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load
        1 0 8) (X86.Sym.lit 6))), (51,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 4) (X86.Sym.bin (X86.BinOp.shl) (Width.W64) (X86.Sym.load
        2 0 8) (X86.Sym.lit 6))), (52, X86.Sym.lit 0), (53, X86.Sym.lit 1), (27, X86.Sym.var 27), (29, X86.Sym.var 29),
        (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26),
        (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim101 : writesWithin w101.S2 [] = true := by decide +kernel
theorem fit101 : fits c101.toCut [] = true := by decide +kernel

theorem ok136a : edgeOk2H ([]) c136 c84 1 w136.S0 [(2, 0, 8)] = true := by decide +kernel
theorem i136a : infer ([]) [] c136.toCut c84.toCut w136.S0 =
    [(33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34), (39,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.lit 8) (X86.Sym.var 39)), (40, X86.Sym.var 40), (41,
        X86.Sym.var 41), (42, X86.Sym.var 42), (43, X86.Sym.var 43), (44,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 44) (X86.Sym.lit 1)), (27, X86.Sym.var 27), (29,
        X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26,
        X86.Sym.var 26), (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim136a : writesWithin w136.S0 [(2, 0, 8)] = true := by decide +kernel
theorem fit136a : fits c136.toCut [(2, 0, 8)] = true := by decide +kernel

theorem ok136b : edgeOk2H ([]) c136 c143 1 w136.S0 [(2, 0, 8)] = true := by decide +kernel
theorem i136b : infer ([]) [] c136.toCut c143.toCut w136.S0 =
    [(33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34), (27, X86.Sym.var 27), (29,
        X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26,
        X86.Sym.var 26), (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim136b : writesWithin w136.S0 [(2, 0, 8)] = true := by decide +kernel
theorem fit136b : fits c136.toCut [(2, 0, 8)] = true := by decide +kernel

theorem ld90 : loadSym w90.S0.mem 2 0 8 = .load 1 0 8 := by decide +kernel
theorem ld136 : loadSym w136.S0.mem 2 0 8 = .load 1 0 8 := by decide +kernel

end

end X86.Pilot.CovPass
