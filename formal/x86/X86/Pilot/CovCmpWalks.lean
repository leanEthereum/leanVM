module

public import X86.Pilot.CovPassWalks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovPassWalks

/-!
# `coverage::sorted_firsts`: the comparison's walk (122), and their edges' decisions
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill

@[expose] public section

sym_walk w122 := run code jumps cutsP 122 c122.toCut2.S

theorem ok122a : edgeOk2H ([(45, srcI), (46, .var 39)]) c122 c90 1 w122.S0 [] = true := by decide +kernel
theorem al122a : c90.aliases.all (aliasOk (infer ([(45, srcI), (46,
    .var 39)]) [] c122.toCut c90.toCut w122.S0) [] c122.toCut c90.toCut) = true := by
  decide +kernel
theorem i122a : infer ([(45, srcI), (46, .var 39)]) [] c122.toCut c90.toCut w122.S0 =
    [(45, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.var 43) (X86.Sym.lit 8))), (46, X86.Sym.var 39), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28,
        X86.Sym.var 28), (34, X86.Sym.var 34), (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42,
        X86.Sym.var 42), (43, X86.Sym.var 43), (44, X86.Sym.var 44), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26,
        X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32,
        X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim122a : writesWithin w122.S0 [] = true := by decide +kernel
theorem fit122a : fits c122.toCut [] = true := by decide +kernel

theorem ok122b : edgeOk2H ([(47, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 50)) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 0))]) c122 c122 1 w122.S1 [] = true := by decide +kernel
theorem al122b : c122.aliases.all (aliasOk (infer ([(47, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 50)) (.lit 0)),
    (48, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 0))]) [] c122.toCut c122.toCut w122.S1) []
    c122.toCut c122.toCut) = true := by
  decide +kernel
theorem i122b : infer ([(47, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 50)) (.lit 0)), (48,
    .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 0))]) [] c122.toCut c122.toCut w122.S1 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.lit 32)
        (X86.Sym.var 50)) (X86.Sym.lit 0)), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.lit 32) (X86.Sym.var
        51)) (X86.Sym.lit 0)), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34),
        (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42, X86.Sym.var 42), (43, X86.Sym.var 43),
        (44, X86.Sym.var 44), (50, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.lit 32) (X86.Sym.var 50)), (51,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.lit 32) (X86.Sym.var 51)), (52, X86.Sym.lit 0), (53,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 53) (X86.Sym.lit 1)), (27, X86.Sym.var 27), (29,
        X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26,
        X86.Sym.var 26), (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim122b : writesWithin w122.S1 [] = true := by decide +kernel
theorem fit122b : fits c122.toCut [] = true := by decide +kernel

theorem ok122c : edgeOk2H ([(47, .bin .add .W64 (.var 50) (.bin .add .W64 (.var 52) (.lit 1))), (48,
    .bin .add .W64 (.var 51) (.bin .add .W64 (.var 52) (.lit 1)))]) c122 c122 1 w122.S2 [] = true := by decide +kernel
theorem al122c : c122.aliases.all (aliasOk (infer ([(47, .bin .add .W64 (.var 50) (.bin .add .W64 (.var 52) (.lit 1))),
    (48, .bin .add .W64 (.var 51) (.bin .add .W64 (.var 52) (.lit 1)))]) [] c122.toCut c122.toCut w122.S2) []
    c122.toCut c122.toCut) = true := by
  decide +kernel
theorem i122c : infer ([(47, .bin .add .W64 (.var 50) (.bin .add .W64 (.var 52) (.lit 1))), (48,
    .bin .add .W64 (.var 51) (.bin .add .W64 (.var 52) (.lit 1)))]) [] c122.toCut c122.toCut w122.S2 =
    [(47, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 50) (X86.Sym.bin (X86.BinOp.add) (Width.W64)
        (X86.Sym.var 52) (X86.Sym.lit 1))), (48,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 51) (X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var
        52) (X86.Sym.lit 1))), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28, X86.Sym.var 28), (34, X86.Sym.var 34),
        (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42, X86.Sym.var 42), (43, X86.Sym.var 43),
        (44, X86.Sym.var 44), (50, X86.Sym.var 50), (51, X86.Sym.var 51), (52,
        X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 52) (X86.Sym.lit 1)), (53, X86.Sym.var 53), (27,
        X86.Sym.var 27), (29, X86.Sym.var 29), (26, X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35,
        X86.Sym.var 35), (26, X86.Sym.var 26), (32, X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim122c : writesWithin w122.S2 [] = true := by decide +kernel
theorem fit122c : fits c122.toCut [] = true := by decide +kernel

theorem ok122d : edgeOk2H ([(45, srcI), (46, .var 39)]) c122 c90 1 w122.S3 [] = true := by decide +kernel
theorem al122d : c90.aliases.all (aliasOk (infer ([(45, srcI), (46,
    .var 39)]) [] c122.toCut c90.toCut w122.S3) [] c122.toCut c90.toCut) = true := by
  decide +kernel
theorem i122d : infer ([(45, srcI), (46, .var 39)]) [] c122.toCut c90.toCut w122.S3 =
    [(45, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.var 43) (X86.Sym.lit 8))), (46, X86.Sym.var 39), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28,
        X86.Sym.var 28), (34, X86.Sym.var 34), (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42,
        X86.Sym.var 42), (43, X86.Sym.var 43), (44, X86.Sym.var 44), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26,
        X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32,
        X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim122d : writesWithin w122.S3 [] = true := by decide +kernel
theorem fit122d : fits c122.toCut [] = true := by decide +kernel

theorem ok122e : edgeOk2H ([(45, srcJ), (46, .var 39)]) c122 c136 1 w122.S4 [] = true := by decide +kernel
theorem al122e : c136.aliases.all (aliasOk (infer ([(45, srcJ), (46,
    .var 39)]) [] c122.toCut c136.toCut w122.S4) [] c122.toCut c136.toCut) = true := by
  decide +kernel
theorem i122e : infer ([(45, srcJ), (46, .var 39)]) [] c122.toCut c136.toCut w122.S4 =
    [(45, X86.Sym.bin (X86.BinOp.add) (Width.W64) (X86.Sym.var 25) (X86.Sym.bin (X86.BinOp.mul) (Width.W64)
        (X86.Sym.var 44) (X86.Sym.lit 8))), (46, X86.Sym.var 39), (33, X86.Sym.var 33), (25, X86.Sym.var 25), (28,
        X86.Sym.var 28), (34, X86.Sym.var 34), (39, X86.Sym.var 39), (40, X86.Sym.var 40), (41, X86.Sym.var 41), (42,
        X86.Sym.var 42), (43, X86.Sym.var 43), (44, X86.Sym.var 44), (27, X86.Sym.var 27), (29, X86.Sym.var 29), (26,
        X86.Sym.var 26), (30, X86.Sym.var 30), (31, X86.Sym.var 31), (35, X86.Sym.var 35), (26, X86.Sym.var 26), (32,
        X86.Sym.var 32), (30, X86.Sym.var 30)] := by decide +kernel
theorem lim122e : writesWithin w122.S4 [] = true := by decide +kernel
theorem fit122e : fits c122.toCut [] = true := by decide +kernel

end

end X86.Pilot.CovPass
