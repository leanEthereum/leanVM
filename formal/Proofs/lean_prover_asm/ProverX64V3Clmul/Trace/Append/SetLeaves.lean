module

public import ProverX64V3Clmul.Trace.Append.States

/-!
# The `SET` table's walks' leaves, in `RowSet::append` (x86-64)

The leaves of the `SET` table's resize and copy walks from their start states (`States.lean`), as
literal definitions: each distinct state `name.S0`, `name.S1`, ..., each leaf `name.L0`, ..., and
their list `name`. They were written from the walks' output (the executor is an untrusted oracle);
nothing is claimed about them here. Each table's module checks, by `sym_walk`, that its walks give
these leaves adapted to it (`Leaves.lean`), so a stale leaf fails the build.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

abbrev rszB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.and)
                 (Width.W32)
                 (NativeRustcX64.Sym.load 0 24 8)
                 (NativeRustcX64.Sym.lit 16383)),
               some (NativeRustcX64.Sym.load 0 88 8),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.load 1 8 8),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.load 1 16 8)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.sub)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.shr)
                       (Width.W64)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 14))
                     (NativeRustcX64.Sym.lit 18446744073709551615))
                   (NativeRustcX64.Sym.ite
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.ult)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 0 24 8)
                         (NativeRustcX64.Sym.lit 16383))
                       (NativeRustcX64.Sym.lit 1))
                     (NativeRustcX64.Sym.lit 1)
                     (NativeRustcX64.Sym.lit 0)))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.shr)
                     (Width.W64)
                     (NativeRustcX64.Sym.load 0 24 8)
                     (NativeRustcX64.Sym.lit 14))
                   (NativeRustcX64.Sym.lit 18446744073709551615))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.cmp
                     (NativeRustcX64.CmpOp.ult)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.and)
                       (Width.W32)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 16383))
                     (NativeRustcX64.Sym.lit 1))
                   (NativeRustcX64.Sym.lit 1)
                   (NativeRustcX64.Sym.lit 0))),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.sub)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.shr)
                       (Width.W64)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 14))
                     (NativeRustcX64.Sym.lit 18446744073709551615))
                   (NativeRustcX64.Sym.ite
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.ult)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 0 24 8)
                         (NativeRustcX64.Sym.lit 16383))
                       (NativeRustcX64.Sym.lit 1))
                     (NativeRustcX64.Sym.lit 1)
                     (NativeRustcX64.Sym.lit 0)))
                 (NativeRustcX64.Sym.load 1 16 8))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.load 1 16 8)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 0 24 8)
                               (NativeRustcX64.Sym.lit 14))
                             (NativeRustcX64.Sym.lit 18446744073709551615))
                           (NativeRustcX64.Sym.ite
                             (NativeRustcX64.SBool.cmp
                               (NativeRustcX64.CmpOp.ult)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.and)
                                 (Width.W32)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 16383))
                               (NativeRustcX64.Sym.lit 1))
                             (NativeRustcX64.Sym.lit 1)
                             (NativeRustcX64.Sym.lit 0)))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.load 1 16 8)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 0 24 8)
                               (NativeRustcX64.Sym.lit 14))
                             (NativeRustcX64.Sym.lit 18446744073709551615))
                           (NativeRustcX64.Sym.ite
                             (NativeRustcX64.SBool.cmp
                               (NativeRustcX64.CmpOp.ult)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.and)
                                 (Width.W32)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 16383))
                               (NativeRustcX64.Sym.lit 1))
                             (NativeRustcX64.Sym.lit 1)
                             (NativeRustcX64.Sym.lit 0)))),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 16 8)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0))))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.load 1 16 8)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 0 24 8)
                               (NativeRustcX64.Sym.lit 14))
                             (NativeRustcX64.Sym.lit 18446744073709551615))
                           (NativeRustcX64.Sym.ite
                             (NativeRustcX64.SBool.cmp
                               (NativeRustcX64.CmpOp.ult)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.and)
                                 (Width.W32)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 16383))
                               (NativeRustcX64.Sym.lit 1))
                             (NativeRustcX64.Sym.lit 1)
                             (NativeRustcX64.Sym.lit 0)))) },
      mem := [{ r := 1,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.sub)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.sub)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 0 24 8)
                           (NativeRustcX64.Sym.lit 14))
                         (NativeRustcX64.Sym.lit 18446744073709551615))
                       (NativeRustcX64.Sym.ite
                         (NativeRustcX64.SBool.cmp
                           (NativeRustcX64.CmpOp.ult)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.and)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 0 24 8)
                             (NativeRustcX64.Sym.lit 16383))
                           (NativeRustcX64.Sym.lit 1))
                         (NativeRustcX64.Sym.lit 1)
                         (NativeRustcX64.Sym.lit 0)) }],
      regions := [176, 24, 8],
      labels := [("malloc@GOTPCREL", 2)],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.load 0 88 8, 1, -64)],
      known := [],
      roRegions := [2],
      vregs := [] }

abbrev rszB.S1 : SState :=
  { regs := [some (NativeRustcX64.Sym.lit 8),
               some (NativeRustcX64.Sym.load 0 88 8),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.load 1 8 8),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.load 0 16 8),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.shr)
                     (Width.W64)
                     (NativeRustcX64.Sym.load 0 24 8)
                     (NativeRustcX64.Sym.lit 14))
                   (NativeRustcX64.Sym.lit 18446744073709551615))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.cmp
                     (NativeRustcX64.CmpOp.ult)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.and)
                       (Width.W32)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 16383))
                     (NativeRustcX64.Sym.lit 1))
                   (NativeRustcX64.Sym.lit 1)
                   (NativeRustcX64.Sym.lit 0))),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.sub)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.shr)
                       (Width.W64)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 14))
                     (NativeRustcX64.Sym.lit 18446744073709551615))
                   (NativeRustcX64.Sym.ite
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.ult)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 0 24 8)
                         (NativeRustcX64.Sym.lit 16383))
                       (NativeRustcX64.Sym.lit 1))
                     (NativeRustcX64.Sym.lit 1)
                     (NativeRustcX64.Sym.lit 0)))
                 (NativeRustcX64.Sym.load 1 16 8))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0))))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0))))),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [{ r := 1,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.sub)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.sub)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 0 24 8)
                           (NativeRustcX64.Sym.lit 14))
                         (NativeRustcX64.Sym.lit 18446744073709551615))
                       (NativeRustcX64.Sym.ite
                         (NativeRustcX64.SBool.cmp
                           (NativeRustcX64.CmpOp.ult)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.and)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 0 24 8)
                             (NativeRustcX64.Sym.lit 16383))
                           (NativeRustcX64.Sym.lit 1))
                         (NativeRustcX64.Sym.lit 1)
                         (NativeRustcX64.Sym.lit 0)) }],
      regions := [176, 24, 8],
      labels := [("malloc@GOTPCREL", 2)],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.load 0 88 8, 1, -64)],
      known := [],
      roRegions := [2],
      vregs := [] }

abbrev rszB.S2 : SState :=
  { regs := [some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.and)
                 (Width.W32)
                 (NativeRustcX64.Sym.load 0 24 8)
                 (NativeRustcX64.Sym.lit 16383)),
               some (NativeRustcX64.Sym.load 0 88 8),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.load 1 8 8),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.load 0 16 8),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.shr)
                     (Width.W64)
                     (NativeRustcX64.Sym.load 0 24 8)
                     (NativeRustcX64.Sym.lit 14))
                   (NativeRustcX64.Sym.lit 18446744073709551615))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.cmp
                     (NativeRustcX64.CmpOp.ult)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.and)
                       (Width.W32)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 16383))
                     (NativeRustcX64.Sym.lit 1))
                   (NativeRustcX64.Sym.lit 1)
                   (NativeRustcX64.Sym.lit 0))),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.sub)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.shr)
                       (Width.W64)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 14))
                     (NativeRustcX64.Sym.lit 18446744073709551615))
                   (NativeRustcX64.Sym.ite
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.ult)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 0 24 8)
                         (NativeRustcX64.Sym.lit 16383))
                       (NativeRustcX64.Sym.lit 1))
                     (NativeRustcX64.Sym.lit 1)
                     (NativeRustcX64.Sym.lit 0)))
                 (NativeRustcX64.Sym.load 1 16 8))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0))))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0))))),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [{ r := 1,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.sub)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.sub)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 0 24 8)
                           (NativeRustcX64.Sym.lit 14))
                         (NativeRustcX64.Sym.lit 18446744073709551615))
                       (NativeRustcX64.Sym.ite
                         (NativeRustcX64.SBool.cmp
                           (NativeRustcX64.CmpOp.ult)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.and)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 0 24 8)
                             (NativeRustcX64.Sym.lit 16383))
                           (NativeRustcX64.Sym.lit 1))
                         (NativeRustcX64.Sym.lit 1)
                         (NativeRustcX64.Sym.lit 0)) }],
      regions := [176, 24, 8],
      labels := [("malloc@GOTPCREL", 2)],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.load 0 88 8, 1, -64)],
      known := [],
      roRegions := [2],
      vregs := [] }

abbrev rszB.S3 : SState :=
  { regs := [some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.load 1 0 8)
                 (NativeRustcX64.Sym.load 1 16 8)),
               some (NativeRustcX64.Sym.load 0 88 8),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.load 0 88 8)
                 (NativeRustcX64.Sym.lit 64)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.load 1 16 8),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.shr)
                     (Width.W64)
                     (NativeRustcX64.Sym.load 0 24 8)
                     (NativeRustcX64.Sym.lit 14))
                   (NativeRustcX64.Sym.lit 18446744073709551615))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.cmp
                     (NativeRustcX64.CmpOp.ult)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.and)
                       (Width.W32)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 16383))
                     (NativeRustcX64.Sym.lit 1))
                   (NativeRustcX64.Sym.lit 1)
                   (NativeRustcX64.Sym.lit 0))),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.sub)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.shr)
                       (Width.W64)
                       (NativeRustcX64.Sym.load 0 24 8)
                       (NativeRustcX64.Sym.lit 14))
                     (NativeRustcX64.Sym.lit 18446744073709551615))
                   (NativeRustcX64.Sym.ite
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.ult)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 0 24 8)
                         (NativeRustcX64.Sym.lit 16383))
                       (NativeRustcX64.Sym.lit 1))
                     (NativeRustcX64.Sym.lit 1)
                     (NativeRustcX64.Sym.lit 0)))
                 (NativeRustcX64.Sym.load 1 16 8))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.load 1 16 8))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 0 8)
                           (NativeRustcX64.Sym.load 1 16 8))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.load 1 16 8))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 0 8)
                           (NativeRustcX64.Sym.load 1 16 8))),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.sub)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.shr)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 14))
                                 (NativeRustcX64.Sym.lit 18446744073709551615))
                               (NativeRustcX64.Sym.ite
                                 (NativeRustcX64.SBool.cmp
                                   (NativeRustcX64.CmpOp.ult)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.bin
                                     (NativeRustcX64.BinOp.and)
                                     (Width.W32)
                                     (NativeRustcX64.Sym.load 0 24 8)
                                     (NativeRustcX64.Sym.lit 16383))
                                   (NativeRustcX64.Sym.lit 1))
                                 (NativeRustcX64.Sym.lit 1)
                                 (NativeRustcX64.Sym.lit 0)))
                             (NativeRustcX64.Sym.load 1 16 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.load 1 0 8)
                             (NativeRustcX64.Sym.load 1 16 8)))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.sub)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 0 24 8)
                                 (NativeRustcX64.Sym.lit 14))
                               (NativeRustcX64.Sym.lit 18446744073709551615))
                             (NativeRustcX64.Sym.ite
                               (NativeRustcX64.SBool.cmp
                                 (NativeRustcX64.CmpOp.ult)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.and)
                                   (Width.W32)
                                   (NativeRustcX64.Sym.load 0 24 8)
                                   (NativeRustcX64.Sym.lit 16383))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.lit 1)
                               (NativeRustcX64.Sym.lit 0)))
                           (NativeRustcX64.Sym.load 1 16 8))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 0 8)
                           (NativeRustcX64.Sym.load 1 16 8))) },
      mem := [],
      regions := [176, 24, 8],
      labels := [("malloc@GOTPCREL", 2)],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.load 0 88 8, 1, -64)],
      known := [],
      roRegions := [2],
      vregs := [] }

abbrev rszB.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.load 1 16 8)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))),
      true),
     (NativeRustcX64.SBool.or
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8))
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8)),
      true)]
  S := rszB.S0
  stop := NativeRustcX64.Sym.Stop.at 79

abbrev rszB.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0))))
        (NativeRustcX64.Sym.lit 0),
      true),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.load 1 16 8)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))),
      false),
     (NativeRustcX64.SBool.or
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8))
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8)),
      true)]
  S := rszB.S1
  stop := NativeRustcX64.Sym.Stop.at 203

abbrev rszB.L2 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0))))
        (NativeRustcX64.Sym.lit 0),
      false),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.load 1 16 8)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))),
      false),
     (NativeRustcX64.SBool.or
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8))
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8)),
      true)]
  S := rszB.S2
  stop := NativeRustcX64.Sym.Stop.at 55

abbrev rszB.L3 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.and
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.sub)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.sub)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.shr)
                    (Width.W64)
                    (NativeRustcX64.Sym.load 0 24 8)
                    (NativeRustcX64.Sym.lit 14))
                  (NativeRustcX64.Sym.lit 18446744073709551615))
                (NativeRustcX64.Sym.ite
                  (NativeRustcX64.SBool.cmp
                    (NativeRustcX64.CmpOp.ult)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.and)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 0 24 8)
                      (NativeRustcX64.Sym.lit 16383))
                    (NativeRustcX64.Sym.lit 1))
                  (NativeRustcX64.Sym.lit 1)
                  (NativeRustcX64.Sym.lit 0)))
              (NativeRustcX64.Sym.load 1 16 8))
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.load 1 0 8)
              (NativeRustcX64.Sym.load 1 16 8))))
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.sub)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.sub)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.shr)
                    (Width.W64)
                    (NativeRustcX64.Sym.load 0 24 8)
                    (NativeRustcX64.Sym.lit 14))
                  (NativeRustcX64.Sym.lit 18446744073709551615))
                (NativeRustcX64.Sym.ite
                  (NativeRustcX64.SBool.cmp
                    (NativeRustcX64.CmpOp.ult)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.and)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 0 24 8)
                      (NativeRustcX64.Sym.lit 16383))
                    (NativeRustcX64.Sym.lit 1))
                  (NativeRustcX64.Sym.lit 1)
                  (NativeRustcX64.Sym.lit 0)))
              (NativeRustcX64.Sym.load 1 16 8))
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.load 1 0 8)
              (NativeRustcX64.Sym.load 1 16 8)))),
      true),
     (NativeRustcX64.SBool.or
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8))
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8)),
      false)]
  S := rszB.S3
  stop := NativeRustcX64.Sym.Stop.out ".LRowSetAppend_299"

abbrev rszB.L4 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.and
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.sub)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.sub)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.shr)
                    (Width.W64)
                    (NativeRustcX64.Sym.load 0 24 8)
                    (NativeRustcX64.Sym.lit 14))
                  (NativeRustcX64.Sym.lit 18446744073709551615))
                (NativeRustcX64.Sym.ite
                  (NativeRustcX64.SBool.cmp
                    (NativeRustcX64.CmpOp.ult)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.and)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 0 24 8)
                      (NativeRustcX64.Sym.lit 16383))
                    (NativeRustcX64.Sym.lit 1))
                  (NativeRustcX64.Sym.lit 1)
                  (NativeRustcX64.Sym.lit 0)))
              (NativeRustcX64.Sym.load 1 16 8))
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.load 1 0 8)
              (NativeRustcX64.Sym.load 1 16 8))))
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.sub)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.sub)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.shr)
                    (Width.W64)
                    (NativeRustcX64.Sym.load 0 24 8)
                    (NativeRustcX64.Sym.lit 14))
                  (NativeRustcX64.Sym.lit 18446744073709551615))
                (NativeRustcX64.Sym.ite
                  (NativeRustcX64.SBool.cmp
                    (NativeRustcX64.CmpOp.ult)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.and)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 0 24 8)
                      (NativeRustcX64.Sym.lit 16383))
                    (NativeRustcX64.Sym.lit 1))
                  (NativeRustcX64.Sym.lit 1)
                  (NativeRustcX64.Sym.lit 0)))
              (NativeRustcX64.Sym.load 1 16 8))
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.load 1 0 8)
              (NativeRustcX64.Sym.load 1 16 8)))),
      false),
     (NativeRustcX64.SBool.or
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8))
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.shr)
                (Width.W64)
                (NativeRustcX64.Sym.load 0 24 8)
                (NativeRustcX64.Sym.lit 14))
              (NativeRustcX64.Sym.lit 18446744073709551615))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.and)
                  (Width.W32)
                  (NativeRustcX64.Sym.load 0 24 8)
                  (NativeRustcX64.Sym.lit 16383))
                (NativeRustcX64.Sym.lit 1))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.load 1 16 8)),
      false)]
  S := rszB.S3
  stop := NativeRustcX64.Sym.Stop.at 17

/-- The resize's entry. -/
abbrev rszB : List Leaf := [rszB.L0, rszB.L1, rszB.L2, rszB.L3, rszB.L4]

abbrev r72B.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r12))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.mul)
                   (Width.W64)
                   (NativeRustcX64.Sym.reg (Reg64.r12))
                   (NativeRustcX64.Sym.lit 2))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.load 1 8 8)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.add)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.mul)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.r12))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.mul)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.r12))
                         (NativeRustcX64.Sym.lit 2)))
                     (NativeRustcX64.Sym.lit 8))
                   (NativeRustcX64.Sym.lit 16))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.load 1 8 8),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.load 0 16 8),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.load 2 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addC)
                         (Width.W64)
                         (NativeRustcX64.Sym.load 1 8 8)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.r12))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.r12))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 16))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 8 8)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.r12))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.r12))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 16)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 8 8)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.r12))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.r12))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 16)))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addV)
                         (Width.W64)
                         (NativeRustcX64.Sym.load 1 8 8)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.r12))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.r12))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 16))) },
      mem := [],
      regions := [176, 24, 8],
      labels := [("malloc@GOTPCREL", 2)],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rbx), 1, -64)],
      known := [],
      roRegions := [2],
      vregs := [] }

abbrev r72B.L0 : Leaf where
  conds :=
    []
  S := r72B.S0
  stop := NativeRustcX64.Sym.Stop.at 26

/-- The allocation loop's setup. -/
abbrev r72B : List Leaf := [r72B.L0]

abbrev malB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.lit 262144),
               some (NativeRustcX64.Sym.ptr 0 0),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.label "malloc"),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.flagCF),
                 zf := some (NativeRustcX64.SBool.flagZF),
                 sf := some (NativeRustcX64.SBool.flagSF),
                 of := some (NativeRustcX64.SBool.flagOF) },
      mem := [{ r := 0, off := 0, n := 8, v := NativeRustcX64.Sym.retAddr }],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev malB.L0 : Leaf where
  conds :=
    []
  S := malB.S0
  stop := NativeRustcX64.Sym.Stop.call "malloc" 30

/-- The allocation loop's call of `malloc`. -/
abbrev malB : List Leaf := [malB.L0]

abbrev malPostB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.label "malloc"),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rax))
                           (NativeRustcX64.Sym.reg (Reg64.rax)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rax))
                           (NativeRustcX64.Sym.reg (Reg64.rax)))),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [],
      regions := [176, 24, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rbx), 1, 16),
                  (NativeRustcX64.Sym.load 0 88 8, 2, -80)],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev malPostB.S1 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 24)
                 (NativeRustcX64.Sym.reg (Reg64.rbx))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.lit 1)),
               some (NativeRustcX64.Sym.label "malloc"),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r15))
                 (NativeRustcX64.Sym.lit 1))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addC)
                         (Width.W64)
                         (NativeRustcX64.Sym.lit 24)
                         (NativeRustcX64.Sym.reg (Reg64.rbx))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.r15))
                           (NativeRustcX64.Sym.lit 1))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.r15))
                           (NativeRustcX64.Sym.lit 1))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.decV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.r15))
                         (NativeRustcX64.Sym.reg (Reg64.r15))) },
      mem := [{ r := 1, off := 16, n := 8, v := NativeRustcX64.Sym.lit 0 },
              { r := 1, off := 8, n := 8, v := NativeRustcX64.Sym.reg (Reg64.rax) },
              { r := 1, off := 0, n := 8, v := NativeRustcX64.Sym.lit 16384 }],
      regions := [176, 24, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rbx), 1, 16),
                  (NativeRustcX64.Sym.load 0 88 8, 2, -80)],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev malPostB.S2 : SState :=
  { regs := [some (NativeRustcX64.Sym.load 0 88 8),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 24)
                 (NativeRustcX64.Sym.reg (Reg64.rbx))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.lit 1)),
               some (NativeRustcX64.Sym.label "malloc"),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r15))
                 (NativeRustcX64.Sym.lit 1))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1)))),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [{ r := 2,
                off := 0,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.r13))
                       (NativeRustcX64.Sym.lit 1) },
              { r := 1, off := 16, n := 8, v := NativeRustcX64.Sym.lit 0 },
              { r := 1, off := 8, n := 8, v := NativeRustcX64.Sym.reg (Reg64.rax) },
              { r := 1, off := 0, n := 8, v := NativeRustcX64.Sym.lit 16384 }],
      regions := [176, 24, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rbx), 1, 16),
                  (NativeRustcX64.Sym.load 0 88 8, 2, -80)],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev malPostB.S3 : SState :=
  { regs := [some (NativeRustcX64.Sym.lit 8),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 24)
                 (NativeRustcX64.Sym.reg (Reg64.rbx))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.lit 1)),
               some (NativeRustcX64.Sym.label "malloc"),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r15))
                 (NativeRustcX64.Sym.lit 1))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.lit 1)))),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [{ r := 2,
                off := 0,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.r13))
                       (NativeRustcX64.Sym.lit 1) },
              { r := 1, off := 16, n := 8, v := NativeRustcX64.Sym.lit 0 },
              { r := 1, off := 8, n := 8, v := NativeRustcX64.Sym.reg (Reg64.rax) },
              { r := 1, off := 0, n := 8, v := NativeRustcX64.Sym.lit 16384 }],
      regions := [176, 24, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rbx), 1, 16),
                  (NativeRustcX64.Sym.load 0 88 8, 2, -80)],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev malPostB.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      true)]
  S := malPostB.S0
  stop := NativeRustcX64.Sym.Stop.out ".LRowSetAppend_691"

abbrev malPostB.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.r15))
            (NativeRustcX64.Sym.lit 1))
          (NativeRustcX64.Sym.lit 0)),
      true),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := malPostB.S1
  stop := NativeRustcX64.Sym.Stop.at 26

abbrev malPostB.L2 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.and)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r13))
              (NativeRustcX64.Sym.lit 1))
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r13))
              (NativeRustcX64.Sym.lit 1)))
          (NativeRustcX64.Sym.lit 0)),
      true),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.r15))
            (NativeRustcX64.Sym.lit 1))
          (NativeRustcX64.Sym.lit 0)),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := malPostB.S2
  stop := NativeRustcX64.Sym.Stop.at 55

abbrev malPostB.L3 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.and)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r13))
              (NativeRustcX64.Sym.lit 1))
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.r13))
              (NativeRustcX64.Sym.lit 1)))
          (NativeRustcX64.Sym.lit 0)),
      false),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W64)
            (NativeRustcX64.Sym.reg (Reg64.r15))
            (NativeRustcX64.Sym.lit 1))
          (NativeRustcX64.Sym.lit 0)),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := malPostB.S3
  stop := NativeRustcX64.Sym.Stop.at 203

/-- After `malloc`. -/
abbrev malPostB : List Leaf := [malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3]

abbrev rsvB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.lit 8),
               some (NativeRustcX64.Sym.reg (Reg64.r15)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 0),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.lit 24),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.flagCF),
                 zf := some (NativeRustcX64.SBool.flagZF),
                 sf := some (NativeRustcX64.SBool.flagSF),
                 of := some (NativeRustcX64.SBool.flagOF) },
      mem := [{ r := 0, off := 0, n := 8, v := NativeRustcX64.Sym.retAddr }],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev rsvB.L0 : Leaf where
  conds :=
    []
  S := rsvB.S0
  stop := NativeRustcX64.Sym.Stop.call
      "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"
      7

/-- The reserve's call. -/
abbrev rsvB : List Leaf := [rsvB.L0]

abbrev rsvPostB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.load 1 16 8),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.flagCF),
                 zf := some (NativeRustcX64.SBool.flagZF),
                 sf := some (NativeRustcX64.SBool.flagSF),
                 of := some (NativeRustcX64.SBool.flagOF) },
      mem := [],
      regions := [176, 24],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rbx), 1, -64)],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev rsvPostB.L0 : Leaf where
  conds :=
    []
  S := rsvPostB.S0
  stop := NativeRustcX64.Sym.Stop.out ".LRowSetAppend_224"

/-- After the reserve. -/
abbrev rsvPostB : List Leaf := [rsvPostB.L0]

abbrev failB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.lit 262144),
               some (NativeRustcX64.Sym.lit 4),
               some (NativeRustcX64.Sym.ptr 0 0),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.flagCF),
                 zf := some (NativeRustcX64.SBool.flagZF),
                 sf := some (NativeRustcX64.SBool.flagSF),
                 of := some (NativeRustcX64.SBool.flagOF) },
      mem := [{ r := 0, off := 0, n := 8, v := NativeRustcX64.Sym.retAddr }],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev failB.L0 : Leaf where
  conds :=
    []
  S := failB.S0
  stop := NativeRustcX64.Sym.Stop.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4

/-- A chunk's failed allocation. -/
abbrev failB : List Leaf := [failB.L0]

abbrev dstB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.mul)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.lit 8)),
               some (NativeRustcX64.Sym.ptr 0 0),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.mul)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.lit 8))],
      flags := { cf := some (NativeRustcX64.SBool.flagCF),
                 zf := some (NativeRustcX64.SBool.flagZF),
                 sf := some (NativeRustcX64.SBool.flagSF),
                 of := some (NativeRustcX64.SBool.flagOF) },
      mem := [{ r := 0, off := 0, n := 8, v := NativeRustcX64.Sym.retAddr }],
      regions := [176, 8],
      labels := [("malloc@GOTPCREL", 1)],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [1],
      vregs := [] }

abbrev dstB.L0 : Leaf where
  conds :=
    []
  S := dstB.S0
  stop := NativeRustcX64.Sym.Stop.callAt (NativeRustcX64.Sym.load 1 0 8) 60

/-- `dst`'s allocation. -/
abbrev dstB : List Leaf := [dstB.L0]

abbrev dstPostB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rax))
                           (NativeRustcX64.Sym.reg (Reg64.rax)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.and)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rax))
                           (NativeRustcX64.Sym.reg (Reg64.rax)))),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev dstPostB.S1 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.lit 0),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.lit true),
                 sf := some (NativeRustcX64.SBool.lit false),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev dstPostB.S2 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.not
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.eq)
                       (Width.W32)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.un
                           (NativeRustcX64.UnOp.trunc)
                           (Width.W32)
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 15))
                       (NativeRustcX64.Sym.lit 0)))
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.and)
                     (Width.W32)
                     (NativeRustcX64.Sym.un
                       (NativeRustcX64.UnOp.trunc)
                       (Width.W32)
                       (NativeRustcX64.Sym.reg (Reg64.r13)))
                     (NativeRustcX64.Sym.lit 15))
                   (NativeRustcX64.Sym.lit 16))),
               some (NativeRustcX64.Sym.ite
                 (NativeRustcX64.SBool.not
                   (NativeRustcX64.SBool.cmp
                     (NativeRustcX64.CmpOp.eq)
                     (Width.W32)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.and)
                       (Width.W32)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.reg (Reg64.r13)))
                       (NativeRustcX64.Sym.lit 15))
                     (NativeRustcX64.Sym.lit 0)))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.and)
                   (Width.W32)
                   (NativeRustcX64.Sym.un
                     (NativeRustcX64.UnOp.trunc)
                     (Width.W32)
                     (NativeRustcX64.Sym.reg (Reg64.r13)))
                   (NativeRustcX64.Sym.lit 15))
                 (NativeRustcX64.Sym.lit 16)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.lit 296)),
               some (NativeRustcX64.Sym.lit 0),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.lit true),
                 sf := some (NativeRustcX64.SBool.lit false),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev dstPostB.S3 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.not
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.eq)
                       (Width.W32)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.un
                           (NativeRustcX64.UnOp.trunc)
                           (Width.W32)
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 3))
                       (NativeRustcX64.Sym.lit 0)))
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.and)
                     (Width.W32)
                     (NativeRustcX64.Sym.un
                       (NativeRustcX64.UnOp.trunc)
                       (Width.W32)
                       (NativeRustcX64.Sym.reg (Reg64.r13)))
                     (NativeRustcX64.Sym.lit 3))
                   (NativeRustcX64.Sym.lit 4))),
               some (NativeRustcX64.Sym.lit 0),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.lit 8)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addC)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.lit 8)),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.lit 8))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.lit 8))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.lit 8)) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev dstPostB.S4 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.lit 0),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.lit 8)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.merge)
                 (Width.W8)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.add)
                   (Width.W64)
                   (NativeRustcX64.Sym.reg (Reg64.rbp))
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.add)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.r13))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.mul)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.r13))
                           (NativeRustcX64.Sym.lit 2)))
                       (NativeRustcX64.Sym.lit 8))
                     (NativeRustcX64.Sym.lit 18446744073709551608)))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.cmp
                     (NativeRustcX64.CmpOp.ult)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rbp))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.add)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.mul)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.r13))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.r13))
                               (NativeRustcX64.Sym.lit 2)))
                           (NativeRustcX64.Sym.lit 8))
                         (NativeRustcX64.Sym.lit 18446744073709551608))))
                   (NativeRustcX64.Sym.lit 1)
                   (NativeRustcX64.Sym.lit 0))),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.lit true),
                 sf := some (NativeRustcX64.SBool.lit false),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev dstPostB.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      true)]
  S := dstPostB.S0
  stop := NativeRustcX64.Sym.Stop.out ".LRowSetAppend_698"

abbrev dstPostB.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.ult)
        (Width.W64)
        (NativeRustcX64.Sym.reg (Reg64.r13))
        (NativeRustcX64.Sym.lit 5),
      true),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := dstPostB.S1
  stop := NativeRustcX64.Sym.Stop.at 162

abbrev dstPostB.L2 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.r13))
          (NativeRustcX64.Sym.lit 17)),
      true),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W8)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W8)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.merge)
            (Width.W8)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rbp))
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.add)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.mul)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.add)
                    (Width.W64)
                    (NativeRustcX64.Sym.reg (Reg64.r13))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.mul)
                      (Width.W64)
                      (NativeRustcX64.Sym.reg (Reg64.r13))
                      (NativeRustcX64.Sym.lit 2)))
                  (NativeRustcX64.Sym.lit 8))
                (NativeRustcX64.Sym.lit 18446744073709551608)))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.reg (Reg64.rax))
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rbp))
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.add)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.mul)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.add)
                        (Width.W64)
                        (NativeRustcX64.Sym.reg (Reg64.r13))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.mul)
                          (Width.W64)
                          (NativeRustcX64.Sym.reg (Reg64.r13))
                          (NativeRustcX64.Sym.lit 2)))
                      (NativeRustcX64.Sym.lit 8))
                    (NativeRustcX64.Sym.lit 18446744073709551608))))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.merge)
            (Width.W8)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rax))
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.mul)
                (Width.W64)
                (NativeRustcX64.Sym.reg (Reg64.r13))
                (NativeRustcX64.Sym.lit 8)))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rbp))
                  (NativeRustcX64.Sym.lit 8))
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rax))
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.mul)
                    (Width.W64)
                    (NativeRustcX64.Sym.reg (Reg64.r13))
                    (NativeRustcX64.Sym.lit 8))))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0))))
        (NativeRustcX64.Sym.lit 0),
      true),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.ult)
        (Width.W64)
        (NativeRustcX64.Sym.reg (Reg64.r13))
        (NativeRustcX64.Sym.lit 5),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := dstPostB.S2
  stop := NativeRustcX64.Sym.Stop.at 113

abbrev dstPostB.L3 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.r13))
          (NativeRustcX64.Sym.lit 17)),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W8)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W8)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.merge)
            (Width.W8)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rbp))
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.add)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.mul)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.add)
                    (Width.W64)
                    (NativeRustcX64.Sym.reg (Reg64.r13))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.mul)
                      (Width.W64)
                      (NativeRustcX64.Sym.reg (Reg64.r13))
                      (NativeRustcX64.Sym.lit 2)))
                  (NativeRustcX64.Sym.lit 8))
                (NativeRustcX64.Sym.lit 18446744073709551608)))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.reg (Reg64.rax))
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rbp))
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.add)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.mul)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.add)
                        (Width.W64)
                        (NativeRustcX64.Sym.reg (Reg64.r13))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.mul)
                          (Width.W64)
                          (NativeRustcX64.Sym.reg (Reg64.r13))
                          (NativeRustcX64.Sym.lit 2)))
                      (NativeRustcX64.Sym.lit 8))
                    (NativeRustcX64.Sym.lit 18446744073709551608))))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.merge)
            (Width.W8)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rax))
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.mul)
                (Width.W64)
                (NativeRustcX64.Sym.reg (Reg64.r13))
                (NativeRustcX64.Sym.lit 8)))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rbp))
                  (NativeRustcX64.Sym.lit 8))
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rax))
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.mul)
                    (Width.W64)
                    (NativeRustcX64.Sym.reg (Reg64.r13))
                    (NativeRustcX64.Sym.lit 8))))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0))))
        (NativeRustcX64.Sym.lit 0),
      true),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.ult)
        (Width.W64)
        (NativeRustcX64.Sym.reg (Reg64.r13))
        (NativeRustcX64.Sym.lit 5),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := dstPostB.S3
  stop := NativeRustcX64.Sym.Stop.at 152

abbrev dstPostB.L4 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W8)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W8)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.merge)
            (Width.W8)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rbp))
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.add)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.mul)
                  (Width.W64)
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.add)
                    (Width.W64)
                    (NativeRustcX64.Sym.reg (Reg64.r13))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.mul)
                      (Width.W64)
                      (NativeRustcX64.Sym.reg (Reg64.r13))
                      (NativeRustcX64.Sym.lit 2)))
                  (NativeRustcX64.Sym.lit 8))
                (NativeRustcX64.Sym.lit 18446744073709551608)))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.reg (Reg64.rax))
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rbp))
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.add)
                    (Width.W64)
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.mul)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.add)
                        (Width.W64)
                        (NativeRustcX64.Sym.reg (Reg64.r13))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.mul)
                          (Width.W64)
                          (NativeRustcX64.Sym.reg (Reg64.r13))
                          (NativeRustcX64.Sym.lit 2)))
                      (NativeRustcX64.Sym.lit 8))
                    (NativeRustcX64.Sym.lit 18446744073709551608))))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0)))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.merge)
            (Width.W8)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.add)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rax))
              (NativeRustcX64.Sym.bin
                (NativeRustcX64.BinOp.mul)
                (Width.W64)
                (NativeRustcX64.Sym.reg (Reg64.r13))
                (NativeRustcX64.Sym.lit 8)))
            (NativeRustcX64.Sym.ite
              (NativeRustcX64.SBool.cmp
                (NativeRustcX64.CmpOp.ult)
                (Width.W64)
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rbp))
                  (NativeRustcX64.Sym.lit 8))
                (NativeRustcX64.Sym.bin
                  (NativeRustcX64.BinOp.add)
                  (Width.W64)
                  (NativeRustcX64.Sym.reg (Reg64.rax))
                  (NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.mul)
                    (Width.W64)
                    (NativeRustcX64.Sym.reg (Reg64.r13))
                    (NativeRustcX64.Sym.lit 8))))
              (NativeRustcX64.Sym.lit 1)
              (NativeRustcX64.Sym.lit 0))))
        (NativeRustcX64.Sym.lit 0),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.ult)
        (Width.W64)
        (NativeRustcX64.Sym.reg (Reg64.r13))
        (NativeRustcX64.Sym.lit 5),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W64)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rax))
          (NativeRustcX64.Sym.reg (Reg64.rax)))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := dstPostB.S4
  stop := NativeRustcX64.Sym.Stop.at 162

/-- After `dst`'s `malloc`. -/
abbrev dstPostB : List Leaf := [dstPostB.L0, dstPostB.L1, dstPostB.L2, dstPostB.L3, dstPostB.L4]

abbrev v16B.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 384)
                 (NativeRustcX64.Sym.reg (Reg64.rsi))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 16)
                 (NativeRustcX64.Sym.reg (Reg64.rdi))),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 16)
                           (NativeRustcX64.Sym.reg (Reg64.rdi)))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 16)
                           (NativeRustcX64.Sym.reg (Reg64.rdi)))),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.lit 16)
                             (NativeRustcX64.Sym.reg (Reg64.rdi))))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 16)
                           (NativeRustcX64.Sym.reg (Reg64.rdi)))) },
      mem := [{ r := 2,
                off := 120,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 360 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 360 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 112,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 336 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 336 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 336 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 336 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 104,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 312 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 312 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 312 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 312 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 96,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 288 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 288 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 288 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 288 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 88,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 264 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 264 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 80,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 240 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 240 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 240 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 240 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 72,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 216 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 216 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 216 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 216 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 64,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 192 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 192 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 192 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 192 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 56,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 168 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 168 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 48,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 144 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 144 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 144 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 144 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 40,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 120 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 120 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 120 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 120 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 32,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 96 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 96 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 96 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 96 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 24,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 72 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 72 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 48 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 48 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 48 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 48 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 8,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 24 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 24 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 24 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 24 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 0,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 0 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 0 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 0 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 0 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) }],
      regions := [176, 368, 128],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rsi), 1, 288),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdi))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [(RegMm.mm3,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 288 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 288 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 288 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 288 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 312 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 312 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 312 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 312 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 336 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 336 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 336 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 336 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 360 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 360 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm4,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 288 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 288 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 312 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 312 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 336 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 336 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 344 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 344 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm2,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 192 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 192 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 192 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 192 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 216 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 216 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 216 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 216 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 240 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 240 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 240 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 240 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 264 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 264 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm1,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 96 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 96 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 96 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 96 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 120 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 120 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 120 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 120 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 144 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 144 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 144 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 144 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 168 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 168 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm0,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 0 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 0 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 0 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 0 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 24 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 24 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 24 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 24 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 48 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 48 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 48 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 48 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 72 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 72 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))])] }

abbrev v16B.S1 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 384)
                 (NativeRustcX64.Sym.reg (Reg64.rsi))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 16)
                 (NativeRustcX64.Sym.reg (Reg64.rdi))),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W32)
                         (NativeRustcX64.Sym.reg (Reg64.rdx))
                         (NativeRustcX64.Sym.lit 5)),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W32)
                         (NativeRustcX64.Sym.reg (Reg64.rdx))
                         (NativeRustcX64.Sym.lit 5)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W32)
                           (NativeRustcX64.Sym.reg (Reg64.rdx))
                           (NativeRustcX64.Sym.lit 5))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W32)
                         (NativeRustcX64.Sym.reg (Reg64.rdx))
                         (NativeRustcX64.Sym.lit 5)) },
      mem := [{ r := 2,
                off := 120,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 360 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 360 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 112,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 336 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 336 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 336 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 336 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 104,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 312 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 312 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 312 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 312 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 96,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 288 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 288 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 288 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 288 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 88,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 264 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 264 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 80,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 240 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 240 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 240 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 240 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 72,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 216 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 216 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 216 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 216 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 64,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 192 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 192 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 192 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 192 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 56,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 168 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 168 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 48,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 144 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 144 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 144 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 144 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 40,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 120 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 120 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 120 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 120 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 32,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 96 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 96 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 96 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 96 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 24,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 72 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 72 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 48 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 48 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 48 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 48 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 8,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 24 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 24 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 24 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 24 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 0,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 0 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 0 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 0 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 0 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) }],
      regions := [176, 368, 128],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rsi), 1, 288),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdi))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [(RegMm.mm3,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 288 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 288 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 288 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 288 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 312 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 312 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 312 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 312 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 336 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 336 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 336 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 336 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 360 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 360 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm4,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 288 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 288 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 312 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 312 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 336 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 336 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 344 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 344 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm2,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 192 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 192 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 192 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 192 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 216 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 216 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 216 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 216 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 240 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 240 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 240 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 240 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 264 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 264 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm1,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 96 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 96 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 96 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 96 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 120 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 120 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 120 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 120 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 144 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 144 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 144 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 144 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 168 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 168 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm0,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 0 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 0 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 0 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 0 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 24 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 24 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 24 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 24 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 48 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 48 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 48 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 48 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 72 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 72 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))])] }

abbrev v16B.S2 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.r13))
                 (NativeRustcX64.Sym.ite
                   (NativeRustcX64.SBool.not
                     (NativeRustcX64.SBool.cmp
                       (NativeRustcX64.CmpOp.eq)
                       (Width.W32)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.and)
                         (Width.W32)
                         (NativeRustcX64.Sym.un
                           (NativeRustcX64.UnOp.trunc)
                           (Width.W32)
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 3))
                       (NativeRustcX64.Sym.lit 0)))
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.and)
                     (Width.W32)
                     (NativeRustcX64.Sym.un
                       (NativeRustcX64.UnOp.trunc)
                       (Width.W32)
                       (NativeRustcX64.Sym.reg (Reg64.r13)))
                     (NativeRustcX64.Sym.lit 3))
                   (NativeRustcX64.Sym.lit 4))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.add)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.mul)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rcx))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.mul)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.lit 2)))
                     (NativeRustcX64.Sym.lit 8))
                   (NativeRustcX64.Sym.lit 8))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 16)
                 (NativeRustcX64.Sym.reg (Reg64.rdi))),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addC)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.rcx))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 8))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rcx))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 8)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rcx))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 8)))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.rcx))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 8))) },
      mem := [{ r := 2,
                off := 120,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 360 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 360 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 112,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 336 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 336 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 336 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 336 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 104,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 312 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 312 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 312 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 312 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 96,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 288 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 288 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 288 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 288 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 88,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 264 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 264 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 80,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 240 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 240 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 240 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 240 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 72,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 216 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 216 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 216 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 216 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 64,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 192 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 192 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 192 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 192 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 56,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 168 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 168 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 48,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 144 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 144 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 144 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 144 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 40,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 120 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 120 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 120 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 120 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 32,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 96 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 96 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 96 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 96 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 24,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 72 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 72 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 48 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 48 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 48 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 48 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 8,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 24 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 24 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 24 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 24 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 0,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 0 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 0 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 0 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 0 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) }],
      regions := [176, 368, 128],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rsi), 1, 288),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdi))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [(RegMm.mm3,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 288 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 288 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 288 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 288 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 312 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 312 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 312 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 312 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 336 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 336 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 336 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 336 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 360 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 360 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm4,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 288 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 288 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 312 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 312 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 336 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 336 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 344 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 344 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm2,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 192 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 192 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 192 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 192 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 216 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 216 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 216 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 216 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 240 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 240 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 240 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 240 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 264 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 264 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm1,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 96 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 96 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 96 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 96 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 120 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 120 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 120 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 120 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 144 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 144 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 144 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 144 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 168 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 168 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm0,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 0 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 0 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 0 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 0 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 24 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 24 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 24 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 24 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 48 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 48 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 48 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 48 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 72 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 72 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))])] }

abbrev v16B.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rcx))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 16)
            (NativeRustcX64.Sym.reg (Reg64.rdi)))),
      true)]
  S := v16B.S0
  stop := NativeRustcX64.Sym.Stop.at 113

abbrev v16B.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.ult)
        (Width.W32)
        (NativeRustcX64.Sym.reg (Reg64.rdx))
        (NativeRustcX64.Sym.lit 5),
      true),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rcx))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 16)
            (NativeRustcX64.Sym.reg (Reg64.rdi)))),
      false)]
  S := v16B.S1
  stop := NativeRustcX64.Sym.Stop.at 162

abbrev v16B.L2 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.ult)
        (Width.W32)
        (NativeRustcX64.Sym.reg (Reg64.rdx))
        (NativeRustcX64.Sym.lit 5),
      false),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rcx))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 16)
            (NativeRustcX64.Sym.reg (Reg64.rdi)))),
      false)]
  S := v16B.S2
  stop := NativeRustcX64.Sym.Stop.at 152

/-- The loop of 16. -/
abbrev v16B : List Leaf := [v16B.L0, v16B.L1, v16B.L2]

abbrev v4B.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 4)
                 (NativeRustcX64.Sym.reg (Reg64.rdx))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 96)
                 (NativeRustcX64.Sym.reg (Reg64.rsi))),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 4)
                           (NativeRustcX64.Sym.reg (Reg64.rdx)))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 4)
                           (NativeRustcX64.Sym.reg (Reg64.rdx)))),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.lit 4)
                             (NativeRustcX64.Sym.reg (Reg64.rdx))))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 4)
                           (NativeRustcX64.Sym.reg (Reg64.rdx)))) },
      mem := [{ r := 2,
                off := 24,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.load 1 72 8))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.load 1 72 8)
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 16,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 48 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 48 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 48 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 48 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 8,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 24 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 24 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 24 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 24 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) },
              { r := 2,
                off := 0,
                n := 8,
                v := NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.or)
                       (Width.W64)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.or)
                           (Width.W64)
                           (NativeRustcX64.Sym.un
                             (NativeRustcX64.UnOp.trunc)
                             (Width.W32)
                             (NativeRustcX64.Sym.load 1 0 8))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.shl)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shr)
                               (Width.W64)
                               (NativeRustcX64.Sym.load 1 0 8)
                               (NativeRustcX64.Sym.lit 32))
                             (NativeRustcX64.Sym.lit 32))))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.shl)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.shr)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.or)
                             (Width.W64)
                             (NativeRustcX64.Sym.un
                               (NativeRustcX64.UnOp.trunc)
                               (Width.W32)
                               (NativeRustcX64.Sym.load 1 0 8))
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.shl)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.shr)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.load 1 0 8)
                                 (NativeRustcX64.Sym.lit 32))
                               (NativeRustcX64.Sym.lit 32)))
                           (NativeRustcX64.Sym.lit 32))
                         (NativeRustcX64.Sym.lit 32)) }],
      regions := [176, 80, 32],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rsi), 1, 0),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdx))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [(RegMm.mm0,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 0 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 0 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 0 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 0 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 24 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 24 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 24 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 24 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.or)
                        (Width.W64)
                        (NativeRustcX64.Sym.un
                          (NativeRustcX64.UnOp.trunc)
                          (Width.W32)
                          (NativeRustcX64.Sym.load 1 48 8))
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.shl)
                          (Width.W64)
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shr)
                            (Width.W64)
                            (NativeRustcX64.Sym.load 1 48 8)
                            (NativeRustcX64.Sym.lit 32))
                          (NativeRustcX64.Sym.lit 32))))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.bin
                          (NativeRustcX64.BinOp.or)
                          (Width.W64)
                          (NativeRustcX64.Sym.un
                            (NativeRustcX64.UnOp.trunc)
                            (Width.W32)
                            (NativeRustcX64.Sym.load 1 48 8))
                          (NativeRustcX64.Sym.bin
                            (NativeRustcX64.BinOp.shl)
                            (Width.W64)
                            (NativeRustcX64.Sym.bin
                              (NativeRustcX64.BinOp.shr)
                              (Width.W64)
                              (NativeRustcX64.Sym.load 1 48 8)
                              (NativeRustcX64.Sym.lit 32))
                            (NativeRustcX64.Sym.lit 32)))
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 72 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 72 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))]),
                (RegMm.mm1,
                 [NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 0 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 0 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 24 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 24 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 48 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 48 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32)),
                  NativeRustcX64.Sym.bin
                    (NativeRustcX64.BinOp.or)
                    (Width.W64)
                    (NativeRustcX64.Sym.un
                      (NativeRustcX64.UnOp.trunc)
                      (Width.W32)
                      (NativeRustcX64.Sym.load 1 56 8))
                    (NativeRustcX64.Sym.bin
                      (NativeRustcX64.BinOp.shl)
                      (Width.W64)
                      (NativeRustcX64.Sym.bin
                        (NativeRustcX64.BinOp.shr)
                        (Width.W64)
                        (NativeRustcX64.Sym.load 1 56 8)
                        (NativeRustcX64.Sym.lit 32))
                      (NativeRustcX64.Sym.lit 32))])] }

abbrev v4B.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rcx))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 4)
            (NativeRustcX64.Sym.reg (Reg64.rdx)))),
      true)]
  S := v4B.S0
  stop := NativeRustcX64.Sym.Stop.at 152

abbrev v4B.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rcx))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 4)
            (NativeRustcX64.Sym.reg (Reg64.rdx)))),
      false)]
  S := v4B.S0
  stop := NativeRustcX64.Sym.Stop.at 162

/-- The loop of 4. -/
abbrev v4B : List Leaf := [v4B.L0, v4B.L1]

abbrev remB.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                 (NativeRustcX64.Sym.reg (Reg64.r13))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.and)
                 (Width.W32)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W32)
                   (NativeRustcX64.Sym.un
                     (NativeRustcX64.UnOp.trunc)
                     (Width.W32)
                     (NativeRustcX64.Sym.reg (Reg64.r13)))
                   (NativeRustcX64.Sym.reg (Reg64.rcx)))
                 (NativeRustcX64.Sym.lit 3)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 18446744073709551612)),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 18446744073709551612)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.rcx))
                             (NativeRustcX64.Sym.reg (Reg64.r13)))
                           (NativeRustcX64.Sym.lit 18446744073709551612))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 18446744073709551612)) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev remB.S1 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.add)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.mul)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rcx))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.mul)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.lit 2)))
                     (NativeRustcX64.Sym.lit 8))
                   (NativeRustcX64.Sym.lit 80))),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.and)
                 (Width.W32)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.sub)
                   (Width.W32)
                   (NativeRustcX64.Sym.un
                     (NativeRustcX64.UnOp.trunc)
                     (Width.W32)
                     (NativeRustcX64.Sym.reg (Reg64.r13)))
                   (NativeRustcX64.Sym.reg (Reg64.rcx)))
                 (NativeRustcX64.Sym.lit 3)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addC)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.rcx))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 80))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rcx))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 80)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rcx))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 80)))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.reg (Reg64.rcx))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 80))) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev remB.S2 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.add)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.mul)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rcx))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.mul)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rcx))
                         (NativeRustcX64.Sym.lit 2)))
                     (NativeRustcX64.Sym.lit 8))
                   (NativeRustcX64.Sym.lit 8))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.and)
                   (Width.W32)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.sub)
                     (Width.W32)
                     (NativeRustcX64.Sym.un
                       (NativeRustcX64.UnOp.trunc)
                       (Width.W32)
                       (NativeRustcX64.Sym.reg (Reg64.r13)))
                     (NativeRustcX64.Sym.reg (Reg64.rcx)))
                   (NativeRustcX64.Sym.lit 3))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.mul)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.and)
                     (Width.W32)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.sub)
                       (Width.W32)
                       (NativeRustcX64.Sym.un
                         (NativeRustcX64.UnOp.trunc)
                         (Width.W32)
                         (NativeRustcX64.Sym.reg (Reg64.r13)))
                       (NativeRustcX64.Sym.reg (Reg64.rcx)))
                     (NativeRustcX64.Sym.lit 3))
                   (NativeRustcX64.Sym.lit 2))),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.lit 0),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.lit false),
                 zf := some (NativeRustcX64.SBool.lit true),
                 sf := some (NativeRustcX64.SBool.lit false),
                 of := some (NativeRustcX64.SBool.lit false) },
      mem := [],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev remB.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.and
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612)))
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612))),
      true),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W32)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W32)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W32)
            (NativeRustcX64.Sym.un
              (NativeRustcX64.UnOp.trunc)
              (Width.W32)
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.reg (Reg64.rcx)))
          (NativeRustcX64.Sym.lit 3))
        (NativeRustcX64.Sym.lit 0),
      true)]
  S := remB.S0
  stop := NativeRustcX64.Sym.Stop.at 203

abbrev remB.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.and
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612)))
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612))),
      false),
     (NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W32)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W32)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W32)
            (NativeRustcX64.Sym.un
              (NativeRustcX64.UnOp.trunc)
              (Width.W32)
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.reg (Reg64.rcx)))
          (NativeRustcX64.Sym.lit 3))
        (NativeRustcX64.Sym.lit 0),
      true)]
  S := remB.S1
  stop := NativeRustcX64.Sym.Stop.at 190

abbrev remB.L2 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.cmp
        (NativeRustcX64.CmpOp.eq)
        (Width.W32)
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.and)
          (Width.W32)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.sub)
            (Width.W32)
            (NativeRustcX64.Sym.un
              (NativeRustcX64.UnOp.trunc)
              (Width.W32)
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.reg (Reg64.rcx)))
          (NativeRustcX64.Sym.lit 3))
        (NativeRustcX64.Sym.lit 0),
      false)]
  S := remB.S2
  stop := NativeRustcX64.Sym.Stop.at 175

/-- The remainder. -/
abbrev remB : List Leaf := [remB.L0, remB.L1, remB.L2]

abbrev s1B.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rdx))
                 (NativeRustcX64.Sym.lit 1)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 3)
                 (NativeRustcX64.Sym.reg (Reg64.r8))),
               some (NativeRustcX64.Sym.load 1 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rdi))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 3)
                           (NativeRustcX64.Sym.reg (Reg64.r8)))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rdi))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 3)
                           (NativeRustcX64.Sym.reg (Reg64.r8)))),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rdi))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.lit 3)
                             (NativeRustcX64.Sym.reg (Reg64.r8))))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rdi))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 3)
                           (NativeRustcX64.Sym.reg (Reg64.r8)))) },
      mem := [{ r := 2, off := 0, n := 8, v := NativeRustcX64.Sym.load 1 0 8 }],
      regions := [176, 8, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rsi))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.r8))
                       (NativeRustcX64.Sym.lit 8)),
                   1,
                   0),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdx))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [] }

abbrev s1B.S1 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.sub)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rcx))
                 (NativeRustcX64.Sym.reg (Reg64.r13))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rdx))
                 (NativeRustcX64.Sym.lit 1)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 3)
                 (NativeRustcX64.Sym.reg (Reg64.r8))),
               some (NativeRustcX64.Sym.load 1 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 18446744073709551612)),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 18446744073709551612)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.sub)
                             (Width.W64)
                             (NativeRustcX64.Sym.reg (Reg64.rcx))
                             (NativeRustcX64.Sym.reg (Reg64.r13)))
                           (NativeRustcX64.Sym.lit 18446744073709551612))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rcx))
                           (NativeRustcX64.Sym.reg (Reg64.r13)))
                         (NativeRustcX64.Sym.lit 18446744073709551612)) },
      mem := [{ r := 2, off := 0, n := 8, v := NativeRustcX64.Sym.load 1 0 8 }],
      regions := [176, 8, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rsi))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.r8))
                       (NativeRustcX64.Sym.lit 8)),
                   1,
                   0),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdx))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [] }

abbrev s1B.S2 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rbp))
                 (NativeRustcX64.Sym.bin
                   (NativeRustcX64.BinOp.add)
                   (Width.W64)
                   (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.mul)
                     (Width.W64)
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.add)
                       (Width.W64)
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.add)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rdx))
                         (NativeRustcX64.Sym.lit 1))
                       (NativeRustcX64.Sym.bin
                         (NativeRustcX64.BinOp.mul)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rdx))
                           (NativeRustcX64.Sym.lit 1))
                         (NativeRustcX64.Sym.lit 2)))
                     (NativeRustcX64.Sym.lit 8))
                   (NativeRustcX64.Sym.lit 80))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.reg (Reg64.rdx))
                 (NativeRustcX64.Sym.lit 1)),
               some (NativeRustcX64.Sym.reg (Reg64.rsi)),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 3)
                 (NativeRustcX64.Sym.reg (Reg64.r8))),
               some (NativeRustcX64.Sym.load 1 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addC)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rdx))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.add)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rdx))
                                   (NativeRustcX64.Sym.lit 1))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 80))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.add)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rdx))
                                   (NativeRustcX64.Sym.lit 1))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.bin
                                     (NativeRustcX64.BinOp.add)
                                     (Width.W64)
                                     (NativeRustcX64.Sym.reg (Reg64.rdx))
                                     (NativeRustcX64.Sym.lit 1))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 80)))
                         (NativeRustcX64.Sym.lit 0)),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.rbp))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.mul)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.add)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rdx))
                                   (NativeRustcX64.Sym.lit 1))
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.mul)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.bin
                                     (NativeRustcX64.BinOp.add)
                                     (Width.W64)
                                     (NativeRustcX64.Sym.reg (Reg64.rdx))
                                     (NativeRustcX64.Sym.lit 1))
                                   (NativeRustcX64.Sym.lit 2)))
                               (NativeRustcX64.Sym.lit 8))
                             (NativeRustcX64.Sym.lit 80)))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.addV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.rbp))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.mul)
                             (Width.W64)
                             (NativeRustcX64.Sym.bin
                               (NativeRustcX64.BinOp.add)
                               (Width.W64)
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.add)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.reg (Reg64.rdx))
                                 (NativeRustcX64.Sym.lit 1))
                               (NativeRustcX64.Sym.bin
                                 (NativeRustcX64.BinOp.mul)
                                 (Width.W64)
                                 (NativeRustcX64.Sym.bin
                                   (NativeRustcX64.BinOp.add)
                                   (Width.W64)
                                   (NativeRustcX64.Sym.reg (Reg64.rdx))
                                   (NativeRustcX64.Sym.lit 1))
                                 (NativeRustcX64.Sym.lit 2)))
                             (NativeRustcX64.Sym.lit 8))
                           (NativeRustcX64.Sym.lit 80))) },
      mem := [{ r := 2, off := 0, n := 8, v := NativeRustcX64.Sym.load 1 0 8 }],
      regions := [176, 8, 8],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rsi))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.r8))
                       (NativeRustcX64.Sym.lit 8)),
                   1,
                   0),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdx))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [] }

abbrev s1B.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rdi))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 3)
            (NativeRustcX64.Sym.reg (Reg64.r8)))),
      true)]
  S := s1B.S0
  stop := NativeRustcX64.Sym.Stop.at 175

abbrev s1B.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.and
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612)))
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612))),
      true),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rdi))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 3)
            (NativeRustcX64.Sym.reg (Reg64.r8)))),
      false)]
  S := s1B.S1
  stop := NativeRustcX64.Sym.Stop.at 203

abbrev s1B.L2 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.and
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.ult)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612)))
        (NativeRustcX64.SBool.not
          (NativeRustcX64.SBool.cmp
            (NativeRustcX64.CmpOp.eq)
            (Width.W64)
            (NativeRustcX64.Sym.bin
              (NativeRustcX64.BinOp.sub)
              (Width.W64)
              (NativeRustcX64.Sym.reg (Reg64.rcx))
              (NativeRustcX64.Sym.reg (Reg64.r13)))
            (NativeRustcX64.Sym.lit 18446744073709551612))),
      false),
     (NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.rdi))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 3)
            (NativeRustcX64.Sym.reg (Reg64.r8)))),
      false)]
  S := s1B.S2
  stop := NativeRustcX64.Sym.Stop.at 190

/-- The loop of 1. -/
abbrev s1B : List Leaf := [s1B.L0, s1B.L1, s1B.L2]

abbrev s4B.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 96)
                 (NativeRustcX64.Sym.reg (Reg64.rcx))),
               some (NativeRustcX64.Sym.bin
                 (NativeRustcX64.BinOp.add)
                 (Width.W64)
                 (NativeRustcX64.Sym.lit 4)
                 (NativeRustcX64.Sym.reg (Reg64.rdx))),
               some (NativeRustcX64.Sym.load 1 72 8),
               some (NativeRustcX64.Sym.reg (Reg64.rdi)),
               some (NativeRustcX64.Sym.ptr 0 8),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.ult)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.r13))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 4)
                           (NativeRustcX64.Sym.reg (Reg64.rdx)))),
                 zf := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.eq)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.r13))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 4)
                           (NativeRustcX64.Sym.reg (Reg64.rdx)))),
                 sf := some (NativeRustcX64.SBool.msb
                         (Width.W64)
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.sub)
                           (Width.W64)
                           (NativeRustcX64.Sym.reg (Reg64.r13))
                           (NativeRustcX64.Sym.bin
                             (NativeRustcX64.BinOp.add)
                             (Width.W64)
                             (NativeRustcX64.Sym.lit 4)
                             (NativeRustcX64.Sym.reg (Reg64.rdx))))),
                 of := some (NativeRustcX64.SBool.cmp
                         (NativeRustcX64.CmpOp.subV)
                         (Width.W64)
                         (NativeRustcX64.Sym.reg (Reg64.r13))
                         (NativeRustcX64.Sym.bin
                           (NativeRustcX64.BinOp.add)
                           (Width.W64)
                           (NativeRustcX64.Sym.lit 4)
                           (NativeRustcX64.Sym.reg (Reg64.rdx)))) },
      mem := [{ r := 2, off := 24, n := 8, v := NativeRustcX64.Sym.load 1 72 8 },
              { r := 2, off := 16, n := 8, v := NativeRustcX64.Sym.load 1 48 8 },
              { r := 2, off := 8, n := 8, v := NativeRustcX64.Sym.load 1 24 8 },
              { r := 2, off := 0, n := 8, v := NativeRustcX64.Sym.load 1 0 8 }],
      regions := [176, 80, 32],
      labels := [],
      bounds := [],
      aliases := [(NativeRustcX64.Sym.reg (Reg64.rcx), 1, 72),
                  (NativeRustcX64.Sym.bin
                     (NativeRustcX64.BinOp.add)
                     (Width.W64)
                     (NativeRustcX64.Sym.reg (Reg64.rax))
                     (NativeRustcX64.Sym.bin
                       (NativeRustcX64.BinOp.mul)
                       (Width.W64)
                       (NativeRustcX64.Sym.reg (Reg64.rdx))
                       (NativeRustcX64.Sym.lit 8)),
                   2,
                   0)],
      known := [],
      roRegions := [1],
      vregs := [] }

abbrev s4B.L0 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.r13))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 4)
            (NativeRustcX64.Sym.reg (Reg64.rdx)))),
      true)]
  S := s4B.S0
  stop := NativeRustcX64.Sym.Stop.at 190

abbrev s4B.L1 : Leaf where
  conds :=
    [(NativeRustcX64.SBool.not
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.eq)
          (Width.W64)
          (NativeRustcX64.Sym.reg (Reg64.r13))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.lit 4)
            (NativeRustcX64.Sym.reg (Reg64.rdx)))),
      false)]
  S := s4B.S0
  stop := NativeRustcX64.Sym.Stop.at 203

/-- The unrolled loop of 4. -/
abbrev s4B : List Leaf := [s4B.L0, s4B.L1]

abbrev fail2B.S0 : SState :=
  { regs := [some (NativeRustcX64.Sym.reg (Reg64.rax)),
               some (NativeRustcX64.Sym.reg (Reg64.rbx)),
               some (NativeRustcX64.Sym.reg (Reg64.rcx)),
               some (NativeRustcX64.Sym.reg (Reg64.rdx)),
               some (NativeRustcX64.Sym.reg (Reg64.r15)),
               some (NativeRustcX64.Sym.lit 8),
               some (NativeRustcX64.Sym.ptr 0 0),
               some (NativeRustcX64.Sym.reg (Reg64.rbp)),
               some (NativeRustcX64.Sym.reg (Reg64.r8)),
               some (NativeRustcX64.Sym.reg (Reg64.r9)),
               some (NativeRustcX64.Sym.reg (Reg64.r10)),
               some (NativeRustcX64.Sym.reg (Reg64.r11)),
               some (NativeRustcX64.Sym.reg (Reg64.r12)),
               some (NativeRustcX64.Sym.reg (Reg64.r13)),
               some (NativeRustcX64.Sym.reg (Reg64.r14)),
               some (NativeRustcX64.Sym.reg (Reg64.r15))],
      flags := { cf := some (NativeRustcX64.SBool.flagCF),
                 zf := some (NativeRustcX64.SBool.flagZF),
                 sf := some (NativeRustcX64.SBool.flagSF),
                 of := some (NativeRustcX64.SBool.flagOF) },
      mem := [{ r := 0, off := 0, n := 8, v := NativeRustcX64.Sym.retAddr }],
      regions := [176],
      labels := [],
      bounds := [],
      aliases := [],
      known := [],
      roRegions := [],
      vregs := [] }

abbrev fail2B.L0 : Leaf where
  conds :=
    []
  S := fail2B.S0
  stop := NativeRustcX64.Sym.Stop.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4

/-- `dst`'s failed allocation. -/
abbrev fail2B : List Leaf := [fail2B.L0]

end

end ProverX64V3Clmul.Trace.Append
