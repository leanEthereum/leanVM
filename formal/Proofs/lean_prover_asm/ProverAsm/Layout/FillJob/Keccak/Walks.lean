module

public import ProverAsm.Layout.FillJob.Keccak.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.Cuts

/-!
# `KECCAK`'s block closure: the walks between its cuts (`Layout.FillJob.Keccak.Cuts`)

One walk from each cut before the rows' (`Keccak.RowWalks*`) but `cP`, the 4-way Keccak-f loop's head, which
`Keccak.loop_ok.permute_spec` runs. Each ends at cuts, at the calls of `memset`, `memcpy` (through the
GOT) and `keccak_f`, or at the calls of `panic_bounds_check` (a lane's index out of the input lanes).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wM0 := run code jt cuts cM0.i cM0.S
sym_walk wG0 := run code jt cuts (cG 0).i (cG 0).S
sym_walk wG1 := run code jt cuts (cG 1).i (cG 1).S
sym_walk wG2 := run code jt cuts (cG 2).i (cG 2).S
sym_walk wG3 := run code jt cuts (cG 3).i (cG 3).S
sym_walk wG4 := run code jt cuts (cG 4).i (cG 4).S
sym_walk wG5 := run code jt cuts (cG 5).i (cG 5).S
sym_walk wG6 := run code jt cuts (cG 6).i (cG 6).S
sym_walk wG7 := run code jt cuts (cG 7).i (cG 7).S
sym_walk wG8 := run code jt cuts (cG 8).i (cG 8).S
sym_walk wG9 := run code jt cuts (cG 9).i (cG 9).S
sym_walk wG10 := run code jt cuts (cG 10).i (cG 10).S
sym_walk wG11 := run code jt cuts (cG 11).i (cG 11).S
sym_walk wG12 := run code jt cuts (cG 12).i (cG 12).S
sym_walk wG13 := run code jt cuts (cG 13).i (cG 13).S
sym_walk wG14 := run code jt cuts (cG 14).i (cG 14).S
sym_walk wG15 := run code jt cuts (cG 15).i (cG 15).S
sym_walk wG16 := run code jt cuts (cG 16).i (cG 16).S
sym_walk wG17 := run code jt cuts (cG 17).i (cG 17).S
sym_walk wG18 := run code jt cuts (cG 18).i (cG 18).S
sym_walk wG19 := run code jt cuts (cG 19).i (cG 19).S
sym_walk wG20 := run code jt cuts (cG 20).i (cG 20).S
sym_walk wG21 := run code jt cuts (cG 21).i (cG 21).S
sym_walk wG22 := run code jt cuts (cG 22).i (cG 22).S
sym_walk wG23 := run code jt cuts (cG 23).i (cG 23).S
sym_walk wG24 := run code jt cuts (cG 24).i (cG 24).S
sym_walk wG25 := run code jt cuts (cG 25).i (cG 25).S
sym_walk wG26 := run code jt cuts (cG 26).i (cG 26).S
sym_walk wG27 := run code jt cuts (cG 27).i (cG 27).S
sym_walk wG28 := run code jt cuts (cG 28).i (cG 28).S
sym_walk wG29 := run code jt cuts (cG 29).i (cG 29).S
sym_walk wG30 := run code jt cuts (cG 30).i (cG 30).S
sym_walk wG31 := run code jt cuts (cG 31).i (cG 31).S
sym_walk wG32 := run code jt cuts (cG 32).i (cG 32).S
sym_walk wL0 := run code jt cuts (cL 0).i (cL 0).S
sym_walk wL1 := run code jt cuts (cL 1).i (cL 1).S
sym_walk wL2 := run code jt cuts (cL 2).i (cL 2).S
sym_walk wL3 := run code jt cuts (cL 3).i (cL 3).S
sym_walk wL4 := run code jt cuts (cL 4).i (cL 4).S
sym_walk wL5 := run code jt cuts (cL 5).i (cL 5).S
sym_walk wL6 := run code jt cuts (cL 6).i (cL 6).S
sym_walk wL7 := run code jt cuts (cL 7).i (cL 7).S
sym_walk wL8 := run code jt cuts (cL 8).i (cL 8).S
sym_walk wL9 := run code jt cuts (cL 9).i (cL 9).S
sym_walk wL10 := run code jt cuts (cL 10).i (cL 10).S
sym_walk wL11 := run code jt cuts (cL 11).i (cL 11).S
sym_walk wL12 := run code jt cuts (cL 12).i (cL 12).S
sym_walk wL13 := run code jt cuts (cL 13).i (cL 13).S
sym_walk wL14 := run code jt cuts (cL 14).i (cL 14).S
sym_walk wL15 := run code jt cuts (cL 15).i (cL 15).S
sym_walk wL16 := run code jt cuts (cL 16).i (cL 16).S
sym_walk wL17 := run code jt cuts (cL 17).i (cL 17).S
sym_walk wL18 := run code jt cuts (cL 18).i (cL 18).S
sym_walk wL19 := run code jt cuts (cL 19).i (cL 19).S
sym_walk wL20 := run code jt cuts (cL 20).i (cL 20).S
sym_walk wL21 := run code jt cuts (cL 21).i (cL 21).S
sym_walk wL22 := run code jt cuts (cL 22).i (cL 22).S
sym_walk wL23 := run code jt cuts (cL 23).i (cL 23).S
sym_walk wL24 := run code jt cuts (cL 24).i (cL 24).S
sym_walk wL25 := run code jt cuts (cL 25).i (cL 25).S
sym_walk wL26 := run code jt cuts (cL 26).i (cL 26).S
sym_walk wL27 := run code jt cuts (cL 27).i (cL 27).S
sym_walk wL28 := run code jt cuts (cL 28).i (cL 28).S
sym_walk wL29 := run code jt cuts (cL 29).i (cL 29).S
sym_walk wL30 := run code jt cuts (cL 30).i (cL 30).S
sym_walk wL31 := run code jt cuts (cL 31).i (cL 31).S
sym_walk wC1 := run code jt cuts cC1.i cC1.S
sym_walk wGr0 := run code jt cuts (cGr 0).i (cGr 0).S
sym_walk wM1_0 := run code jt cuts (cM1 0).i (cM1 0).S
sym_walk wA0 := run code jt cuts (cA 0).i (cA 0).S
sym_walk wGr1 := run code jt cuts (cGr 1).i (cGr 1).S
sym_walk wM1_1 := run code jt cuts (cM1 1).i (cM1 1).S
sym_walk wA1 := run code jt cuts (cA 1).i (cA 1).S
sym_walk wGr2 := run code jt cuts (cGr 2).i (cGr 2).S
sym_walk wM1_2 := run code jt cuts (cM1 2).i (cM1 2).S
sym_walk wA2 := run code jt cuts (cA 2).i (cA 2).S
sym_walk wGr3 := run code jt cuts (cGr 3).i (cGr 3).S
sym_walk wM1_3 := run code jt cuts (cM1 3).i (cM1 3).S
sym_walk wA3 := run code jt cuts (cA 3).i (cA 3).S
sym_walk wGr4 := run code jt cuts (cGr 4).i (cGr 4).S
sym_walk wM1_4 := run code jt cuts (cM1 4).i (cM1 4).S
sym_walk wA4 := run code jt cuts (cA 4).i (cA 4).S
sym_walk wGr5 := run code jt cuts (cGr 5).i (cGr 5).S
sym_walk wM1_5 := run code jt cuts (cM1 5).i (cM1 5).S
sym_walk wA5 := run code jt cuts (cA 5).i (cA 5).S
sym_walk wGr6 := run code jt cuts (cGr 6).i (cGr 6).S
sym_walk wM1_6 := run code jt cuts (cM1 6).i (cM1 6).S
sym_walk wA6 := run code jt cuts (cA 6).i (cA 6).S
sym_walk wGr7 := run code jt cuts (cGr 7).i (cGr 7).S
sym_walk wGr8 := run code jt cuts (cGr 8).i (cGr 8).S
sym_walk wM1_7 := run code jt cuts (cM1 7).i (cM1 7).S
sym_walk wA7 := run code jt cuts (cA 7).i (cA 7).S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wK := run code jt cuts cK.i cK.S
sym_walk wKr := run code jt cuts cKr.i cKr.S

end

end ProverAsm.Layout.FillJob.Keccak
