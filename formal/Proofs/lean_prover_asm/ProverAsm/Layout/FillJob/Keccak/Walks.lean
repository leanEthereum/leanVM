module

public import ProverAsm.Layout.FillJob.Keccak.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.Cuts

/-!
# `KECCAK`'s block closure: the walks between its cuts (`Layout.FillJob.Keccak.Cuts`)

One walk from each cut but `cP`, the 4-way Keccak-f loop's head, which `Keccak.loop_ok.permute_spec` runs, and `cW`, the
rows' head (the rows' cuts are not here yet). Each ends at cuts, at the calls of `memset`, `memcpy` (through the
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
sym_walk wM1_7 := run code jt cuts (cM1 7).i (cM1 7).S
sym_walk wA7 := run code jt cuts (cA 7).i (cA 7).S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wK0 := run code jt cuts (cK 0).i (cK 0).S
sym_walk wK1 := run code jt cuts (cK 1).i (cK 1).S
sym_walk wK2 := run code jt cuts (cK 2).i (cK 2).S
sym_walk wK3 := run code jt cuts (cK 3).i (cK 3).S
sym_walk wK4 := run code jt cuts (cK 4).i (cK 4).S
sym_walk wK5 := run code jt cuts (cK 5).i (cK 5).S
sym_walk wK6 := run code jt cuts (cK 6).i (cK 6).S
sym_walk wK7 := run code jt cuts (cK 7).i (cK 7).S
sym_walk wK8 := run code jt cuts (cK 8).i (cK 8).S
sym_walk wK9 := run code jt cuts (cK 9).i (cK 9).S
sym_walk wK10 := run code jt cuts (cK 10).i (cK 10).S
sym_walk wK11 := run code jt cuts (cK 11).i (cK 11).S
sym_walk wK12 := run code jt cuts (cK 12).i (cK 12).S
sym_walk wK13 := run code jt cuts (cK 13).i (cK 13).S
sym_walk wK14 := run code jt cuts (cK 14).i (cK 14).S
sym_walk wK15 := run code jt cuts (cK 15).i (cK 15).S
sym_walk wK16 := run code jt cuts (cK 16).i (cK 16).S
sym_walk wK17 := run code jt cuts (cK 17).i (cK 17).S
sym_walk wK18 := run code jt cuts (cK 18).i (cK 18).S
sym_walk wK19 := run code jt cuts (cK 19).i (cK 19).S
sym_walk wK20 := run code jt cuts (cK 20).i (cK 20).S
sym_walk wK21 := run code jt cuts (cK 21).i (cK 21).S
sym_walk wK22 := run code jt cuts (cK 22).i (cK 22).S
sym_walk wK23 := run code jt cuts (cK 23).i (cK 23).S
sym_walk wK24 := run code jt cuts (cK 24).i (cK 24).S
sym_walk wK25 := run code jt cuts (cK 25).i (cK 25).S
sym_walk wK26 := run code jt cuts (cK 26).i (cK 26).S
sym_walk wK27 := run code jt cuts (cK 27).i (cK 27).S
sym_walk wK28 := run code jt cuts (cK 28).i (cK 28).S
sym_walk wK29 := run code jt cuts (cK 29).i (cK 29).S
sym_walk wK30 := run code jt cuts (cK 30).i (cK 30).S
sym_walk wK31 := run code jt cuts (cK 31).i (cK 31).S
sym_walk wKr0 := run code jt cuts (cKr 0).i (cKr 0).S
sym_walk wKr1 := run code jt cuts (cKr 1).i (cKr 1).S
sym_walk wKr2 := run code jt cuts (cKr 2).i (cKr 2).S
sym_walk wKr3 := run code jt cuts (cKr 3).i (cKr 3).S
sym_walk wKr4 := run code jt cuts (cKr 4).i (cKr 4).S
sym_walk wKr5 := run code jt cuts (cKr 5).i (cKr 5).S
sym_walk wKr6 := run code jt cuts (cKr 6).i (cKr 6).S
sym_walk wKr7 := run code jt cuts (cKr 7).i (cKr 7).S
sym_walk wKr8 := run code jt cuts (cKr 8).i (cKr 8).S
sym_walk wKr9 := run code jt cuts (cKr 9).i (cKr 9).S
sym_walk wKr10 := run code jt cuts (cKr 10).i (cKr 10).S
sym_walk wKr11 := run code jt cuts (cKr 11).i (cKr 11).S
sym_walk wKr12 := run code jt cuts (cKr 12).i (cKr 12).S
sym_walk wKr13 := run code jt cuts (cKr 13).i (cKr 13).S
sym_walk wKr14 := run code jt cuts (cKr 14).i (cKr 14).S
sym_walk wKr15 := run code jt cuts (cKr 15).i (cKr 15).S
sym_walk wKr16 := run code jt cuts (cKr 16).i (cKr 16).S
sym_walk wKr17 := run code jt cuts (cKr 17).i (cKr 17).S
sym_walk wKr18 := run code jt cuts (cKr 18).i (cKr 18).S
sym_walk wKr19 := run code jt cuts (cKr 19).i (cKr 19).S
sym_walk wKr20 := run code jt cuts (cKr 20).i (cKr 20).S
sym_walk wKr21 := run code jt cuts (cKr 21).i (cKr 21).S
sym_walk wKr22 := run code jt cuts (cKr 22).i (cKr 22).S
sym_walk wKr23 := run code jt cuts (cKr 23).i (cKr 23).S
sym_walk wKr24 := run code jt cuts (cKr 24).i (cKr 24).S
sym_walk wKr25 := run code jt cuts (cKr 25).i (cKr 25).S
sym_walk wKr26 := run code jt cuts (cKr 26).i (cKr 26).S
sym_walk wKr27 := run code jt cuts (cKr 27).i (cKr 27).S
sym_walk wKr28 := run code jt cuts (cKr 28).i (cKr 28).S
sym_walk wKr29 := run code jt cuts (cKr 29).i (cKr 29).S
sym_walk wKr30 := run code jt cuts (cKr 30).i (cKr 30).S
sym_walk wKr31 := run code jt cuts (cKr 31).i (cKr 31).S

end

end ProverAsm.Layout.FillJob.Keccak
