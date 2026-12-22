module

public import ProverX64V3Clmul.KeccakGkr.Prove.WalksShape
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksPoint
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksClaim
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksShape
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksPoint
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksClaim
public meta import ProverAsm.Heavy

/-!
# `Witness::prove`'s edges (x86-64)

The checks of the walks' leaves against the cuts they reach (`edgeOkF`, `callOk2`), up to
`slot_weights`' return. The leaves not checked are the stop calls (`stopSites`) and those whose
conditions the shape excludes (`depth > 24`, a point of no element, a reserve past the
capacity), which the steps rule out from their facts.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- A register of a leaf, `0` if unknown. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The frame's whole range: what the walks may write. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, 2008)]

/-- `depth`, `n_log`, AX before the first division. -/
def σ32 : List (Nat × Sym) :=
  [(30, .load 2 72 8), (31, .load 2 64 8), (57, regOf wEntry.S2 .rax)]

/-- AX before the second division. -/
def σ54 : List (Nat × Sym) := [(58, regOf w33.S1 .rax)]

/-- The segment's `Vec`, written by `sample_vec`. -/
def segRes : List (Nat × Nat × Nat) := [(0, 488, 35), (0, 496, 36), (0, 504, 37)]

/-- `sample_vec`'s ranges: its `Vec` and the transcript. -/
def segClim : List (Nat × Nat × Nat) := [(0, 488, 512), (3, 0, 288)]

/-- The point's length and `output.instance`'s pointer. -/
def σ94 : List (Nat × Sym) := [(40, lenS), (41, .load 4 8 8)]

/-- The weights' length and pointer. -/
def σ156 : List (Nat × Sym) := [(44, .load 4 40 8), (45, .load 4 32 8)]

/-- `mu[0]`. -/
def σ218 : List (Nat × Sym) := [(48, .load 8 16 8), (49, .load 8 0 8), (50, .load 8 8 8)]

/-- `eq`'s `Vec`, written by `eq_table`. -/
def eqRes : List (Nat × Nat × Nat) := [(0, 512, 51), (0, 520, 52), (0, 528, 53)]

/-- `slot_weights`' `Vec`. -/
def swRes : List (Nat × Nat × Nat) := [(0, 208, 60), (0, 216, 61), (0, 224, 62)]

end

public section

theorem e32 : edgeOkF 18 σ32 entryC c32 8 wEntry.S2 lim0 = true := by heavy_decide
theorem e54 : edgeOkF 18 σ54 c33 c54 8 w33.S1 lim0 = true := by heavy_decide
theorem e64a : callOk2 [] [] segRes c33 c64 8 w33.S2 lim0 segClim [] = true := by heavy_decide
theorem e64b : callOk2 [] [] segRes c55 c64 8 w55.S0 lim0 segClim [] = true := by heavy_decide
theorem e94 : callOk2 σ94 [(.rax, 38)] [] c64 c94 8 w64.S2 lim0 [] [] = true := by heavy_decide
theorem e104 : edgeOkF 18 [(39, .var 40)] c94 c104 8 w94.S0 lim0 = true := by heavy_decide
theorem e125a : edgeOkF 18 [] c104 c125 8 w104.S1 lim0 = true := by heavy_decide
theorem e124 : callOk2 [] [] [] c104 c124 8 w104.S2 lim0 [] [] = true := by heavy_decide
theorem e125b : edgeOkF 18 [] c124 c125 8 w124.S0 lim0 = true := by heavy_decide
theorem e144a : edgeOkF 18 [] c125 c144 8 w125.S1 lim0 = true := by heavy_decide
theorem e143 : callOk2 [] [] [] c125 c143 8 w125.S2 lim0 [] [] = true := by heavy_decide
theorem e144b : edgeOkF 18 [] c143 c144 8 w143.S0 lim0 = true := by heavy_decide
theorem e170a : edgeOkF 18 [(43, .lit 8), (44, .load 4 40 8)] c144 c170 8 w144.S0 lim0 = true := by
  heavy_decide
theorem e156 : callOk2 σ156 [(.rax, 43)] [] c144 c156 8 w144.S1 lim0 [] [] = true := by heavy_decide
theorem e163 : callOk2 [] [] [] c156 c163 8 w156.S1 lim0 [] [] = true := by heavy_decide
theorem e170b : edgeOkF 18 [] c163 c170 8 w163.S0 lim0 = true := by heavy_decide
theorem e181 : edgeOkF 18 [(59, regOf w170.S0 .rax)] c170 c181 8 w170.S0 lim0 = true := by
  heavy_decide
theorem e199a : callOk2 [] [(.rax, 47)] [] c170 c199 8 w170.S3 lim0 [] [] = true := by heavy_decide
theorem e199b : callOk2 [] [(.rax, 47)] [] c182 c199 8 w182.S2 lim0 [] [] = true := by heavy_decide
theorem e207 : callOk2 [] [] [] c199 c207 9 w199.S1 lim0 [(8, 0, 384)] [] = true := by heavy_decide
theorem e218 : callOk2 σ218 [] [] c207 c218 9 w207.S0 lim0 [(0, 592, 952)] [] = true := by heavy_decide
theorem e220 : callOk2 [] [] [] c218 c220 8 w218.S0 lim0 [] [] = true := by heavy_decide
theorem e227 : callOk2 [] [] [] c220 c227 8 w220.S0 lim0 [(0, 1600, 1960)] [] = true := by heavy_decide
theorem e244 : callOk2 [] [] eqRes c227 c244 8 w227.S0 lim0 [(0, 512, 536)] [] = true := by heavy_decide
theorem e252 : edgeOkF 18 [(54, .load 4 56 8), (55, .load 4 64 8)] c244 c252 8 w244.S1 lim0 = true := by
  heavy_decide
theorem e267 : callOk2 [] [] swRes c253 c267 8 w253.S0 lim0 [(0, 208, 232)] [] = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
