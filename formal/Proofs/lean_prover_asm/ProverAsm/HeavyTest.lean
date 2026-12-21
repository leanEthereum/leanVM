module

public import ProverAsm.Heavy

/-! `heavy_decide` closes a decidable goal, in either mode; `check-all.sh` reads the axioms of these two theorems. -/

public theorem heavy_decide_sum : (List.range 2000).foldl (· + ·) 0 = 1999000 := by heavy_decide

public theorem heavy_decide_ne : ¬ (List.range 3).sum = 4 := by heavy_decide
