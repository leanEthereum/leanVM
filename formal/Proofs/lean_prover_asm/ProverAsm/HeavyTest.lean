module

public import ProverAsm.Heavy

/-! `heavy_decide` closes a decidable goal, in either mode; `check-all.sh` reads the axioms of these two theorems. -/

public theorem heavy_decide_sum : (List.range 2000).foldl (· + ·) 0 = 1999000 := by heavy_decide

public theorem heavy_decide_ne : ¬ (List.range 3).sum = 4 := by heavy_decide

/-! `#guard_axioms` passes them in either mode; its filter takes exactly the auxiliary axioms' names. -/

#guard_axioms heavy_decide_sum
#guard_axioms heavy_decide_ne

/-- `pre._native.<tactic>.last`, the tactic's name in two pieces. -/
def auxName (pre : Lean.Name) (tac last : String) : Lean.Name := .str (.str (.str pre "_native") tac) last

#guard heavyAux (auxName (.mkNum `_private.A.B 0 ++ `A.B.t) ("native" ++ "_decide") "ax_11")
#guard heavyAux (auxName `A.t ("native" ++ "_decide") "ax_1_2")
#guard heavyAux (auxName `A.t ("native" ++ "_decide") "ax")
#guard !heavyAux (auxName `A.t ("bv" ++ "_decide") "ax_1")
#guard !heavyAux (auxName `A.t ("native" ++ "_decide") "decl_1")
#guard !heavyAux (auxName `A.t ("native" ++ "_decide") "ax_")
#guard !heavyAux (auxName `A.t ("native" ++ "_decide") "ax_1x")
#guard !heavyAux (auxName .anonymous ("native" ++ "_decide") "ax_1")
#guard !heavyAux `A.extra
