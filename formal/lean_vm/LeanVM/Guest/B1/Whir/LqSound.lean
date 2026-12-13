/-
  LeanVM.Guest.B1.Whir.LqSound

  `level_queries` (a level's cap checked to its root, its queries opened, `λ^q`), unfolded at a
  frame map.
-/

module

public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Main.FramesP
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.DataSpecP
import Mathlib.Tactic.NormNum

/-!
# `level_queries`, unfolded

`lq_consts`: where a specialization's body holds, the counts and the last query's word it hands `opening_queries`,
constants of the body. `lq_unfold`: under a call relation `C` unfolding at the frame map `V`, a call of a
specialization whose body is `lqBody q base folds leaf d cd mu nhs hbits fin` on
`[lam, coefs, hs, queries, zeros, tabs]`, its valuation `σ = V name args rets`: the cap and its
flags (cells `lqCap`, `9`) checked to the root `[σ lqRoot, σ (lqRoot + 1)]`
(`verify_merkle_cap__L{cd}`); the `opening_queries` call on `[cap·g^(2^(cd+1)), flags·g^(2^cd),
coefs, queries, tabs, g^iters, g^odd, g^(q - 1), zeros]`, `iters` and `odd` the constants
`lqIters q base`, `lqOdd q base`; at the final level the `final_folds` call on the queries, `hs`
and `g^q`; and the returns `[root_0, root_1, lam^q]`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

theorem lqBodyA_flat (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqBodyA q base folds leaf d cd mu nhs hbits fin).all Stmt.flat = true := by
  by_cases hfin : fin = 1 <;>
    simp [lqBodyA, lqCalls, hfin, osHeap, Stmt.flat, osPowSteps_flat]

/-- **The words `level_queries` hands `opening_queries`**: where its body holds at `σ`, the count of iterations, the
odd count and the last query's word, constants of the body. -/
theorem lq_consts {C : CallRel} {rd : Reader} {σ : Val} {q base folds leaf d cd mu nhs hbits fin : ℕ}
    {rets : List E} (hq : q < u128Bound)
    (hb : Stmt.HoldsList C rd σ (lqBody q base folds leaf d cd mu nhs hbits fin) False (· = rets)) :
    σ (.n lqItersG) = gen ^ lqIters q base ∧ σ (.n lqOddG) = gen ^ lqOdd q base ∧
      σ (.n lqLast) = gen ^ (q - 1) := by
  rw [lqBody, holdsList_flat_ret _ (lqBodyA_flat _ _ _ _ _ _ _ _ _ _)] at hb
  have hc : ∀ k e, osCst k e ∈ lqBodyA q base folds leaf d cd mu nhs hbits fin → σ (.n k) = e :=
    fun k e he ↦ by
      have h := hb.1 _ he
      rwa [osCst, stmtOk_atom, holds_const] at h
  have hit : lqIters q base < u128Bound :=
    lt_of_le_of_lt (by unfold lqIters; split_ifs <;> omega) hq
  have hod : lqOdd q base < u128Bound :=
    lt_of_le_of_lt (by unfold lqOdd; split_ifs <;> omega) (by decide : 2 < u128Bound)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc lqItersG (gw (lqIters q base)) (by simp [lqBodyA, lqCalls]),
      gw_eq hit]
  · rw [hc lqOddG (gw (lqOdd q base)) (by simp [lqBodyA, lqCalls]), gw_eq hod]
  · rw [hc lqLast (gw (q - 1)) (by simp [lqBodyA, lqCalls]),
      gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) hq)]

/-- **`level_queries`, unfolded at `V`.** -/
theorem lq_unfold {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V) {name : FnId}
    {q base folds leaf d cd mu nhs hbits fin : ℕ}
    (hf : FnIsP P name (osParams 6) (lqBody q base folds leaf d cd mu nhs hbits fin))
    (hq1 : q < u128Bound) (hc1 : 2 ^ (cd + 1) < u128Bound)
    (hq : digitsVal (osPowDigits q) 1 = q)
    {args rets : List E} (hc : C name args rets) :
    let σ := V name args rets
    (∀ i < 6, σ (.n i) = args.getD i 0) ∧
      C (merkleCapName cd) [σ (.n lqCap), σ (.n 9)] [σ (.n lqRoot), σ (.n (lqRoot + 1))] ∧
      σ (.n lqCapL) = σ (.n lqCap) * gen ^ 2 ^ (cd + 1) ∧
      σ (.n lqFlagsL) = σ (.n 9) * gen ^ 2 ^ cd ∧
      σ (.n lqItersG) = gen ^ lqIters q base ∧ σ (.n lqOddG) = gen ^ lqOdd q base ∧
      σ (.n lqLast) = gen ^ (q - 1) ∧
      C (oqName base folds leaf (d - cd))
        [σ (.n lqCapL), σ (.n lqFlagsL), args.getD 1 0, args.getD 3 0, args.getD 5 0,
          σ (.n lqItersG), σ (.n lqOddG), σ (.n lqLast), args.getD 4 0] [] ∧
      (fin = 1 → C (finalFoldsName mu nhs hbits) [args.getD 3 0, args.getD 2 0, gen ^ q] []) ∧
      rets = [σ (.n lqRoot), σ (.n (lqRoot + 1)), args.getD 0 0 ^ q] := by
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', hp, hh⟩ := hU name args rets hc
  rw [hfind] at hf'
  cases hf'
  intro σ
  have hσ : V name args rets = σ := rfl
  rw [hσ] at hh
  rw [hps, hσ] at hp
  have ha : ∀ i < 6, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  have hcs := lq_consts hq1 (by rw [← hb]; exact hh)
  have hc2 : 2 ^ cd < u128Bound :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ cd)) hc1
  rw [hb, lqBody, holdsList_flat_ret _ (lqBodyA_flat _ _ _ _ _ _ _ _ _ _)] at hh
  obtain ⟨hok, hret⟩ := hh
  simp only [lqBodyA, allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hcalls⟩, hcp⟩, hpw⟩, hk⟩ := hok
  have hpow := osPowSteps_val (rd := rd) 0 (osPowDigits q) 0 (19 + fin + 2) 1 (by rw [pow_one]) hpw
  rw [hq, ha 0 (by decide)] at hpow
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_copy, osCp] at hcp hk
  simp only [lqCalls, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
    holds_const, holds_mul, osCst, osMul, List.map_cons, List.map_nil] at hcalls
  obtain ⟨⟨hvm, c12, m13, c14, m15, -, -, -, hoq⟩, hfin⟩ := hcalls
  rw [ha 1 (by decide), ha 3 (by decide), ha 5 (by decide), ha 4 (by decide)] at hoq
  refine ⟨ha, hvm, by rw [m13, c12, gw_eq hc1], by rw [m15, c14, gw_eq hc2], hcs.1, hcs.2.1, hcs.2.2, hoq,
    fun h1 ↦ ?_, ?_⟩
  · simp only [h1, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
      holds_const, List.map_cons, List.map_nil] at hfin
    obtain ⟨c3, hff⟩ := hfin
    rwa [c3, gw_eq hq1, ha 3 (by decide), ha 2 (by decide)] at hff
  · rw [← hret]
    simp only [List.map_cons, List.map_nil]
    rw [show 20 + fin = 19 + fin + 1 by omega,
      show 21 + fin + osPowLen q = 19 + fin + 2 + osPowLen q by omega, hcp.1, hcp.2, hk, hpow]

end
end LeanVM.Guest.B1.Whir
