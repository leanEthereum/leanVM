/-
  Guest.Functions.Whir.LqSound

  `level_queries` (a level's cap checked to its root, its opened positions, its repeats, `λ^q`),
  unfolded at a frame map.
-/

module

public import Guest.Functions.Whir.HelperT
public import Guest.Functions.Whir.Loops
public import Guest.Functions.Main.FramesP
import Guest.StmtsAppend
public import Guest.Functions.Whir.DataSpecP
import Mathlib.Tactic.NormNum

/-!
# `level_queries`, unfolded

`lq_unfold`: under a call relation `C` unfolding at the frame map `V`, a call of a
specialization whose body is `lqBody q base folds leaf d cd mu nhs hbits fin` on
`[lam, coefs, hs, queries, zeros, tabs]`, its valuation `σ = V name args rets`: the cap and its
flags (cells `lqCap`, `9`) checked to the root `[σ (lqRoot base), σ (lqRoot base + 1)]`
(`verify_merkle_cap__L{cd}`); the `opening_queries` call on `[cap·g^(2^(cd+1)), flags·g^(2^cd),
coefs, queries, tabs, g^iters, odd_g, g^(q - 1), zeros]` (the hinted counts at `lqItersG`,
`lqOddG base`, which is the constant `1` past level 0); the `level_repeats` call on the queries,
`g^q / g^D` and `g^(q - 1)`, `g^D` the distinct positions' count (`lqDistinct base`:
`(g^iters)^2·odd_g` at level 0, `g^iters` deeper); at the final level the `final_folds` call on
the queries, `hs` and `g^q`; and the returns `[root_0, root_1, lam^q]`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

variable {P : Program} {rd : Reader}

private theorem hint_holds {σ : Val} (h : Hint) : (Atom.hint h).Holds rd σ ↔ True := Iff.rfl

theorem lqBodyA_flat (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqBodyA q base folds leaf d cd mu nhs hbits fin).all Stmt.flat = true := by
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [lqBodyA, lqHead, lqCalls, hb, hfin, osHeap, Stmt.flat, osPowSteps_flat]

/-- **`level_queries`, unfolded at `V`.** -/
theorem lq_unfold {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V) {name : FnId}
    {q base folds leaf d cd mu nhs hbits fin : ℕ}
    (hf : FnIsP P name (osParams 6) (lqBody q base folds leaf d cd mu nhs hbits fin))
    (hq1 : q < u128Bound) (hc1 : 2 ^ (cd + 1) < u128Bound)
    (hq : digitsVal (osPowDigits q) 1 = q)
    {args rets : List E} (hc : C name args rets) :
    let σ := V name args rets
    (∀ i < 6, σ (.n i) = args.getD i 0) ∧
      C (merkleCapName cd) [σ (.n lqCap), σ (.n 9)]
        [σ (.n (lqRoot base)), σ (.n (lqRoot base + 1))] ∧
      σ (.n (lqCapL base)) = σ (.n lqCap) * gen ^ 2 ^ (cd + 1) ∧
      σ (.n (lqFlagsL base)) = σ (.n 9) * gen ^ 2 ^ cd ∧
      σ (.n (lqLast base)) = gen ^ (q - 1) ∧
      σ (.n (lqDistinct base)) =
        (if base = 1 then σ (.n lqItersG) * σ (.n lqItersG) * σ (.n (lqOddG base))
          else σ (.n lqItersG)) ∧
      (base ≠ 1 → σ (.n (lqOddG base)) = 1) ∧
      C (oqName base folds leaf (d - cd))
        [σ (.n (lqCapL base)), σ (.n (lqFlagsL base)), args.getD 1 0, args.getD 3 0, args.getD 5 0,
          σ (.n lqItersG), σ (.n (lqOddG base)), σ (.n (lqLast base)), args.getD 4 0] [] ∧
      gen ^ q = σ (.n (lqAll base + 1)) * σ (.n (lqDistinct base)) ∧
      C levelRepeatsName [args.getD 3 0, σ (.n (lqAll base + 1)), gen ^ (q - 1)] [] ∧
      (fin = 1 → C (finalFoldsName mu nhs hbits) [args.getD 3 0, args.getD 2 0, gen ^ q] []) ∧
      rets = [σ (.n (lqRoot base)), σ (.n (lqRoot base + 1)), args.getD 0 0 ^ q] := by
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
  have hq' : q - 1 < u128Bound := lt_of_le_of_lt (Nat.sub_le _ _) hq1
  have hc2 : 2 ^ cd < u128Bound :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ cd)) hc1
  rw [hb, lqBody, holdsList_flat_ret _ (lqBodyA_flat _ _ _ _ _ _ _ _ _ _)] at hh
  obtain ⟨hok, hret⟩ := hh
  simp only [lqBodyA, allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hhead⟩, hcalls⟩, hcp⟩, hpw⟩, hk⟩ := hok
  have hpow := osPowSteps_val (rd := rd) 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2) 1
    (by rw [pow_one]) hpw
  rw [hq, ha 0 (by decide)] at hpow
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_copy, osCp] at hcp hk
  -- the calls: the opened positions, the repeats, the final level's checks
  have hcalls' : C (oqName base folds leaf (d - cd))
        [σ (.n (lqCapL base)), σ (.n (lqFlagsL base)), args.getD 1 0, args.getD 3 0, args.getD 5 0,
          σ (.n lqItersG), σ (.n (lqOddG base)), σ (.n (lqLast base)), args.getD 4 0] [] ∧
      gen ^ q = σ (.n (lqAll base + 1)) * σ (.n (lqDistinct base)) ∧
      σ (.n (lqAll base + 2)) = gen ^ (q - 1) ∧
      C levelRepeatsName [args.getD 3 0, σ (.n (lqAll base + 1)), σ (.n (lqAll base + 2))] [] ∧
      (fin = 1 → C (finalFoldsName mu nhs hbits) [args.getD 3 0, args.getD 2 0, gen ^ q] []) := by
    simp only [lqCalls, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
      holds_const, holds_mul, osCst, osMul, List.map_cons, List.map_nil] at hcalls
    obtain ⟨⟨hoq, ce, me, ce2, hrep⟩, hfin⟩ := hcalls
    rw [ha 1 (by decide), ha 3 (by decide), ha 5 (by decide), ha 4 (by decide)] at hoq
    rw [ha 3 (by decide)] at hrep
    refine ⟨hoq, by rw [← me, ce, gw_eq hq1], by rw [ce2, gw_eq hq'], hrep, fun h1 ↦ ?_⟩
    simp only [h1, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
      holds_const, List.map_cons, List.map_nil] at hfin
    obtain ⟨c3, hff⟩ := hfin
    rwa [c3, gw_eq hq1, ha 3 (by decide), ha 2 (by decide)] at hff
  obtain ⟨hoq, hall, hl2, hrep, hfin⟩ := hcalls'
  rw [hl2] at hrep
  have hrets : rets = [σ (.n (lqRoot base)), σ (.n (lqRoot base + 1)), args.getD 0 0 ^ q] := by
    rw [← hret]
    simp only [List.map_cons, List.map_nil]
    rw [show lqAll base + 4 + fin = lqAll base + 3 + fin + 1 by omega,
      show lqAll base + 5 + fin + osPowLen q = lqAll base + 3 + fin + 2 + osPowLen q by omega,
      hcp.1, hcp.2, hk, hpow]
  -- the head, by the base
  by_cases hb1 : base = 1
  · subst hb1
    simp only [lqHead, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
      hint_holds, true_and, holds_const, holds_mul, osCst, osMul, List.map_cons, List.map_nil]
      at hhead
    obtain ⟨m12, m13, -, -, hvm, c16, m17, c18, m19, c20⟩ := hhead
    simp only [lqRoot, lqCapL, lqFlagsL, lqLast, lqDistinct, lqOddG, ↓reduceIte] at hoq hall hrets ⊢
    exact ⟨ha, hvm, by rw [m17, c16, gw_eq hc1], by rw [m19, c18, gw_eq hc2], by
      rw [c20, gw_eq hq'], by rw [m13, m12], fun h ↦ absurd rfl h, hoq, hall, hrep, hfin, hrets⟩
  · simp only [lqHead, hb1, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
      hint_holds, true_and, holds_const, holds_mul, osCst, osMul, List.map_cons, List.map_nil]
      at hhead
    obtain ⟨-, -, hvm, c13, m14, c15, m16, c17, c18⟩ := hhead
    simp only [lqRoot, lqCapL, lqFlagsL, lqLast, lqDistinct, lqOddG, hb1, ↓reduceIte] at hoq hall hrets ⊢
    exact ⟨ha, hvm, by rw [m14, c13, gw_eq hc1], by rw [m16, c15, gw_eq hc2], by
      rw [c18, gw_eq hq'], trivial, fun _ ↦ by rw [c17, gw_eq (by decide : 0 < u128Bound), pow_zero],
      hoq, hall, hrep, hfin, hrets⟩

end
end LeanVM.Guest.Functions.Whir
