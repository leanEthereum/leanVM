/-
  LeanVM.Guest.Compiled.Obl.Lq

  The obligations of `level_queries`' specializations: their call of `opening_queries` gets the
  walk's precondition from their own, with `N = g^n` and `odd_g = g^odd`.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestU
public import LeanVM.Guest.B1.Opening.QueriesWalk

/-!
# `level_queries`

`level_queries__L{q}_L{base}_…_L{d}_L{cd}_…` (six parameters) calls its `opening_queries`
specialization, keyed by the path depth `pd = d - cd`, at statement `i` on `[…, win_ptrs, g^n,
g^odd]`, `win_ptrs` its argument `5`, the two others constants set before the call. Its
precondition (`XSpec.lq n odd base d cd`) is `OqMainWins` on `win_ptrs` at `g^n`, from which B1
gives the callee's (`XSpec.main pd base`): deeper the walk from `1` (`winWalkP_of_mainWins`), at
level `0` `OqStartP` for `odd` (`oqStartP_of_mainWins`). `lqOk` decides the shape, `lq_obl` gives
`OblFn`.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol.Verifier LeanVM.Core.Value

@[expose] public section

/-- The numbers of a walk `level_queries` hands `opening_queries`: an odd first query only at level
`0` and then with a query left for the loop or the odd one, `n` below the order of `g`. -/
def lqNumsOk (n odd base : ℕ) : Bool :=
  if base = 1 then decide (odd < 2) && decide (odd = 1 ∨ 0 < n) && decide (n < 2 ^ 64 - 1)
  else decide (odd = 0) && decide (base = 0)

/-- The call of the walk at statement `i`: `main` on `[…, win_ptrs, g^n, g^odd]`. -/
def lqCallOk (pre : List Stmt) (n odd : ℕ) (main : String) : List Stmt → Bool
  | .call f args _ :: _ =>
      decide (f = main) && decide (9 ≤ args.length) && decide (args.getD 6 default = .n 5) &&
        gpConst pre (args.getD 7 default) n && gpConst pre (args.getD 8 default) odd
  | _ => false

/-- **A `level_queries` specialization's decided check**: function `g` is named `name`, has six
parameters, its table entry is `lq n odd base d cd` and its callee's `main (d - cd) base`, its
statements before `i` return nowhere, statement `i` calls the walk, and the analysis accepts it
with the call as a site. -/
def lqOkF (g : Fn) (name main : String) (i : ℕ) : Bool :=
  match xSpecOf name with
  | some (.lq n odd base d cd) =>
      decide (g.name = name) && decide (g.params = (List.range 6).map V.n) &&
        (guestTab.sig name).ext && decide (xSpecOf main = some (.main (d - cd) base)) &&
        lqNumsOk n odd base && Stmt.noRetList (g.body.take i) &&
        lqCallOk (g.body.take i) n odd main (g.body.drop i) && chkFnX guestTab [] [i] g
  | _ => false

/-- `lqOkF` of function `j`. -/
noncomputable def lqOk (j : ℕ) (name main : String) (i : ℕ) : Bool :=
  lqOkF (coreProgram.getD j default) name main i

theorem lqCallOk_spec {pre : List Stmt} {n odd : ℕ} {main : String} {l : List Stmt}
    (h : lqCallOk pre n odd main l = true) :
    ∃ args rets r, l = .call main args rets :: r ∧ 9 ≤ args.length ∧ args.getD 6 default = .n 5 ∧
      gpConst pre (args.getD 7 default) n = true ∧ gpConst pre (args.getD 8 default) odd = true := by
  unfold lqCallOk at h
  split at h
  · rename_i f args rets r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, hlen⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨args, rets, r, rfl, hlen, h6, h7, h8⟩
  · exact absurd h (by simp)

/-- **The callee's walk from `level_queries`' windows.** -/
theorem lq_main {rd : Reader} {n odd base d cd : ℕ} {t u : E} (hnums : lqNumsOk n odd base = true)
    (hu : u = gen ^ odd) (h : OqMainWins rd d cd odd base t (gen ^ n)) :
    MainWalk rd (d - cd) base t (gen ^ n) u := by
  unfold MainWalk
  by_cases hb : base = 1
  · subst hb
    simp only [lqNumsOk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hnums
    obtain ⟨⟨ho, hq⟩, hn⟩ := hnums
    simp only [↓reduceIte]
    exact ⟨odd, hu, oqStartP_of_mainWins h hq hn ho⟩
  · simp only [lqNumsOk, hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hnums
    obtain ⟨rfl, rfl⟩ := hnums
    simp only [show ¬ (0 : ℕ) = 1 from by decide, ↓reduceIte]
    exact winWalkP_of_mainWins h

/-- **A `level_queries` specialization's obligations**, from its decided check. -/
theorem lq_obl {j : ℕ} {name main : String} {i : ℕ} (hok : lqOk j name main i = true) :
    OblFn (coreProgram.getD j default) := by
  unfold lqOk lqOkF at hok
  split at hok
  case h_2 => exact absurd hok (by simp)
  rename_i n odd base d cd hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hp⟩, he⟩, hxm⟩, hnums⟩, hnr⟩, hcall⟩, hc⟩ := hok
  obtain ⟨args, rets, r, hi, hlen, h6, h7, h8⟩ := lqCallOk_spec hcall
  apply oblFn_of_chkX hc (fun _ _ _ _ _ _ _ p hp => absurd hp List.not_mem_nil)
  intro κ L _ _ C σ _ hpre i' hi' st ss hd hl
  simp only [List.mem_singleton] at hi'
  subst hi'
  have own := own_spec hpre (by rw [hn]; exact he) (by rw [hn]; exact hx)
  rw [hp] at own
  simp only [XSpec.Holds, getD_range_map (by norm_num : 5 < 6)] at own
  rw [hi] at hd
  obtain ⟨rfl, -⟩ := List.cons.inj hd
  intro _ sp hsp
  rw [hxm] at hsp
  obtain rfl := (Option.some.inj hsp).symm
  simp only [XSpec.Holds]
  rw [getD_map_lt (by omega), getD_map_lt (by omega), getD_map_lt (by omega), h6,
    gpConst_spec hnr hl h7]
  exact lq_main hnums (gpConst_spec hnr hl h8) own

end
end LeanVM.Guest.Compiled.Obl
