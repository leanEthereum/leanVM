module

public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Extractor.LinkTransforms
public import LeanVM.Ram.Price.Extractor.LinkAsmKit
public import LeanVM.Ram.Price.Decoder.Basic

/-!
# The decoder's readers within their bounds: the kit

The readers of the fast decoder (`Guest/DecodeR/Read.lean`, `Main.lean`, `Whir.lean`), compiled
(`Ram/Decoder/Compiled*.lean`), each within a closed bound. They reach the dictionary through two
functions the core prices: a memory word (`wordRC`) and the table's logarithm (`dlRC`). Their
bounds, and the entry map's values at most `2^64`, are the hypotheses (`ReadOK`). Here: the
primitives on small numbers, `a ^ n` by squaring (`powSq_le`), a site's cell (`siteAt_le`).
-/

open Lean in
/-- The subterms of `e` with no bound variable whose head is the constant `c`. -/
meta partial def LeanVM.Ram.Price.Whir.appsOf (c : Name) (e : Expr) (acc : Array Expr) :
    Array Expr :=
  let acc := if e.getAppFn.isConstOf c && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => appsOf c a (appsOf c f acc)
  | .lam _ t b _ | .forallE _ t b _ => appsOf c b (appsOf c t acc)
  | .letE _ t v b _ => appsOf c b (appsOf c v (appsOf c t acc))
  | .mdata _ b | .proj _ _ b => appsOf c b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- `gen_apps f`: every application of `f` in the goal with no bound variable generalized,
the largest first, so that a goal holding a value many times (a frame read inside the next) stays
small. -/
elab "gen_apps " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let es := LeanVM.Ram.Price.Whir.appsOf n (← instantiateMVars (← getMainTarget)) #[]
  for e in es.qsort (fun a b ↦ a.approxDepth.toNat > b.approxDepth.toNat) do
    let ex ← Term.exprToSyntax e
    try evalTactic (← `(tactic| with_reducible generalize $ex = _f at *)) catch _ => pure ()

open Lean Meta Elab Tactic in
/-- `bound_with [l, …]`: for every bound `l : ∀ xs, hyps → f xs ≤ r xs` and every subterm `f as`
of the goal matching it up to reducible unfolding (a compiled price is never unfolded), the
hypothesis `f as ≤ r as` when `omega` or `assumption` proves `l`'s hypotheses. -/
elab "bound_with " "[" ls:term,* "]" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for l in ls.getElems do
    let lty ← inferType (← elabTerm l none)
    let head ← forallTelescopeReducing lty fun _ concl ↦ do
      let some (_, lhs, _) := concl.le? | throwError "bound_with: {l} is not a bound"
      pure lhs.getAppFn.constName!
    for e in LeanVM.Ram.Price.Whir.appsOf head tgt #[] do
      let rhs? ← withoutModifyingState do
        let (_, _, concl) ← forallMetaTelescopeReducing lty
        let some (_, lhs, rhs) := concl.le? | return none
        if ← withReducible (isDefEq lhs e) then
          let rhs ← instantiateMVars rhs
          return if rhs.hasExprMVar then none else some rhs
        return none
      let some rhs := rhs? | continue
      let ty ← mkAppM ``LE.le #[e, rhs]
      let pf ← mkFreshExprMVar ty
      let ok ← try
          let gs ← Tactic.run pf.mvarId! (withoutRecover <| evalTactic (← `(tactic|
            with_reducible apply $l <;> first | omega | assumption)))
          pure gs.isEmpty
        catch _ => pure false
      if ok then
        let g ← getMainGoal
        let (_, g) ← (← g.assert `this ty (← instantiateMVars pf)).intro1P
        replaceMainGoal [g]

namespace LeanVM.Ram.Price.Whir

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **What the readers take from the core**: a memory word within `cW`, a table logarithm within
`cL`, the entry map's values at most `2^64` (a frame plus one). -/
structure ReadOK {κ : ℕ} (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (pdl₀ : K → ℕ)
    (cW cL : ℕ) : Prop where
  word : ∀ a, wordRC.price d L a ≤ cW
  dl : ∀ x, dlRC.price d dl₀ pdl₀ x ≤ cL
  ent : ∀ k, d.get (Guest.DecodeR.callAddr k) ≤ 2 ^ 64

/-! ## Primitives -/

/-- A primitive on numbers below `2^127`, but a product or a left shift: at most `30`. -/
theorem op_le_wide {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 127) (hb : b < 2 ^ 127)
    (hs : o ≠ .shiftLeft) (hm : o ≠ .multiply) (hc : o ≠ .carrylessMultiply) : op o a b ≤ 30 :=
  (Glue.op_le_wide ha hb hs hm hc).trans (by simp [Glue.values])

/-- A comparison of a number below `2^64` with any. -/
theorem op_lt_le_word_left {a b : ℕ} (ha : a < 2 ^ 64) : op .lessThan a b ≤ word := by
  have : limbs a = 1 := limbs_eq_one ha
  simp only [op, opBody, Op.price, word]
  omega

/-! ## `a ^ n` by squaring -/

/-- **`a ^ n`, `n` below `2^k`**: at most `k` rounds of `700`. -/
theorem powSq_le (a : K) {n k : ℕ} (hn : n < 2 ^ k) (hk : k ≤ 64) :
    LeanVM.Cost.Rewrite.powSq.c0.price a n ≤ 700 * k + 200 := by
  induction k generalizing a n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Cost.Rewrite.powSq.c0.price_eq]
    bound_ops
    simp only [↓reduceIte]
    link_norm
    link_omega
  | succ k ih =>
    have h64 : n < 2 ^ 64 := hn.trans_le (Nat.pow_le_pow_right (by omega) hk)
    have := ih (a * a) (n := n / 2) (by rw [Nat.pow_succ] at hn; omega) (by omega)
    rw [LeanVM.Cost.Rewrite.powSq.c0.price_eq]
    have : n % 2 < 2 := Nat.mod_lt _ (by omega)
    have : n / 2 < 2 ^ 64 := by omega
    bound_ops
    split_ifs <;> link_norm <;> link_omega

/-! ## A site's cell -/

/-- An array of numbers below `2^64`, as the sites' packed cells. -/
def Small (a : Array ℕ) : Prop := ∀ i, a.getD i 0 < 2 ^ 64

theorem small_of_all {l : List ℕ} (h : (l.all fun x ↦ decide (x < 2 ^ 64)) = true) :
    Small l.toArray := by
  intro i
  unfold Array.getD
  split
  · rename_i hi
    exact of_decide_eq_true (List.all_eq_true.1 h _ (List.getElem_mem (by simpa using hi)))
  · exact Nat.two_pow_pos 64

theorem siteAt_lt (a : Array ℕ) (k : ℕ) : Guest.DecodeR.siteAt a k < 2 ^ 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- **A site's cell**: six primitives, the entry. -/
theorem siteAt_le {a : Array ℕ} (ha : Small a) {k : ℕ} (hk : k < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.siteAt.c0.price a k ≤ 200 := by
  have h1 := ha (k / 4)
  have h2 : k % 4 < 4 := Nat.mod_lt _ (by omega)
  have h3 : a.getD (k / 4) 0 >>> (16 * (k % 4)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h1
  rw [Auto.LeanVM.Guest.DecodeR.siteAt.c0.price_eq]
  bound_ops
  link_norm
  link_omega

/-- **The sites' packed cells are below `2^64`**, every table's. -/
structure TabsSmall (T : Guest.DecodeR.CellTabs) : Prop where
  main : Small T.main
  xmssWins : Small T.xmssWins
  xmssRhos : Small T.xmssRhos
  xmssDigits : Small T.xmssDigits
  xmssStartsIds : Small T.xmssStartsIds
  xmssStartsCls : Small T.xmssStartsCls
  xmssSibs : Small T.xmssSibs
  sphincsWords : Small T.sphincsWords
  forsSecrets : Small T.forsSecrets
  forsBits : Small T.forsBits
  forsKids : Small T.forsKids
  forsKids1 : Small T.forsKids1
  pathBits : Small T.pathBits
  pathKids : Small T.pathKids
  pathKids1 : Small T.pathKids1
  wotsSels : Small T.wotsSels
  wotsStarts : Small T.wotsStarts
  daWords : Small T.daWords
  aggWords : Small T.aggWords
  verifySubWords : Small T.verifySubWords
  osWord9 : Small T.osWord9
  osCallWords : Small T.osCallWords
  lqWords : Small T.lqWords
  oqFnHeads : Small T.oqFnHeads
  oqFnRows : Small T.oqFnRows
  oqFnSibs : Small T.oqFnSibs
  oqFnArgs : Small T.oqFnArgs
  oqLoopHeads : Small T.oqLoopHeads
  oqLoopRows : Small T.oqLoopRows
  oqLoopSibs : Small T.oqLoopSibs

theorem cellTabs_small : TabsSmall Guest.DecodeR.cellTabs where
  main := small_of_all (l := Guest.Sites.mainRowCells) (by decide +kernel)
  xmssWins := small_of_all (l := Guest.Sites.xmssWinsCells) (by decide +kernel)
  xmssRhos := small_of_all (l := Guest.Sites.xmssRhosCells) (by decide +kernel)
  xmssDigits := small_of_all (l := Guest.Sites.xmssDigitsCells) (by decide +kernel)
  xmssStartsIds := small_of_all (l := Guest.Sites.xmssStartsIds) (by decide +kernel)
  xmssStartsCls := small_of_all (l := Guest.Sites.xmssStartsCls) (by decide +kernel)
  xmssSibs := small_of_all (l := Guest.Sites.xmssSibsCells) (by decide +kernel)
  sphincsWords := small_of_all (l := Guest.Sites.sphincsWordsCells) (by decide +kernel)
  forsSecrets := small_of_all (l := Guest.Sites.forsSecretsCells) (by decide +kernel)
  forsBits := small_of_all (l := Guest.Sites.forsBitsCells) (by decide +kernel)
  forsKids := small_of_all (l := Guest.Sites.forsKidsCells) (by decide +kernel)
  forsKids1 := small_of_all (l := Guest.Sites.forsKids1Cells) (by decide +kernel)
  pathBits := small_of_all (l := Guest.Sites.pathBitsCells) (by decide +kernel)
  pathKids := small_of_all (l := Guest.Sites.pathKidsCells) (by decide +kernel)
  pathKids1 := small_of_all (l := Guest.Sites.pathKids1Cells) (by decide +kernel)
  wotsSels := small_of_all (l := Guest.Sites.wotsSelsCells) (by decide +kernel)
  wotsStarts := small_of_all (l := Guest.Sites.wotsStartsCells) (by decide +kernel)
  daWords := small_of_all (l := Guest.Sites.daWordsCells) (by decide +kernel)
  aggWords := small_of_all (l := Guest.Sites.aggWordsCells) (by decide +kernel)
  verifySubWords := small_of_all (l := Guest.Sites.verifySubWordsCells) (by decide +kernel)
  osWord9 := small_of_all (l := Guest.Sites.osWord9Cells) (by decide +kernel)
  osCallWords := small_of_all (l := Guest.Sites.osCallWordsCells) (by decide +kernel)
  lqWords := small_of_all (l := Guest.Sites.lqWordsCells) (by decide +kernel)
  oqFnHeads := small_of_all (l := Guest.Sites.oqFnHeadsCells) (by decide +kernel)
  oqFnRows := small_of_all (l := Guest.Sites.oqFnRowsCells) (by decide +kernel)
  oqFnSibs := small_of_all (l := Guest.Sites.oqFnSibsCells) (by decide +kernel)
  oqFnArgs := small_of_all (l := Guest.Sites.oqFnArgsCells) (by decide +kernel)
  oqLoopHeads := small_of_all (l := Guest.Sites.oqLoopHeadsCells) (by decide +kernel)
  oqLoopRows := small_of_all (l := Guest.Sites.oqLoopRowsCells) (by decide +kernel)
  oqLoopSibs := small_of_all (l := Guest.Sites.oqLoopSibsCells) (by decide +kernel)

end

end LeanVM.Ram.Price.Whir
