module

public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Decoder.Basic
public meta import Lean.Elab.Tactic

/-!
# The decoder compiled: the links' kit

The tactics and the small bounds every link of the decoder's prices uses:

* `dl_ops` bounds each scalar primitive of the goal by `word` or `wide`, `dl_omega` closes a price
  bound; `gen_apps f` generalizes the applications of `f`, `bound_with [l, …]` instantiates
  bounds at the goal's subterms;
* the primitives on numbers of a few limbs, `a ^ n` by squaring (`powSq_le`), `g^c` off the two
  tables (`cellPow_le`);
* the sites' packed cells, words of four cells below `2^14` (`cellTabs_small`), a cell `176`
  (`siteAt_le`);
* a cell's number (`cellNat_le`), a digest of two cells (`digestOfCells_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Machine (Op limbs)

@[expose] public section

/-- `1 <<< k`, `k < 127`: at most `wide`. -/
theorem op_shl_one_le_wide {k : ℕ} (hk : k < 127) :
    op .shiftLeft 1 k ≤ LeanVM.Ram.Glue.wide := by
  have h1 : 1 <<< k < 2 ^ 127 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk
  have := limbs_le_two (show 1 <<< k < 2 ^ 128 by omega)
  have := limbs_eq_one (show 1 < 2 ^ 64 by omega)
  have := limbs_le_two (show k < 2 ^ 128 by omega)
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, Glue.wide, fetch, put,
    A] at *
  omega

/-- `x = y` or `x - y` on numbers below `2^128`: at most `wide`. -/
theorem op_eqsub_le_wide {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 128)
    (hb : b < 2 ^ 128) (ho : o = .equal ∨ o = .truncatedSubtract) :
    op o a b ≤ LeanVM.Ram.Glue.wide := by
  have := limbs_le_two ha
  have := limbs_le_two hb
  have := limbs_le_two (Nat.xor_lt_two_pow (n := 128) ha hb)
  have := limbs_le_two (show a - b < 2 ^ 128 by omega)
  rcases ho with rfl | rfl <;>
    simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, Glue.wide, fetch,
      put, A] <;> omega

end

/-! ## The tactics -/

open Lean in
/-- The subterms of `e` with no bound variable whose head is the constant `c`. -/
meta partial def appsOf (c : Name) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.getAppFn.isConstOf c && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => appsOf c a (appsOf c f acc)
  | .lam _ t b _ | .forallE _ t b _ => appsOf c b (appsOf c t acc)
  | .letE _ t v b _ => appsOf c b (appsOf c v (appsOf c t acc))
  | .mdata _ b | .proj _ _ b => appsOf c b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- `dl_ops`: for every scalar primitive `op o a b` of the goal, `op o a b ≤ word` (its operands
below `2^64`, a shift's result too) or `op o a b ≤ wide` (operands below `2^127`, not a product
nor a shift; `1 <<< k`, `k < 127`; `=` and `-` below `2^128`), each by `omega` from the
context, then `op o a b` generalized; a primitive with neither is left. -/
elab "dl_ops" : tactic => withMainContext do
  let ops := appsOf ``LeanVM.Ram.Price.op (← instantiateMVars (← getMainTarget)) #[]
  for e in ops do
    unless e.getAppNumArgs == 3 do continue
    let ex ← Term.exprToSyntax e
    let tyW ← Term.exprToSyntax (← mkAppM ``LE.le #[e, mkConst ``LeanVM.Ram.Price.word])
    let tyN ← Term.exprToSyntax (← mkAppM ``LE.le #[e, mkConst ``LeanVM.Ram.Glue.wide])
    let ok ← (do
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $tyW := by
          first
          | (apply LeanVM.Ram.Price.Ext.op_le_word <;> first | omega | decide)
          | (apply LeanVM.Ram.Price.Ext.op_shl_one_le_word; omega)
          | (apply LeanVM.Ram.Price.Ext.op_shl_le_word <;> omega)))
        pure true) <|> (do
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $tyN := by
          first
          | (apply LeanVM.Ram.Glue.op_le_wide <;> first | omega | decide)
          | (apply LeanVM.Ram.Price.Dec.op_shl_one_le_wide; omega)
          | (apply LeanVM.Ram.Price.Dec.op_eqsub_le_wide <;> first | omega | decide)))
        pure true) <|> pure false
    if ok then evalTactic (← `(tactic| generalize $ex = _x at *))

/-- **`omega` on a price bound**: any `if` split, the constructs' prices as numerals. -/
macro "dl_omega" : tactic =>
  `(tactic| ((try split_ifs) <;> first | omega | (link_norm; omega) |
    (simp only [LeanVM.Ram.Glue.wide] at *; link_norm; omega) | link_norm))

open Lean Meta Elab Tactic in
/-- `gen_apps f`: every application of `f` in the goal with no bound variable generalized,
the largest first, so that a goal holding a value many times (a frame read inside the next) stays
small. -/
elab "gen_apps " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let es := appsOf n (← instantiateMVars (← getMainTarget)) #[]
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
    for e in appsOf head tgt #[] do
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

@[expose] public section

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

theorem limbs_le {x m : ℕ} (hm : 1 ≤ m) (h : x < 2 ^ (64 * m)) : limbs x ≤ m :=
  Glue.limbs_le hm h

/-! Primitives on two limbs: at most `word`. -/

theorem op_add_le_128 {a b : ℕ} (h : a + b < 2 ^ 128) : op .add a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .add) (by omega) (by omega)
    (by simp only [Op.eval]; omega))

theorem op_mul_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : a * b < 2 ^ 128) :
    op .multiply a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .mul) ha hb (by simp only [Op.eval]; omega))

theorem op_shl_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : a <<< b < 2 ^ 128) :
    op .shiftLeft a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .shiftLeft) ha hb (by simp only [Op.eval]; omega))

theorem op_div_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .divide a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .div) ha hb
    (by simp only [Op.eval]; exact lt_of_le_of_lt (Nat.div_le_self a b) ha))

/-- A remainder of two limbs: its quotient, product, difference. -/
theorem op_mod_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .modulo a b ≤ 30 := by
  have hq : a / b < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hm : b * (a / b) < 2 ^ 128 := lt_of_le_of_lt (Nat.mul_div_le a b) ha
  have h1 := Price.opPrice_le_four (o := .div) ha hb (by simpa [Op.eval] using hq)
  have h2 := Price.opPrice_le_four (o := .mul) hb hq (by simpa [Op.eval] using hm)
  have h3 := Price.opPrice_le_four (o := .sub) ha hm (by simp only [Op.eval]; omega)
  simp only [op, opBody, fetch, put, A]
  omega

/-! ## Powers of `g` -/

/-- **`a ^ n` by squaring, `n < 2^k`**: at most `k` rounds of `656`. -/
theorem powSq_le (a : K) {n k : ℕ} (hn : n < 2 ^ k) (hk : k ≤ 64) :
    LeanVM.Ram.Lang.Rewrite.powSq.c0.price a n ≤ 656 * k + 76 := by
  induction k generalizing a n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | succ k ih =>
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have := ih (a * a) (n := n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      have : n % 2 < 2 := Nat.mod_lt _ (by omega)
      bound_ops
      link_norm
      split <;> omega

/-- An array of words. -/
def Words (a : Array ℕ) : Prop := ∀ i, a.getD i 0 < 2 ^ 64

theorem words_of_all {l : List ℕ} (h : (l.all fun x ↦ decide (x < 2 ^ 64)) = true) :
    Words l.toArray := by
  intro i
  unfold Array.getD
  split
  · rename_i hi
    exact of_decide_eq_true (List.all_eq_true.1 h _ (List.getElem_mem (by simpa using hi)))
  · exact Nat.two_pow_pos 64

/-- A site's packed cells: words, each of four cells below `2^14`. -/
def Small (a : Array ℕ) : Prop :=
  ∀ i, a.getD i 0 < 2 ^ 64 ∧ ∀ j < 4, (a.getD i 0 >>> (16 * j)) % 2 ^ 16 < 2 ^ 14

/-- The check of a packed number (`Small`'s). -/
def smallCells (x : ℕ) : Bool :=
  decide (x < 2 ^ 64) && (List.range 4).all fun j ↦ decide ((x >>> (16 * j)) % 2 ^ 16 < 2 ^ 14)

theorem small_of_all {l : List ℕ} (h : l.all smallCells = true) : Small l.toArray := by
  have h0 : smallCells 0 = true := by decide
  intro i
  have hx : smallCells (l.toArray.getD i 0) = true := by
    unfold Array.getD
    split
    · rename_i hi
      exact List.all_eq_true.1 h _ (List.getElem_mem (by simpa using hi))
    · exact h0
  simp only [smallCells, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hx
  exact ⟨hx.1, hx.2⟩

theorem gLoTab_words : Words gLoTab := words_of_all (l := Guest.Fast.gLanes) (by decide +kernel)

theorem gHiTab_words : Words gHiTab :=
  words_of_all (l := Guest.Fast.gHiLanes) (by decide +kernel)

/-- **`g^c`**: for `c < 2^14` two tables' entries and a product, else by squaring. -/
theorem cellPow_le {c k : ℕ} (hc : c < 2 ^ k) (hk : k ≤ 64) :
    Auto.LeanVM.Ram.Decoder.cellPow.c0.price c ≤ 656 * k + 500 := by
  have h1 := gLoTab_words (c % 256)
  have h2 := gHiTab_words (c / 256)
  have h64 : c < 2 ^ 64 := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hk)
  have := powSq_le g hc hk
  rw [Auto.LeanVM.Ram.Decoder.cellPow.c0.price_eq]
  bound_ops
  split <;> link_norm <;> omega

/-- **`g^c`, `c < 2^14`**: two tables' entries and a product. -/
theorem cellPow_le_small {c : ℕ} (hc : c < 16384) :
    Auto.LeanVM.Ram.Decoder.cellPow.c0.price c ≤ 500 := by
  have h1 := gLoTab_words (c % 256)
  have h2 := gHiTab_words (c / 256)
  rw [Auto.LeanVM.Ram.Decoder.cellPow.c0.price_eq]
  bound_ops
  simp only [hc, ↓reduceIte]
  link_norm
  omega

/-! ## The sites' cells -/

theorem siteAt_lt (a : Array ℕ) (k : ℕ) : siteAt a k < 2 ^ 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- **A site's cell**: its packed number, shifted, masked. -/
theorem siteAt_le {a : Array ℕ} (ha : Small a) {k : ℕ} (hk : k < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.siteAt.c0.price a k ≤ 176 := by
  have h1 := (ha (k / 4)).1
  have h2 := Nat.shiftRight_le (a.getD (k / 4) 0) (16 * (k % 4))
  have h3 : k % 4 < 4 := Nat.mod_lt _ (by omega)
  rw [Auto.LeanVM.Guest.DecodeR.siteAt.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- **A site's cell is below `2^14`.** -/
theorem siteAt_lt14 {a : Array ℕ} (ha : Small a) (k : ℕ) : siteAt a k < 2 ^ 14 := by
  have := (ha (k / 4)).2 (k % 4) (Nat.mod_lt _ (by omega))
  unfold siteAt
  rwa [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem mem_siteList_lt {a : Array ℕ} (ha : Small a) {n c : ℕ} (h : c ∈ siteList a n) :
    c < 2 ^ 14 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt14 ha k

@[simp] theorem length_siteList (a : Array ℕ) (n : ℕ) : (siteList a n).length = n := by
  simp [siteList]

/-- **The sites' packed cells are below `2^64`**, every table's. -/
structure TabsSmall (T : CellTabs) : Prop where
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

theorem cellTabs_small : TabsSmall cellTabs where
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

/-- **The logarithm's lanes, each below `2^64`.** -/
theorem gLanes_lt : ∀ x ∈ Guest.Fast.gLanes, x < 2 ^ 64 := fun x hx ↦ by
  simpa using List.all_eq_true.1
    (by decide +kernel : Guest.Fast.gLanes.all (· < 2 ^ 64) = true) x hx

/-! ## Cells' numbers -/

/-- **A cell's number** (`B1.Sig.cellNat`): its two limbs, `2^64` and its product, the sum. -/
theorem cellNat_le (x : E) : Auto.LeanVM.Guest.B1.Sig.cellNat.c0.price x ≤ 127 := by
  have h0 := Guest.Value.kToNat_lt (x.limb 0)
  have h1 := Guest.Value.kToNat_lt (x.limb 1)
  have := op_shl_le_128 (a := 1) (b := 64) (by norm_num) (by norm_num) (by norm_num)
  have := op_mul_le_128 (a := 2 ^ 64) (b := Protocol.Verifier.kToNat (x.limb 1)) (by norm_num)
    (by omega) (by omega)
  have := op_add_le_128 (a := Protocol.Verifier.kToNat (x.limb 0))
    (b := 2 ^ 64 * Protocol.Verifier.kToNat (x.limb 1)) (by omega)
  rw [Auto.LeanVM.Guest.B1.Sig.cellNat.c0.price_eq]
  link_norm
  omega

theorem cellNat_lt (x : E) : Guest.B1.Sig.cellNat x < 2 ^ 128 := by
  have h0 := Guest.Value.kToNat_lt (x.limb 0)
  have h1 := Guest.Value.kToNat_lt (x.limb 1)
  unfold Guest.B1.Sig.cellNat
  have : 2 ^ 64 * Protocol.Verifier.kToNat (x.limb 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- A digest of two cells (`B1.Main.digestOfCells`). -/
theorem digestOfCells_le (a b : E) :
    Auto.LeanVM.Guest.B1.Main.digestOfCells.c0.price a b ≤ 379 := by
  rw [Auto.LeanVM.Guest.B1.Main.digestOfCells.c0.price_eq]
  link_norm
  omega

/-- `B1.Main.gLog` off the table: below `2^34`. -/
theorem gLogR_lt (d : Dict) (dl₀ : K → Option ℕ) (x : E) : gLogR d dl₀ x < 2 ^ 34 := by
  unfold gLogR
  split
  · split <;> omega
  · omega

end

end LeanVM.Ram.Price.Dec
