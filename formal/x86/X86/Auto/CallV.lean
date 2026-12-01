module

public import X86.Auto.HintsV
public import X86.Auto.CallKit
public import X86.Auto.ViewMatch
public meta import Lean.Elab.Tactic
public meta import X86.Sym

/-!
# One-tactic call sites: a callee's views from the caller's (`sep_c`, `call_pre`, `bv_lin`)

A callee's precondition at a call leaf is its `Sep` over cells named by its own accessors (`outOf d`, `pkP d`), plus
pure facts. Once the accessors are rewritten to the caller's terms (registers by `auto_args`, frame words by
`fr_word`, definitions unfolded), each callee cell lies inside one caller cell, and several callee cells may share
one (a window, an argument and a closure in the caller's frame cell): `Sep.subA` takes the containers by index, not
injectively, and asks two callee cells sharing a container to be apart (`PwSame`, `RoSame`), proved by offsets.
A tail of cells common to both sides (a group's moving cells `T`, as `HintsV` holds them) is kept as it is.

- `bv_lin [f, …]`: a goal of `Nat` arithmetic over `toNat` of addresses (`Wi`, `Ap`, `Apart`, `NoWrap`, `In`,
  `Within`, `SepH` unfolded first): each `(a ± BitVec.ofNat 64 k).toNat` (or a numeral `k`) becomes `a.toNat ± k`
  where `omega` proves it does not wrap (innermost first, the facts `f, …` in context), then `omega`.
- `sep_c hS [s, …] [f, …]`: `Sep d (own' ++ T) ro'` from `hS : Sep d (own ++ T) ro` (`T` optional), both rewritten by
  `simp only [s, …]` first; each callee cell's container found by `bv_lin` (among caller cells with the same root),
  then `Sep.subA` with every obligation closed the same way.
- `call_pre hS [s, …] [f, …] using [t, …]`: a view-native precondition (a structure): each field by `sep_c`, a term
  `t` (`exact`, or `simpa only [s, …] using t`), `assumption` or `omega`; the fields none closes are left in order.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- Cell `c` (container `i`) apart from each cell of `cs` matched to the same container (`I`). -/
def PwOne (i : Nat) (c : Rng) : List Nat → List Rng → Prop
  | j :: I, d :: cs => (j = i → Ap c d) ∧ PwOne i c I cs
  | _, _ => True

/-- Cells matched to one container (`I`) pairwise apart. -/
def PwSame : List Nat → List Rng → Prop
  | i :: I, c :: cs => PwOne i c I cs ∧ PwSame I cs
  | _, _ => True

/-- Each read-only cell (container in `J`) apart from each owned cell matched to the same container. -/
def RoSame (I : List Nat) (own' : List Rng) : List Nat → List Rng → Prop
  | j :: J, d :: ds => PwOne j d I own' ∧ RoSame I own' J ds
  | _, _ => True

theorem toNat_add_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem toNat_mul_lit {a : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) (h : a.toNat * k < 2 ^ 64) :
    (a * BitVec.ofNat 64 k).toNat = a.toNat * k := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt h

/-- An index of `own ++ ro` as one of `own ++ T ++ ro`. -/
def shT (no nt j : Nat) : Nat := if j < no then j else j + nt

theorem pwOne_mem {i : Nat} {c : Rng} : ∀ {I : List Nat} {cs : List Rng}, PwOne i c I cs →
    ∀ p ∈ I.zip cs, p.1 = i → Ap c p.2
  | j :: I, d :: cs, h, p, hp, hi => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1 hi
    · exact pwOne_mem h.2 p hp hi
  | [], _, _, _, hp, _ => by simp at hp
  | _ :: _, [], _, _, hp, _ => by simp at hp

theorem All2.zip_mem {α β : Type} {R : α → β → Prop} {I : List α} {cs : List β} (h : All2 R I cs) {y : β}
    (hy : y ∈ cs) : ∃ j, (j, y) ∈ I.zip cs ∧ R j y := by
  induction h with
  | nil => cases hy
  | @cons a b l1 l2 hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hr⟩
    · obtain ⟨j, hj, h⟩ := ih hy
      exact ⟨j, List.mem_cons_of_mem _ hj, h⟩

theorem getE_app {l l' : List Rng} {i : Nat} {x : Rng} (h : l[i]? = some x) : (l ++ l')[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem wIn_shT {own T ro : List Rng} {j : Nat} {c : Rng} (h : WIn (own ++ ro) j c) :
    WIn (own ++ T ++ ro) (shT own.length T.length j) c := by
  obtain ⟨x, hx, hw⟩ := h
  refine ⟨x, ?_, hw⟩
  unfold shT
  split
  · rename_i hj
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega), List.getElem?_append_left hj]
    rwa [List.getElem?_append_left hj] at hx
  · rename_i hj
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega), List.length_append,
      Nat.add_sub_add_right]
    rwa [List.getElem?_append_right (by omega)] at hx

theorem shT_ne {no nt i j : Nat} (hi : i < no) (hij : i ≠ j) : i ≠ shT no nt j := by
  unfold shT
  split <;> omega

/-- Owned callee cells inside the caller's owned cells, two in one container apart. -/
theorem pw_sub {L : List Rng} (hL : ∀ (i j : Nat) (X Y : Rng), i ≠ j → L[i]? = some X → L[j]? = some Y → Ap X Y) :
    ∀ {I : List Nat} {cs : List Rng}, All2 (WIn L) I cs → PwSame I cs → cs.Pairwise Ap
  | _, _, .nil, _ => List.Pairwise.nil
  | i :: I, c :: cs, .cons hr ho, hp => by
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, pw_sub hL ho hp.2⟩
    obtain ⟨j, hj, X, hX, hwy⟩ := All2.zip_mem ho hy
    obtain ⟨Y, hY, hwx⟩ := hr
    by_cases e : j = i
    · exact pwOne_mem hp.1 (j, y) hj e
    · exact ap_wi hwx hwy (hL i j Y X (Ne.symm e) hY hX)

section
variable [AllocModel] {d : DataMem}

/-- **A callee's `Sep` from the caller's**: owned cells inside owned cells (`I`, two in one container apart), read-only
cells inside any cell (`J`, apart from an owned cell in the same container), a common tail `T` kept. -/
theorem Sep.subA {own T ro own' ro' : List Rng} {I J : List Nat} (h : Sep d (own ++ T) ro)
    (ho : All2 (WIn own) I own') (hr : All2 (WIn (own ++ ro)) J ro') (hpw : PwSame I own')
    (hro : RoSame I own' J ro') : Sep d (own' ++ T) ro' := by
  have hlt := All2.idx_lt ho
  have hidx : ∀ (i j : Nat) (X Y : Rng), i ≠ j → (own ++ T)[i]? = some X → (own ++ T ++ ro)[j]? = some Y → Ap X Y :=
    fun _ _ _ _ hij hX hY => h.ap_idx hX hY hij
  have hT : ∀ y ∈ T, ∃ k, (own ++ T)[own.length + k]? = some y := fun y hy => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
    exact ⟨k, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk⟩
  have hO : ∀ c ∈ own', ∃ i, i < own.length ∧ WIn (own ++ T) i c := fun c hc => by
    obtain ⟨i, hi, hw⟩ := All2.zip_mem ho hc
    exact ⟨i, hlt i (List.of_mem_zip hi).1, wIn_append hw⟩
  have hR : ∀ c ∈ ro', ∃ j, WIn (own ++ T ++ ro) (shT own.length T.length j) c ∧ WIn (own ++ ro) j c ∧
      (j, c) ∈ J.zip ro' := fun c hc => by
    obtain ⟨j, hj, hw⟩ := All2.zip_mem hr hc
    exact ⟨j, wIn_shT hw, hw, hj⟩
  have hw : ∀ c ∈ own' ++ T ++ ro', ∃ j, WIn (own ++ T ++ ro) j c := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨i, -, hw⟩ := hO c hc
        exact ⟨i, wIn_append hw⟩
      · exact ⟨_, c, getE_app (hT c hc).choose_spec, wi_refl _⟩
    · obtain ⟨j, hw, -⟩ := hR c hc
      exact ⟨_, hw⟩
  refine ⟨fun c hc => (h.wIn (hw c hc).choose_spec).1, fun c hc => (h.wIn (hw c hc).choose_spec).2.1,
    fun c hc => (h.wIn (hw c hc).choose_spec).2.2, ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨pw_sub (L := own ++ T) (fun i j X Y hij hX hY => hidx i j X Y hij hX
      (getE_app hY)) (All2.wInApp ho) hpw,
      h.pw.sublist (List.sublist_append_right own T), fun x hx y hy => ?_⟩
    obtain ⟨i, hi, X, hX, hwx⟩ := hO x hx
    obtain ⟨k, hk⟩ := hT y hy
    exact ap_wi hwx (wi_refl y) (hidx i _ X y (by omega) hX (getE_app hk))
  · intro x hx y hy
    obtain ⟨j, ⟨Y, hY, hwy⟩, -, hjz⟩ := hR y hy
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hiz, hwi⟩ := All2.zip_mem ho hx
      by_cases e : i = j
      · subst e
        have hro' : ∀ {J : List Nat} {ro' : List Rng}, RoSame I own' J ro' → ∀ q ∈ J.zip ro',
            PwOne q.1 q.2 I own' := by
          intro J ro' h q hq
          induction J generalizing ro' with
          | nil => simp at hq
          | cons j J ih =>
            cases ro' with
            | nil => simp at hq
            | cons d ds =>
              rcases List.mem_cons.mp hq with rfl | hq
              · exact h.1
              · exact ih h.2 hq
        exact ap_symm (pwOne_mem (hro' hro _ hjz) (i, x) hiz rfl)
      · obtain ⟨X, hX, hwx⟩ := hwi
        have hil := hlt i (List.of_mem_zip hiz).1
        exact ap_wi hwx hwy (hidx i _ X Y (shT_ne hil e) (getE_app hX) hY)
    · obtain ⟨k, hk⟩ := hT x hx
      have hne : own.length + k ≠ shT own.length T.length j := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_append] at this
        unfold shT
        split <;> omega
      exact ap_wi (wi_refl x) hwy (hidx _ _ x Y hne hk hY)

theorem Sep.nwO {own T ro : List Rng} (h : Sep d (own ++ T) ro) {i : Nat} {c : Rng} (hc : own[i]? = some c) :
    NoWrap c.1 c.2 :=
  h.nw c (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hc)))

theorem Sep.nwR {L ro : List Rng} (h : Sep d L ro) {i : Nat} {c : Rng} (hc : ro[i]? = some c) : NoWrap c.1 c.2 :=
  h.nw c (List.mem_append_right _ (List.mem_of_getElem? hc))

/-- `Sep.subA` with no common tail. -/
theorem Sep.subA0 {own ro own' ro' : List Rng} {I J : List Nat} (h : Sep d own ro)
    (ho : All2 (WIn own) I own') (hr : All2 (WIn (own ++ ro)) J ro') (hpw : PwSame I own')
    (hro : RoSame I own' J ro') : Sep d own' ro' := by
  have h' : Sep d (own ++ []) ro := by rwa [List.append_nil]
  have := Sep.subA h' ho hr hpw hro
  rwa [List.append_nil] at this

end

end

end X86.Auto.V

namespace X86.Auto.CallV

open Lean Meta Elab Tactic X86 X86.Auto.V

/-- `k` of an offset `BitVec.ofNat 64 k` or a numeral. -/
meta def offOf? (b : Expr) : MetaM (Option Expr) := do
  let b ← instantiateMVars b
  match_expr b with
  | BitVec.ofNat w k => if (← evalNat w) == some 64 then return some k else return none
  | OfNat.ofNat _ n _ => match n with
    | .lit (.natVal k) => return some (mkNatLit k)
    | _ => return none
  | _ => return none

/-- The subterms `a + k`, `a - k` (`k` a literal offset, kinds 0 and 1), `a + b` (kind 2) and `a * k` (kind 3) of
type `BitVec 64`, innermost first. -/
meta partial def offTerms (e : Expr) (acc : Array (Expr × Expr × Expr × Nat)) :
    MetaM (Array (Expr × Expr × Expr × Nat)) := do
  let acc ← match e with
    | .app f x => do offTerms x (← offTerms f acc)
    | .lam _ t b _ | .forallE _ t b _ => do offTerms b (← offTerms t acc)
    | .letE _ t v b _ => do offTerms b (← offTerms v (← offTerms t acc))
    | .mdata _ x => offTerms x acc
    | .proj _ _ x => offTerms x acc
    | _ => pure acc
  if acc.any (·.1 == e) then return acc
  match_expr e with
  | HAdd.hAdd t _ _ _ a b =>
    if (← whnfR t).isAppOfArity ``BitVec 1 then
      if let some k ← offOf? b then return acc.push (e, a, k, 0)
      return acc.push (e, a, b, 2)
    return acc
  | HSub.hSub t _ _ _ a b =>
    if (← whnfR t).isAppOfArity ``BitVec 1 then
      if let some k ← offOf? b then return acc.push (e, a, k, 1)
    return acc
  | HMul.hMul t _ _ _ a b =>
    if (← whnfR t).isAppOfArity ``BitVec 1 then
      if let some k ← offOf? b then return acc.push (e, a, k, 3)
    return acc
  | _ => return acc

/-- Clears every proposition of the main goal's context but `keep` (`omega` then sees only those). -/
meta def clearExcept (keep : Array FVarId) : TacticM Unit := withMainContext do
  let mut drop := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || keep.contains d.fvarId then continue
    if ← isProp d.type then drop := drop.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany drop]

/-- The `toNat` atoms of `e`. -/
meta partial def toNatAtoms (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``BitVec.toNat 2 then (if acc.contains e then acc else acc.push e) else
  match e with
  | .app f x => toNatAtoms x (toNatAtoms f acc)
  | .lam _ t b _ | .forallE _ t b _ => toNatAtoms b (toNatAtoms t acc)
  | .mdata _ x => toNatAtoms x acc
  | _ => acc

/-- `omega` over the facts `keep` alone, every `toNat` of an address an opaque number (bounded below `2 ^ 64`):
`omega`'s own reading of `(x - k).toNat` with a symbolic `k` recurses without end. -/
meta def omegaG (keep : Array FVarId) : TacticM Unit := do
  clearExcept keep
  let g ← getMainGoal
  let g ← g.withContext do
    let mut atoms := toNatAtoms (← instantiateMVars (← g.getType)) #[]
    for h in keep do
      if (← g.getDecl).lctx.contains h then atoms := toNatAtoms (← instantiateMVars (← h.getType)) atoms
    let mut g1 := g
    let mut fs := #[]
    for t in atoms do
      let x := t.appArg!
      let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
      let (f, g') ← (← g1.assert (← mkFreshUserName `hlt) (← mkAppM ``LT.lt #[t, p64])
        (← mkAppM ``BitVec.isLt #[x])).intro1P
      g1 := g'
      fs := fs.push f
    let (vs, g2) ← g1.revert (keep ++ fs) (preserveOrder := true)
    let (_, g3) ← g2.generalize (atoms.map fun a => ({ expr := a } : GeneralizeArg))
    let (_, g4) ← g3.introNP vs.size
    return g4
  replaceMainGoal [g]
  evalTactic (← `(tactic| try simp -failIfUnchanged only [Nat.reducePow, ← Nat.add_assoc] at *))
  evalTactic (← `(tactic| omega))

/-- Whether `omega` proves `ty` from the facts `keep` alone. -/
meta def omegaOk (ty : Expr) (keep : Array FVarId) : TacticM (Option Expr) := do
  let mv ← mkFreshExprMVar ty
  let s ← saveState
  try
    let gs ← Tactic.run mv.mvarId! (omegaG keep)
    if gs.isEmpty then return some (← instantiateMVars mv)
    s.restore
    return none
  catch _ =>
    s.restore
    return none

/-- Each fact's and the goal's offset terms, once: `e.toNat = a.toNat ± k` where `omega` proves no wrap from the
facts; returns the facts with the new ones. -/
meta def linAll (hs : Array FVarId) : TacticM (Array FVarId) := withMainContext do
  let mut ts := #[]
  for h in hs do
    ts ← offTerms (← instantiateMVars (← h.getType)) ts
  ts ← offTerms (← instantiateMVars (← getMainTarget)) ts
  let mut keep := hs
  let mut bounded : Array Expr := #[]
  for (e, a, k, kind) in ts do
    let r ← withMainContext do
      let ta ← mkAppM ``BitVec.toNat #[a]
      let te ← mkAppM ``BitVec.toNat #[e]
      let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
      let some (pf, rhs) ← (do
        match kind with
        | 0 =>
          let some p ← omegaOk (← mkAppM ``LT.lt #[← mkAppM ``HAdd.hAdd #[ta, k], p64]) keep | return none
          return some (← mkAppM ``X86.Sym.toNat_add_ofNat #[a, k, p], ← mkAppM ``HAdd.hAdd #[ta, k])
        | 1 =>
          let some p ← omegaOk (← mkAppM ``LE.le #[k, ta]) keep | return none
          return some (← mkAppM ``X86.toNat_below #[p], ← mkAppM ``HSub.hSub #[ta, k])
        | 2 =>
          let tb ← mkAppM ``BitVec.toNat #[k]
          let some p ← omegaOk (← mkAppM ``LT.lt #[← mkAppM ``HAdd.hAdd #[ta, tb], p64]) keep | return none
          return some (← mkAppM ``toNat_add_lt #[p], ← mkAppM ``HAdd.hAdd #[ta, tb])
        | _ =>
          let some pk ← omegaOk (← mkAppM ``LT.lt #[k, p64]) keep | return none
          let some p ← omegaOk (← mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[ta, k], p64]) keep | return none
          return some (← mkAppM ``toNat_mul_lit #[pk, p], ← mkAppM ``HMul.hMul #[ta, k]) :
          TacticM (Option (Expr × Expr)))
        | return #[]
      let goalTy ← mkEq te rhs
      unless ← isDefEq (← inferType pf) goalTy do return #[]
      let g ← getMainGoal
      let (f1, g) ← (← g.assert (← mkFreshUserName `hlin) goalTy pf).intro1P
      if bounded.any (· == a) then
        replaceMainGoal [g]
        return #[f1]
      let (f2, g) ← (← g.assert (← mkFreshUserName `hlt) (← mkAppM ``LT.lt #[ta, p64])
        (← mkAppM ``BitVec.isLt #[a])).intro1P
      replaceMainGoal [g]
      return #[f1, f2]
    if r.size == 2 then bounded := bounded.push a
    keep := keep ++ r
  return keep

/-- `bv_lin [f, …]`: address arithmetic over `toNat` by `omega` from the facts `f, …` alone, the offsets
linearized. -/
syntax "bv_lin" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bv_lin $[[$fs?,*]]?) => do
    let mut ns : Array Ident := #[]
    for f in (fs?.map (·.getElems)).getD #[] do
      let n := mkIdent (← mkFreshUserName `hf)
      evalTactic (← `(tactic| have $n := $f))
      ns := ns.push n
    evalTactic (← `(tactic| try simp only [Wi, Ap, In, X86.Cfg.Within, X86.Cfg.SepH, X86.Apart, X86.NoWrap,
      X86.InRange, Nat.reducePow] at $ns:ident* ⊢))
    let keep ← withMainContext do
      let ids ← ns.mapM fun n => return (← getLocalDeclFromUserName n.getId).fvarId
      linAll ids
    omegaG keep

/-- A list as its literal prefix and the rest (`none` when the list is a literal). -/
meta partial def splitList (e : Expr) : MetaM (Array Expr × Option Expr) := do
  let e ← instantiateMVars e
  match_expr e with
  | List.cons _ a t =>
    let (xs, r) ← splitList t
    return (#[a] ++ xs, r)
  | List.nil _ => return (#[], none)
  | HAppend.hAppend _ _ _ _ a b =>
    let (xs, r) ← splitList a
    if r.isSome then return (#[], some e)
    let (ys, r2) ← splitList b
    return (xs ++ ys, r2)
  | _ =>
    let e' ← whnfR e
    if e' != e && (e'.isAppOf ``List.cons || e'.isAppOf ``List.nil || e'.isAppOf ``HAppend.hAppend) then
      splitList e'
    else return (#[], some e)

/-- An address without its offsets: summands after the first, `- BitVec.ofNat 64 k` (any `k`) and numerals. -/
meta partial def rootOf (x : Expr) : MetaM Expr := do
  let x ← instantiateMVars x
  match_expr x with
  | HAdd.hAdd _ _ _ _ a _ => rootOf a
  | HSub.hSub _ _ _ _ a b => if (← offOf? b).isSome || b.isAppOf ``BitVec.ofNat then rootOf a else return x
  | _ => return x

meta def cellBase (c : Expr) : MetaM Expr := do
  let c ← whnfR (← instantiateMVars c)
  match_expr c with
  | Prod.mk _ _ b _ => return b
  | _ => mkAppM ``Prod.fst #[c]

/-- Whether `tac` closes `ty` (state restored either way). -/
meta def closes (ty : Expr) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  try
    let mv ← mkFreshExprMVar ty
    let gs ← Term.withoutErrToSorry <| Tactic.run mv.mvarId! (evalTactic tac)
    s.restore
    return gs.isEmpty
  catch _ =>
    s.restore
    return false

meta def lit (xs : Array Nat) : TermElabM Term := do
  let ns := xs.map fun i => Syntax.mkNumLit (toString i)
  `([$ns,*])

/-- `sep_c hS [s, …] facts [f, …]`: a callee's `Sep` from the caller's, containers found, obligations by `bv_lin`. -/
syntax "sep_c " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? (&" facts " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| sep_c $h $[[$ss?,*]]? $[facts [$fs?,*]]?) => do
    let ss := (ss?.map (·.getElems)).getD #[]
    let hS := mkIdent (← mkFreshUserName `hS)
    evalTactic (← `(tactic| have $hS := $h))
    let mut fns : Array Ident := #[]
    for f in (fs?.map (·.getElems)).getD #[] do
      let n := mkIdent (← mkFreshUserName `hf)
      evalTactic (← `(tactic| have $n := $f))
      fns := fns.push n
    if ss.size > 0 then
      evalTactic (← `(tactic| try simp only [$ss,*] at $hS:ident $fns:ident* ⊢))
    let fs : Array Term := fns.map (⟨·.raw⟩)
    withMainContext do
      let goal ← whnfR (← instantiateMVars (← getMainTarget))
      unless goal.isAppOf ``X86.Auto.V.Sep do throwError "sep_c: not a Sep goal{indentExpr goal}"
      let hT ← whnfR (← instantiateMVars (← inferType (← elabTerm hS none)))
      unless hT.isAppOf ``X86.Auto.V.Sep do throwError "sep_c: not a Sep{indentExpr hT}"
      let ga := goal.getAppArgs
      let ha := hT.getAppArgs
      let (own', T') ← splitList ga[ga.size - 2]!
      let (ro', r1) ← splitList ga[ga.size - 1]!
      let (own, T) ← splitList ha[ha.size - 2]!
      let (ro, r2) ← splitList ha[ha.size - 1]!
      if r1.isSome || r2.isSome then throwError "sep_c: read-only cells not a literal list"
      match T, T' with
      | some t, some t' => unless ← isDefEq t t' do throwError "sep_c: tails differ{indentExpr t}{indentExpr t'}"
      | none, none => pure ()
      | _, _ => throwError "sep_c: one side has a tail"
      let ownS ← Term.exprToSyntax (← mkListLit (mkConst ``X86.Auto.V.Rng) own.toList)
      let roS ← Term.exprToSyntax (← mkListLit (mkConst ``X86.Auto.V.Rng) ro.toList)
      let tS ← match T with
        | some t => Term.exprToSyntax t
        | none => `([])
      -- each caller cell's no-wrap fact, by index
      let nwO (i : Nat) : TermElabM Term :=
        `(X86.Auto.V.Sep.nwO (own := $ownS) (T := $tS) $hS (i := $(quote i)) rfl)
      let nwR (i : Nat) : TermElabM Term := `(X86.Auto.V.Sep.nwR $hS (ro := $roS) (i := $(quote i)) rfl)
      let mut allNw : Array Term := #[]
      for i in [0:own.size] do allNw := allNw.push (← nwO i)
      for i in [0:ro.size] do allNw := allNw.push (← nwR i)
      let roots ← (own ++ ro).mapM fun c => do rootOf (← cellBase c)
      let find (c' : Expr) (cands : Array Nat) : TacticM Nat := do
        let r ← rootOf (← cellBase c')
        for i in cands do
          unless r == roots[i]! || (← withReducible (isDefEq r roots[i]!)) do continue
          let nw ← if i < own.size then nwO i else nwR (i - own.size)
          let ty ← mkAppM ``Wi #[c', (own ++ ro)[i]!]
          if ← closes ty (← `(tactic| bv_lin [$(#[nw] ++ fs),*])) then return i
        throwError "sep_c: no container for{indentExpr c'}"
      let I ← own'.mapM fun c => find c (Array.range own.size)
      let J ← ro'.mapM fun c => find c ((Array.range ro.size).map (· + own.size) ++ Array.range own.size)
      if T.isSome then
        evalTactic (← `(tactic| refine X86.Auto.V.Sep.subA (own := $ownS) (T := $tS) (ro := $roS) (I := $(← lit I))
          (J := $(← lit J)) $hS ?_ ?_ ?_ ?_))
      else
        evalTactic (← `(tactic| refine X86.Auto.V.Sep.subA0 (own := $ownS) (ro := $roS) (I := $(← lit I))
          (J := $(← lit J)) $hS ?_ ?_ ?_ ?_))
      let gs ← getGoals
      let [g1, g2, g3, g4] := gs.take 4 | throwError "sep_c: rule shape"
      let rest := gs.drop 4
      -- containment, in cell order
      let wi (g : MVarId) (idx : Array Nat) : TacticM Unit := do
        setGoals [g]
        evalTactic (← `(tactic| repeat' (first | exact All2.nil | refine All2.cons ⟨_, rfl, ?_⟩ ?_)))
        let ws ← getGoals
        unless ws.length == idx.size do throwError "sep_c: {ws.length} containment goals for {idx.size} cells"
        for (w, i) in ws.zip idx.toList do
          setGoals [w]
          let nw ← if i < own.size then nwO i else nwR (i - own.size)
          evalTactic (← `(tactic| bv_lin [$(#[nw] ++ fs),*]))
      wi g1 I
      wi g2 J
      for (g, d) in [(g3, ``PwSame), (g4, ``RoSame)] do
        setGoals [g]
        evalTactic (← `(tactic| simp only [$(mkIdent d):ident, PwOne, false_implies, true_implies, and_true,
          true_and, imp_self, implies_true]))
        evalTactic (← `(tactic| repeat' apply And.intro))
        evalTactic (← `(tactic| all_goals bv_lin [$(allNw ++ fs),*]))
      setGoals rest

/-- `call_pre hS [s, …] facts [f, …] using [t, …]`: a view-native precondition's fields; those left are goals. -/
syntax "call_pre " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? (&" facts " "[" term,* "]")?
  (&" using " "[" term,* "]")? : tactic

meta partial def preFields (h : Term) (ss : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (fs : Syntax.TSepArray `term ",") (us : Array Term) (g : MVarId) :
    TacticM (List MVarId) := do
  setGoals [g]
  let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOf ``X86.Auto.V.Sep then
    evalTactic (← `(tactic| sep_c $h [$ss,*] facts [$fs,*]))
    return ← getGoals
  for u in us do
    let s ← saveState
    try
      evalTactic (← `(tactic| first | exact $u | (simpa only [$ss,*] using $u)))
      if (← getGoals).isEmpty then return []
      s.restore
    catch _ => s.restore
  for t in [← `(tactic| assumption), ← `(tactic| omega), ← `(tactic| (simp only [$ss,*]; bv_lin [$fs,*]))] do
    let s ← saveState
    try
      Term.withoutErrToSorry (evalTactic t)
      if (← getGoals).isEmpty then return []
      s.restore
    catch _ => s.restore
  -- a structure holding a `Sep` (views): its fields
  if let some n := ty.getAppFn.constName? then
    if isStructure (← getEnv) n then
      let s ← saveState
      try
        evalTactic (← `(tactic| constructor))
        let gs ← getGoals
        let mut out := []
        for g' in gs do out := out ++ (← preFields h ss fs us g')
        return out
      catch _ => s.restore
  return [g]

elab_rules : tactic
  | `(tactic| call_pre $h $[[$ss?,*]]? $[facts [$fs?,*]]? $[using [$us?,*]]?) => do
    let ss := (ss?.map (·.getElems)).getD #[]
    let us := (us?.map (·.getElems)).getD #[]
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    let some n := ty.getAppFn.constName? | throwError "call_pre: not a structure"
    unless isStructure (← getEnv) n do throwError "call_pre: {n} is not a structure"
    evalTactic (← `(tactic| constructor))
    let mut out := []
    for g' in ← getGoals do out := out ++ (← preFields h ss (fs?.getD {}) us g')
    setGoals out

/-- The hypothesis `auto_args` names a register's value by. -/
meta def regHypName (n : Name) : String :=
  match n.getString! with
  | "rax" => "hax" | "rbx" => "hbx" | "rcx" => "hcx" | "rdx" => "hdx" | "rsi" => "hsi" | "rdi" => "hdi"
  | "rsp" => "hsp" | "rbp" => "hbp" | s => "h" ++ s.drop 1

/-- `call_v hA hm regs [r, …] words [o, …] using hS [s, …] facts [f, …] with [t, …]`: a callee's view-native
precondition at a call leaf. The argument registers by `auto_args` (`hdi`, `hsi`, …), the frame words at offsets
`o` by `fr_word` (`hw<o>`), each rewritten by `simp only [s, …]`, then `call_pre hS [s, …, those] facts [f, …]
using [t, …]`: the callee's cells matched into `hS`'s, pure fields by the terms `t`, `assumption`, `omega`. -/
syntax "call_v " term:max term:max (&" regs " "[" term,* "]")? (&" words " "[" num,* "]")? &" using " term:max
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? (&" facts " "[" term,* "]")? (&" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| call_v $hA $hm $[regs [$rs?,*]]? $[words [$ws?,*]]? using $h $[[$ss?,*]]? $[facts [$fs?,*]]?
      $[with [$us?,*]]?) => do
    let rsA : Syntax.TSepArray `term "," := rs?.getD {}
    let rs := rsA.getElems
    let ws := (ws?.map (·.getElems)).getD #[]
    let mut ns : Array Ident := #[]
    if rs.size > 0 then
      evalTactic (← `(tactic| auto_args $hA $hm [$rsA,*]))
      for r in rs do
        let rE ← withMainContext <| elabTerm r (mkConst ``Reg64)
        let some rn := (← whnf rE).constName? | throwError "call_v: not a register"
        ns := ns.push (mkIdent (Name.mkSimple (regHypName rn)))
    for o in ws do
      let n := mkIdent (Name.mkSimple ("hw" ++ toString o.getNat))
      evalTactic (← `(tactic| fr_word $hA $hm $o as $n))
      ns := ns.push n
    let sa := (ss?.map (·.getElems)).getD #[]
    if sa.size > 0 then
      for n in ns do
        let s ← saveState
        try evalTactic (← `(tactic| simp only [$sa,*] at $n:ident))
        catch e =>
          s.restore
          logInfo m!"call_v: {n} not rewritten: {e.toMessageData}"
    let all ← (ns.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $n:ident))
    let all := sa ++ all
    let fs := (fs?.map (·.getElems)).getD #[]
    let us := (us?.map (·.getElems)).getD #[]
    evalTactic (← `(tactic| call_pre $h [$all,*] facts [$fs,*] using [$us,*]))

end X86.Auto.CallV
