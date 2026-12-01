module

public import X86.Auto.ViewPieces
public import X86.Auto.ViewSpec
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic

/-!
# Classic contracts as views: `pre_c` and `view_contract`

A classic precondition is mostly positional (`Mapped`, `NoWrap`, `Apart` per pair of ranges). `pre_c hS [e, …]`
proves such facts from one `hS : Sep d own ro`: each address is written as a root plus a byte offset (`x + o`, `x - o`
and their nestings; `e, …` are rewritten first, one by one, as `rw` does), its container is searched among the cells
with the same root, and the offsets go to `omega` (with the context's facts). Two ranges in two cells are apart when
one cell is owned; two in one cell by their offsets. On a structure or a conjunction it splits the goal and leaves
what it cannot prove (the non-positional fields) in order.

`view_contract N from Pre Post (ro [f, …])?` (`?` prints the generated text) generates, in the current namespace:
- `N.PreV m`: `sep : Sep m.dmem own ro` over the cells of `Pre`'s `Mapped` fields (`ro` those of the fields named),
  then every field of `Pre` that `pre_c` cannot prove from `sep` and the other fields, as it is;
- `N.PreV.pre : N.PreV m → Pre m` (by `pre_c`);
- `N.PostV m m'`: `post : PostN m m' F` (or `eff : Eff m.dmem m'.dmem F` and `saved` when the frame names the
  registry), `F` the ranges of `Post`'s `SameOutside` (none for `m'.dmem = m.dmem`), then the other conjuncts of
  `Post` as `q0, q1, …`;
- `N.PostV.of : Post m m' → N.PostV m m'` and `N.specV : Spec e Pre Post → Spec e N.PreV N.PostV`.
The generated text is ordinary Lean, elaborated and checked as such.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-! ## Addresses as a root plus an offset -/

theorem ofs_zero (x : BitVec 64) : x = x + BitVec.ofNat 64 0 := by simp

theorem ofs_add {x r : BitVec 64} {o : Nat} (h : x = r + BitVec.ofNat 64 o) (k : Nat) :
    x + BitVec.ofNat 64 k = r + BitVec.ofNat 64 (o + k) := by
  rw [h, add_ofNat_add]

theorem ofs_sub {x r : BitVec 64} {o : Nat} (h : x = r + BitVec.ofNat 64 o) (k : Nat) (hk : k ≤ o) :
    x - BitVec.ofNat 64 k = r + BitVec.ofNat 64 (o - k) := by
  obtain ⟨j, rfl⟩ : ∃ j, o = j + k := ⟨o - k, by omega⟩
  rw [h, Nat.add_sub_cancel, add_ofNat_add, BitVec.add_sub_cancel]

/-- `n` bytes at offset `o` of a root, inside a cell at offset `oc` of the same root. -/
theorem wi_at {B r x : BitVec 64} {N oc o n : Nat} (hnw : NoWrap B N) (hb : B = r + BitVec.ofNat 64 oc)
    (hx : x = r + BitVec.ofNat 64 o) (h1 : oc ≤ o) (h2 : o + n ≤ oc + N) (h3 : 0 < n ∨ o < oc + N) :
    Wi (x, n) (B, N) := by
  have hx' : x = B + BitVec.ofNat 64 (o - oc) := by
    rw [hx, hb, ← add_ofNat_add, Nat.add_sub_cancel' h1]
  subst hx'
  unfold NoWrap at hnw
  show B.toNat ≤ (B + _).toNat ∧ (B + _).toNat + n ≤ B.toNat + N
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- Two ranges at offsets of one non-wrapping cell, disjoint by their offsets: apart. -/
theorem apart_at {B r x y : BitVec 64} {N oc o1 o2 n1 n2 : Nat} (hnw : NoWrap B N)
    (hb : B = r + BitVec.ofNat 64 oc) (hx : x = r + BitVec.ofNat 64 o1) (hy : y = r + BitVec.ofNat 64 o2)
    (h1 : oc ≤ o1) (h2 : oc ≤ o2) (h3 : o1 < oc + N) (h4 : o2 < oc + N) (hd : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) :
    Apart x n1 y n2 := by
  have hx' : x = B + BitVec.ofNat 64 (o1 - oc) := by rw [hx, hb, ← add_ofNat_add, Nat.add_sub_cancel' h1]
  have hy' : y = B + BitVec.ofNat 64 (o2 - oc) := by rw [hy, hb, ← add_ofNat_add, Nat.add_sub_cancel' h2]
  subst hx' hy'
  unfold NoWrap at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [AllocModel] {d : DataMem} {own ro : List Rng}

theorem Sep.nwOf (h : Sep d own ro) (i : Nat) {B : BitVec 64} {N : Nat} (hi : (own ++ ro)[i]? = some (B, N)) :
    NoWrap B N :=
  h.nw _ (List.mem_of_getElem? hi)

/-- A range inside cell `i`: data memory. -/
theorem Sep.mapAt (h : Sep d own ro) (i : Nat) {X : Rng} (hi : (own ++ ro)[i]? = some X) {x : BitVec 64} {n : Nat}
    (hw : Wi (x, n) X) : Mapped d x n := (h.wIn ⟨X, hi, hw⟩).1

/-- A range inside cell `i`: no wrap. -/
theorem Sep.nwAt (h : Sep d own ro) (i : Nat) {X : Rng} (hi : (own ++ ro)[i]? = some X) {x : BitVec 64} {n : Nat}
    (hw : Wi (x, n) X) : NoWrap x n := (h.wIn ⟨X, hi, hw⟩).2.1

/-- A range inside cell `i`: apart from the registry. -/
theorem Sep.regAt (h : Sep d own ro) (i : Nat) {X : Rng} (hi : (own ++ ro)[i]? = some X) {x : BitVec 64} {n : Nat}
    (hw : Wi (x, n) X) : Apart x n base size := (h.wIn ⟨X, hi, hw⟩).2.2

/-- Two nonempty ranges inside cells `i ≠ j`, one of them owned: apart. -/
theorem Sep.apAt (h : Sep d own ro) (i j : Nat) {X Y : Rng} (hi : (own ++ ro)[i]? = some X)
    (hj : (own ++ ro)[j]? = some Y) {no : Nat} (hl : own.length = no) (hij : i ≠ j) (ho : i < no ∨ j < no)
    {x y : BitVec 64} {n n' : Nat} (hx : Wi (x, n) X) (hy : Wi (y, n') Y) (hn : 0 < n) (hn' : 0 < n') :
    Apart x n y n' := by
  subst hl
  rcases ho with ho | ho
  · rw [List.getElem?_append_left ho] at hi
    exact (ap_wi hx hy (h.ap_idx hi hj hij)).apart hn hn'
  · rw [List.getElem?_append_left ho] at hj
    exact ((ap_wi hy hx (h.ap_idx hj hi (Ne.symm hij))).apart hn' hn).symm

end

/-- A classic contract weakened to its views. -/
theorem Spec.view [XHost0] {e : Int64} {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : Spec e P Q) (hp : ∀ m, P' m → P m) (hq : ∀ m m', Q m m' → Q' m m') : Spec e P' Q' := fun m hm =>
  (h m (hp m hm)).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hq _ _ h3⟩

/-- A frame stated as ranges (`InRange x n a ∨ …`), as cells. -/
theorem sameOutside_cells {d d' : DataMem} {R : BitVec 64 → Prop} {F : List Rng} (h : SameOutside d d' R)
    (hR : ∀ a, R a → ∃ c ∈ F, In c a) : SameOutside d d' fun a => ∃ c ∈ F, In c a := h.mono hR

/-- Memory unchanged: no cell written. -/
theorem sameOutside_eq {d d' : DataMem} (h : d' = d) (F : List Rng) : SameOutside d d' fun a => ∃ c ∈ F, In c a :=
  fun _ _ => by rw [h]

/-- A frame with the registry and the bytes that were not data memory, as an `Eff`. -/
theorem eff_cells [AllocModel] {d d' : DataMem} {R : BitVec 64 → Prop} {F : List Rng} (h : SameOutside d d' R)
    (hk : Kept d d') (hR : ∀ a, R a → (∃ c ∈ F, In c a) ∨ InRange base size a ∨ d.get? a = none) :
    Eff d d' F :=
  ⟨h.mono hR, hk⟩

theorem cells_cons {a : BitVec 64} {c : Rng} {F : List Rng} :
    (∃ x ∈ c :: F, In x a) ↔ In c a ∨ ∃ x ∈ F, In x a := by
  simp

theorem cells_nil {a : BitVec 64} : (∃ x ∈ ([] : List Rng), In x a) ↔ False := by simp

end

end X86.Auto.V

/-! ## `pre_c` -/

namespace X86.Auto.ViewC

open Lean Meta Elab Tactic X86 X86.Auto.V

/-- A cell of the `Sep`: index, base split into root and offset (its proof as syntax), owned. -/
public meta structure Cell where
  idx : Nat
  root : Expr
  off : Expr
  pf : Term
  owned : Bool

public meta partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnfD (← instantiateMVars e)
  match_expr e with
  | List.cons _ a t => return a :: (← listElems t)
  | List.nil _ => return []
  | _ => throwError "pre_c: not a list literal{indentExpr e}"

/-- A natural-number literal offset `BitVec.ofNat 64 k` or a numeral. -/
public meta def litOff? (b : Expr) : MetaM (Option Expr) := do
  let b ← instantiateMVars b
  match_expr b with
  | BitVec.ofNat _ k => return some k
  | OfNat.ofNat _ n _ => match n with
    | .lit (.natVal k) => return some (mkNatLit k)
    | _ => return none
  | _ => return none

/-- `x` as a root plus an offset: `(root, offset, proof of x = root + BitVec.ofNat 64 offset)`. -/
public meta partial def decomp (x : Expr) : TermElabM (Expr × Expr × Term) := do
  let x ← instantiateMVars x
  let base : TermElabM (Expr × Expr × Term) := do
    return (x, mkNatLit 0, ← `(ofs_zero $(← Term.exprToSyntax x)))
  match_expr x with
  | HAdd.hAdd _ _ _ _ a b =>
    match ← litOff? b with
    | some k =>
      let (r, o, p) ← decomp a
      return (r, ← mkAppM ``HAdd.hAdd #[o, k], ← `(ofs_add $p $(← Term.exprToSyntax k)))
    | none => base
  | HSub.hSub _ _ _ _ a b =>
    match ← litOff? b with
    | some k =>
      let (r, o, p) ← decomp a
      return (r, ← mkAppM ``HSub.hSub #[o, k], ← `(ofs_sub $p $(← Term.exprToSyntax k) (by omega)))
    | none => base
  | _ => base

public meta def sameRoot (a b : Expr) : MetaM Bool := do
  let s ← saveState
  if ← withReducible (isDefEq a b) then return true
  s.restore
  try
    if ← withTransparency .default (isDefEq a b) then return true
  catch _ => pure ()
  s.restore
  return false

/-- The cells of `hS : Sep d own ro`, and `own.length`. -/
public meta def cellsOf (hS : Expr) : TermElabM (Array Cell × Nat) := do
  let ty ← whnfR (← instantiateMVars (← inferType hS))
  let args := ty.getAppArgs
  unless ty.isAppOf ``X86.Auto.V.Sep && args.size == 4 do throwError "pre_c: not a Sep{indentExpr ty}"
  let own ← listElems args[2]!
  let ro ← listElems args[3]!
  let mut out := #[]
  for (c, j) in (own ++ ro).zipIdx do
    let b ← mkAppM ``Prod.fst #[c]
    let b ← whnfR b
    let (r, o, p) ← decomp b
    out := out.push { idx := j, root := r, off := o, pf := p, owned := j < own.length }
  return (out, own.length)

/-- `Mapped`, `NoWrap` or `Apart` under binders. -/
public meta def positional (t : Expr) : MetaM Bool := forallTelescope t fun _ b => do
  let b ← whnfR b
  return b.isAppOf ``Mapped || b.isAppOf ``NoWrap || b.isAppOf ``Apart

/-- Runs `tac` on the main goal; true when it closes it, the state restored otherwise. -/
public meta def tryClose (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    Term.withoutErrToSorry tac
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore; return false
  catch _ =>
    s.restore; return false

/-- One positional fact `Mapped d x n`, `NoWrap x n`, `Apart x n y n'` (either side the registry) from the cells. -/
public meta def solveAtom (hS : Term) (cells : Array Cell) (no : Nat) : TacticM Bool := withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let args := t.getAppArgs
  let cand (x : Expr) : TacticM (Array (Cell × Expr × Term)) := do
    let (r, o, p) ← decomp x
    let mut out := #[]
    for c in cells do
      if ← sameRoot r c.root then out := out.push (c, o, p)
    return out
  let wi (c : Cell) (p : Term) : TacticM Term := do
    `(wi_at (Sep.nwOf $hS $(quote c.idx) rfl) $c.pf $p (by omega) (by omega) (by omega))
  let one (x : Expr) (mk : Cell → Term → TacticM Term) : TacticM Bool := do
    for (c, _, p) in ← cand x do
      let e ← mk c (← wi c p)
      if ← tryClose (evalTactic (← `(tactic| exact $e))) then return true
    return false
  let isBase (y : Expr) : Bool := y.isAppOf ``AllocModel.base
  if t.isAppOf ``Mapped && args.size == 3 then
    one args[1]! fun c w => `(Sep.mapAt $hS $(quote c.idx) rfl $w)
  else if t.isAppOf ``NoWrap && args.size == 2 then
    one args[0]! fun c w => `(Sep.nwAt $hS $(quote c.idx) rfl $w)
  else if t.isAppOf ``Apart && args.size == 4 then
    let (x, y) := (args[0]!, args[2]!)
    if isBase y then
      one x fun c w => `(Sep.regAt $hS $(quote c.idx) rfl $w)
    else if isBase x then
      one y fun c w => `(Apart.symm (Sep.regAt $hS $(quote c.idx) rfl $w))
    else
      let cx ← cand x
      let cy ← cand y
      for (c1, _, p1) in cx do
        for (c2, _, p2) in cy do
          let e ← if c1.idx == c2.idx then
              `(apart_at (Sep.nwOf $hS $(quote c1.idx) rfl) $c1.pf $p1 $p2 (by omega) (by omega) (by omega)
                (by omega) (by omega))
            else if c1.owned || c2.owned then
              `(Sep.apAt $hS $(quote c1.idx) $(quote c2.idx) rfl rfl (no := $(quote no)) rfl (by decide)
                (by decide) $(← wi c1 p1) $(← wi c2 p2) (by omega) (by omega))
            else continue
          if ← tryClose (evalTactic (← `(tactic| exact $e))) then return true
      return false
  else return false

/-- Splits conjunctions and implications, then `solveAtom`; what it cannot prove is left. `top`: also split a
structure. -/
public meta partial def preC (hS : Term) (cells : Array Cell) (no : Nat) (eqs : Array Term) (top : Bool) :
    TacticM Unit := withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  if t.isForall then
    if ← positional t then
      let s ← saveState
      evalTactic (← `(tactic| intro))
      preC hS cells no eqs false
      unless (← getGoals).isEmpty do s.restore
  else if t.isAppOf ``And || (top && isStructure (← getEnv) (t.getAppFn.constName?.getD .anonymous) &&
      !t.isAppOf ``Mapped && !t.isAppOf ``NoWrap && !t.isAppOf ``Apart) then
    let gs ← (← getMainGoal).constructor
    let mut left := #[]
    for g in gs do
      setGoals [g]
      preC hS cells no eqs false
      left := left ++ (← getGoals)
    setGoals left.toList
  else
    for e in eqs do
      unless (← getGoals).isEmpty do
        try evalTactic (← `(tactic| rw [$e:term])) catch _ => pure ()
    unless (← getGoals).isEmpty do
      let _ ← solveAtom hS cells no

end X86.Auto.ViewC

namespace X86.Auto.V

open Lean Elab Tactic in
/-- `pre_c hS [e, …]`: positional facts (`Mapped`, `NoWrap`, `Apart`, the registry's) from `hS : Sep d own ro`, each
address found in a cell by its root and offset; `e, …` rewritten first. Splits a structure or conjunction and leaves
the rest. -/
elab "pre_c " hS:term:max " [" eqs:term,* "]" : tactic => withMainContext do
  let h ← Term.elabTerm hS none
  let (cells, no) ← X86.Auto.ViewC.cellsOf h
  X86.Auto.ViewC.preC (← Term.exprToSyntax h) cells no eqs.getElems true

open Lean Elab Tactic in
/-- `pre_c hS`: `pre_c hS []`. -/
elab "pre_c " hS:term:max : tactic => withMainContext do
  let h ← Term.elabTerm hS none
  let (cells, no) ← X86.Auto.ViewC.cellsOf h
  X86.Auto.ViewC.preC (← Term.exprToSyntax h) cells no #[] true

/-- `cells_or`: a frame's disjunct (`h`, after `intro a h; rcases h with h | …`) inside the cells. -/
macro "cells_or" : tactic =>
  `(tactic| simp only [cells_cons, cells_nil, In, or_false, true_or, or_true, *])

end X86.Auto.V

/-! ## `view_contract` -/

namespace X86.Auto.ViewC

open Lean Meta Elab Command Term X86

/-- One line, in the current scope. -/
public meta def pp1 (e : Expr) : MetaM String := return (← ppExpr e).pretty 100000

public meta partial def conjs (e : Expr) : List Expr :=
  match_expr e with
  | And a b => a :: conjs b
  | _ => [e]

public meta partial def disjs (e : Expr) : List Expr :=
  match_expr e with
  | Or a b => a :: disjs b
  | _ => [e]


/-- `m.dmem`, as the field's function applied. -/
public meta def dmemOf (m : Expr) : MetaM Expr := do
  mkAppM ((← whnf (← inferType m)).getAppFn.constName! ++ `dmem) #[m]

/-- Binders as text (instance binders unnamed). -/
public meta def bindersText (xs : Array Expr) : MetaM String := do
  let mut out := ""
  for x in xs do
    let d ← x.fvarId!.getDecl
    let ty ← pp1 d.type
    out := out ++ match d.binderInfo with
      | .instImplicit => s!" [{ty}]"
      | .implicit | .strictImplicit => s!" \{{d.userName} : {ty}}"
      | .default => s!" ({d.userName} : {ty})"
  return out

public meta def hasHost (xs : Array Expr) : MetaM Bool := xs.anyM fun x => do
  let t ← inferType x
  return t.isAppOf ``X86.XHostV || t.isAppOf ``X86.XHost || t.isAppOf ``X86.XHost0

/-- Binders as text, with an `[AllocModel]` (the views') when missing. -/
public meta def bindersA (xs : Array Expr) : MetaM String := do
  let has ← xs.anyM fun x => return (← inferType x).isAppOf ``X86.AllocModel
  return (← bindersText xs) ++ (if has then "" else " [X86.AllocModel]")

/-- Elaborates `text` as commands, one per paragraph. -/
public meta def elabText (text : String) : CommandElabM Unit := do
  for c in text.splitOn "\n\n" do
    if c.trimAscii.isEmpty then continue
    match Parser.runParserCategory (← getEnv) `command c with
    | .ok stx => elabCommand stx
    | .error e => throwError "view_contract: cannot parse the generated text: {e}\n{c}"

/-- The text of `N.PreV`, `N.PreV.pre`. -/
public meta def preText (n : String) (pre : Name) (preS : String) (ros : Array Name) :
    TermElabM (String × String) := do
  let ci ← getConstInfo pre
  let fields := getStructureFields (← getEnv) pre
  forallTelescopeReducing ci.type fun xs _ => do
    let m := xs.back!
    let mN := (← m.fvarId!.getDecl).userName
    let ps := xs.pop
    let self ← mkFreshExprMVar (mkAppN (Lean.mkConst pre (ci.levelParams.map mkLevelParam)) xs)
    let mut tys : Array (Name × Expr) := #[]
    for f in fields do
      let pj := Lean.mkConst (pre ++ f) (ci.levelParams.map mkLevelParam)
      tys := tys.push (f, ← instantiateForall (← inferType pj) (xs.push self))
    -- cells: the `Mapped` fields' ranges
    let mut own : Array Expr := #[]
    let mut ro : Array Expr := #[]
    for (f, t) in tys do
      let t ← whnfR t
      if t.isAppOf ``Mapped && t.getAppNumArgs == 3 then
        let c ← mkAppM ``Prod.mk #[t.getAppArgs[1]!, t.getAppArgs[2]!]
        if ← (own ++ ro).anyM (fun x => (isDefEq c x : MetaM Bool)) then continue
        if ros.contains f then ro := ro.push c else own := own.push c
    let rng ← mkAppM ``Prod #[mkApp (Lean.mkConst ``BitVec) (mkNatLit 64), Lean.mkConst ``Nat]
    let dm ← dmemOf m
    let hasA ← ps.anyM fun x => return (← inferType x).isAppOf ``X86.AllocModel
    let withA {α : Type} (k : TermElabM α) : TermElabM α :=
      if hasA then k else withLocalDecl `instA .instImplicit (Lean.mkConst ``X86.AllocModel) fun _ => k
    withA do
    let sepT ← mkAppM ``X86.Auto.V.Sep #[dm, ← mkListLit rng own.toList, ← mkListLit rng ro.toList]
    -- kept: what `pre_c` cannot prove from the cells and the other fields
    let kept ← withLocalDeclD `hS sepT fun _ => do
      let np ← tys.filterM fun (_, t) => return !(← positional t)
      withLocalDeclsDND np fun _ => do
        let mut acc : Array (Name × Expr) := #[]
        for (f, t) in tys do
          unless ← positional t do
            acc := acc.push (f, t)
            continue
          let g ← mkFreshExprMVar t
          let ok ← try
              let tac ← `(tactic| pre_c $(mkIdent `hS))
              let gs ← withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.evalTactic tac)
              pure gs.isEmpty
            catch _ => pure false
          unless ok do acc := acc.push (f, t)
        return acc
    let bs ← bindersA ps
    let MD ← pp1 (← inferType m)
    let mut s := s!"structure {n}.PreV{bs} ({mN} : {MD}) : Prop where\n  sep : {← pp1 sepT}\n"
    for (f, t) in kept do s := s ++ s!"  {f} : {← pp1 t}\n"
    let pf := s!"theorem {n}.PreV.pre{bs} \{{mN} : {MD}} (h : {n}.PreV {mN}) : {preS} {mN} := by\n" ++
      s!"  obtain ⟨hS, {", ".intercalate (kept.toList.map fun (f, _) => toString f)}⟩ := h\n" ++
      s!"  pre_c hS\n  all_goals assumption\n"
    return (s ++ "\n" ++ pf, bs ++ (if ← hasHost ps then "" else " [X86.XHost0]"))

/-- The text of `N.PostV`, `N.PostV.of`; `none` when `Post` is not a conjunction with a frame and `Saved`. -/
public meta def postText (n : String) (post : Name) (postS : String) : TermElabM (Option String) := do
  let ci ← getConstInfo post
  forallTelescopeReducing ci.type fun xs _ => do
    let m := xs[xs.size - 2]!
    let m' := xs.back!
    let (mN, mN') := ((← m.fvarId!.getDecl).userName, (← m'.fvarId!.getDecl).userName)
    let some body ← unfoldDefinition? (mkAppN (Lean.mkConst post (ci.levelParams.map mkLevelParam)) xs)
      | return none
    let body ← whnfCore body
    let cs := conjs body
    let dm ← dmemOf m
    let dm' ← dmemOf m'
    let rng ← mkAppM ``Prod #[mkApp (Lean.mkConst ``BitVec) (mkNatLit 64), Lean.mkConst ``Nat]
    -- the frame: (conjunct index, cells, registry, disjuncts, `=`)
    let mut frame : Option (Nat × List Expr × Bool × Nat × Bool) := none
    let mut saved : Option Nat := none
    let mut kept : Array (Nat × Expr) := #[]
    for (c, i) in cs.zipIdx do
      if c.isAppOf ``Saved then saved := some i; continue
      if frame.isNone && c.isAppOf ``SameOutside && c.getAppNumArgs == 3 then
        if ← isDefEq c.getAppArgs[0]! dm then
          let r := c.getAppArgs[2]!
          let fr ← withLocalDeclD `a (mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)) fun a => do
            let ds := disjs (← whnfCore (mkApp r a)).headBeta
            let mut cells := #[]
            let mut reg := false
            for dj in ds do
              let dj ← whnfR dj
              unless dj.isAppOf ``InRange && dj.getAppNumArgs == 3 do return none
              let (x, k) := (dj.getAppArgs[0]!, dj.getAppArgs[1]!)
              if x.isAppOf ``AllocModel.base then reg := true
              else cells := cells.push (← mkAppM ``Prod.mk #[x, k])
            return some (cells.toList, reg, ds.length)
          if let some (cells, reg, k) := fr then frame := some (i, cells, reg, k, false); continue
      if frame.isNone && c.isAppOf ``Eq && c.getAppNumArgs == 3 then
        if (← isDefEq c.getAppArgs[1]! dm') && (← isDefEq c.getAppArgs[2]! dm) then
          frame := some (i, [], false, 0, true); continue
      kept := kept.push (i, c)
    let some (fi, cells, reg, k, isEq) := frame | return none
    let some si := saved | return none
    let bs ← bindersA (xs.pop.pop)
    let MD ← pp1 (← inferType m)
    let F ← pp1 (← mkListLit rng cells)
    let mut s := s!"structure {n}.PostV{bs} ({mN} {mN'} : {MD}) : Prop where\n"
    s := s ++ (if reg then s!"  eff : X86.Auto.V.Eff {mN}.dmem {mN'}.dmem {F}\n  saved : X86.Saved {mN} {mN'}\n"
      else s!"  post : X86.Auto.V.PostN {mN} {mN'} {F}\n")
    for ((_, t), j) in kept.toList.zipIdx do s := s ++ s!"  q{j} : {← pp1 t}\n"
    let pat := ", ".intercalate ((List.range cs.length).map fun i => s!"c{i}")
    let alts := " | ".intercalate ((List.range k).map fun _ => "h")
    let tac := s!"(by intro a h; rcases h with {alts} <;> cells_or)"
    let fr := if isEq then s!"X86.Auto.V.sameOutside_eq c{fi} _"
      else if reg then s!"X86.Auto.V.eff_cells c{fi} c{si}.2.1 {tac}"
      else s!"X86.Auto.V.sameOutside_cells c{fi} {tac}"
    let qs := String.join (kept.toList.map fun (i, _) => s!", c{i}")
    let ctor := if reg then s!"⟨{fr}, c{si}{qs}⟩" else s!"⟨⟨{fr}, c{si}⟩{qs}⟩"
    let pf := s!"theorem {n}.PostV.of{bs} \{{mN} {mN'} : {MD}} (h : {postS} {mN} {mN'}) :\n" ++
      s!"    {n}.PostV {mN} {mN'} := by\n  obtain ⟨{pat}⟩ := h\n  exact {ctor}\n"
    return some (s ++ "\n" ++ pf)

public meta def viewContract (print : Bool) (n pre post : Ident) (ros : Array Ident) : CommandElabM Unit := do
  let preN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo pre
  let postN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo post
  unless isStructure (← getEnv) preN do throwError "view_contract: {preN} is not a structure"
  let nS := n.getId.toString
  let (preT, bsH) ← liftTermElabM <|
    preText nS preN pre.getId.toString (ros.map fun i => i.getId)
  let some postT ← liftTermElabM <| postText nS postN post.getId.toString
    | do
      if print then logInfo preT
      elabText preT
      logInfo m!"view_contract: {postN} is not a conjunction with a frame (SameOutside or m'.dmem = m.dmem) and \
        Saved: only {nS}.PreV and {nS}.PreV.pre"
  let specT := s!"theorem {nS}.specV{bsH} \{e : Int64} (h : X86.Spec e {pre.getId} {post.getId}) :\n" ++
    s!"    X86.Spec e {nS}.PreV {nS}.PostV :=\n" ++
    s!"  X86.Auto.V.Spec.view h (fun _ hp => {nS}.PreV.pre hp) (fun _ _ hq => {nS}.PostV.of hq)\n"
  let text := preT ++ "\n" ++ postT ++ "\n" ++ specT
  if print then logInfo text
  elabText text

end X86.Auto.ViewC

namespace X86.Auto.V

open Lean Elab Command in
/-- `view_contract N from Pre Post ro [f, …]`: `N.PreV`, `N.PreV.pre`, `N.PostV`, `N.PostV.of`, `N.specV` (module
doc). `view_contract?` also prints the generated text. -/
elab "view_contract " n:ident " from " pre:ident post:ident &" ro " "[" ros:ident,* "]" : command =>
  X86.Auto.ViewC.viewContract false n pre post ros.getElems

open Lean Elab Command in
/-- `view_contract` printing the generated text. -/
elab "view_contract? " n:ident " from " pre:ident post:ident &" ro " "[" ros:ident,* "]" : command =>
  X86.Auto.ViewC.viewContract true n pre post ros.getElems

end X86.Auto.V
