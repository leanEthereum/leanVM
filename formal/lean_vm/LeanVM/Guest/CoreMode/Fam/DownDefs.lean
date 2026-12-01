/-
  LeanVM.Guest.CoreMode.Fam.DownDefs

  The facts carried to callees, every family's check of one function in one walk of its body at the generator's hints
  (`downH`): what `Gen/Down*` evaluate. Their soundness is `Fam/ResDown.lean`.
-/

module

public import LeanVM.Guest.CoreMode.Fam.TabDefs
public import LeanVM.Guest.CoreMode.Fam.Spine
public import LeanVM.Guest.CoreMode.Fam.CarryDefs
public import LeanVM.Guest.CoreMode.Fam.ExpCDefs
public import LeanVM.Guest.CoreMode.Fam.LinkDefs

/-!
# The facts carried to callees, in one walk

The families' checks (the carried and nonzero facts `Res.carryG`, `Res.carryNzG`, the exponent bounds
`CoreMode.carryExpB`, the callers' `Res.callersG`, `Res.callersM`, `Res.callersB`) each walk a whole body and search
its whole spine. `downH` walks it once (`allB`), at the generator's hints (`DownHints`, `Fam/TabDefs.lean`): each
search over the sub-spine the hints name, each list of functions read through its table (`DownT`, each table pinned to its
list by `tabOk`). At an atom it checks the carried facts' heap witness and a dynamic allocation's size, at a call site
each family's site check (`siteD`), the callee's index read once.
-/

namespace LeanVM.Guest.Res

open LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Exec (natSeq)

@[expose] public section

/-! ## Each family's checks at the hints -/

/-- `selTabB` over a spine and selectors. -/
noncomputable def selTabS (sp : List Ev) (sels : List (V × ℕ)) (v : V) : Bool :=
  sp.any fun
    | .atom (.load d p off) => veq d v && sp.any (fun
        | .atom (.mul q a b) => veq q p && (selTabAt sp sels a b off || selTabAt sp sels b a off)
        | _ => false)
    | _ => false

/-- `kvNz` by the tables of `carriedNz` and `ownNz`. -/
noncomputable def kvNzH (T O : NTab ℕ) (fn : Fn) : List V :=
  ((T.at fn.id).filterMap fun i ↦ fn.params[i]?) ++ (if fn.loop then fn.params.take 1 else []) ++
    (O.at fn.id).map V.n

/-- `upChk` over a sub-spine. -/
noncomputable def upChkH (fn : Fn) (sp : List Ev) (i : ℕ) : Bool :=
  match fn.params[i]? with
  | some p => nzOf [] sp nzDepth p
  | none => allB (fun _ s ↦ retNz (i - fn.params.length) sp s) fn.body (spineE fn.body)

/-- `ownChk` over a sub-spine, the table read first. -/
noncomputable def ownChkH (fn : Fn) (sp : List Ev) (v : V) : Bool :=
  selTabS sp (topSelsC fn.body) v || armNzB v fn.body

/-- `pin` over a sub-spine. -/
noncomputable def pinH (fn : Fn) (sp : List Atom) : Kd → V → Bool
  | .inK, v => kOf (cvars fn .inK) sp kDepth v
  | .tab, v => pin fn .tab v

/-- **`siteC` by the table of `carried`**, over a sub-spine, `c` the callee's index. -/
noncomputable def siteCH (T : NTab (ℕ × Kd)) (fn : Fn) (sp : List Atom) (c : ℕ) (args : List V) : Bool :=
  (T.at c).all fun e ↦ match args[e.1]? with
    | some a => pinH fn sp e.2 a
    | none => false

/-- **`siteNz` by the table of `carriedNz`**, over a sub-spine, `c` the callee's index. -/
noncomputable def siteNzH (T : NTab ℕ) (kv : List V) (sp : List Ev) (c : ℕ) (args : List V) : Bool :=
  (T.at c).all fun i ↦ match args[i]? with
    | some a => nzOf kv sp nzDepth a
    | none => false

/-- **`carryExpB`'s check of a site by the table of its list**, over a sub-spine, `c` the callee's index. -/
noncomputable def siteExpH (T : NTab (ℕ × ℕ × ℕ)) (fn : Fn) (sp : List Ev) (c : ℕ) (args : List V) : Bool :=
  (T.at c).all fun e ↦ match args[e.1]? with
    | some a => CoreMode.constExpS a e.2.1 e.2.2 sp || CoreMode.armExpB a e.2.1 e.2.2 fn.body ||
        CoreMode.rcExpB fn.body a e.2.1 e.2.2 || (T.at fn.id).any fun e' ↦ decide (fn.params[e'.1]? = some a) && Nat.ble e.2.1 e'.2.1 &&
          Nat.ble e'.2.2 e.2.2
    | none => false

/-- **`callersG`'s check of a site by the table of its list**: the index `k` of `fn` that of each caller of the
callee `f` (index `c`), or `fn` is the callee, a loop. -/
noncomputable def siteGH (T : NTab ℕ) (fn : Fn) (k : ℕ) (f : FnId) (c : ℕ) : Bool :=
  (T.at c).all fun d ↦ Nat.beq d k || (fn.id == f && fn.loop)

/-- **`callersM`'s check of a site by the table of its list**: `k` among the callee's callers' indices, or `fn` the
callee, a loop. -/
noncomputable def siteMH (T : NTab (List ℕ)) (fn : Fn) (k : ℕ) (f : FnId) (c : ℕ) : Bool :=
  (T.at c).all fun cs ↦ cs.contains k || (fn.id == f && fn.loop)

/-- **`callersB`'s check of a site by the table of its link's callees**: the callee not linked, or `k` the caller's
index `o`, or `fn` the callee, a loop. -/
noncomputable def siteBH (T : NTab Unit) (o : ℕ) (fn : Fn) (k : ℕ) (f : FnId) (c : ℕ) : Bool :=
  (T.at c).isEmpty || Nat.beq k o || (fn.id == f && fn.loop)

/-! ## Every family in one walk -/

/-- **The tables the families read**, each pinned to its list by `tabOk` (`Gen/DownTab.lean`), and the index of the
linked callees' caller. -/
structure DownT where
  carried : NTab (ℕ × Kd)
  cnz : NTab ℕ
  up : NTab ℕ
  own : NTab ℕ
  exp : NTab (ℕ × ℕ × ℕ)
  term : NTab ℕ
  gl : NTab (List ℕ)
  mono : NTab ℕ
  any : NTab Unit
  anyO : ℕ

/-- **A function's hints**: the sub-spines of the carried facts' searches (over `Res.spine`), of the nonzero facts'
and of the exponent bounds' (over `Memory.spineE`), each a bitset. -/
structure DownHints where
  g : ℕ
  nz : ℕ
  exp : ℕ

/-- **Every family's check of a call site**, `k` the caller's index, `c` the callee's. -/
noncomputable def siteD (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (f : FnId)
    (args : List V) (c : ℕ) : Bool :=
  siteCH D.carried fn spA c args && siteNzH D.cnz kv spN c args && siteExpH D.exp fn spX c args &&
    siteGH D.term fn k f c && siteMH D.gl fn k f c && siteGH D.mono fn k f c && siteBH D.any D.anyO fn k f c

/-- A dynamic allocation's size nonzero in `K`. -/
noncomputable def nzAtom (kv : List V) (sp : List Ev) : Atom → Bool
  | .hint (.allocDyn _ s) => nzOf kv sp nzDepth s
  | _ => true

/-- **Every family's check of a statement**: an atom's (a heap witness, a dynamic allocation's size), a call site's
(`siteD`, the callee's index evaluated first). -/
noncomputable def stmtD (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) :
    Stmt → Bool
  | .atom a => witAtomC fn spA a && nzAtom kv spN a
  | .call f args _ => natSeq f (siteD D fn spA kv spN spX k f args)
  | .callIf _ f args => natSeq f (siteD D fn spA kv spN spX k f args)
  | .dispatch _ fs args _ => fs.all fun f ↦ natSeq f (siteD D fn spA kv spN spX k f args)
  | _ => true

/-- **`downH`'s walk over statements `ss` of `fn`'s body**, at its hints `w`. -/
noncomputable def downWalk (D : DownT) (fn : Fn) (w : DownHints) (ss : List Stmt) : Bool :=
  natSeq fn.id fun k ↦
    allB (fun _ s ↦ stmtD D fn (pickB w.g (spine fn.body)) (kvNzH D.cnz D.own fn) (pickB w.nz (spineE fn.body))
      (pickB w.exp (spineE fn.body)) k s) ss (spineE fn.body)

/-- **`stmtD` by the recursors** (`stmtDK_eq`): one dispatch on the statement and its atom, an atom but a hint passing
at once, where `stmtD`, `witAtomC` and `nzAtom` each dispatch through their `match`es. -/
noncomputable def stmtDK (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (s : Stmt) :
    Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ _ ↦ true)
      (fun h ↦ witAtomC fn spA (.hint h) && nzAtom kv spN (.hint h)) (fun _ _ ↦ true))
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun f args _ ↦ natSeq f (siteD D fn spA kv spN spX k f args))
    (fun _ f args ↦ natSeq f (siteD D fn spA kv spN spX k f args))
    (fun _ fs args _ ↦ fs.all fun f ↦ natSeq f (siteD D fn spA kv spN spX k f args)) (fun _ ↦ true)

theorem stmtDK_eq (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (s : Stmt) :
    stmtDK D fn spA kv spN spX k s = stmtD D fn spA kv spN spX k s := by
  cases s with
  | atom a => cases a <;> rfl
  | _ => rfl

/-- `downWalk` at `stmtDK` (`downWalkK_eq`). -/
noncomputable def downWalkK (D : DownT) (fn : Fn) (w : DownHints) (ss : List Stmt) : Bool :=
  natSeq fn.id fun k ↦
    allB (fun _ s ↦ stmtDK D fn (pickB w.g (spine fn.body)) (kvNzH D.cnz D.own fn) (pickB w.nz (spineE fn.body))
      (pickB w.exp (spineE fn.body)) k s) ss (spineE fn.body)

theorem downWalkK_eq (D : DownT) (fn : Fn) (w : DownHints) (ss : List Stmt) :
    downWalkK D fn w ss = downWalk D fn w ss := by
  simp only [downWalkK, downWalk, stmtDK_eq]

/-- **`downH`'s checks of the callee words and own values.** -/
noncomputable def downRest (D : DownT) (fn : Fn) (w : DownHints) : Bool :=
  natSeq fn.id fun k ↦
    (D.up.at k).all (upChkH fn (pickB w.nz (spineE fn.body))) &&
      (D.own.at k).all fun v ↦ ownChkH fn (pickB w.nz (spineE fn.body)) (V.n v)

/-- **The facts carried to callees, every family's check of one function**, at its hints `w`. -/
noncomputable def downH (D : DownT) (fn : Fn) (w : DownHints) : Bool := downWalk D fn w fn.body && downRest D fn w

theorem downH_eq_K (D : DownT) (fn : Fn) (w : DownHints) : downH D fn w = (downWalkK D fn w fn.body && downRest D fn w) := by
  rw [downH, downWalkK_eq]

/-- **`downH` over windows of the statements `ss`**, `ns` their lengths: a long body's walk in parts the kernel checks
apart, then its other checks. -/
noncomputable def downWins (D : DownT) (fn : Fn) (w : DownHints) : List Stmt → List ℕ → Bool
  | ss, [] => ss.isEmpty && downRest D fn w
  | ss, n :: ns => downWalk D fn w (ss.take n) && downWins D fn w (ss.drop n) ns

end

end LeanVM.Guest.Res
