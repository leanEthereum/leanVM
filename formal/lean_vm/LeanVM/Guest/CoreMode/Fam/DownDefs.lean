/-
  LeanVM.Guest.CoreMode.Fam.DownDefs

  The facts carried to callees, every family's check of one function in one walk of its body at the generator's hints
  (`downH`): what `Gen/Down*` evaluate. Their soundness is `Fam/ResDown.lean`.
-/

module

public import LeanVM.Guest.CoreMode.Fam.TabDefs
public import LeanVM.Guest.CoreMode.Fam.CarryDefs
public import LeanVM.Guest.CoreMode.Fam.ExpCDefs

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

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (spine)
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
        CoreMode.rcExpS a e.2.1 e.2.2 sp || (T.at fn.id).any fun e' ↦ decide (fn.params[e'.1]? = some a) && Nat.ble e.2.1 e'.2.1 &&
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

/-- **A function's hints**: the sub-spines of the carried facts' searches (over `Bridge.spine`), of the nonzero facts'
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

/-- **Every family's check of a statement** but the heap witnesses' (`witS`, in its context): an atom's (a dynamic
allocation's size), a call site's (`siteD`, the callee's index evaluated first). -/
noncomputable def stmtD (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) :
    Stmt → Bool
  | .atom a => nzAtom kv spN a
  | .call f args _ => natSeq f (siteD D fn spA kv spN spX k f args)
  | .callIf _ f args => natSeq f (siteD D fn spA kv spN spX k f args)
  | .dispatch _ fs args _ => fs.all fun f ↦ natSeq f (siteD D fn spA kv spN spX k f args)
  | _ => true

/-- **`downH`'s walk over statements `ss` of `fn`'s body**, at its hints `w`. -/
noncomputable def downWalk (D : DownT) (fn : Fn) (w : DownHints) (ss : List Stmt) : Bool :=
  natSeq fn.id fun k ↦
    allB (fun ctx s ↦ stmtD D fn (pickB w.g (spine fn.body)) (kvNzH D.cnz D.own fn) (pickB w.nz (spineE fn.body))
      (pickB w.exp (spineE fn.body)) k s && witS fn (pickB w.g (spine fn.body)) ctx s) ss (spineE fn.body)

/-- **`downH`'s checks of the callee words and own values.** -/
noncomputable def downRest (D : DownT) (fn : Fn) (w : DownHints) : Bool :=
  natSeq fn.id fun k ↦
    (D.up.at k).all (upChkH fn (pickB w.nz (spineE fn.body))) &&
      (D.own.at k).all fun v ↦ ownChkH fn (pickB w.nz (spineE fn.body)) (V.n v)

/-- **The facts carried to callees, every family's check of one function**, at its hints `w`. -/
noncomputable def downH (D : DownT) (fn : Fn) (w : DownHints) : Bool := downWalk D fn w fn.body && downRest D fn w

/-! ## The kernel's forms

`armNzB`, `armExpB` and `scanCall` each walk the body's top level again at every value they are asked of; the kernel's
forms search lists of what they read instead (`topArmsE`, `topCalls`, `armNzB_eqA`, `armExpB_eqA`, `scanCall_eqA`), each
one term of a function, so the kernel's cache evaluates it once, where a check first reads it, and dispatch once per
statement and atom (`stmtDK`). -/

/-- The spines of the arms of each top-level `match` before any statement that may return: what `armNzB` and
`armExpB` search. -/
noncomputable def topArmsE : List Stmt → List (List (List Ev))
  | [] => []
  | s :: ss => (match s with
      | .match_ _ (a :: as) => [(a :: as).map spineE]
      | _ => []) ++ (bif Bridge.noRet [s] then topArmsE ss else [])

/-- The top-level calls before any statement that may return: what `scanCall` searches. -/
noncomputable def topCalls : List Stmt → List (FnId × List V × List V)
  | [] => []
  | s :: ss => (match s with
      | .call f args rets => [(f, args, rets)]
      | _ => []) ++ (bif Memory.Stmt.noRet s then topCalls ss else [])

theorem armNzB_eqA (v : V) : ∀ body : List Stmt,
    armNzB v body = (topArmsE body).any fun A ↦ A.all fun sp ↦ nzOf [] sp nzDepth v
  | [] => rfl
  | s :: ss => by
    have ih := armNzB_eqA v ss
    cases hr : Bridge.noRet [s] <;> cases s with
    | match_ x arms => cases arms <;> simp [armNzB, topArmsE, hr, ih, List.all_map, Function.comp_def]
    | _ => simp [armNzB, topArmsE, hr, ih]

theorem armExpB_eqA (v : V) (lo hi : ℕ) : ∀ body : List Stmt,
    CoreMode.armExpB v lo hi body = (topArmsE body).any fun A ↦ A.all fun sp ↦ CoreMode.copyExpS v lo hi sp
  | [] => rfl
  | s :: ss => by
    have ih := armExpB_eqA v lo hi ss
    cases hr : Bridge.noRet [s] <;> cases s with
    | match_ x arms => cases arms <;> simp [CoreMode.armExpB, topArmsE, hr, ih, List.all_map, Function.comp_def]
    | _ => simp [CoreMode.armExpB, topArmsE, hr, ih]

theorem scanCall_eqA (p : FnId → List V → List V → Bool) : ∀ body : List Stmt,
    scanCall p body = (topCalls body).any fun c ↦ p c.1 c.2.1 c.2.2
  | [] => rfl
  | s :: ss => by
    have ih := scanCall_eqA p ss
    cases hr : Memory.Stmt.noRet s <;> cases s <;> simp [scanCall, topCalls, hr, ih]

/-- `pinH` with the top-level calls `C` listed (`pinHA_eq`). -/
noncomputable def pinHA (C : List (FnId × List V × List V)) (fn : Fn) (sp : List Atom) : Kd → V → Bool
  | .inK, v => kOf (cvars fn .inK) sp kDepth v
  | .tab, v => (cvars fn .tab).contains v ||
      C.any fun c ↦ c.1 == fn_idx% «exponent_tables» && c.2.1.isEmpty && c.2.2 == [v]

theorem pinHA_eq (fn : Fn) (sp : List Atom) (kd : Kd) (v : V) : pinHA (topCalls fn.body) fn sp kd v = pinH fn sp kd v := by
  cases kd
  · rfl
  · simp only [pinHA, pinH, pin, scanCall_eqA]

/-- `siteCH` with the top-level calls listed. -/
noncomputable def siteCHA (C : List (FnId × List V × List V)) (T : NTab (ℕ × Kd)) (fn : Fn) (sp : List Atom) (c : ℕ)
    (args : List V) : Bool :=
  (T.at c).all fun e ↦ match args[e.1]? with
    | some a => pinHA C fn sp e.2 a
    | none => false

/-- `siteExpH` with the top-level arms' spines listed. -/
noncomputable def siteExpHA (A : List (List (List Ev))) (T : NTab (ℕ × ℕ × ℕ)) (fn : Fn) (sp : List Ev) (c : ℕ)
    (args : List V) : Bool :=
  (T.at c).all fun e ↦ match args[e.1]? with
    | some a => CoreMode.constExpS a e.2.1 e.2.2 sp || (A.any fun B ↦ B.all fun sp ↦ CoreMode.copyExpS a e.2.1 e.2.2 sp) ||
        CoreMode.rcExpS a e.2.1 e.2.2 sp || (T.at fn.id).any fun e' ↦ decide (fn.params[e'.1]? = some a) && Nat.ble e.2.1 e'.2.1 &&
          Nat.ble e'.2.2 e.2.2
    | none => false

/-- `siteD` with the top-level arms' spines `A` and calls `C` listed. -/
noncomputable def siteDA (A : List (List (List Ev))) (C : List (FnId × List V × List V)) (D : DownT) (fn : Fn)
    (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (f : FnId) (args : List V) (c : ℕ) : Bool :=
  siteCHA C D.carried fn spA c args && siteNzH D.cnz kv spN c args && siteExpHA A D.exp fn spX c args &&
    siteGH D.term fn k f c && siteMH D.gl fn k f c && siteGH D.mono fn k f c && siteBH D.any D.anyO fn k f c

theorem siteDA_eq (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (f : FnId)
    (args : List V) :
    siteDA (topArmsE fn.body) (topCalls fn.body) D fn spA kv spN spX k f args = siteD D fn spA kv spN spX k f args := by
  funext c
  simp only [siteDA, siteD, siteCHA, siteCH, siteExpHA, siteExpH, pinHA_eq, armExpB_eqA]

/-- A hint's check (`nzAtom`), one dispatch on it: a dynamic allocation its size's, any other none. -/
noncomputable def hintDK (kv : List V) (spN : List Ev) (h : Hint) : Bool :=
  Hint.casesOn (motive := fun _ ↦ Bool) h
    (fun _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ ↦ true) (fun d sz ↦ nzAtom kv spN (.hint (.allocDyn d sz)))
    (fun _ ↦ true)

theorem hintDK_eq (kv : List V) (spN : List Ev) (h : Hint) : hintDK kv spN h = nzAtom kv spN (.hint h) := by
  cases h <;> simp [hintDK, nzAtom]

/-- **`witS` by the recursors** (`witSK_eq`): one dispatch on the statement, its atom, its hint and its destination,
a heap witness's by `witAtomC`. -/
noncomputable def witSK (fn : Fn) (spA : List Atom) (ctx : List Ev) (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
      (fun h ↦ Hint.casesOn (motive := fun _ ↦ Bool) h
        (fun st d ↦ Dest.casesOn (motive := fun _ ↦ Bool) d (fun _ ↦ true)
          (fun p off len ↦ witAtomC fn spA ctx (.hint (.witness st (.heap p off len)))))
        (fun _ _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
        (fun _ _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ ↦ true) (fun _ ↦ true))
      (fun _ _ ↦ true))
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true)

theorem witSK_eq (fn : Fn) (spA : List Atom) (ctx : List Ev) (s : Stmt) : witSK fn spA ctx s = witS fn spA ctx s := by
  cases s with
  | atom a =>
    cases a with
    | hint h =>
      cases h with
      | witness st d => cases d <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- **`stmtD` by the recursors** (`stmtDK_eq`): one dispatch on the statement and its atom, an atom but a hint passing
at once, a hint by `hintDK`, where `stmtD`, `witAtomC` and `nzAtom` each dispatch through their `match`es; the
top-level arms' spines and calls listed. -/
noncomputable def stmtDK (A : List (List (List Ev))) (C : List (FnId × List V × List V)) (D : DownT) (fn : Fn)
    (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
      (hintDK kv spN) (fun _ _ ↦ true))
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun f args _ ↦ natSeq f (siteDA A C D fn spA kv spN spX k f args))
    (fun _ f args ↦ natSeq f (siteDA A C D fn spA kv spN spX k f args))
    (fun _ fs args _ ↦ fs.all fun f ↦ natSeq f (siteDA A C D fn spA kv spN spX k f args)) (fun _ ↦ true)

theorem stmtDK_eq (D : DownT) (fn : Fn) (spA : List Atom) (kv : List V) (spN spX : List Ev) (k : ℕ) (s : Stmt) :
    stmtDK (topArmsE fn.body) (topCalls fn.body) D fn spA kv spN spX k s = stmtD D fn spA kv spN spX k s := by
  cases s with
  | atom a =>
    cases a with
    | hint h => exact hintDK_eq kv spN h
    | _ => rfl
  | _ => simp only [stmtDK, stmtD, siteDA_eq]

/-- `downWalk` at `stmtDK` (`downWalkK_eq`), the top-level arms' spines and calls each one term, evaluated once
where a check first reads it. -/
noncomputable def downWalkK (D : DownT) (fn : Fn) (w : DownHints) (ss : List Stmt) : Bool :=
  natSeq fn.id fun k ↦
    allB (fun ctx s ↦ stmtDK (topArmsE fn.body) (topCalls fn.body) D fn (pickB w.g (spine fn.body))
      (kvNzH D.cnz D.own fn) (pickB w.nz (spineE fn.body)) (pickB w.exp (spineE fn.body)) k s &&
        witSK fn (pickB w.g (spine fn.body)) ctx s) ss (spineE fn.body)

theorem downWalkK_eq (D : DownT) (fn : Fn) (w : DownHints) (ss : List Stmt) :
    downWalkK D fn w ss = downWalk D fn w ss := by
  simp only [downWalkK, downWalk, stmtDK_eq, witSK_eq]

/-- `ownChkH` with the top-level arms' spines listed. -/
noncomputable def ownChkHA (A : List (List (List Ev))) (fn : Fn) (sp : List Ev) (v : V) : Bool :=
  selTabS sp (topSelsC fn.body) v || A.any fun B ↦ B.all fun sp ↦ nzOf [] sp nzDepth v

/-- `downRest` with the top-level arms' spines one term (`downRestK_eq`). -/
noncomputable def downRestK (D : DownT) (fn : Fn) (w : DownHints) : Bool :=
  natSeq fn.id fun k ↦
    (D.up.at k).all (upChkH fn (pickB w.nz (spineE fn.body))) &&
      (D.own.at k).all fun v ↦ ownChkHA (topArmsE fn.body) fn (pickB w.nz (spineE fn.body)) (V.n v)

theorem downRestK_eq (D : DownT) (fn : Fn) (w : DownHints) : downRestK D fn w = downRest D fn w := by
  simp only [downRestK, downRest, ownChkHA, ownChkH, armNzB_eqA]

theorem downH_eq_K (D : DownT) (fn : Fn) (w : DownHints) :
    downH D fn w = (downWalkK D fn w fn.body && downRestK D fn w) := by
  rw [downH, downWalkK_eq, downRestK_eq]

/-- **`downH` over windows of the statements `ss`**, `ns` their lengths: a long body's walk in parts the kernel checks
apart, then its other checks. -/
noncomputable def downWins (D : DownT) (fn : Fn) (w : DownHints) : List Stmt → List ℕ → Bool
  | ss, [] => ss.isEmpty && downRest D fn w
  | ss, n :: ns => downWalk D fn w (ss.take n) && downWins D fn w (ss.drop n) ns

end

end LeanVM.Guest.Res
