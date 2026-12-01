/-
  LeanVM.Guest.CoreMode.Fam.FamB

  A function's checks against its heap certificate and its view of its callees (`famB`), read off its own data: the
  definitions only, which the generated checks evaluate; their soundness is `EndExecCoreNode.lean`'s.
-/

module

public import LeanVM.Guest.CoreMode.HeapModed
public import LeanVM.Guest.CoreMode.CoreResG
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.CoreMode.Fam.LoopDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.B1.Digest.MonoDefs

/-!
# A function's family checks

`famB H cs xc mz f fn`, per function: its residuals of families (`resOk`), `xc` among its parameters whose bounds every
call site carries (`xcB`), its parameters `V.n 0, V.n 1, …`, its ghost kind (`kindB`), its termination facts its loop
counter's (`termB`), its back-solved products' other factors nonzero (`Res.mulChk`'s pass from `nzOf`), and each call
site's ghost monomials (`linkB`: a loop's tail call its own ghosts, another call its parameter `d - 2` for the callee's
caller cell `d`), its callees' signatures read in its view `cs`, which `HeapModed.CertOk` makes their own.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (HCert HSig CCell gargsOf ghostDs resOk gwSlots paramsN GB)

@[expose] public section

/-- **The listed nonzero values**: the registry's (`FnReg.nzs`) and each `mlNames` specialization's parameter
`region`. -/
noncomputable def nzList : List (FnId × V) := CoreMode.FnReg.nzs ++ B1.Digest.mlNames.map fun n ↦ (n, .n 1)

/-- The listed nonzero values of a function. -/
noncomputable def nzOf (f : FnId) : List V := (nzList.filter fun p ↦ p.1 == f).map (·.2)

/-- **The frame cells `xc` hold parameters whose bounds, below `2^62`, every call site carries** (`FnReg.expCarry`). -/
noncomputable def xcB (f : FnId) (np : ℕ) (xc : List ℕ) : Bool :=
  xc.all fun o ↦ CoreMode.FnReg.expCarry.any fun c ↦
    c.1 == f && Nat.beq o (2 + c.2.1) && Nat.blt c.2.1 np && Nat.ble c.2.2.2 (2 ^ 62)

/-- **The ghost kind**: no own parameter words and one ghost per caller cell (`ghostDs`), or own parameter words
as the ghosts (`gwSlots`) and no caller cell family. -/
noncomputable def kindB (H : HCert) (f : FnId) (fn : Fn) : Bool :=
  bif H.sig.gw.isEmpty then Nat.beq H.sig.ghosts (ghostDs f).length
  else (CoreMode.FnReg.cmLoops.lookup f).isNone && (CoreMode.stLoops.lookup f).isNone &&
    (CoreMode.FnReg.mlLoops.lookup f).isNone && gwSlots ⟨fn, H, [], []⟩

/-- **The termination facts**: a loop helper's counter (its parameter `0`) below its end (its parameter `1`, or
the constant its shape names). -/
noncomputable def termB (H : HCert) (fn : Fn) : Bool :=
  H.sig.term.all fun p ↦ fn.loop && decide (p.1 = .val 0) && match Res.endOfFn fn with
    | some none => decide (p.2 = .val 1)
    | some (some e) => decide (p.2 = .num e)
    | none => false

/-- **A value's defining step among atoms**: a constant `g^e` (`.inl e`), or `σ v = σ u · g^j` (`.inr (u, j)`): a
copy, or a product by a constant power of `g`. -/
noncomputable def stepV (as : List Atom) (v : V) : Option (ℕ ⊕ (V × ℕ)) :=
  as.findSome? fun
    | .const d w => if d = v then (Res.powOf1 w).map Sum.inl else none
    | .copy d s => if d = v then some (.inr (s, 0)) else none
    | .mul d a b => if d = v then
        match (Res.constOf as b).bind Res.powOf1 with
        | some j => some (.inr (a, j))
        | none => ((Res.constOf as a).bind Res.powOf1).map fun j ↦ .inr (b, j)
      else none
    | _ => none

/-- **A value as a monomial** over the values its atoms define it from (`stepV`, at most `n` steps): a constant
`⟨[], e⟩`, or a value `u` times `g^j`, `⟨[(u, 1)], j⟩`. -/
noncomputable def normV (as : List Atom) : ℕ → V → Option CCell
  | 0, v => bif v == V.n v.idx then some ⟨[(v.idx, 1)], 0⟩ else none
  | n + 1, v => match stepV as v with
    | some (.inl e) => some ⟨[], e⟩
    | some (.inr (u, j)) => (normV as n u).map fun c ↦ ⟨c.bases, c.off + j⟩
    | none => normV as 0 v

/-- **A normalized ghost monomial** `m` for the callee's word at `a · g^off`, `a` the call's argument: `a` is
`V.n b` times `g^j` (`normV`) and a top-level `load x (V.n b) (j + off)` names a value `x` whose monomial is `m`, over
the caller's own values. -/
noncomputable def gwArgN (fn : Fn) (a : V) (off : ℕ) (m : CCell) : Bool :=
  m.bases.all (fun p ↦ Nat.blt p.1 GB) && match normV (Res.topAtoms fn.body) 16 a with
  | some ⟨[(b, 1)], j⟩ => (Res.topAtoms fn.body).any fun
      | .load x p k => decide (p = V.n b) && Nat.beq k (j + off) &&
          decide (normV (Res.topAtoms fn.body) 16 x = some m)
      | _ => false
  | _ => false

/-- **A ghost monomial for a callee's own parameter word** at its cell `⟨[(pp, 1)], d⟩` over its parameters, the
call's arguments `args`: the caller's value `x` a top-level `load x args[pp] d` names, or the caller's own ghost
`x - GB`, its own parameter word at the cell `⟨[(q, 1)], d⟩`, `args[pp] = V.n q`, or a monomial `gwArgN` accepts. -/
noncomputable def gwArgB (H : HCert) (fn : Fn) (args : List V) (c m : CCell) : Bool :=
  (match c.bases, m.bases with
  | [(pp, 1)], [(x, 1)] => Nat.beq m.off 0 && match args[pp]? with
    | some a => (Nat.blt x GB && Res.scanAt (fun t ↦ decide (t = .load (V.n x) a c.off)) fn.body) ||
        (Nat.ble GB x && (H.sig.gw[x - GB]?).any fun e ↦ Nat.beq e.1.off c.off && match e.1.bases with
          | [(q, 1)] => decide (a = V.n q)
          | _ => false)
    | none => false
  | _, _ => false) ||
  match c.bases with
  | [(pp, 1)] => (args[pp]?).any fun a ↦ gwArgN fn a c.off m
  | _ => false

/-- **The callees of a block** pass `q` (`Stmt.blockCallees`), by the recursor over its call sites. -/
theorem sitesB_callees (q : FnId → Bool) (ss : List Stmt) :
    Res.sitesB (fun g _ _ ↦ q g) ss = (Stmt.blockCallees ss).all q :=
  Stmt.rec_1 (motive_1 := fun s ↦ Res.sitesS (fun g _ _ ↦ q g) s = (Stmt.callees s).all q)
    (motive_2 := fun ss ↦ Res.sitesB (fun g _ _ ↦ q g) ss = (Stmt.blockCallees ss).all q)
    (motive_3 := fun as ↦ Res.sitesA (fun g _ _ ↦ q g) as = (Stmt.armsCallees as).all q)
    (fun _ ↦ by simp [Res.sitesS, Stmt.callees])
    (fun _ z n hz hn ↦ by
      show (Res.sitesB _ z && Res.sitesB _ n) = _
      rw [hz, hn]; simp [Stmt.callees, List.all_append])
    (fun _ arms ha ↦ by show Res.sitesA _ arms = _; rw [ha]; simp [Stmt.callees])
    (fun _ _ _ ↦ by simp [Res.sitesS, Stmt.callees])
    (fun _ _ _ ↦ by simp [Res.sitesS, Stmt.callees])
    (fun _ _ _ _ ↦ by simp [Res.sitesS, Stmt.callees])
    (fun _ ↦ by simp [Res.sitesS, Stmt.callees])
    (by simp [Res.sitesB, Stmt.blockCallees])
    (fun s ss hs hss ↦ by
      show (Res.sitesS _ s && Res.sitesB _ ss) = _
      rw [hs, hss]; simp [Stmt.blockCallees, List.all_append])
    (by simp [Res.sitesA, Stmt.armsCallees])
    (fun a as ha has ↦ by
      show (Res.sitesB _ a && Res.sitesA _ as) = _
      rw [ha, has]; simp [Stmt.armsCallees, List.all_append])
    ss

/-- **Each call site's ghost monomials**, `H` the function's certificate and `cs` its view of its callees' signatures
(`HeapModed.sigL`): a call of `f` itself is a loop's tail call passing its ghost values, `f` naming no own parameter
word; a callee of caller cells (`ghostDs`) gets the parameter `d - 2` for each cell `d`; a callee of own parameter words
(`HSig.gw`) gets for each one a monomial `gwArgB` accepts. -/
noncomputable def linkB (H : HCert) (cs : List (FnId × HSig)) (f : FnId) (fn : Fn) : Bool :=
  Res.sitesB (fun g args _ ↦
    bif g == f then decide (gargsOf H.gargs g args = (List.range H.sig.ghosts).map fun j ↦ ⟨[(GB + j, 1)], 0⟩) &&
      fn.loop && H.sig.gw.isEmpty && Res.sitesB (fun g _ _ ↦ !(g == f)) (loopBody fn)
    else bif (HeapModed.sigL cs g).gw.isEmpty then
      decide (gargsOf H.gargs g args = (ghostDs g).map fun d ↦ ⟨[(d - 2, 1)], 0⟩) &&
        (ghostDs g).all fun d ↦ Nat.ble 2 d && Nat.blt (d - 2) fn.params.length && Nat.blt (d - 2) GB
    else Nat.beq (gargsOf H.gargs g args).length (HeapModed.sigL cs g).gw.length &&
      ((HeapModed.sigL cs g).gw.zip (gargsOf H.gargs g args)).all fun p ↦ gwArgB H fn args p.1.1 p.2) fn.body

/-- **The frame cells holding parameters whose exponent bounds below `2^62` every call site carries**
(`FnReg.expCarry`, `xcB`). -/
noncomputable def xcOf (f : FnId) : List ℕ :=
  (CoreMode.FnReg.expCarry.filter fun c ↦ c.1 == f && Nat.ble c.2.2.2 (2 ^ 62)).map fun c ↦ 2 + c.2.1

/-- **A function's checks against its certificate data**: its certificate `H`, its view `cs` of its callees'
signatures, its frame cells `xc`, the runs `mz` its back-solved products' check goes by (`Res.namedC`). -/
noncomputable def famB (H : HCert) (cs : List (FnId × HSig)) (xc : List ℕ) (mz : List (ℕ × List V × List V))
    (f : FnId) (fn : Fn) : Bool :=
  resOk ⟨fn, H, xc, []⟩ && xcB f fn.params.length xc && paramsN fn.params 0 && kindB H f fn &&
    termB H fn && Res.namedC Res.mulChk (nzOf f) fn mz && linkB H cs f fn

/-- **`famB` from its checks**, each decided apart. -/
theorem famB_of {H : HCert} {cs : List (FnId × HSig)} {xc : List ℕ} {mz : List (ℕ × List V × List V)} {f : FnId}
    {fn : Fn} (h1 : resOk ⟨fn, H, xc, []⟩ = true) (h2 : xcB f fn.params.length xc = true)
    (h3 : paramsN fn.params 0 = true) (h4 : kindB H f fn = true) (h5 : termB H fn = true)
    (h6 : Res.namedC Res.mulChk (nzOf f) fn mz = true) (h7 : linkB H cs f fn = true) :
    famB H cs xc mz f fn = true := by
  simp only [famB, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

/-- **`famB` at a lookup's certificate and view** (`Gen/Hc.lean`), from the check at the function's own. -/
theorem famB_of_local {hc : FnId → HCert} {C cs : List (FnId × HSig)} {mz mz' : List (ℕ × List V × List V)}
    {f : FnId} {fn : Fn} {H : HCert} (hH : hc f = H) (hC : C = cs) (hm : mz = mz')
    (h : famB H ((f, H.sig) :: cs) (xcOf f) mz' f fn = true) :
    famB (hc f) ((f, (hc f).sig) :: C) (xcOf f) mz f fn = true := by
  subst hH hC hm
  exact h

end

end LeanVM.Guest.EndExec
