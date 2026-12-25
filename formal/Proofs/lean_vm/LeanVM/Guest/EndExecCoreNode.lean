/-
  LeanVM.Guest.EndExecCoreNode

  Every node of the honest tree has its heap certificate's facts at its ghost words
  (`HeapModed.NodeFacts`), the ghost words passed down by the callers' monomials (`kidG`), from the
  residual families and per-function checks of the certificate data.
-/

module

public import LeanVM.Guest.CoreMode.HeapModed
public import LeanVM.Guest.CoreMode.Fam.Nodes
public import LeanVM.Guest.CoreMode.Fam.MulNz
public import LeanVM.Guest.CoreMode.Fam.LoopCtr
public import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.EndExecCoreResAll
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMR
public import LeanVM.Guest.EndExecCoreSt
public import LeanVM.Guest.CoreMode.Gen.FnSound
public import LeanVM.Guest.CoreMode.Gen.MonoWalkOk
public import LeanVM.Prover.Ntt
public import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Semantics.Lemmas
import LeanVM.Guest.CoreMode.Fam.ResExp
import LeanVM.Guest.CoreMode.Fam.ResF

/-!
# The certificates' facts at every node

An honest instance's ghost words of its kind (`ghostsOf`): its own parameter words (`HSig.gw`, the
memory's words at its cells), or the words at the cells `ghostDs` of the frame its header names (a
stream cursor loop's stream, a frame loop's entries and bound, a ghost family's entries table). A
function with a passed stream (`CoreMode.lkK`) has one more, the word passed down to its instance
(`LkW`), which is no function of the instance: `GhostsAt` is the relation.

The certificate data: the heap certificates `hc`, and for each function the frame cells `xc` its
entry knows to hold powers of `g`. `famB hc xc f fn`, per function: its residuals of families, `xc`
among its parameters whose bounds every call site carries (`xcB`), its parameters `V.n 0, V.n 1, …`,
its ghost words' check (`ghostB`: a passed stream's ghost, or its kind `kindB`), its termination
facts its loop counter's (`termB`), its back-solved products' other factors nonzero (`Res.mulNzB`
from `nzOf`), and each call site's ghost monomials (`linkB`: a loop's tail call its own ghosts,
another call its parameter `d - 2` for the callee's caller cell `d`, a callee's passed stream the
caller's own or the value it owns).

`instFacts_of`: at an honest instance of a function passing `famB`, every field of
`HeapModed.InstFacts` at its ghost words. `kidCtx_ghosts`: an entered callee's ghost words are its
caller's monomials at the call (`kidG`): the header names the caller's frame, whose cell `d` holds
its parameter `d - 2`, or, at a loop's tail call, keeps the loop's; a passed stream's word is passed
down by construction (`LkW`). `nodeFacts_allAt`: the honest tree, every node at its ghost words,
`main` at none.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CFun CRes HCert HSig CCell CIdx ResF EntryF GwOk GwR LtF idxC slotW vw gargsOf
  gargsW ghostDs resOkF gwSlotsF gwFam mlSub stSub cmSub stK cmK mlK setG setG_eq ngB paramsN GB capE rep_of
  rep_const valW_baseC CRun lkK lkSrcK lkSlotsF)
open LeanVM.Guest.Bridge (stmtsOf evsC walk_callS walk_atomS)
open LeanVM.Guest.HeapModed (InstFacts NodeFacts kidG withGhosts withGhosts_eq)
open LeanVM.Prover.Exec

@[expose] public section

variable {κ : ℕ}

/-! ## Ghost words -/

/-- **The word at cell `d` of the frame whose address a header word names** (`0` past the memory). -/
noncomputable def hdrW (img : MemoryImage κ) (h : E) (d : ℕ) : E := (img.read (h.limb 0 * addressOfIndex d)).getD 0

/-- **An instance's ghost words**: the values of its body the registry lists (`FnReg.vgLoops`), its own
parameter words (`HSig.gw`) at its valuation, or the words at the cells `ghostDs` of the frame its header names. -/
noncomputable def ghostsOf (img : MemoryImage κ) (hc : FnId → HCert) (J : Inst) : List E :=
  match J.t with
  | .node f σ _ _ => match CoreMode.FnReg.vgLoops.lookup f with
    | some vs => vs.map fun v ↦ σ (V.n v)
    | none => bif (hc f).sig.gw.isEmpty then (ghostDs f).map (hdrW img J.hdr.2)
        else (hc f).sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0
  | .phantom .. => []

/-- The length of the run of the passed stream of an instance's function, if it has one (`CoreMode.FnReg.lkLoops`). -/
noncomputable def lkOf (J : Inst) : Option ℕ :=
  match J.t with
  | .node f _ _ _ => CoreMode.FnReg.lkLoops.lookup f
  | .phantom .. => none

theorem lkOf_node {J : Inst} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (h : J.t = .node f σ bufs kids) :
    lkOf J = CoreMode.FnReg.lkLoops.lookup f := by
  simp only [lkOf, h]

/-- **The ghost words an instance may have**: those of its kind (`ghostsOf`), then, for a function with a passed
stream, a word passed down to the instance (`LkW`). -/
def GhostsAt (r : PRef) (hc : FnId → HCert) (J : Inst) (g : List E) : Prop :=
  match lkOf J with
  | some _ => ∃ M, LkW r J M ∧ ghostsOf r.img hc J ++ [M] = g
  | none => ghostsOf r.img hc J = g

theorem ghostsAt_lk {r : PRef} {hc : FnId → HCert} {J : Inst} {g : List E} {L : ℕ} (h : lkOf J = some L) :
    GhostsAt r hc J g ↔ ∃ M, LkW r J M ∧ ghostsOf r.img hc J ++ [M] = g := by
  simp only [GhostsAt, h]

theorem ghostsAt_none {r : PRef} {hc : FnId → HCert} {J : Inst} {g : List E} (h : lkOf J = none) :
    GhostsAt r hc J g ↔ ghostsOf r.img hc J = g := by
  simp only [GhostsAt, h]

theorem hdrW_ofK (img : MemoryImage κ) (a d : ℕ) :
    hdrW img (ofK (addressOfIndex a)) d = (img.read (addressOfIndex a * addressOfIndex d)).getD 0 := by
  simp [hdrW]

/-- A word of the memory by its index, through its address. -/
theorem getD_read (hκ : κ ≤ 28) (img : MemoryImage κ) {n : ℕ} (hn : n < 2 ^ 62) :
    (img.read (addressOfIndex n)).getD 0 = refMem img n := by
  cases h : img.read (addressOfIndex n) with
  | some v => exact ((refRd_img hκ img n v hn h).2).symm
  | none =>
    simp only [Option.getD_none, refMem]
    split_ifs with hlt
    · have := MemoryImage.read_gpow (by omega) img ⟨n, hlt⟩
      rw [h] at this
      cases this
    · rfl

theorem hdrW_ref (hκ : κ ≤ 28) (img : MemoryImage κ) {a d : ℕ} (h : a + d < maxCells) :
    hdrW img (ofK (addressOfIndex a)) d = refMem img (a + d) := by
  rw [hdrW_ofK, show addressOfIndex a * addressOfIndex d = addressOfIndex (a + d) by simp [pow_add]]
  exact getD_read hκ img (by unfold maxCells at h; omega)

/-- A loop's tail call passes its own ghost words: the monomials of its ghost values. -/
theorem ownGhosts (σ : Val) (g : List E) :
    ((List.range g.length).map fun j ↦ (⟨[(GB + j, 1)], 0⟩ : CCell)).map (fun c ↦ c.valW (vw (withGhosts σ g))) = g := by
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, CoreMode.CCell.valW, CoreMode.prodW, pow_one, mul_one,
    addressOfIndex, pow_zero, ofK_one, vw, withGhosts, V.n]
  simp [h2]

/-- The word of the monomial of one value. -/
theorem valW_one (w : ℕ → E) (b : ℕ) : (⟨[(b, 1)], 0⟩ : CCell).valW w = w b := by
  simp [CoreMode.CCell.valW, CoreMode.prodW, addressOfIndex]

/-- **The ghost value after the words `l`** holds the word that follows them. -/
theorem withGhosts_last (σ : Val) (l : List E) (M : E) : withGhosts σ (l ++ [M]) (.n (GB + l.length)) = M := by
  simp [withGhosts, V.n]

/-! ## The per-function checks -/

/-- **The listed nonzero values**: the registry's (`FnReg.nzs`) and the parameter `region`, its parameter `1`, of each
specialization of the last claims' ghost family (`ListFns.monoLast`, of every entry size). -/
noncomputable def nzList : List (FnId × V) :=
  CoreMode.FnReg.nzs ++ (B1.Digest.listFnsAll.flatMap (·.monoLast)).map fun n ↦ (n, .n 1)

/-- Each `monoLast` specialization's parameter `1` is the value `1`. -/
theorem monoLast_p1 : ∀ n ∈ B1.Digest.listFnsAll.flatMap (·.monoLast),
    ((coreProgram.find? n).bind fun fn ↦ fn.params[1]?) = some (.n 1) := by
  decide +kernel

/-- The listed nonzero values of a function. -/
noncomputable def nzOf (f : FnId) : List V := (nzList.filter fun p ↦ p.1 == f).map (·.2)

theorem nzList_ok : ∀ p ∈ nzList, NzVal p.1 p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact CoreMode.FnReg.nzs_ok p h
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    intro r hr I hI σ bufs kids ht
    obtain ⟨args, rets, fn, hf, -⟩ := inst_valid' hr hI ht
    have hv : fn.params[1]? = some (.n 1) := by simpa [hf] using monoLast_p1 n hn
    obtain ⟨W, hW, hnW⟩ := List.mem_flatMap.mp hn
    exact nzVal_ml_of hW (mono_ok W hW) hf hnW hv r hr I hI σ bufs kids ht

theorem nzOf_ok {f : FnId} {v : V} (h : v ∈ nzOf f) : NzVal f v := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  rw [List.mem_filter, beq_iff_eq] at hp
  rw [← hp.2]
  exact nzList_ok p hp.1

/-- **The frame cells `xc` hold parameters whose bounds, below `2^62`, every call site carries** (`FnReg.expCarry`). -/
noncomputable def xcB (f : FnId) (np : ℕ) (xc : List ℕ) : Bool :=
  xc.all fun o ↦ CoreMode.FnReg.expCarry.any fun c ↦
    c.1 == f && Nat.beq o (2 + c.2.1) && Nat.blt c.2.1 np && Nat.ble c.2.2.2 (2 ^ 62)

/-- **The ghost kind**: ghost words that are values of the body (`CoreMode.vgK`): one per value, each below `GB`, no
own parameter word nor caller cell family, and its callers' view of its preconditions (its exempt runs `xpre` left
out) naming no ghost slot (`HeapModed.preFreeB`); otherwise no own parameter words and one ghost per caller cell
(`ghostDs`), or own parameter words as the ghosts and no caller cell family. -/
noncomputable def kindB (H : HCert) (xpre : List CRun) (f : FnId) (fn : Fn) : Bool :=
  match CoreMode.vgK fn with
  | some vs => H.sig.gw.isEmpty && Nat.beq H.sig.ghosts vs.length && vs.all (Nat.blt · GB) &&
      (CoreMode.FnReg.cmLoops.lookup f).isNone && (CoreMode.stLoops.lookup f).isNone &&
      (CoreMode.FnReg.mlLoops.lookup f).isNone &&
      HeapModed.preFreeB fn.params.length (HeapModed.viewS H.sig xpre [])
  | none => bif H.sig.gw.isEmpty then Nat.beq H.sig.ghosts (ghostDs f).length
    else (CoreMode.FnReg.cmLoops.lookup f).isNone && (CoreMode.stLoops.lookup f).isNone &&
      (CoreMode.FnReg.mlLoops.lookup f).isNone && gwSlotsF fn H

/-- **The ghost words' check**: a passed stream's ghost after the own parameter words' (`CoreMode.lkSlotsF`), no
ghost word a value of the body; for a function with no passed stream, its ghost kind (`kindB`). -/
noncomputable def ghostB (H : HCert) (xpre : List CRun) (f : FnId) (fn : Fn) : Bool :=
  bif (lkK fn).isSome then (CoreMode.vgK fn).isNone && lkSlotsF fn H else kindB H xpre f fn

/-- A function with a passed stream that passes `ghostB` names no ghost value, its slots a passed stream's. -/
theorem ghostB_some {H : HCert} {xpre : List CRun} {f : FnId} {fn : Fn} {L : ℕ} (hlk : lkK fn = some L)
    (h : ghostB H xpre f fn = true) : CoreMode.vgK fn = none ∧ lkSlotsF fn H = true := by
  simpa only [ghostB, hlk, Option.isSome_some, Bool.cond_true, Bool.and_eq_true, Option.isNone_iff_eq_none] using h

/-- A function with no passed stream that passes `ghostB` passes its kind's check. -/
theorem ghostB_none {H : HCert} {xpre : List CRun} {f : FnId} {fn : Fn} (hlk : lkK fn = none)
    (h : ghostB H xpre f fn = true) : kindB H xpre f fn = true := by
  simpa only [ghostB, hlk, Option.isSome_none, Bool.cond_false] using h

/-- **The ghost words of the kind of a function with a passed stream**: its own parameter words. -/
theorem ghostsOf_lk {img : MemoryImage κ} {hc : FnId → HCert} {J : Inst} {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : J.t = .node f σ bufs kids) {fn : Fn} (hid : fn.id = f) (hvk : CoreMode.vgK fn = none)
    (hs : lkSlotsF fn (hc f) = true) :
    ghostsOf img hc J = (hc f).sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0 := by
  obtain ⟨-, -, -, -, -, hcm, hst, hml⟩ := CoreMode.lkSlotsF_spec hs
  have hvf : CoreMode.FnReg.vgLoops.lookup f = none := by rw [← hid]; exact hvk
  have hds : ghostDs f = [] := by rw [← hid]; exact CoreMode.ghostDs_none hcm hst hml
  simp only [ghostsOf, ht, hvf, hds, List.map_nil]
  cases hgw : (hc f).sig.gw.isEmpty
  · rfl
  · rw [List.isEmpty_iff.mp hgw]; rfl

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

/-- **The monomial a function names a callee's passed stream by**: its own last ghost, the word passed down to it, if
it has a passed stream (`lkK`); else the value it owns (`lkSrcK`), below `GB`. -/
noncomputable def lkArgB (H : HCert) (fn : Fn) (m : Option CCell) : Bool :=
  match lkK fn with
  | some _ => decide (m = some ⟨[(GB + H.sig.gw.length, 1)], 0⟩)
  | none => match lkSrcK fn with
    | some v => Nat.blt v GB && decide (m = some ⟨[(v, 1)], 0⟩)
    | none => false

/-- **Each call site's ghost monomials**: none for a callee whose ghost words are values of its body (`FnReg.vgLoops`,
its own); a callee with a passed stream (`FnReg.lkLoops`) gets for each of its own parameter words a monomial `gwArgB`
accepts, then the stream's (`lkArgB`); a call of `f` itself is a loop's tail call passing its ghost values, `f` naming
no own parameter word; a callee of caller cells (`ghostDs`) gets the parameter `d - 2` for each cell `d`; a callee of
own parameter words (`HSig.gw`) gets for each one a monomial `gwArgB` accepts. -/
noncomputable def linkB (hc : FnId → HCert) (f : FnId) (fn : Fn) : Bool :=
  Res.sitesB (fun g args _ ↦
    bif (CoreMode.FnReg.vgLoops.lookup g).isSome then true
    else bif (CoreMode.FnReg.lkLoops.lookup g).isSome then
      Nat.beq (gargsOf (hc f).gargs g args).length ((hc g).sig.gw.length + 1) &&
        (((hc g).sig.gw.zip (gargsOf (hc f).gargs g args)).all fun p ↦ gwArgB (hc f) fn args p.1.1 p.2) &&
        lkArgB (hc f) fn (gargsOf (hc f).gargs g args)[(hc g).sig.gw.length]?
    else bif g == f then decide (gargsOf (hc f).gargs g args = (List.range (hc f).sig.ghosts).map fun j ↦ ⟨[(GB + j, 1)], 0⟩) &&
      fn.loop && (hc f).sig.gw.isEmpty && !(Stmt.blockCallees (loopBody fn)).contains f
    else bif (hc g).sig.gw.isEmpty then
      decide (gargsOf (hc f).gargs g args = (ghostDs g).map fun d ↦ ⟨[(d - 2, 1)], 0⟩) &&
        (ghostDs g).all fun d ↦ Nat.ble 2 d && Nat.blt (d - 2) fn.params.length && Nat.blt (d - 2) GB
    else Nat.beq (gargsOf (hc f).gargs g args).length (hc g).sig.gw.length &&
      ((hc g).sig.gw.zip (gargsOf (hc f).gargs g args)).all fun p ↦ gwArgB (hc f) fn args p.1.1 p.2) fn.body

/-! ## The semantic contracts -/

/-- **The guest's semantic data**: the registry's contracts (`FnReg.semOf`) and ghost words that are values of a body
(`FnReg.vgLoops`), each function's runs exempt from its callers' view (`xpreOf`, `xpostOf`, the certificate data's). -/
noncomputable def semDOf (xpreOf xpostOf : FnId → List CRun) : HeapModed.SemD :=
  ⟨CoreMode.FnReg.semOf, xpreOf, xpostOf, fun f ↦ CoreMode.FnReg.vgLoops.lookup f⟩

section
variable {p : FnId → List V → List V → Bool}

mutual
/-- `Res.sitesB` holds of every statement of the block, nested ones included. -/
theorem sitesB_stmtsOf : ∀ {ss : List Stmt}, Res.sitesB p ss = true → ∀ t ∈ stmtsOf ss, Res.sitesS p t = true
  | [], _, _, ht => by simp [stmtsOf] at ht
  | s :: ss, h, t, ht => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (show (Res.sitesS p s && Res.sitesB p ss) = true from h)
    rw [stmtsOf, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    exacts [h1, sitesS_stmtsSub h1 t ht, sitesB_stmtsOf h2 t ht]

theorem sitesS_stmtsSub : ∀ {s : Stmt}, Res.sitesS p s = true → ∀ t ∈ Bridge.stmtsSub s, Res.sitesS p t = true
  | .ite _ z n, h, t, ht => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (show (Res.sitesB p z && Res.sitesB p n) = true from h)
    rw [Bridge.stmtsSub, List.mem_append] at ht
    rcases ht with ht | ht
    exacts [sitesB_stmtsOf h1 t ht, sitesB_stmtsOf h2 t ht]
  | .match_ _ arms, h, t, ht => sitesA_stmtsArms (as := arms) h t (by rwa [Bridge.stmtsSub] at ht)
  | .atom _, _, _, ht | .call .., _, _, ht | .callIf .., _, _, ht | .dispatch .., _, _, ht | .ret _, _, _, ht => by
    simp [Bridge.stmtsSub] at ht

theorem sitesA_stmtsArms : ∀ {as : List (List Stmt)}, Res.sitesA p as = true → ∀ t ∈ Bridge.stmtsArms as,
    Res.sitesS p t = true
  | [], _, _, ht => by simp [Bridge.stmtsArms] at ht
  | a :: as, h, t, ht => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (show (Res.sitesB p a && Res.sitesA p as) = true from h)
    rw [Bridge.stmtsArms, List.mem_append] at ht
    rcases ht with ht | ht
    exacts [sitesB_stmtsOf h1 t ht, sitesA_stmtsArms h2 t ht]
end

/-- `Res.sitesB` holds of every callee, at some arguments and returns. -/
theorem sitesB_calledIn {ss : List Stmt} (h : Res.sitesB p ss = true) {g : FnId} (hg : HeapModed.CalledIn g ss) :
    ∃ a r, p g a r = true := by
  obtain ⟨t, ht, a, r, hcs⟩ := hg
  have := sitesB_stmtsOf h t ht
  cases t with
  | call g' a' r' => obtain ⟨rfl, -, -⟩ := hcs; exact ⟨_, _, this⟩
  | callIf c g' a' => obtain ⟨rfl, -, -⟩ := hcs; exact ⟨_, _, this⟩
  | dispatch x fs a' r' => exact ⟨_, _, List.all_eq_true.mp this g hcs.1⟩
  | _ => exact hcs.elim

end

/-- No callee of the body has a semantic contract. -/
noncomputable def calleesNoSemB (body : List Stmt) : Bool :=
  Res.sitesB (fun g _ _ ↦ (CoreMode.FnReg.semOf g).isNone) body

theorem calleesNoSem {body : List Stmt} (h : calleesNoSemB body = true) {g : FnId} (hg : HeapModed.CalledIn g body) :
    CoreMode.FnReg.semOf g = none := by
  obtain ⟨_, _, h⟩ := sitesB_calledIn h hg
  exact Option.isNone_iff_eq_none.mp h

/-- No call of `f` among the statements. -/
noncomputable def noCallB (f : FnId) (ss : List Stmt) : Bool := Res.sitesB (fun g _ _ ↦ g != f) ss

theorem noCall_of {f : FnId} {ss : List Stmt} (h : noCallB f ss = true) : ¬ HeapModed.CalledIn f ss := fun hg ↦ by
  obtain ⟨_, _, h⟩ := sitesB_calledIn h hg
  simp at h

/-- The values of the frame runs among the statements `ss` are among the named values `N`. -/
noncomputable def faNamedAt (N : Compiler.VMap Unit) (ss : List Stmt) : Bool :=
  (stmtsOf ss).all fun s ↦ match s with
    | .atom (.frameAddr _ run) => run.all fun v ↦ N.contains v
    | _ => true

/-- **The values of a loop's frame runs are named at the end of its body** (`Compiler.snL`, every path through
`loopBody`). -/
noncomputable def faNamedB (fn : Fn) : Bool :=
  match Compiler.snL (fun _ _ _ ↦ true) (Compiler.nameAll {} fn.params) (loopBody fn) with
  | (b, ns) => b && faNamedAt (Compiler.nameAll (Compiler.nameAll {} fn.params) ns) (loopBody fn)

/-- **A call of itself**: none, or, in a loop, its tail call only, the values of its frame runs named before it. -/
noncomputable def selfB (f : FnId) (fn : Fn) : Bool :=
  bif fn.loop then noCallB f (loopBody fn) && faNamedB fn else noCallB f fn.body

/-- `g` is the callee of a call, a conditional call or a dispatch of the body, nested ones included. -/
noncomputable def calledB (g : FnId) (body : List Stmt) : Bool :=
  (stmtsOf body).any fun s ↦ match s with
    | .call g' _ _ => g' == g
    | .callIf _ g' _ => g' == g
    | .dispatch _ fs _ _ => fs.contains g
    | _ => false

theorem calledIn_of {g : FnId} {body : List Stmt} (h : calledB g body = true) : HeapModed.CalledIn g body := by
  obtain ⟨t, ht, hp⟩ := List.any_eq_true.mp h
  refine ⟨t, ht, ?_⟩
  cases t with
  | call g' a r => exact ⟨a, r, beq_iff_eq.mp hp, rfl, rfl⟩
  | callIf c g' a => exact ⟨a, [], beq_iff_eq.mp hp, rfl, rfl⟩
  | dispatch x fs a r => exact ⟨a, r, List.contains_iff_mem.mp hp, rfl, rfl⟩
  | _ => simp at hp

/-- **The callees' guarantees a function's semantic obligations cite** (`FnReg.semPostOf`) are their heap signatures':
each callee the function itself or a callee of its body, the cells, runs and pointer runs cited among its
certificate's guarantees. -/
noncomputable def postsB (hc : FnId → HCert) (f : FnId) (fn : Fn) : Bool :=
  (CoreMode.FnReg.semPostOf f).all fun p ↦ (p.1 == f || calledB p.1 fn.body) &&
    p.2.1.all (fun c ↦ (hc p.1).sig.post.any c.eqK) && p.2.2.1.all (fun q ↦ (hc p.1).sig.postR.any q.eqK) &&
    p.2.2.2.all fun q ↦ (hc p.1).sig.postPR.any fun q' ↦ q.1.eqK q'.1 && decide (q.2 = q'.2)

/-- **A callee's guarantees in a function's view** hold those of its heap signature: the view of the function itself is
its signature, that of a callee of its body the callee's view (`HeapModed.viewOf`), which adds runs only. -/
theorem sigOf_post {pows : Exec.PowTree} {hc : FnId → HCert} {D : HeapModed.SemD} {cs : List (FnId × HSig)} {f : FnId}
    {fn : Fn} (hC : HeapModed.CertOk pows hc D cs f fn) (hid : fn.id = f) (ents : Trie FnId) {g : FnId}
    (hg : g = f ∨ HeapModed.CalledIn g fn.body) :
    (∀ c ∈ (hc g).sig.post, c ∈ ((HeapModed.semCf fn (hc f) cs D ents).sigOf g).post) ∧
      (∀ q ∈ (hc g).sig.postR, q ∈ ((HeapModed.semCf fn (hc f) cs D ents).sigOf g).postR) ∧
      ∀ q ∈ (hc g).sig.postPR, q ∈ ((HeapModed.semCf fn (hc f) cs D ents).sigOf g).postPR := by
  have hs : (HeapModed.semCf fn (hc f) cs D ents).sigOf g = HeapModed.sigL cs g :=
    congrFun (HeapModed.sigOfL_eq (by rw [HeapModed.semCf_fn, hid]; exact hC.self)) g
  rw [hs]
  by_cases hgf : g = f
  · subst hgf
    rw [hC.self]
    exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩
  · rw [HeapModed.agree_of hC.agreeL hC.called g (hg.resolve_left hgf) hgf]
    exact ⟨fun _ h ↦ h, fun _ h ↦ List.mem_append_left _ h, fun _ h ↦ h⟩

/-- **Its part in the semantic contracts** (main's route's `CoreMode.semB`), its runs exempt from its callers' view
`xpre`, `xpost`: on the list of functions whose obligations are proved by hand (`FnReg.semFns`), its exempt runs among
those its entry allows, the frame run cells a contract may name guaranteed at return but in a loop (`faNeedK`), the
runs those proofs take as written at entry among its heap signature's, the callees' guarantees they cite among those
callees' heap signatures' (`postsB`), and, with a contract, a call of itself only a loop's tail call (`selfB`); off the
list, neither it nor a callee has a contract and no run of it is exempt. -/
noncomputable def semB (hc : FnId → HCert) (xpre xpost : List CRun) (f : FnId) (fn : Fn) : Bool :=
  match CoreMode.FnReg.semFns.lookup f with
  | some x => xpre.all x.1 && xpost.all x.2 &&
      (fn.loop || !CoreMode.faTail (HeapModed.semCf fn (hc f) [] (semDOf (fun _ ↦ []) (fun _ ↦ [])) .nil) ||
        CoreMode.faNeedK (HeapModed.semCf fn (hc f) [] (semDOf (fun _ ↦ []) (fun _ ↦ [])) .nil)) &&
      ((CoreMode.FnReg.semReqOf f).all fun q ↦ (hc f).sig.preR.any q.eqK) && postsB hc f fn &&
      ((CoreMode.FnReg.semOf f).isNone || selfB f fn)
  | none => xpre.isEmpty && xpost.isEmpty && (CoreMode.FnReg.semOf f).isNone && calleesNoSemB fn.body

/-- `main` has no semantic contract. -/
theorem semOf_main : (CoreMode.FnReg.semOf fn_idx% «main»).isNone = true := by decide +kernel

/-- `main`'s ghost words are not values of its body. -/
theorem vg_main : (CoreMode.FnReg.vgLoops.lookup fn_idx% «main»).isNone = true := by decide +kernel

/-- `main` has no passed stream. -/
theorem lk_main : (CoreMode.FnReg.lkLoops.lookup fn_idx% «main»).isNone = true := by decide +kernel

/-- **A function's checks against the certificate data** (`hc`, its frame cells `xc`, its runs exempt from its callers'
view `xp`), its back-solved products' (`Res.mulNzB`) apart. -/
noncomputable def famRest (hc : FnId → HCert) (xc : List ℕ) (xp : List CRun × List CRun) (f : FnId) (fn : Fn) : Bool :=
  resOkF fn (hc f) xc && xcB f fn.params.length xc && paramsN fn.params 0 && ghostB (hc f) xp.1 f fn &&
    termB (hc f) fn && linkB hc f fn && semB hc xp.1 xp.2 f fn

/-- **A function's checks against the certificate data**, its back-solved products' included. -/
noncomputable def famB (hc : FnId → HCert) (xc : List ℕ) (xp : List CRun × List CRun) (f : FnId) (fn : Fn) : Bool :=
  famRest hc xc xp f fn && Res.mulNzB (nzOf f) fn

/-- `famRest` from its checks, each decided apart. -/
theorem famRest_of {hc : FnId → HCert} {xc : List ℕ} {xp : List CRun × List CRun} {f : FnId} {fn : Fn}
    (h1 : resOkF fn (hc f) xc = true) (h2 : xcB f fn.params.length xc = true) (h3 : paramsN fn.params 0 = true)
    (h4 : ghostB (hc f) xp.1 f fn = true) (h5 : termB (hc f) fn = true) (h6 : linkB hc f fn = true)
    (h7 : semB hc xp.1 xp.2 f fn = true) : famRest hc xc xp f fn = true := by
  simp only [famRest, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

/-- **`famB` from its two parts**: a kernel evaluation, and the pass that checks the stores too (`Res.namePassB`). -/
theorem famB_of {hc : FnId → HCert} {xc : List ℕ} {xp : List CRun × List CRun} {f : FnId} {fn : Fn}
    (h : famRest hc xc xp f fn = true) (hm : Res.mulNzB (nzOf f) fn = true) : famB hc xc xp f fn = true :=
  Bool.and_eq_true_iff.mpr ⟨h, hm⟩

/-! ## One instance -/

section

variable {r : PRef}

/-- A loop helper's last call is its tail call, of itself. -/
theorem loop_last {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) (hl : fn.loop = true)
    {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    {i : ℕ} {c : Call} (hci : (calls es)[i]? = some c) (hi : i + 1 = (calls es).length) : c.f = f := by
  obtain ⟨-, e0, -, hsh, -⟩ := progOk_guest.loop _ _ hf hl
  obtain ⟨p0, prest, c0, i0, es1, -, -, hes, -, -⟩ := Res.loop_path hsh hw hh
  subst hes
  rw [Res.loop_calls] at hci hi
  simp only [List.length_append, List.length_singleton] at hi
  rw [List.getElem?_append_right (by omega), show i - (calls es1).length = 0 by omega] at hci
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hci
  rw [← hci]
  exact Program.id_of_find? hf

/-- **A call of itself, where `selfB` holds**: a loop's tail call, returning nothing, the values of its frame runs
named before it. -/
theorem self_of {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) (hs : selfB f fn = true)
    {σ : Val} {pre rest : List Ev} {args rets : List V} {vs : List V}
    (hw : walk σ fn.body = .ret (pre ++ .call f args rets :: rest) vs)
    (hh : ∀ e ∈ pre ++ .call f args rets :: rest, e.Holds rd σ) :
    rets = [] ∧ ∀ p run, Ev.atom (.frameAddr p run) ∈ pre → ∀ v ∈ run, NamedBy fn.params pre v := by
  have hin : Ev.call f args rets ∈ evsC (walk σ fn.body) := by rw [hw]; simp [evsC]
  cases hl : fn.loop
  · simp only [selfB, hl, Bool.cond_false] at hs
    obtain ⟨t, ht, hcs⟩ := walk_callS (σ := σ) fn.body hin
    exact absurd ⟨t, ht, args, rets, hcs⟩ (noCall_of hs)
  · simp only [selfB, hl, Bool.cond_true, Bool.and_eq_true] at hs
    obtain ⟨hnc, hnm⟩ := hs
    obtain ⟨-, e0, -, hsh, -⟩ := progOk_guest.loop _ _ hf hl
    obtain ⟨p0, prest, c, i', es1, -, h1, hes, -, -⟩ := Res.loop_path hsh hw hh
    have hno : Ev.call f args rets ∉ es1 := fun hm ↦ by
      obtain ⟨t, ht, hcs⟩ := walk_callS (σ := σ) (loopBody fn) (by rw [h1]; exact hm)
      exact noCall_of hnc ⟨t, ht, args, rets, hcs⟩
    -- the call is the tail call, after the loop body's events and its condition
    obtain ⟨rfl, hpre⟩ : rets = [] ∧ pre = es1 ++ [.inK c] := by
      rcases List.append_eq_append_iff.mp hes with ⟨a', h2, h3⟩ | ⟨c', h2, h3⟩
      · rcases a' with _ | ⟨x, a''⟩
        · simp at h3
        · simp only [List.cons_append, List.cons.injEq] at h3
          exact absurd (by rw [h2, ← h3.1]; simp) hno
      · rcases c' with _ | ⟨y, _ | ⟨z, c''⟩⟩
        · simp at h3
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
          obtain ⟨rfl, h4, -⟩ := h3
          refine ⟨?_, h2⟩
          split_ifs at h4
          cases h4
          rfl
        · simp at h3
    refine ⟨rfl, fun p run hfa v hv ↦ ?_⟩
    rw [hpre] at hfa ⊢
    have hfa1 : Ev.atom (.frameAddr p run) ∈ es1 := by simpa using hfa
    -- the loop body's named values (`Compiler.snL`)
    rcases hsn : Compiler.snL (fun _ _ _ ↦ true) (Compiler.nameAll {} fn.params) (loopBody fn) with ⟨b, ns⟩
    simp only [faNamedB, faNamedAt, hsn, Bool.and_eq_true] at hnm
    obtain ⟨hb, hnm⟩ := hnm
    have h0 : Compiler.NInv (Compiler.nameAll {} fn.params) fn.params [] := fun v hv ↦ by
      rcases (Compiler.contains_nameAll fn.params {} v).mp hv with hv | hv
      · exact Or.inl hv
      · simp [Compiler.KMap.contains] at hv
    have hN := (Compiler.walk_sn (isRead := fun _ _ _ ↦ true) (σ := σ) (loopBody fn)
      (by rw [hsn]; exact hb) h0 (by rw [h1]; rfl)).2 es1 h1
    simp only [hsn, List.nil_append] at hN
    have hst := walk_atomS (σ := σ) (loopBody fn) (by rw [h1]; exact hfa1)
    have hc := List.all_eq_true.mp hnm _ hst
    simp only [List.all_eq_true] at hc
    exact Compiler.namedBy_append (hN v (hc v hv)) _

/-- **An honest instance's certificate facts** (`HeapModed.InstFacts`) at ghost words it may have (`GhostsAt`), its
function passing `famB`, its certificate checked (`hC`). -/
theorem instFacts_of (hr : r.Ok) {hc : FnId → HCert} {xc : List ℕ} {pows : Exec.PowTree}
    {xpreOf xpostOf : FnId → List CRun} {cs : List (FnId × HSig)} {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hC : HeapModed.CertOk pows hc (semDOf xpreOf xpostOf) cs f fn)
    (hok : famB hc xc (xpreOf f, xpostOf f) f fn = true) {g : List E} (hg : GhostsAt r hc I g) :
    InstFacts r.img.read hc (semDOf xpreOf xpostOf) cs g f σ fn := by
  simp only [famB, famRest, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hres, hxc⟩, hpn⟩, hghost⟩, hterm⟩, -⟩, hsemB⟩, hmul⟩ := hok
  have hng : CoreMode.noGhost fn = true := hC.ghost
  have hname : fn.id = f := Program.id_of_find? hf
  have hκ : r.κ ≤ 28 := hr.log28
  have hpN : fn.params = (List.range fn.params.length).map V.n := by
    rw [List.range_eq_range']; exact CoreMode.paramsN_eq _ 0 hpn
  have hget : ∀ k < fn.params.length, fn.params[k]? = some (V.n k) := fun k hk ↦ by
    rw [hpN]; simp [hk]
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hpe : pathEvs σ fn.body = es := by simp [pathEvs, hw]
  have hpar : ∀ k < fn.params.length, CoreMode.Rd r.img I.fp (2 + k) = some (σ (V.n k)) := fun k hk ↦ by
    have h1 := hr.param_read hI ht hf hk
    have hpk : fn.params[k] = V.n k := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hget k hk))
    rw [hpk] at h1
    simpa [CoreMode.Rd] using h1
  have hx : CoreMode.ExpW r.img xc I.fp := by
    intro o ho
    obtain ⟨c, hc, hcx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hxc o ho)
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcx
    obtain ⟨⟨⟨hcf, rfl⟩, hk⟩, hhi⟩ := hcx
    obtain ⟨e, -, he, hσ⟩ := expCarryQ_all hr I hI c hc σ bufs kids (by rw [ht, hcf]) fn (by rw [hcf]; exact hf)
      (V.n c.2.1) (hget _ hk)
    exact ⟨e, by omega, by rw [hpar _ hk, hσ]⟩
  have hag : ∀ g, ∀ m < GB, withGhosts σ g (V.n m) = σ (V.n m) := fun g m hm ↦ withGhosts_eq hm
  -- the termination facts
  have hentry : EntryF (hc f) (fn.params.map σ) := by
    intro p hp
    have h1 := List.all_eq_true.mp hterm p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hl, h0⟩, hend⟩ := h1
    obtain ⟨e, he, p0, prest, e1, m, hps, hσ0, hev, hm1, hm2⟩ := loop_term hr hI ht hf hl
    have hcap : ∀ n, n ≤ 2 ^ 28 + 1 → n < capE := fun n hn ↦ by unfold capE; omega
    have hlo : CoreMode.rep ((idxC p.1).valW (slotW (fn.params.map σ))) = some e1 := by
      rw [h0]
      simp only [idxC, valW_baseC, slotW, hps, List.map_cons, List.getD_cons_zero, hσ0]
      exact rep_of (hcap _ (by omega))
    rw [he] at hend
    rcases e with _ | e'
    · rw [decide_eq_true_eq] at hend
      refine ⟨e1, e1 + m, hlo, ?_, by omega⟩
      rw [hend]
      simp only [idxC, valW_baseC]
      have hsl : slotW (fn.params.map σ) 1 = Res.endVal σ fn none := by
        simp only [Res.endVal, hps]
        cases prest <;> simp [slotW]
      rw [hsl, hev]
      exact rep_of (hcap _ hm2)
    · rw [decide_eq_true_eq] at hend
      have he' : e' < 256 := Res.endOfFn_lt he
      have h2 : CoreMode.rep (ofK (addressOfIndex e')) = some (e1 + m) := by
        have := hev; simp only [Res.endVal] at this; rw [this]; exact rep_of (hcap _ hm2)
      have h3 : CoreMode.rep (ofK (addressOfIndex e')) = some e' := rep_of (by unfold capE; omega)
      have he1 : e' = e1 + m := Option.some.inj (h3.symm.trans h2)
      refine ⟨e1, e', hlo, ?_, by omega⟩
      rw [hend]
      exact rep_const (by unfold capE; omega)
  -- the back-solved products
  have hmulF := Res.mulNzB_sound hmul (fun v hv ↦ nzOf_ok hv r hr I hI σ bufs kids ht) hw hh
  have hmulL : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre a →
      σ b ≠ 0 := fun pre d a b rest he hn ↦ (hmulF pre d a b rest (hpe ▸ he)).1 hn
  have hmulR : ∀ pre d a b rest, pathEvs σ fn.body = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy fn.params pre b →
      σ a ≠ 0 := fun pre d a b rest he hn ↦ (hmulF pre d a b rest (hpe ▸ he)).2 hn
  -- the semantic contracts' obligations, at ghost words that are the listed body values (`vgK`)
  have hsem : ∀ g : List E, (∀ vs, CoreMode.vgK fn = some vs → (hc f).sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → withGhosts σ g (.n (GB + j)) = σ (.n v)) →
      ∀ ents : Trie FnId, (∀ t g', Trie.get ents t = some g' → HeapModed.CalledIn g' fn.body) →
        CoreMode.SemF (HeapModed.semCf fn (hc f) cs (semDOf xpreOf xpostOf) ents) r.img.read (withGhosts σ g) := by
    intro g hvg ents hents
    cases hsf : CoreMode.FnReg.semFns.lookup f with
    | some x =>
      simp only [semB, hsf, Bool.and_eq_true, List.all_eq_true] at hsemB
      obtain ⟨⟨⟨⟨⟨hxp, hxq⟩, hfa⟩, hreq⟩, hposts⟩, -⟩ := hsemB
      have hwg : walk (withGhosts σ g) fn.body = .ret es vs := by rw [HeapModed.ghosts_walk hng]; exact hw
      refine CoreMode.FnReg.semFns_ok _ (CoreMode.lookup_memL hsf) hr I hI σ bufs kids ht
        (HeapModed.semCf fn (hc f) cs (semDOf xpreOf xpostOf) ents) hf rfl
        (fun q hq ↦ hxp q (by rw [← hname]; exact hq)) (fun q hq ↦ hxq q (by rw [← hname]; exact hq))
        (by rw [← CoreMode.faNeedK_eq]; exact hfa) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (withGhosts σ g)
        (fun v hv ↦ withGhosts_eq hv)
        hvg ⟨⟨es, vs, r.img.read, hwg, fun e he ↦ (HeapModed.ghosts_holds hng hw g e he).mpr (hh e he)⟩,
          fun es' vs' hw' e he ↦ ?_⟩
      · obtain ⟨q', hq', he⟩ := List.any_eq_true.mp (hreq q hq)
        rwa [CoreMode.CRun.eqK_iff.mp he]
      · -- the callees' guarantees cited: their heap signatures', which the function's view of them holds
        unfold postsB at hposts
        have hp' := List.all_eq_true.mp hposts p hp
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hp'
        obtain ⟨⟨⟨hcal, h1⟩, h2⟩, h3⟩ := hp'
        obtain ⟨g1, g2, g3⟩ := sigOf_post hC hname ents (hcal.imp id calledIn_of)
        refine ⟨fun x hx ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · obtain ⟨c', hc', he⟩ := List.any_eq_true.mp (h1 x hx)
          rw [CoreMode.CCell.eqK_iff.mp he]
          exact g1 _ hc'
        · obtain ⟨q', hq', he⟩ := List.any_eq_true.mp (h2 q hq)
          rw [CoreMode.CRun.eqK_iff.mp he]
          exact g2 _ hq'
        · obtain ⟨q', hq', he⟩ := List.any_eq_true.mp (h3 q hq)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he
          rw [show q = q' from Prod.ext (CoreMode.CRun.eqK_iff.mp he.1) he.2]
          exact g3 _ hq'
      · have hw2 : walk (withGhosts σ g) fn.body = .ret es' vs' := hw'
        rw [hwg] at hw2
        cases hw2
        exact (HeapModed.ghosts_holds hng hw g e he).mpr (hh e he)
    | none =>
      simp only [semB, hsf, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsemB
      obtain ⟨⟨⟨h3, h4⟩, h1⟩, h2⟩ := hsemB
      exact CoreMode.semF_none (show CoreMode.FnReg.semOf fn.id = none by rw [hname]; exact h1)
        (fun t g' hg ↦ calleesNoSem h2 (hents t g' hg)) (show xpreOf fn.id = [] by rw [hname]; exact h3)
        (show xpostOf fn.id = [] by rw [hname]; exact h4)
  -- a call of itself
  have hself : ∀ S, CoreMode.FnReg.semOf f = some S → ∀ pre args rets rest vs',
      walk σ fn.body = .ret (pre ++ .call f args rets :: rest) vs' →
      rets = [] ∧ ∀ p run, Ev.atom (.frameAddr p run) ∈ pre → ∀ v ∈ run, NamedBy fn.params pre v := by
    intro S hS pre args rets rest vs' hw'
    have hsl : selfB f fn = true := by
      cases hsf : CoreMode.FnReg.semFns.lookup f with
      | none => simp [semB, hsf, hS] at hsemB
      | some x =>
        simp only [semB, hsf, hS, Bool.and_eq_true, Option.isNone_some, Bool.false_or] at hsemB
        exact hsemB.2
    rw [hw] at hw'
    obtain ⟨rfl, rfl⟩ : es = pre ++ .call f args rets :: rest ∧ vs = vs' := by cases hw'; exact ⟨rfl, rfl⟩
    exact self_of hf hsl hw hh
  -- the ghost words
  cases hlk : lkK fn with
  | some L =>
    -- a passed stream: its own parameter words, then a word passed down to the instance
    obtain ⟨hvk, hslots⟩ := ghostB_some hlk hghost
    obtain ⟨hgh, hix, hlt, hngB, -, hcm, hst, hml⟩ := CoreMode.lkSlotsF_spec hslots
    have hvf : CoreMode.FnReg.vgLoops.lookup f = none := by rw [← hname]; exact hvk
    have hlf : lkOf I = some L := by rw [lkOf_node ht, ← hname]; exact hlk
    obtain ⟨M, hM, rfl⟩ := (ghostsAt_lk hlf).mp hg
    rw [ghostsOf_lk ht hname hvk hslots]
    have hR : GwR r.img (hc f).sig
        (setG σ (((hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0) ++ [M])) :=
      CoreMode.gwR_setG_app (tl := [M]) (by rw [hgh]; rfl) hix hlt
    have hlast := withGhosts_last σ ((hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0) M
    rw [List.length_map] at hlast
    refine ⟨by rw [List.length_append, List.length_map, hgh]; rfl, ?_, CoreMode.GwR.ok hR, hentry, hmulL, hmulR,
      hsem _ (fun vs' h ↦ by rw [hvk] at h; cases h), hself,
      fun vs' h ↦ by simp only [semDOf, hvf] at h; cases h⟩
    exact resOkF_instG hr hI ht hf hres hpar hx (hag _)
      (fun x hx ↦ by cases x <;> simp [mlSub, hml] at hx)
      (fun x hx ↦ by cases x <;> simp [stSub, hst] at hx)
      (fun x hx ↦ by rw [CoreMode.cmSub_none hcm] at hx; cases hx)
      (fun x hx ↦ gwFam_inst hr hI ht hf (fun v hv ↦ setG_eq hv) hngB hR hx)
      (fun x hx ↦ by rw [CoreMode.vgSub_none hvk] at hx; cases hx)
      (fun x hx ↦ lkSub_inst hr hI ht hf hM (fun v hv ↦ withGhosts_eq hv) hlast hx)
  | none =>
  -- no passed stream: the ghost words of its kind
  have hkind : kindB (hc f) (xpreOf f, xpostOf f).1 f fn = true := ghostB_none hlk hghost
  obtain rfl := (ghostsAt_none (show lkOf I = none by rw [lkOf_node ht, ← hname]; exact hlk)).mp hg
  have lkOpen : ∀ (σ' : Val) (n : ℕ) (x : CRes), CoreMode.lkSub fn n x = true → x.Holds σ' := fun _ n x hx ↦ by
    rw [CoreMode.lkSub_none hlk] at hx; cases hx
  cases hvk : CoreMode.vgK fn with
  | some vs =>
    -- values of its body
    rw [kindB, hvk] at hkind
    simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq, List.all_eq_true, Nat.blt_eq,
      Option.isNone_iff_eq_none] at hkind
    obtain ⟨⟨⟨⟨⟨⟨hgw0, hgh⟩, hlt⟩, hcm⟩, hst⟩, hml⟩, hfree⟩ := hkind
    have hvf : CoreMode.FnReg.vgLoops.lookup f = some vs := by rw [← hname]; exact hvk
    have hG : ghostsOf r.img hc I = vs.map fun v ↦ σ (V.n v) := by simp only [ghostsOf, ht, hvf]
    rw [hG]
    have hσg : ∀ j v, vs[j]? = some v → withGhosts σ (vs.map fun v ↦ σ (V.n v)) (.n (GB + j)) = σ (.n v) :=
      fun j v hv ↦ by simp [withGhosts, V.n, hv]
    have hvg : ∀ vs', CoreMode.vgK fn = some vs' → (hc f).sig.ghosts = vs'.length ∧
        ∀ j v, vs'[j]? = some v → withGhosts σ (vs.map fun v ↦ σ (V.n v)) (.n (GB + j)) = σ (.n v) :=
      fun vs' h ↦ by rw [hvk, Option.some.injEq] at h; subst h; exact ⟨hgh, hσg⟩
    have hcmK : cmK fn = none := by simp only [cmK, hname]; exact hcm
    have hstK : stK fn = none := by simp only [stK, hname]; exact hst
    have hmlK : mlK fn = none := by simp only [mlK, hname]; exact hml
    refine ⟨by rw [List.length_map, hgh], ?_, CoreMode.gwOk_nil hgw0 _ _, hentry, hmulL, hmulR, hsem _ hvg,
      hself, fun vs' h ↦ HeapModed.preFree_of hfree⟩
    exact resOkF_instG hr hI ht hf hres hpar hx (hag _)
      (fun x hx ↦ by cases x <;> simp [mlSub, hmlK] at hx)
      (fun x hx ↦ by cases x <;> simp [stSub, hstK] at hx)
      (fun x hx ↦ by rw [CoreMode.cmSub_none hcmK] at hx; cases hx)
      (fun x hx ↦ by rw [hgw0, CoreMode.gwFam_nil] at hx; cases hx)
      (CoreMode.vgSub_holds (σ₀ := σ) (fun x hx ↦ ownFam_inst hr hI ht hf hx) (hag _) fun vs' h j v hv ↦ by
        rw [hvk, Option.some.injEq] at h
        subst h
        rw [hσg j v hv, hag _ v (hlt v (List.mem_of_getElem? hv))])
      (lkOpen _ _)
  | none =>
  have hvf : CoreMode.FnReg.vgLoops.lookup f = none := by rw [← hname]; exact hvk
  have vgOpen : ∀ (σ' : Val) (x : CRes), CoreMode.vgSub fn x = true → x.Holds σ' := fun _ x hx ↦ by
    rw [CoreMode.vgSub_none hvk] at hx; cases hx
  have hvg : ∀ g, ∀ vs', CoreMode.vgK fn = some vs' → (hc f).sig.ghosts = vs'.length ∧
      ∀ j v, vs'[j]? = some v → withGhosts σ g (.n (GB + j)) = σ (.n v) := fun _ vs' h ↦ by
    rw [hvk] at h; cases h
  have hfree : ∀ vs', (semDOf xpreOf xpostOf).vg f = some vs' →
      HeapModed.PreFree r.img.read (HeapModed.viewOf hc (semDOf xpreOf xpostOf) f) fn.params.length :=
    fun vs' h ↦ by simp only [semDOf, hvf] at h; cases h
  rw [kindB, hvk] at hkind
  have hG : ghostsOf r.img hc I = bif (hc f).sig.gw.isEmpty then (ghostDs f).map (hdrW r.img I.hdr.2)
      else (hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0 := by
    simp only [ghostsOf, ht, hvf]
  cases hgw : (hc f).sig.gw.isEmpty
  · -- own parameter words
    simp only [hgw, Bool.cond_false, Bool.and_eq_true, Option.isNone_iff_eq_none] at hkind
    obtain ⟨⟨⟨hcm, hst⟩, hml⟩, hslots⟩ := hkind
    rw [hG, hgw, Bool.cond_false]
    set g := (hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0 with hg
    have hR : GwR r.img (hc f).sig (setG σ g) := CoreMode.gwR_setGF hslots
    have hng : ngB fn = true := by
      simp only [gwSlotsF, Bool.and_eq_true] at hslots; exact hslots.2
    have hcmK : cmK fn = none := by simp only [cmK, hname]; exact hcm
    have hstK : stK fn = none := by simp only [stK, hname]; exact hst
    have hmlK : mlK fn = none := by simp only [mlK, hname]; exact hml
    refine ⟨?_, ?_, CoreMode.GwR.ok hR, hentry, hmulL, hmulR, hsem _ (hvg _), hself, hfree⟩
    · simp only [gwSlotsF, Bool.and_eq_true, Nat.beq_eq] at hslots
      rw [List.length_map]; exact hslots.1.1.1.symm
    · exact resOkF_instG hr hI ht hf hres hpar hx (hag g)
        (fun x hx ↦ by cases x <;> simp [mlSub, hmlK] at hx)
        (fun x hx ↦ by cases x <;> simp [stSub, hstK] at hx)
        (fun x hx ↦ by rw [CoreMode.cmSub_none hcmK] at hx; cases hx)
        (fun x hx ↦ gwFam_inst hr hI ht hf (fun v hv ↦ setG_eq hv) hng hR hx) (vgOpen _) (lkOpen _ _)
  · -- the caller's cells
    simp only [hgw, Bool.cond_true, Nat.beq_eq] at hkind
    rw [hG, hgw, Bool.cond_true]
    have hgw0 : (hc f).sig.gw = [] := List.isEmpty_iff.mp hgw
    have hvx : ∀ g, ∀ x, gwFam fn (hc f).sig.gw x = true → x.Holds (withGhosts σ g) := fun g x hx ↦ by
      rw [hgw0, CoreMode.gwFam_nil] at hx; cases hx
    refine ⟨by rw [List.length_map, hkind], ?_, CoreMode.gwOk_nil hgw0 _ _, hentry, hmulL, hmulR, hsem _ (hvg _),
      hself, hfree⟩
    cases hcm : cmK fn with
    | some p =>
      obtain ⟨a, ha, hd, hsub⟩ := CoreMode.FnReg.cmLoops_ok (fn.id, p) (CoreMode.lookup_memL hcm) hr I hI σ
        bufs kids (by rw [hname]; exact ht) fn (by rw [hname]; exact hf) hcm
      have hds : ghostDs f = p.2.2.2.2.2 := by rw [← hname]; exact CoreMode.ghostDs_cm hcm
      have hg : (ghostDs f).map (hdrW r.img I.hdr.2) = p.2.2.2.2.2.map fun d ↦ refMem r.img (a + d) := by
        rw [hds, ha]
        exact List.map_congr_left fun d hdm ↦ hdrW_ref hκ r.img (hd d hdm)
      rw [hg]
      exact resOkF_instG hr hI ht hf hres hpar hx (hag _)
        (fun x hx ↦ by cases x <;> simp [mlSub, cmK_mlK hcm] at hx)
        (fun x hx ↦ by cases x <;> simp [stSub, cmK_stK hcm] at hx) hsub (hvx _) (vgOpen _) (lkOpen _ _)
    | none =>
    cases hsk : stK fn with
    | some p =>
      obtain ⟨D, v, S⟩ := p
      obtain ⟨a, ha, haD, hsub⟩ := st_inst hr hI ht hf hsk
      have hds : ghostDs f = [D] := by rw [← hname]; exact CoreMode.ghostDs_st hcm hsk
      rw [hds, ha, List.map_singleton, hdrW_ref hκ r.img haD]
      exact resOkF_instG hr hI ht hf hres hpar hx (hag _)
        (fun x hx ↦ by cases x <;> simp [mlSub, stK_mlK hsk] at hx) hsub
        (fun x hx ↦ by rw [CoreMode.cmSub_none hcm] at hx; cases hx) (hvx _) (vgOpen _) (lkOpen _ _)
    | none =>
    cases hmk : mlK fn with
    | some p =>
      obtain ⟨a, ha, ha2, hsub⟩ := CoreMode.FnReg.mlLoops_ok (fn.id, p) (CoreMode.lookup_memL hmk) hr I hI σ
        bufs kids (by rw [hname]; exact ht) fn (by rw [hname]; exact hf) hmk
      have hds : ghostDs f = [2] := by rw [← hname]; exact CoreMode.ghostDs_ml hcm hsk hmk
      rw [hds, ha, List.map_singleton, hdrW_ref hκ r.img ha2]
      exact resOkF_instG hr hI ht hf hres hpar hx (hag _) hsub
        (fun x hx ↦ by cases x <;> simp [stSub, hsk] at hx)
        (fun x hx ↦ by rw [CoreMode.cmSub_none hcm] at hx; cases hx) (hvx _) (vgOpen _) (lkOpen _ _)
    | none =>
      have hds : ghostDs f = [] := by rw [← hname]; exact CoreMode.ghostDs_none hcm hsk hmk
      rw [hds, List.map_nil]
      exact resOkF_instG hr hI ht hf hres hpar hx (hag _)
        (fun x hx ↦ by cases x <;> simp [mlSub, hmk] at hx)
        (fun x hx ↦ by cases x <;> simp [stSub, hsk] at hx)
        (fun x hx ↦ by rw [CoreMode.cmSub_none hcm] at hx; cases hx) (hvx _) (vgOpen _) (lkOpen _ _)

/-! ## Down the calls -/

/-- The address of a single-base cell. -/
theorem addrW_single (w : ℕ → E) {c : CCell} {pp : ℕ} (h : c.bases = [(pp, 1)]) :
    c.addrW w = (w pp).limb 0 * addressOfIndex c.off := by
  unfold CoreMode.CCell.addrW CoreMode.CCell.valW
  rw [h]
  simp only [CoreMode.prodW, pow_one, mul_one]
  rw [mul_comm, LeanVM.Prover.Enc.limb_ofK_mul, mul_comm]

/-- What a defining step (`stepV`) says of a value. -/
def StepHolds (σ : Val) (v : V) : ℕ ⊕ (V × ℕ) → Prop
  | .inl e => σ v = ofK (addressOfIndex e)
  | .inr (u, j) => σ v = σ u * ofK (addressOfIndex j)

/-- **A defining step holds** where the atoms hold. -/
theorem stepV_sound {rd : Reader} {σ : Val} {as : List Atom} (hh : ∀ a ∈ as, a.Holds rd σ) {v : V}
    {s : ℕ ⊕ (V × ℕ)} (h : stepV as v = some s) : StepHolds σ v s := by
  unfold stepV at h
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  have hA := hh a ha
  cases a with
  | const d w =>
    simp only at hf
    split_ifs at hf with hd
    subst hd
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hf
    simp only [Atom.Holds] at hA
    simp only [StepHolds]
    rw [hA, powOf1_sound he]
  | copy d t =>
    simp only at hf
    split_ifs at hf with hd
    subst hd
    obtain rfl := Option.some.inj hf
    simp only [Atom.Holds] at hA
    simp only [StepHolds]
    rw [hA, addressOfIndex, pow_zero, ofK_one, mul_one]
  | mul d x y =>
    simp only at hf
    split_ifs at hf with hd
    subst hd
    simp only [Atom.Holds] at hA
    cases hy : (Res.constOf as y).bind Res.powOf1 with
    | some j =>
      rw [hy] at hf
      obtain rfl := Option.some.inj hf
      obtain ⟨w, hw, hj⟩ := Option.bind_eq_some_iff.mp hy
      have hyw : σ y = w := hh _ (constOf_sound hw)
      simp only [StepHolds]
      rw [hA, hyw, powOf1_sound hj]
    | none =>
      rw [hy] at hf
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨w, hw, hj'⟩ := Option.bind_eq_some_iff.mp hj
      have hxw : σ x = w := hh _ (constOf_sound hw)
      simp only [StepHolds]
      rw [hA, hxw, powOf1_sound hj', mul_comm]
  | _ => simp at hf

/-- **A value's monomial** (`normV`) is its word, where the atoms hold. -/
theorem normV_sound {rd : Reader} {σ : Val} {as : List Atom} (hh : ∀ a ∈ as, a.Holds rd σ) :
    ∀ (n : ℕ) {v : V} {c : CCell}, normV as n v = some c → c.valW (vw σ) = σ v
  | 0, v, c, h => by
    cases hv : (v == V.n v.idx)
    · simp [normV, hv] at h
    · simp only [normV, hv, Bool.cond_true, Option.some.injEq] at h
      subst h
      have hvn : v = V.n v.idx := beq_iff_eq.mp hv
      simp only [CoreMode.CCell.valW, CoreMode.prodW, vw, pow_one, mul_one, addressOfIndex, pow_zero, ofK_one]
      exact congrArg σ hvn.symm
  | n + 1, v, c, h => by
    simp only [normV] at h
    cases hs : stepV as v with
    | none => rw [hs] at h; exact normV_sound hh 0 (by simpa [normV] using h)
    | some s =>
      have hS := stepV_sound hh hs
      rw [hs] at h
      rcases s with e | ⟨u, j⟩
      · obtain rfl := Option.some.inj h
        simp only [StepHolds] at hS
        simp only [CoreMode.CCell.valW, CoreMode.prodW, one_mul, hS]
      · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [StepHolds] at hS
        have hu := normV_sound hh n hc'
        unfold CoreMode.CCell.valW at hu ⊢
        rw [hS, ← hu, addressOfIndex, addressOfIndex, addressOfIndex, pow_add, ofK_mul, mul_assoc]

theorem prodW_congr {w w' : ℕ → E} :
    ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, w p.1 = w' p.1) → CoreMode.prodW w l = CoreMode.prodW w' l
  | [], _ => rfl
  | (b, e) :: l, h => by
    simp only [CoreMode.prodW]
    rw [h (b, e) List.mem_cons_self, prodW_congr fun p hp ↦ h p (List.mem_cons_of_mem _ hp)]

/-- **A normalized ghost monomial `gwArgN` accepts names the word at `a · g^off`**: the loaded value's monomial, its
address `a`'s. -/
theorem gwArgN_val {img : MemoryImage κ} {fn : Fn} {σ : Val} {gI : List E} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds img.read σ) {a : V} {off : ℕ} {m : CCell}
    (hp : gwArgN fn a off m = true) :
    (img.read ((σ a).limb 0 * addressOfIndex off)).getD 0 = m.valW (vw (withGhosts σ gI)) := by
  have hall : ∀ t ∈ Res.topAtoms fn.body, t.Holds img.read σ := fun t ht ↦ hh _ (topAtoms_on_path hw ht)
  unfold gwArgN at hp
  rw [Bool.and_eq_true] at hp
  obtain ⟨hgb, hp⟩ := hp
  have hR : m.valW (vw (withGhosts σ gI)) = m.valW (vw σ) := by
    unfold CoreMode.CCell.valW
    rw [prodW_congr fun p hp ↦ ?_]
    have hlt := List.all_eq_true.mp hgb p hp
    rw [Nat.blt_eq] at hlt
    exact withGhosts_eq (show (V.n p.1).idx < GB from hlt)
  rw [hR]
  split at hp
  next b j hn =>
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp hp
    cases t with
    | load x p k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hte
      obtain ⟨⟨rfl, rfl⟩, hx⟩ := hte
      have hl := hall _ ht
      simp only [Atom.Holds, LoadHolds] at hl
      have ha := normV_sound hall 16 hn
      have hlimb : (σ a).limb 0 * addressOfIndex off = (σ (V.n b)).limb 0 * addressOfIndex (j + off) := by
        rw [← ha]
        simp only [CoreMode.CCell.valW, CoreMode.prodW, vw, pow_one, mul_one]
        rw [show σ (V.n b) * ofK (addressOfIndex j) = ofK (addressOfIndex j) * σ (V.n b) from mul_comm _ _,
          LeanVM.Prover.Enc.limb_ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, pow_add]
        ring
      rw [hlimb, hl.2, Option.getD_some, normV_sound hall 16 hx]
    | _ => simp at hte
  next => cases hp

/-- **A ghost monomial `gwArgB` accepts names the word at its callee's cell**: the caller's loaded value, or its
own ghost word at the same cell, or a normalized monomial (`gwArgN_val`), the callee's parameters the call's
arguments' words, the caller's first ghost words its own parameter words. -/
theorem gwArg_val {img : MemoryImage κ} {H : HCert} {fn : Fn} {args : List V} {σ σJ : Val} {gI : List E}
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds img.read σ)
    (hσJ : ∀ pp a, args[pp]? = some a → σJ (V.n pp) = σ a)
    (hgI : H.sig.gw ≠ [] → ∃ tl, gI = (H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl)
    {cc m : CCell} (hp : gwArgB H fn args cc m = true) :
    (img.read (cc.addrW (vw σJ))).getD 0 = m.valW (vw (withGhosts σ gI)) := by
  unfold gwArgB at hp
  rcases Bool.or_eq_true_iff.mp hp with hp | hp
  · split at hp
    · rename_i pp x hcb hmb
      simp only [Bool.and_eq_true, Nat.beq_eq] at hp
      obtain ⟨hm0, hp⟩ := hp
      cases ha : args[pp]? with
      | none => rw [ha] at hp; cases hp
      | some a =>
        rw [ha] at hp
        have hL : cc.addrW (vw σJ) = (σ a).limb 0 * addressOfIndex cc.off := by
          rw [addrW_single _ hcb]
          simp only [vw]
          rw [hσJ pp a ha]
        have hR : m.valW (vw (withGhosts σ gI)) = withGhosts σ gI (V.n x) := by
          unfold CoreMode.CCell.valW
          rw [hmb, hm0]
          simp [CoreMode.prodW, vw]
        rw [hL, hR]
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hp
        rcases hp with ⟨hx, hsc⟩ | ⟨hx, hany⟩
        · obtain ⟨t, ht, hte⟩ := Res.scanAt_sound hsc hw
          rw [decide_eq_true_eq] at ht
          subst ht
          have hl := hh _ hte
          simp only [Ev.Holds, Atom.Holds, LoadHolds] at hl
          rw [hl.2, Option.getD_some, withGhosts_eq (show (V.n x).idx < GB from hx)]
        · cases he : H.sig.gw[x - GB]? with
          | none => rw [he] at hany; cases hany
          | some e =>
            rw [he, Option.any_some, Bool.and_eq_true, Nat.beq_eq] at hany
            obtain ⟨hoff, hq⟩ := hany
            split at hq
            · rename_i q heb
              rw [decide_eq_true_eq] at hq
              subst hq
              have hne : H.sig.gw ≠ [] := fun h0 ↦ by rw [h0] at he; simp at he
              have hg : withGhosts σ gI (V.n x) = (img.read (e.1.addrW (vw σ))).getD 0 := by
                obtain ⟨tl, rfl⟩ := hgI hne
                have hlt : x - GB < H.sig.gw.length := (List.getElem?_eq_some_iff.mp he).1
                unfold withGhosts
                rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt)]
                simp [V.n, hx, he]
              rw [hg, addrW_single _ heb, hoff]
              rfl
            · cases hq
    · cases hp
  · split at hp
    · rename_i pp hcb
      cases ha : args[pp]? with
      | none => rw [ha] at hp; cases hp
      | some a =>
        rw [ha, Option.any_some] at hp
        have hL : cc.addrW (vw σJ) = (σ a).limb 0 * addressOfIndex cc.off := by
          rw [addrW_single _ hcb]
          simp only [vw]
          rw [hσJ pp a ha]
        rw [hL]
        exact gwArgN_val hw hh hp
    · cases hp

/-- **The ghost words of an entered callee are its caller's monomials at the call** (`kidG`), at any ghost words the
caller may have (`GhostsAt`), or the values of its body the registry lists, every function passing `famB`: the callee's
own parameter words and its caller's cells as its kind has them, and its passed stream's word, the caller's own or the
value it owns, a word passed down to it (`LkW`). -/
theorem kidCtx_ghosts (hr : r.Ok) {hc : FnId → HCert} {xcOf : FnId → List ℕ}
    {xpOf : FnId → List CRun × List CRun}
    (hok : ∀ f fn, coreProgram.find? f = some fn → famB hc (xcOf f) (xpOf f) f fn = true) :
    Res.KidCtx coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T) (GhostsAt r hc)
      (kidG coreProgram hc fun f ↦ CoreMode.FnReg.vgLoops.lookup f) := by
  intro I hI gI hgI f σ bufs kids hIt fn hf es vs hw hh i c J hci htk hJ hkJ _ hhdr hname hval
  have hpe : pathEvs σ fn.body = es := by simp [pathEvs, hw]
  have hok' := hok f fn hf
  simp only [famB, famRest, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hpn⟩, hghost⟩, -⟩, hlink⟩, -⟩, -⟩ := hok'
  have hfid : fn.id = f := Program.id_of_find? hf
  have hpN : fn.params = (List.range fn.params.length).map V.n := by
    rw [List.range_eq_range']; exact CoreMode.paramsN_eq _ 0 hpn
  have K : EndExec.KidCtx r I J f σ fn es vs c :=
    ⟨hI, hJ, ⟨bufs, kids, hIt⟩, hf, hw, hh, ⟨i, hci⟩, hname, fun _ ↦ hval, fun h ↦ absurd htk (by rw [h]; decide)⟩
  -- the callee's node, its function and its checks
  obtain ⟨g, σJ, bJ, kJ, hJt⟩ : ∃ g σJ bJ kJ, J.t = .node g σJ bJ kJ := by
    cases h : J.t with
    | node g σJ bJ kJ => exact ⟨g, σJ, bJ, kJ, rfl⟩
    | phantom => rw [h] at hval; exact hval.elim
  have hgc : g = c.f := by rw [← hname, hJt]; rfl
  have hvalJ := hval
  rw [hJt] at hvalJ
  obtain ⟨fnJ, hfJ, hparJ, -⟩ := hvalJ
  have hgid : fnJ.id = g := Program.id_of_find? hfJ
  have hokJ := hok g fnJ hfJ
  simp only [famB, famRest, Bool.and_eq_true] at hokJ
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hpnJ'⟩, hghostJ⟩, -⟩, -⟩, -⟩, -⟩ := hokJ
  have hpnJ : fnJ.params = (List.range fnJ.params.length).map V.n := by
    rw [List.range_eq_range']; exact CoreMode.paramsN_eq _ 0 hpnJ'
  have hσJ : ∀ pp a, c.args[pp]? = some a → σJ (V.n pp) = σ a := fun pp a ha ↦ by
    have hl : pp < c.args.length := (List.getElem?_eq_some_iff.mp ha).1
    have hlJ : pp < fnJ.params.length := by
      have := congrArg List.length hparJ
      simp only [List.length_map] at this
      omega
    have hgetJ : fnJ.params[pp]? = some (V.n pp) := by rw [hpnJ]; simp [hlJ]
    have h1 := congrArg (·[pp]?) hparJ
    simp only [List.getElem?_map, hgetJ, ha, Option.map_some] at h1
    exact Option.some.inj h1
  -- the caller's ghost words: those of its kind, then the word passed down to it if it has a passed stream
  have hlI : lkOf I = lkK fn := by rw [lkOf_node hIt, ← hfid]; rfl
  have hgIpre : ∃ tl, gI = ghostsOf r.img hc I ++ tl := by
    cases hl : lkOf I with
    | some L =>
      obtain ⟨M, -, rfl⟩ := (ghostsAt_lk hl).mp hgI
      exact ⟨[M], rfl⟩
    | none => exact ⟨[], by rw [List.append_nil]; exact ((ghostsAt_none hl).mp hgI).symm⟩
  -- where the caller names own parameter words, its kind's ghost words are those words
  have hGIgw : (hc f).sig.gw ≠ [] →
      ghostsOf r.img hc I = (hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0 := fun hne ↦ by
    have hgwf : (hc f).sig.gw.isEmpty = false := by simpa using hne
    cases hlk : lkK fn with
    | some L =>
      obtain ⟨hvk, hslots⟩ := ghostB_some hlk hghost
      exact ghostsOf_lk hIt hfid hvk hslots
    | none =>
      have hkind : kindB (hc f) (xpOf f).1 f fn = true := ghostB_none hlk hghost
      cases hvf : CoreMode.FnReg.vgLoops.lookup f with
      | none => simp only [ghostsOf, hIt, hvf, hgwf, Bool.cond_false]
      | some vsf =>
        have hvk : CoreMode.vgK fn = some vsf := by simp only [CoreMode.vgK, hfid]; exact hvf
        rw [kindB, hvk] at hkind
        simp [hgwf] at hkind
  have hgI' : (hc f).sig.gw ≠ [] →
      ∃ tl, gI = ((hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0) ++ tl := fun hne ↦ by
    obtain ⟨tl, rfl⟩ := hgIpre
    exact ⟨tl, by rw [hGIgw hne]⟩
  cases hvc : CoreMode.FnReg.vgLoops.lookup c.f with
  | some vsc =>
    -- a callee whose ghost words are values of its body: those values
    have hlJ : lkOf J = none := by
      rw [lkOf_node hJt]
      cases hlc : CoreMode.FnReg.lkLoops.lookup g with
      | none => rfl
      | some L =>
        have hlk : lkK fnJ = some L := by simp only [lkK, hgid]; exact hlc
        have hvk : CoreMode.vgK fnJ = some vsc := by simp only [CoreMode.vgK, hgid, hgc]; exact hvc
        cases (ghostB_some hlk hghostJ).1.symm.trans hvk
    rw [ghostsAt_none hlJ]
    subst hgc
    rw [hIt]
    simp only [kidG, ghostsOf, hJt, hvc, hf, hpe, hci, hkJ]
  | none =>
  -- the caller's side: its monomials at the call
  have hR : kidG coreProgram hc (fun f ↦ CoreMode.FnReg.vgLoops.lookup f) gI I.t i =
      gargsW (hc f) (withGhosts σ gI) c.f c.args := by
    rw [hIt]
    simp only [kidG, hf, hpe, hci, hvc]
  rw [hR]
  have hs := Res.calls_sites hlink hw c (List.mem_of_getElem? hci)
  simp only [hvc, Option.isSome_none, Bool.cond_false] at hs
  unfold gargsW
  cases hlc : CoreMode.FnReg.lkLoops.lookup c.f with
  | some L =>
    -- a callee with a passed stream: its own parameter words, then the word the caller passes down
    subst hgc
    have hlkJ : lkK fnJ = some L := by simp only [lkK, hgid]; exact hlc
    obtain ⟨hvkJ, hslotsJ⟩ := ghostB_some hlkJ hghostJ
    rw [ghostsAt_lk (show lkOf J = some L by rw [lkOf_node hJt]; exact hlc), ghostsOf_lk hJt hgid hvkJ hslotsJ]
    simp only [hlc, Option.isSome_some, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hs
    obtain ⟨⟨hlen, hall⟩, harg⟩ := hs
    obtain ⟨m, hm⟩ : ∃ m, (gargsOf (hc f).gargs c.f c.args)[(hc c.f).sig.gw.length]? = some m :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact Nat.lt_succ_self _)⟩
    rw [hm] at harg
    refine ⟨m.valW (vw (withGhosts σ gI)), ?_, ?_⟩
    · -- the word is passed down: the caller's own, or the value it owns
      unfold lkArgB at harg
      cases hlk : lkK fn with
      | some L' =>
        simp only [hlk, decide_eq_true_eq, Option.some.injEq] at harg
        subst harg
        have hghost := ghostB_some hlk hghost
        obtain ⟨M, hM, rfl⟩ := (ghostsAt_lk (hlI.trans hlk)).mp hgI
        rw [ghostsOf_lk hIt hfid hghost.1 hghost.2, valW_one]
        have hlast := withGhosts_last σ ((hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0) M
        rw [List.length_map] at hlast
        rw [show vw (withGhosts σ (((hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0) ++ [M]))
          (GB + (hc f).sig.gw.length) = M from hlast]
        exact .pass K (by rw [hlk]; rfl) hM
      | none =>
        cases hsk : lkSrcK fn with
        | none => simp [hlk, hsk] at harg
        | some v =>
          simp only [hlk, hsk, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, Option.some.injEq] at harg
          obtain ⟨hv, rfl⟩ := harg
          rw [valW_one, show vw (withGhosts σ gI) v = σ (.n v) from withGhosts_eq (show (V.n v).idx < GB from hv)]
          exact .src K hsk
    · -- the words: the own parameter words by `gwArgB`, then the last monomial's
      refine List.ext_getElem? fun j ↦ ?_
      rcases Nat.lt_or_ge j (hc c.f).sig.gw.length with hj | hj
      · have hj2 : j < (gargsOf (hc f).gargs c.f c.args).length := by rw [hlen]; exact Nat.lt_succ_of_lt hj
        have hjz : j < ((hc c.f).sig.gw.zip (gargsOf (hc f).gargs c.f c.args)).length := by
          simp only [List.length_zip]
          omega
        have hp := hall _ (List.getElem_mem hjz)
        rw [List.getElem_zip] at hp
        rw [List.getElem?_append_left (by rw [List.length_map]; exact hj), List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj2, Option.map_some, Option.map_some]
        exact congrArg some (gwArg_val hw hh hσJ hgI' hp)
      · rw [List.getElem?_append_right (by rw [List.length_map]; exact hj), List.length_map, List.getElem?_map]
        rcases Nat.eq_or_lt_of_le hj with rfl | hj'
        · rw [Nat.sub_self, hm]
          rfl
        · have h1 : (gargsOf (hc f).gargs c.f c.args)[j]? = none :=
            List.getElem?_eq_none (by rw [hlen]; omega)
          have h2 : ([m.valW (vw (withGhosts σ gI))] : List E)[j - (hc c.f).sig.gw.length]? = none :=
            List.getElem?_eq_none (by rw [List.length_singleton]; omega)
          rw [h1, h2]
          rfl
  | none =>
  -- a callee with no passed stream: the ghost words of its kind
  rw [ghostsAt_none (show lkOf J = none by rw [lkOf_node hJt, hgc]; exact hlc)]
  simp only [hlc, Option.isSome_none, Bool.cond_false] at hs
  have hGI : CoreMode.FnReg.vgLoops.lookup f = none → ghostsOf r.img hc I =
      bif (hc f).sig.gw.isEmpty then (ghostDs f).map (hdrW r.img I.hdr.2)
      else (hc f).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0 := fun h ↦ by
    simp only [ghostsOf, hIt, h]
  have hGJ : ghostsOf r.img hc J = bif (hc g).sig.gw.isEmpty then (ghostDs g).map (hdrW r.img J.hdr.2)
      else (hc g).sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σJ))).getD 0 := by
    simp only [ghostsOf, hJt, hgc, hvc]
  by_cases hcf : c.f = f
  · -- a loop's tail call: its header and ghost words kept
    simp only [hcf, beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨hga, hl⟩, hgw⟩, hnc⟩ := hs
    have hvf : CoreMode.FnReg.vgLoops.lookup f = none := by rw [← hcf]; exact hvc
    have hvk : CoreMode.vgK fn = none := by simp only [CoreMode.vgK, hfid]; exact hvf
    have hlk : lkK fn = none := by simp only [lkK, hfid, ← hcf]; exact hlc
    have hkind : kindB (hc f) (xpOf f).1 f fn = true := ghostB_none hlk hghost
    obtain rfl := (ghostsAt_none (hlI.trans hlk)).mp hgI
    rw [kindB, hvk] at hkind
    replace hGI := hGI hvf
    have hnc' : f ∉ Stmt.blockCallees (loopBody fn) := fun hm ↦ by
      rw [List.contains_iff_mem.mpr hm] at hnc; cases hnc
    obtain ⟨-, -, -, -, -, -, hH⟩ := loop_tail_hdr hr hf hl hnc' hI hIt hw hh hci hcf
    rw [hcf, hga]
    rw [hcf] at hgc
    subst hgc
    simp only [hgw, Bool.cond_true, Nat.beq_eq] at hkind hGI hGJ
    rw [hGJ, hhdr, hH, ← hGI]
    have hlen : (ghostsOf r.img hc I).length = (hc g).sig.ghosts := by rw [hGI, List.length_map, hkind]
    rw [← hlen]
    exact (ownGhosts σ _).symm
  have hne : (c.f == f) = false := by simpa using hcf
  simp only [hne, Bool.cond_false] at hs
  rw [← hgc] at hs ⊢
  cases hgwc : (hc g).sig.gw.isEmpty
  · -- a callee of own parameter words: the caller's monomials name the words at its cells
    simp only [hgwc, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hs
    obtain ⟨hlen, hall⟩ := hs
    rw [hGJ, hgwc, Bool.cond_false]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 ↦ ?_
    simp only [List.getElem_map]
    have hj : j < ((hc g).sig.gw.zip (gargsOf (hc f).gargs g c.args)).length := by
      simp only [List.length_zip]
      simp only [List.length_map] at h1 h2
      omega
    have hp := hall _ (List.getElem_mem hj)
    rw [List.getElem_zip] at hp
    exact gwArg_val hw hh hσJ hgI' hp
  · -- a callee of caller cells: its header names this frame, whose cells hold this function's parameters
    simp only [hgwc, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hs
    obtain ⟨hga, hds⟩ := hs
    have hnl : ¬ (fn.loop = true ∧ i + 1 = (calls es).length) := fun ⟨hl, hi⟩ ↦ hcf (loop_last hf hl hw hh hci hi)
    have hH := (hr.kidHdr I hI f σ bufs kids hIt fn hf es vs hw i c hci).2 hnl
    rw [hga, hGJ, hgwc, Bool.cond_true, List.map_map, hhdr, hH]
    refine List.map_congr_left fun d hd ↦ ?_
    obtain ⟨⟨h2, hlt⟩, hgb⟩ := hds d hd
    have hrd := hr.param_read hI hIt hf hlt
    have hpk : fn.params[d - 2] = V.n (d - 2) := by
      have := congrArg (·[d - 2]?) hpN
      simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some] at this
      exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans this)
    rw [hpk, show 2 + (d - 2) = d by omega] at hrd
    simp only [Function.comp, hdrW_ofK, hrd, Option.getD_some, CoreMode.CCell.valW, CoreMode.prodW, pow_one,
      mul_one, addressOfIndex, pow_zero, ofK_one, vw]
    exact (withGhosts_eq (show (V.n (d - 2)).idx < GB from hgb)).symm

end

/-! ## The tree -/

/-- **Every node of the honest tree has its certificate's facts at its ghost words**, the ghost words passed down
by the callers' monomials (or a callee's own body values) from `main`'s, none; every function's certificate checked
(`CertOk`, its heap check naming no ghost) and its families' checks passing (`famB`) against the certificate data
(`hc`, `xcOf`, the exempt runs `xpreOf`, `xpostOf`), `main` naming no own parameter word. -/
theorem nodeFacts_allAt {r : PRef} (hr : r.Ok) {hc : FnId → HCert} {pows : FnId → Exec.PowTree}
    {csigs : FnId → List (FnId × HSig)} {xcOf : FnId → List ℕ}
    {xpreOf xpostOf : FnId → List CRun}
    (hcert : ∀ f fn, coreProgram.find? f = some fn →
      HeapModed.CertOk (pows f) hc (semDOf xpreOf xpostOf) (csigs f) f fn)
    (hok : ∀ f fn, coreProgram.find? f = some fn → famB hc (xcOf f) (xpreOf f, xpostOf f) f fn = true)
    (hmain : (hc fn_idx% «main»).sig.gw = []) :
    r.T.AllAt (kidG coreProgram hc (semDOf xpreOf xpostOf).vg)
      (NodeFacts coreProgram r.img.read hc (semDOf xpreOf xpostOf) csigs) [] := by
  refine allAt_honest hr (kidCtx_ghosts hr hok) (fun J hJ g hg ↦ ?_) (fun _ _ _ ↦ trivial) (fun J hm ↦ ?_)
  · cases ht : J.t with
    | node f σ bufs kids =>
      intro fn hf
      exact instFacts_of hr hJ ht hf (hcert f fn hf) (hok f fn hf) hg
    | phantom => trivial
  · cases ht : J.t with
    | node f σ bufs kids =>
      obtain rfl := hm f σ bufs kids ht
      have hd : ghostDs fn_idx% «main» = [] := by decide
      have hv : CoreMode.FnReg.vgLoops.lookup fn_idx% «main» = none := Option.isNone_iff_eq_none.mp vg_main
      rw [ghostsAt_none (by rw [lkOf_node ht]; exact Option.isNone_iff_eq_none.mp lk_main)]
      simp only [ghostsOf, ht, hv, hmain, List.isEmpty_nil, Bool.cond_true, hd, List.map_nil]
    | phantom =>
      rw [ghostsAt_none (by simp only [lkOf, ht])]
      simp only [ghostsOf, ht]

/-- **A root needing only the public words**: its precondition cells constants `g^0` or `g^1`, no run, pointer
fact or pointer run, no semantic contract. -/
theorem root_of_pub {P : Core.Program} {rd : Reader} {hc : FnId → HCert} {D : HeapModed.SemD} {f : FnId} {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (h1 : ∀ c ∈ (hc f).sig.pre, c.bases = [] ∧ c.off < 2)
    (h2 : (hc f).sig.preR = []) (h3 : (hc f).sig.preP = []) (h4 : (hc f).sig.prePR = []) (h5 : D.sm f = none) :
    ∀ x, (HeapModed.certSpec P rd hc D).Pre [] (.node f σ bufs kids) x → Memory.Written [] x := by
  rintro x ⟨fn, -, hx | ⟨S, hS, -⟩⟩
  · simp only [CoreMode.PreSet, CoreMode.SigSet, CoreMode.PtrSigSet, HeapModed.viewOf, HeapModed.viewS, h2, h3, h4,
      List.filter_nil, List.not_mem_nil, false_and, exists_false, or_false] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨hb, hoff⟩ := h1 c hc
    have ha : c.addrW (slotW (fn.params.map σ ++ [])) = addressOfIndex c.off := by
      unfold CoreMode.CCell.addrW CoreMode.CCell.valW
      rw [hb]
      simp [CoreMode.prodW]
    rw [ha]
    rcases (show c.off = 0 ∨ c.off = 1 by omega) with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
  · rw [h5] at hS
    cases hS

/-- **The honest tree is moded** (`HeapModed.moded_of_certs`): every function's heap certificate checked
(`CertOk`, at the guest's semantic data `semDOf`) and its families' checks passing (`famB`), `main` needing only the
public words and naming no own parameter word. -/
theorem moded_of_ref {r : PRef} (hr : r.Ok) {hc : FnId → HCert} {pows : FnId → Exec.PowTree}
    {csigs : FnId → List (FnId × HSig)} {xcOf : FnId → List ℕ}
    {xpreOf xpostOf : FnId → List CRun}
    (hcert : ∀ f fn, coreProgram.find? f = some fn →
      HeapModed.CertOk (pows f) hc (semDOf xpreOf xpostOf) (csigs f) f fn)
    (hok : ∀ f fn, coreProgram.find? f = some fn → famB hc (xcOf f) (xpreOf f, xpostOf f) f fn = true)
    (hgw : (hc fn_idx% «main»).sig.gw = []) (h1 : ∀ c ∈ (hc fn_idx% «main»).sig.pre, c.bases = [] ∧ c.off < 2)
    (h2 : (hc fn_idx% «main»).sig.preR = []) (h3 : (hc fn_idx% «main»).sig.preP = [])
    (h4 : (hc fn_idx% «main»).sig.prePR = []) :
    r.T.Moded coreProgram := by
  refine HeapModed.moded_of_certs hcert hr.valid (nodeFacts_allAt hr hcert hok hgw) ?_
  have hn := hr.name
  have hv := hr.valid
  cases ht : r.T with
  | node f σ bufs kids =>
    rw [ht] at hn
    obtain rfl : f = fn_idx% «main» := hn
    have h5 : (semDOf xpreOf xpostOf).sm fn_idx% «main» = none := by
      simp only [semDOf]
      exact Option.isNone_iff_eq_none.mp semOf_main
    exact root_of_pub h1 h2 h3 h4 h5
  | phantom => rw [ht] at hv; exact hv.elim

end

end LeanVM.Guest.EndExec

/-- info: 'LeanVM.Guest.EndExec.nodeFacts_allAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.nodeFacts_allAt

/-- info: 'LeanVM.Guest.EndExec.moded_of_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.moded_of_ref
