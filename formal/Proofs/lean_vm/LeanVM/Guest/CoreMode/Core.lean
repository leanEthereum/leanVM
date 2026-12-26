/-
  LeanVM.Guest.CoreMode.Core

  What the core route knows of a function (`CFun`), and its semantic contracts: the cells a function needs written, or
  guarantees written, by a fact of the run and not by its heap signature.
-/

module

public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Guest.Bridge.Track
public import LeanVM.Guest.CoreMode.StmtWalk
public import LeanVM.Guest.CoreMode.HeapCSpec
public import LeanVM.Guest.CoreMode.HeapC
public import Spec.Data.AdviceHints

/-!
# The core route's functions

`CFun`: what the core route knows of one function: its core function `fn`, its heap certificate `H`, its callees'
heap signatures `cs`, and its semantic contracts.

`SemC`, `SemW`, `SemF`: the semantic contracts: address sets a function needs written
at entry and guarantees at return where no static signature states them, what they give after the events so far, and
the obligations an honest valuation carries for them (`SemF`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (stmtsOf)
open LeanVM.Prover.Exec (Hint St Ctx Fine Moves StepOk HintOk refMem maxCells runOp Mem gpow_inj
  Mem.get_of_written OpModed OnRef Agree)

@[expose] public section

variable {κ : ℕ}

/-! ## Data -/

/-- **A semantic contract**: the addresses a function needs written at its entry (`pre`) and guarantees written at its
return (`post`), as sets depending on the final memory and the words of its frame's slots (its `np` parameters for
`pre`; its parameters, then its `nr` returned words, for `post`). It states what no static signature does: cells whose
being written rests on a fact of the run, proved by hand (`SemF`). -/
structure SemC where
  np : ℕ
  nr : ℕ
  pre : Reader → List E → K → Prop
  post : Reader → List E → K → Prop

/-- **What the core route knows of a function.** -/
structure CFun where
  fn : Fn
  H : HCert
  /-- The callees' heap signatures, by index. -/
  cs : List (FnId × HSig)
  /-- Callees of its body, by any key. -/
  ents : Trie FnId
  /-- The semantic contracts (`SemC`), by function index: its own and its callees'; none for all but a few. -/
  sm : FnId → Option SemC
  /-- Guaranteed runs that its heap signature does not give: over slots, written at return by its semantic contract
  (`SemF.xpost`). -/
  xpost : List CRun
  /-- Runs of its heap signature's preconditions (`preR`) written at entry by its semantic contract (`SemF.xpre`):
  over slots and ghost slots. -/
  xpre : List CRun

/-- **The heap signatures the heap check reads**: its own at its own index, its callees' (`cs`). -/
def CFun.sigOf (Cf : CFun) (f : FnId) : HSig := sigOfL Cf.fn.id Cf.H.sig Cf.cs f

/-- Frame cell `o`'s word in the reference image at frame `fp`. -/
noncomputable abbrev Rd (img : MemoryImage κ) (fp o : ℕ) : Option E := img.read (g ^ fp * addressOfIndex o)

/-- **The words of frame `fp`'s cells `os` in the reference are powers of `g`** of exponents below `2 ^ 62`. -/
def ExpW (img : MemoryImage κ) (os : List ℕ) (fp : ℕ) : Prop :=
  ∀ o ∈ os, ∃ e, e < 2 ^ 62 ∧ Rd img fp o = some (ofK (g ^ e))

/-- **The own parameter words** (`HSig.gw`) at the valuation `σ`: ghost `j` the reference's word at the address of
the cell `c` of each `(c, j)` (`0` past the image). -/
def GwR (img : MemoryImage κ) (G : HSig) (σ : Val) : Prop :=
  ∀ c j, (c, j) ∈ G.gw → vw σ (GB + j) = (img.read (c.addrW (vw σ))).getD 0

theorem GwR.ok {img : MemoryImage κ} {G : HSig} {σ : Val} (h : GwR img G σ) : GwOk G img.read σ :=
  fun c j hc w hw ↦ by rw [h c j hc, hw]; rfl

/-- No `frameAddr` atom in the body (so no frame run's cell is guaranteed at return, `FAW`). -/
noncomputable def noFA (body : List Stmt) : Bool :=
  stmtsAll (fun s ↦ match s with
    | .atom (.frameAddr ..) => false
    | _ => true) body

/-- No guarantee at return: no cell, run, pointer fact or pointer run. -/
def noPost (h : HSig) : Bool :=
  h.post.isEmpty && h.postR.isEmpty && h.postP.isEmpty && h.postPR.isEmpty && h.postQ.isEmpty &&
    h.postN.isEmpty && h.postRN.isEmpty

/-- **Frame run cells guaranteed**: a `frameAddr` atom, a guarantee, and frame run cells in the heap certificate
(`HCert.fas`). -/
noncomputable def faNeed (Cf : CFun) : Bool := !(noFA Cf.fn.body || noPost Cf.H.sig || Cf.H.fas.isEmpty)

/-- `faNeed` with the walk of the body last, for the kernel (`faNeedK_eq`). -/
noncomputable def faNeedK (Cf : CFun) : Bool := !(Cf.H.fas.isEmpty || noPost Cf.H.sig || noFA Cf.fn.body)

theorem faNeedK_eq (Cf : CFun) : faNeedK Cf = faNeed Cf := by
  unfold faNeedK faNeed
  cases noFA Cf.fn.body <;> cases noPost Cf.H.sig <;> cases Cf.H.fas.isEmpty <;> rfl

/-- **Frame runs written at the tail call**: a function whose body takes a frame run's address, with a semantic
contract (at its tail call its entry set may be its frame runs' cells, `FaS`, `SemF.tail`) or a loop helper
guaranteeing a pointer run (its path's `frameAddr`s hold again at the next iteration's memory). -/
noncomputable def faTail (Cf : CFun) : Bool :=
  ((Cf.sm Cf.fn.id).isSome || Cf.fn.loop && !Cf.H.sig.postPR.isEmpty) && !noFA Cf.fn.body

/-- What an event writes, for a semantic obligation: an atom's write, a call's guaranteed cells and runs, and the
cells its guaranteed pointer facts and pointer runs name at the reader. -/
def EvWS (sigOf : FnId → HSig) (rd : Reader) (σ : Val) : Ev → K → Prop
  | .atom a, x => Writes σ a x
  | .call f args rets, x => SigSet (sigOf f).post (sigOf f).postR ((args ++ rets).map σ) x ∨
      PtrSigSet rd (sigOf f).postP (sigOf f).postPR ((args ++ rets).map σ) x
  | _, _ => False

/-- **Written after the events `es`**, for a semantic obligation: `WrittenC` without the own pointer preconditions,
the frame run cells at reads and a call's runs at words: the own preconditions' cells and runs, an atom's write, a
call's guaranteed cells, runs, pointer facts and pointer runs. -/
def WrittenS (sigOf : FnId → HSig) (H : HCert) (rd : Reader) (σ : Val) (ws0 : List E) (es : List Ev) (x : K) :
    Prop :=
  SigSet H.sig.pre H.sig.preR (ws0 ++ ownG H.sig σ) x ∨ ∃ e ∈ es, EvWS sigOf rd σ e x

theorem WrittenS.writtenC {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E} {es : List Ev}
    {x : K} (h : WrittenS sigOf H rd σ ws0 es x) : WrittenC sigOf H rd σ ws0 es x :=
  h.imp .inl fun ⟨e, he, hw⟩ ↦ ⟨e, he, by
    cases e with
    | atom a => exact .inl hw
    | call f args rets => exact hw.imp id .inl
    | inK c => cases hw
    | skip f args => cases hw⟩

/-- **A run a call's callee guarantees is written after the events.** -/
theorem WrittenS.of_callR {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E} {es : List Ev}
    {g : FnId} {args rets : List V} {q : CRun} {y : K} (he : Ev.call g args rets ∈ es) (hq : q ∈ (sigOf g).postR)
    (hy : q.Set (slotW ((args ++ rets).map σ)) y) : WrittenS sigOf H rd σ ws0 es y :=
  .inr ⟨_, he, .inl (.inr ⟨q, hq, hy⟩)⟩

/-- **A cell a call's callee guarantees is written after the events.** -/
theorem WrittenS.of_callC {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E} {es : List Ev}
    {g : FnId} {args rets : List V} {c : CCell} (he : Ev.call g args rets ∈ es) (hc : c ∈ (sigOf g).post) :
    WrittenS sigOf H rd σ ws0 es (c.addrW (slotW ((args ++ rets).map σ))) :=
  .inr ⟨_, he, .inl (.inl ⟨c, hc, rfl⟩)⟩

/-- **A cell behind a pointer run a call's callee guarantees is written after the events**: past the word the reader
has at a cell `a` of the run, at one of its offsets. -/
theorem WrittenS.of_callPR {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E} {es : List Ev}
    {g : FnId} {args rets : List V} {p : CRun × List ℕ} {a y : K} (he : Ev.call g args rets ∈ es)
    (hp : p ∈ (sigOf g).postPR) (ha : p.1.Set (slotW ((args ++ rets).map σ)) a) (hy : PtrSet rd a p.2 y) :
    WrittenS sigOf H rd σ ws0 es y :=
  .inr ⟨_, he, .inr (.inr ⟨p, hp, a, ha, hy⟩)⟩

/-- **The addresses the semantic contracts give written after the events `pre`**: the own contract's entry set at the
parameters' words, and the return set of each call entered among `pre`, at its words. -/
def SemW (Cf : CFun) (rd : Reader) (σ : Val) (pre : List Ev) (y : K) : Prop :=
  (∃ S, Cf.sm Cf.fn.id = some S ∧ S.pre rd (Cf.fn.params.map σ) y) ∨
  ∃ g args rets S, Ev.call g args rets ∈ pre ∧ Cf.sm g = some S ∧ S.post rd ((args ++ rets).map σ) y

/-- **A frame run's cell**: cell `k` of a `frameAddr p run` among the events `es`. -/
def FaS (σ : Val) (es : List Ev) (y : K) : Prop :=
  ∃ p run k, Ev.atom (.frameAddr p run) ∈ es ∧ k < run.length ∧ y = cellAt σ p k

/-- **The semantic contracts' obligations at a valuation `σ`** of `Cf.fn`, at the reader `rd`, each on a returning
path: a contract's slot counts are its function's (`own`) and a call's (`call`); the entry set of another function
the context names is written before its call (`call`) and the own return set at the return (`ret`), by the events
before (`WrittenS`) or by a contract (`SemW`), the return set also as the frame run cells guaranteed at return (`FAW`,
where `faNeed`); the own entry set is written before a call of the function itself, a loop's tail call (`tail`), by
the events, a contract or as cells of the frame's runs (`FaS`); likewise the runs exempt from the static checks
(`xpre` at entry, `xpost` at return). -/
structure SemF (Cf : CFun) (rd : Reader) (σ : Val) : Prop where
  own : ∀ S, Cf.sm Cf.fn.id = some S → S.np = Cf.fn.params.length ∧
    ∀ es vs, walk σ Cf.fn.body = .ret es vs → S.nr = vs.length
  call : ∀ t g, Trie.get Cf.ents t = some g → g ≠ Cf.fn.id → ∀ pre args rets es vs S,
    walk σ Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs →
    Cf.sm g = some S → S.np = args.length ∧ S.nr = rets.length ∧ ∀ y, S.pre rd (args.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y
  tail : ∀ pre args es vs S, walk σ Cf.fn.body = .ret (pre ++ Ev.call Cf.fn.id args [] :: es) vs →
    Cf.sm Cf.fn.id = some S → S.np = args.length ∧ S.nr = 0 ∧ ∀ y, S.pre rd (args.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y ∨ FaS σ pre y
  ret : ∀ es vs S, walk σ Cf.fn.body = .ret es vs → Cf.sm Cf.fn.id = some S → ∀ y,
    S.post rd (Cf.fn.params.map σ ++ vs.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y ∨
        (faNeed Cf = true ∧ FAW σ Cf.H.fas es y)
  xpre : ∀ q ∈ Cf.xpre, ∀ y, q.Set (slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ)) y → SemW Cf rd σ [] y
  xpost : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ q ∈ Cf.xpost, ∀ y,
    q.Set (slotW (Cf.fn.params.map σ ++ vs.map σ)) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y

/-- **No semantic contract in sight**: the obligations of a function with none, whose callees have none, with no run
exempt from the static checks. -/
theorem semF_none {Cf : CFun} {rd : Reader} {σ : Val} (h1 : Cf.sm Cf.fn.id = none)
    (h2 : ∀ t g, Trie.get Cf.ents t = some g → Cf.sm g = none) (h3 : Cf.xpre = []) (h4 : Cf.xpost = []) :
    SemF Cf rd σ where
  own S hS := by rw [h1] at hS; cases hS
  call t g hg _ _ _ _ _ _ S _ hS := by rw [h2 t g hg] at hS; cases hS
  tail _ _ _ _ S _ hS := by rw [h1] at hS; cases hS
  ret _ _ S _ hS := by rw [h1] at hS; cases hS
  xpre q hq := by rw [h3] at hq; cases hq
  xpost _ _ _ q hq := by rw [h4] at hq; cases hq

/-- **An honest valuation's path and its events' checks**: what the semantic contracts' proofs (`EndExec.SemFnOk`)
read of an honest valuation. -/
structure HonP (img : MemoryImage κ) (Cf : CFun) (σ : Val) : Prop where
  path : ∃ es vs rd, walk σ Cf.fn.body = .ret es vs ∧ ∀ e ∈ es, e.Holds rd σ
  holds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds img.read σ

end

end LeanVM.Guest.CoreMode
