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

`LkAt`, `LkF`: the linked streams (`SemC.lk`): a run a function needs written at its entry whose base is a word of a
frame above it, and the obligations an honest valuation carries for it.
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
being written rests on a fact of the run, proved by hand (`SemF`). `lk`, if any, is a linked stream `(h, D, L)`: the
run `[M]·[0, L)` is needed at entry too, `M` the word at cell `D` of the frame `h` header hops above its own
(`LkAt`, `LkF`). -/
structure SemC where
  np : ℕ
  nr : ℕ
  pre : Reader → List E → K → Prop
  post : Reader → List E → K → Prop
  lk : Option (ℕ × ℕ × ℕ)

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

/-! ## Linked streams

A function may need a run `[M]·[0, L)` written at its entry whose base `M` no frame cell of its own holds and no
parameter reaches: `M` is a word of a frame above it, the function that hinted the run (the leanPCS verifier's stream,
a local of `pcs_open` that the levels read through a cursor loaded from a record). A heap signature cannot state it: a
ghost word that is a cell of the caller's frame (`ghostDs`) is a parameter of the caller, as for the cursor loops of the
proof stream (`st`), a local is not, and a frame two calls above gives none. So the link is stated on the reference
image (`LkAt`), where no cell has to be written yet, and the run is a clause of the contract beside the semantic one
(`SemC.lk`). In the function's own heap signature the run is over one more ghost slot, after its own parameter words',
and it is listed among the runs its callers' view leaves out (`CFun.xpre`, told from the semantic ones by its base,
`lkB`). A caller's check sees nothing of it: that the callee's run is written at the call is an obligation of the
caller's honest valuation (`LkF.call`), proved with the family (`EndExec.LkFnOk`). -/

/-- **The word a link names** in the reader `rd`: `h` header hops up from frame `fp` (each frame's cell `1` holding
the address of the frame above), then that frame's cell `D` holding `M`. -/
def LkAt (rd : Reader) : ℕ → ℕ → ℕ → E → Prop
  | 0, fp, D, M => rd (addressOfIndex (fp + D)) = some M
  | h + 1, fp, D, M =>
    ∃ a, rd (addressOfIndex (fp + 1)) = some (ofK (addressOfIndex a)) ∧ a < maxCells ∧ LkAt rd h a D M

/-- A link names one word. -/
theorem LkAt.unique {rd : Reader} {D : ℕ} {M M' : E} : ∀ {h fp : ℕ}, LkAt rd h fp D M → LkAt rd h fp D M' → M = M'
  | 0, _, h1, h2 => Option.some.inj (h1.symm.trans h2)
  | h + 1, _, ⟨a, ha, hal, h1⟩, ⟨a', ha', hal', h2⟩ => by
    have he : (ofK (g ^ a) : E) = ofK (g ^ a') := Option.some.inj (ha.symm.trans ha')
    unfold maxCells at hal hal'
    obtain rfl : a = a' := gpow_inj (by omega) (by omega) (ofK_injective he)
    exact LkAt.unique h1 h2

/-- **A link one hop longer, from a frame whose header names the frame it starts at.** -/
theorem LkAt.up {rd : Reader} {h fp kfp D : ℕ} {M : E} (hk : rd (addressOfIndex (kfp + 1)) = some (ofK (g ^ fp)))
    (hfp : fp < maxCells) : LkAt rd (h + 1) kfp D M ↔ LkAt rd h fp D M := by
  constructor
  · rintro ⟨a, ha, hal, h1⟩
    have he : (ofK (g ^ a) : E) = ofK (g ^ fp) := Option.some.inj (ha.symm.trans hk)
    unfold maxCells at hal hfp
    obtain rfl : a = fp := gpow_inj (by omega) (by omega) (ofK_injective he)
    exact h1
  · exact fun h1 ↦ ⟨fp, hk, hfp, h1⟩

/-- **A link of at least one hop depends on the frame's header only.** -/
theorem LkAt.hdr {rd : Reader} {h fp fp' D : ℕ} {M : E}
    (hk : rd (addressOfIndex (fp' + 1)) = rd (addressOfIndex (fp + 1))) :
    LkAt rd (h + 1) fp' D M ↔ LkAt rd (h + 1) fp D M := by
  simp only [LkAt, hk]

/-- **A linked stream's run**, over the slot `s`: `[s]·[0, L)`. -/
def lkRun (s L : ℕ) : CRun := ⟨⟨[(s, 1)], 0⟩, 1, .num 0, .num L⟩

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

/-- **A run that may be a linked stream's** (`SemC.lk`): its base the ghost slot after the own parameter words',
the last one. -/
def lkB (Cf : CFun) (q : CRun) : Bool :=
  Nat.beq Cf.H.sig.ghosts (Cf.H.sig.gw.length + 1) &&
    decide (q.base = ⟨[(Cf.fn.params.length + Cf.H.sig.gw.length, 1)], 0⟩)

/-- **The core data the semantic obligations are about**: the runs exempt at entry but those that may be a linked
stream's (`lkB`), which `LkF` covers. -/
@[reducible] def CFun.semV (Cf : CFun) : CFun := { Cf with xpre := Cf.xpre.filter fun q ↦ !lkB Cf q }

/-- A semantic obligation's exempt run: one of the function's, no linked stream's. -/
theorem CFun.mem_semV {Cf : CFun} {q : CRun} (hq : q ∈ Cf.xpre) (hb : lkB Cf q = false) : q ∈ Cf.semV.xpre :=
  List.mem_filter.mpr ⟨hq, by simp [hb]⟩

/-- **The linked streams' obligations at a valuation `σ`** of `Cf.fn` in frame `fp` of the reference: an exempt run
that may be a linked stream's (`lkB`) is given by the semantic contract, or is the run of the function's link at its
last ghost word, the word the link names from `fp` (`own`); before a call of a function with a link, of one hop more
than a link from `fp`, the run at the word that link names is written, by the events before or by a contract
(`call`); and the run of the function's own link at the word it names is among its heap signature's preconditions
(`self`, for a loop's tail call, whose frame has this frame's header). -/
structure LkF (img : MemoryImage κ) (Cf : CFun) (fp : ℕ) (σ : Val) : Prop where
  own : ∀ q ∈ Cf.xpre, lkB Cf q = true →
    (∀ y, q.Set (slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ)) y → SemW Cf img.read σ [] y) ∨
    ∃ S h D L, Cf.sm Cf.fn.id = some S ∧ S.lk = some (h, D, L) ∧ L < 2 ^ 62 ∧
      q = lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L ∧
      LkAt img.read h fp D (vw σ (GB + Cf.H.sig.gw.length))
  call : ∀ t g, Trie.get Cf.ents t = some g → g ≠ Cf.fn.id → ∀ pre args rets es vs S p,
    walk σ Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs → Cf.sm g = some S → S.lk = some p →
    ∃ h, p.1 = h + 1 ∧ ∀ M, LkAt img.read h fp p.2.1 M → ∀ j < p.2.2,
      WrittenS Cf.sigOf Cf.H img.read σ (Cf.fn.params.map σ) pre ((M * ofK (addressOfIndex j)).limb 0) ∨
        SemW Cf img.read σ pre ((M * ofK (addressOfIndex j)).limb 0)
  self : ∀ S p, Cf.sm Cf.fn.id = some S → S.lk = some p → p.1 ≠ 0 ∧
    ∀ M, LkAt img.read p.1 fp p.2.1 M → ∀ j < p.2.2,
      SigSet Cf.H.sig.pre Cf.H.sig.preR (Cf.fn.params.map σ ++ ownG Cf.H.sig σ)
        ((M * ofK (addressOfIndex j)).limb 0)

/-- **No linked stream in sight**: the obligations of a function whose exempt runs its semantic contract gives, with
no link of its own or of a callee. -/
theorem lkF_none {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ : Val}
    (hx : ∀ q ∈ Cf.xpre, ∀ y, q.Set (slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ)) y → SemW Cf img.read σ [] y)
    (h1 : ∀ S, Cf.sm Cf.fn.id = some S → S.lk = none)
    (h2 : ∀ t g, Trie.get Cf.ents t = some g → ∀ S, Cf.sm g = some S → S.lk = none) : LkF img Cf fp σ where
  own q hq _ := .inl (hx q hq)
  call t g hg _ _ _ _ _ _ S p _ hS hp := by rw [h2 t g hg S hS] at hp; cases hp
  self S p hS hp := by rw [h1 S hS] at hp; cases hp

/-- The semantic obligations, the exempt runs that may be a linked stream's left to `LkF`. -/
theorem SemF.semV {Cf : CFun} {rd : Reader} {σ : Val} (h : SemF Cf rd σ) : SemF Cf.semV rd σ where
  own := h.own
  call := h.call
  tail := h.tail
  ret := h.ret
  xpre q hq := h.xpre q (List.mem_filter.mp hq).1
  xpost := h.xpost

/-- **An honest valuation's path and its events' checks**: what the semantic contracts' proofs (`EndExec.SemFnOk`)
read of an honest valuation. -/
structure HonP (img : MemoryImage κ) (Cf : CFun) (σ : Val) : Prop where
  path : ∃ es vs rd, walk σ Cf.fn.body = .ret es vs ∧ ∀ e ∈ es, e.Holds rd σ
  holds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds img.read σ

/-- An honest valuation's path and its events' checks, of the core data the semantic obligations are about. -/
theorem HonP.semV {img : MemoryImage κ} {Cf : CFun} {σ : Val} (h : HonP img Cf σ) : HonP img Cf.semV σ :=
  ⟨h.path, h.holds⟩

end

end LeanVM.Guest.CoreMode
