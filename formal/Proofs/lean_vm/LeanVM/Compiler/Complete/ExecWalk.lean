/-
  LeanVM.Compiler.Complete.ExecWalk

  One instance's tracked walk along its placed body: the instance (`IW`) and what it assumes
  (`IW.Ok`), what the walk keeps of the executor's track between statements (`IW.WInv`), and how a
  piece of the placed body leaves (`IW.TOut`). The interface between the statements' proofs
  (`ExecStmt.lean`) and the block induction.
-/

module

public import LeanVM.Compiler.Complete.ExecTrack

/-!
# One instance's tracked walk

An instance `I` of function `tf` (placed as `pf`, its code with its hints `l`) at frame `I.fp` runs on a
memory `L` covering the honest writes of the run `T` (the honest memory extended by its hints'
words), with the executor's table `C`. The walk goes along the placed
body (`cplL`, the instructions' meaning on `L`), the modedness check (`chkL`) and the core path
`es` together. Between statements it keeps (`WInv`), of the executor's track `a`:

* the check's state holds (`MInv`);
* every value named on the path so far (the parameters, the events done, the `HeapBuf`s whose hint
  fired) held in a cell has that cell written: what turns `Step.Named` into written cells;
* every address written by the run's steps so far (`Written`, the steps before the instance and
  the instance's done steps, a `HeapBuf` atom whose hint has not fired left out) is written;
* the bump pointer is `nxt` (the caller's position: `HeapBuf`s fired, callees run), the cursors
  count the pops so far (the instance's events entered);
* the `HeapBuf` atoms passed and the `HeapBuf` hints fired differ by the queues (`MSt.cq`,
  `MSt.bq`), no core hint is queued, the jump tables the function reads are written;
* the events entered `en` are a prefix of the path, ending at the atom the check is at.

A piece of the placed body from `pc` with the track `a` is a tracked segment (`TSeg`) that leaves
(`TOut`) past its last instruction (`e`), by a taken jump, by the frame's return or by `main`'s
closing jump, the track only grown.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec
open LeanVM.Guest.Memory (splice)

@[expose] public section

/-- **One instance's walk**: the run and the memory it runs on, the executor's table and streams,
the instance and its function, placed and with its hints, its path, and its place in the run's steps and
pops. -/
structure IW where
  κ₀ : ℕ
  W : World κ₀
  hdr : E × E
  T : Tree
  /-- The memory: one covering the honest writes. -/
  L : MemoryImage (logMem (T.total W.fsB))
  C : LeanVM.Prover.Exec.Ctx
  streams : List (String × List (List E))
  I : Memory.Inst
  σ : Val
  bufs : List ℕ
  kids : List Tree
  tf : TracedFn
  pf : Placed
  l : Lowered
  es : List Ev
  vs : List V
  id : List ℕ
  pre : List Step
  pops : List Pop
  /-- The jump table slots written: those the function finds, and in `main` those its branches write. -/
  tab : ℕ → Prop

namespace IW

variable (X : IW)

/-- The reference's words. -/
noncomputable abbrev M : ℕ → E := refMem X.L

/-- The memory's words. -/
abbrev U : ℕ := 2 ^ logMem (X.T.total X.W.fsB)

/-- The frame. -/
abbrev fp : ℕ := X.I.fp

/-- The function's name. -/
abbrev f : FnId := X.tf.core.id

/-- The function's entry. -/
abbrev pc0 : ℕ := X.W.ent X.f

/-- The function's frame size in the layout. -/
abbrev frame : ℕ := X.W.layout.frame.getD X.f 0

/-- The program. -/
abbrev prog : LeanIsaProgram := X.W.prog

/-- The memory's reader. -/
noncomputable abbrev rd : Reader := X.L.read

/-- The function's code on the honest memory. -/
noncomputable abbrev Γ : Site (logMem (X.T.total X.W.fsB)) := World.cplSite (World.withL X.W X.L) X.f

/-- The modedness check's context (`modedB`'s). -/
def cx : MCx :=
  ⟨X.pf.locs, (blockCells X.pf.locs ({}, {}) X.tf.core.body).1,
    (blockCells X.pf.locs ({}, {}) X.tf.core.body).2, X.l.hintsAt,
    constPow X.tf.core.body⟩

/-- The executor's hint of a hint of the function. -/
def xh (lh : LHint) : XHint := execHint (resolveHint X.W.layout X.frame lh)

/-- The callees' steps. -/
noncomputable def kss : List (List Step) := Tree.stepsKids X.W.core X.id 0 X.kids

/-- The callees' pops. -/
noncomputable def kps : List (List Pop) := Tree.popsKids X.W.core X.rd X.kids

/-- The instance's steps of its events `ed`, its callees' woven in. -/
noncomputable def stepsOf (ed : List Ev) : List Step := weave X.id X.σ X.tf.core.params ed [] X.kss

/-- The pops of its events `ed`, its callees' spliced in. -/
noncomputable def popsOf (ed : List Ev) : List Pop := splice X.rd X.σ ed X.kps

/-- The values the path reads (`readsP`), whose words the frame holds. -/
noncomputable def reads : List V := readsP X.tf.core.params X.tf.core.body X.σ X.es X.vs

/-- **The `cellAddress` hints of `H` find their words**: each pointer cell holds the address of
its cell (the frame pointer's `DEREF` they sit on, `FpSem`, gives it). -/
def CAOk (H : List LHint) : Prop :=
  ∀ q c, LHint.resolved (.cellAddress q c) ∈ H →
    X.fp + c < maxCells ∧ X.fp + q < X.U ∧ X.M (X.fp + q) = ofK (g ^ (X.fp + c))

/-! ## What the walk assumes -/

/-- **What the walk of one instance assumes**: the executor's table at the function's code
(its instructions, the hints resolved), the code loaded, the instance in the run, its
values' words in its frame, the run moded, exact, its pops the streams, its heap runs within
the memory, D/E and C's reservations of the instance's `HeapBuf`s. -/
structure Ok : Prop where
  /-- The executor's instruction at each instruction of the function is the labelled one. -/
  ops : ∀ pos (h : pos < X.l.code.size), ∃ op, X.C.ops[X.pc0 + pos]? = some op ∧
    LeanVM.Compiler.OpOf X.l.code[pos].op op ∧ OpSmall op
  /-- The table holds every instruction of the program. -/
  opsSize : X.C.ops.size = 2 ^ X.prog.logSize
  /-- The table's instructions are the program's, decoded. -/
  spec : ∀ (i : ℕ) (hi : i < 2 ^ X.prog.logSize) (hi' : i < X.C.ops.size),
    LeanVM.Prover.Exec.OpOf (X.prog.instructions ⟨i, hi⟩) X.C.ops[i]
  /-- The slots the function finds are written. -/
  tabSees : ∀ s, X.W.slots.sees (X.W.slots.keys.fn X.f) s = true → X.tab s
  /-- The jump tables within the memory. -/
  tablesU : ∀ s < X.W.slots.size, X.W.layout.tablesBase + s < X.U
  /-- The executor's hints at each instruction of the function are the ones its code has. -/
  hints : ∀ pos (h : pos < X.l.code.size), X.C.hints[X.pc0 + pos]? = some (X.l.code[pos].hints.map X.xh)
  /-- The program holds the code from the entry. -/
  loaded : Loaded X.prog X.Γ (X.l.code.toList.map (·.op))
  /-- The code's instructions are the placed body's. -/
  codeOps : X.l.code.toList.map (·.op) = blockOps X.pf.fn.body 0
  /-- The instance is a node of the function. -/
  node : X.I.t = .node X.f X.σ X.bufs X.kids
  /-- The function. -/
  find : X.W.core.find? X.f = some X.tf.core
  /-- Its path. -/
  walk : walk X.σ X.tf.core.body = .ret X.es X.vs
  /-- Its events hold on the honest memory. -/
  holds : ∀ e ∈ X.es, e.Holds X.rd X.σ
  /-- The frame within the memory. -/
  frameU : X.fp + X.frame ≤ X.U
  /-- The memory of at most `2^28` words. -/
  log28 : logMem (X.T.total X.W.fsB) ≤ 28
  /-- The words of the values the path reads, held in a cell. -/
  cell : ∀ v ∈ X.reads, ∀ n, cellP X.pf.locs v = some n → n < X.frame ∧ X.M (X.fp + n) = X.σ v
  /-- The words of the heap pointers the path reads through (`ptrOf`), kept shifted. -/
  shifted : ∀ (a : Atom) (v : V), Ev.atom a ∈ X.es → ptrOf a = some v → ∀ n e,
    X.pf.locs[v]? = some (.shifted n e) →
    n < X.frame ∧ X.σ v = X.M (X.fp + n) * ofK (addressOfIndex e) ∧
      ∃ b', X.M (X.fp + n) = ofK (g ^ b') ∧ b' + e < maxCells
  /-- A `frameAddr`'s run is in frame cells, its address that of the first. -/
  faddr : ∀ p run, Ev.atom (.frameAddr p run) ∈ X.es → ∀ k (hk : k < run.length), ∃ c,
    vcell X.pf.locs run[k] = some c ∧ Memory.cellAt X.σ p k = addressOfIndex (X.fp + c)
  /-- The next frame (a loop helper's next iteration) within the cells. -/
  nextFrame : X.fp + X.frame < maxCells
  /-- The instance's steps. -/
  steps : X.I.t.steps X.W.core X.id = X.stepsOf X.es
  /-- The instance's pops. -/
  ipops : X.I.t.pops X.W.core X.rd = X.popsOf X.es
  /-- The instance's place in the run's steps. -/
  place : ∃ post, X.T.steps X.W.core [] = X.pre ++ X.stepsOf X.es ++ post
  /-- The instance's place in the run's pops. -/
  pplace : ∃ post, X.T.pops X.W.core X.rd = X.pops ++ X.popsOf X.es ++ post
  /-- No step before the instance is its own or its subtree's. -/
  preId : ∀ s ∈ X.pre, ¬ X.id <+: s.id
  /-- The callees' steps are not the instance's own. -/
  kidIds : ∀ l ∈ X.kss, ∀ s ∈ l, s.id ≠ X.id
  /-- (a) -/
  moded : X.T.Moded X.W.core
  /-- (f) -/
  placed : X.T.PlacedZero X.W.core
  /-- (b), at the instance's events. -/
  exactI : ∀ e ∈ X.es, e.Exact X.rd X.σ
  /-- (c) -/
  streamsOf : StreamsOf (X.T.pops X.W.core X.rd) X.streams
  /-- The executor's streams. -/
  cstreams : X.C.streams = Std.HashMap.ofList (X.streams.map fun q => (q.1, q.2.toArray))
  /-- (d) -/
  heapRuns : HeapRunsIn X.W.core X.T X.U
  /-- D/E. -/
  words : HintWordsStmt
  /-- C, the instance's `HeapBuf`s. -/
  bufRes : ∀ (k : ℕ) (ch : Core.Hint) (rh : RHint) (n sz : ℕ), (bufHints X.es)[k]? = some ch →
    bufForB X.pf.locs (constPow X.tf.core.body) ch rh = true →
    (∀ v ∈ hintUses ch, ∀ c, cellP X.pf.locs v = some c → X.M (X.fp + c) = X.σ v) →
    (∀ d s, ch = .allocDyn d s → X.σ s = ofK (g ^ sz)) →
    (bases X.I.cur X.bufs)[k]? = some n → X.bufs[k]? = some sz →
    ResVal X.M X.U X.fp n sz (execHint rh)
  /-- A dynamic `HeapBuf`'s size word is `g` to its size. -/
  dyn : ∀ (k : ℕ) (ch : Core.Hint) (sz : ℕ), (bufHints X.es)[k]? = some ch → X.bufs[k]? = some sz →
    ∀ d s, ch = .allocDyn d s → X.σ s = ofK (g ^ sz)
  /-- One `HeapBuf` size per `HeapBuf` atom of the path. -/
  nbufs : (bufHints X.es).length = X.bufs.length

/-- The memory within the executor's cells. -/
theorem Ok.U28 {X : IW} (hX : X.Ok) : X.U ≤ maxCells :=
  (Nat.pow_le_pow_right (by norm_num) hX.log28).trans
    (by norm_num [maxCells_eq])

/-! ## What the walk keeps -/

/-- The core atoms a block starts with. -/
def leadAtoms : List Stmt → List Atom
  | .atom a :: cs => a :: leadAtoms cs
  | _ => []

theorem leadAtoms_append (as : List Atom) (cs : List Stmt) :
    leadAtoms (as.map Stmt.atom ++ cs) = as ++ leadAtoms cs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [leadAtoms, ih]

/-- The events done of the events entered `en`, the check at `st`: all but the atom it is at,
unless that is a hint (which fired). -/
def doneEv (en : List Ev) (st : MSt) : List Ev :=
  match st.cur with
  | some (.hint _) => en
  | some _ => en.dropLast
  | none => en

/-- An event that is a `HeapBuf` atom. -/
def isBufEv : Ev → Bool
  | .atom (.hint h) => isHeapBufB h
  | _ => false

/-- **Named so far**: a parameter, a value an event done names (a `HeapBuf` atom apart), or the
pointer of one of the first `nb` `HeapBuf`s of the path (whose hints fired; a `HeapBuf` names only
its pointer). -/
def Named (en : List Ev) (st : MSt) (nb : ℕ) (v : V) : Prop :=
  v ∈ X.tf.core.params ∨ (∃ e ∈ doneEv en st, isBufEv e = false ∧ v ∈ e.names) ∨
    ∃ k < nb, ∃ h, (bufHints X.es)[k]? = some h ∧ v = bufDst h

/-- The steps whose writes are on the track: but this instance's `HeapBuf` atoms whose hint has not
fired (the `nb` first fired). -/
def keep (nb : ℕ) (s : Step) : Bool :=
  !(s.id == X.id) || match s.ev with
    | .atom (.hint h) => !isHeapBufB h || decide ((bufHints s.pre).length < nb)
    | _ => true

/-- The instance's steps done, those `keep` keeps. -/
noncomputable def dsteps (en : List Ev) (st : MSt) (nb : ℕ) : List Step :=
  (X.stepsOf (doneEv en st)).filter (X.keep nb)

/-- **What the walk keeps of the track** between statements: events entered `en`, `nb` `HeapBuf`
hints fired, the bump pointer `nxt`, the check's state `st`. -/
structure WInv (en : List Ev) (nb nxt : ℕ) (st : MSt) (a : Track) : Prop where
  minv : MInv X.M X.fp st a
  names : ∀ v c, X.Named en st nb v → vcell X.pf.locs v = some c → a.W (X.fp + c)
  written : ∀ x b, Written (X.pre ++ X.dsteps en st nb) x → x = addressOfIndex b → b < X.U → a.W b
  next : a.next = nxt
  cur : ∀ s, a.cur s = ((X.pops ++ X.popsOf en).filter (·.1 == s)).length
  bufs : (bufHints en).length + st.bq.length = nb + st.cq.length
  hq : st.hq = []
  tables : ∀ s < X.W.slots.size, X.tab s → a.W (X.W.layout.tablesBase + s)
  pfx : en <+: X.es
  last : ∀ c, st.cur = some c → en.getLast? = some (.atom c)

/-- **How a piece of the placed body from `pc` with the track `a` leaves**: a tracked segment to
instruction `e` of the function at its frame (`next`), to the words of a taken jump (`kj`), to the
frame's return registers (`kret`) or to the final registers (`khalt`), the track only grown. -/
def TOut (pc : ℕ) (a : Track) (e : ℕ) (next : Track → Prop) (kj : E → E → Track → Prop)
    (kret khalt : Track → Prop) : Prop :=
  ∃ n pc' fp' a', TSeg X.prog X.L X.C n pc X.fp a pc' fp' a' ∧ LeanVM.Compiler.Grows a a' ∧
    ((pc' = X.pc0 + e ∧ fp' = X.fp ∧ next a') ∨
      (∃ d fv, g ^ pc' = d.limb 0 ∧ g ^ fp' = fv.limb 0 ∧ kj d fv a') ∨
      (retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ pc', g ^ fp'⟩ ∧ kret a') ∨
      ((⟨g ^ pc', g ^ fp'⟩ : Registers K) = Registers.final X.prog ∧ khalt a'))

/-- The `HeapBuf` hints among hints. -/
def bufsOf (hs : List LHint) : List RHint := hs.filterMap bufHint?

/-- **The `HeapBuf` hints at an instruction pair with the path's**: the `k`-th of those at `pos`
is placed as the `nb + k`-th `HeapBuf` atom of the path (`bufForB`, a folded size one the body
makes `g^k`, `constPow`). -/
def PairsAt (pos nb : ℕ) : Prop :=
  ∀ k rh, (bufsOf (hintsAt X.cx pos))[k]? = some rh →
    ∃ ch, (bufHints X.es)[nb + k]? = some ch ∧
      bufForB X.pf.locs (constPow X.tf.core.body) ch rh = true

/-- **A jump table read through cell `x` from slot `first` lands in the tables**: the cell holds
`g` to a selector `j`, slot `first + j` one of the tables' and written. -/
def SelIn (x first : ℕ) : Prop :=
  ∃ j, X.M (X.fp + x) = ofK (g ^ j) ∧ first + j < X.W.slots.size ∧ X.tab (first + j)

/-- The `n` slots from `first` on are of the tables and written. -/
def TabIn (first n : ℕ) : Prop := first + n ≤ X.W.slots.size ∧ ∀ i < n, X.tab (first + i)

/-- **The function may call `g`**, on the condition cell `oc`: entered, the slots `g` finds are written. -/
def CallTab (oc : Option Cell) (g : FnId) : Prop :=
  (∀ c, oc = some c → X.M (X.fp + c) ≠ 0) → ∀ s, X.W.slots.sees (X.W.slots.keys.fn g) s = true → X.tab s

end IW

/-! ## The statements' interface -/

/-- **One instruction of the placed body** (`PStmt.op`), its hints firing first (`stepOp`), or an
arm's exit (`exit`): from the track `a` holding `WInv` and the instructions' meaning on the honest
memory (`OpSem`, a taken jump's target in the table, an exit's jump table read's selector in
range, the frame pointer's `DEREF`'s pointer cell, `FpSem`), a tracked segment to the next
instruction (or the jump's words), the check's atoms passed `as`
entered, its `HeapBuf` hints fired (paired with the path's, the bump pointer at the instance's
next `HeapBuf`, no callee reserved yet). -/
def OpTrackedStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (h : List LHint) (o : LOp) (pos : ℕ) (exit : Bool) (cs cs' : List Stmt)
    (st st' : MSt), chkS X.cx (.op h o) pos exit cs st = some (st', cs') →
    (exit = true → st'.hq = []) →
    (blockOps X.pf.fn.body 0)[pos]? = some o →
    ∀ (P : Prop) (KJ : E → E → Prop), OpSem X.Γ (addressOfIndex X.fp) o pos P KJ →
    FpSem X.Γ (addressOfIndex X.fp) o →
    (∀ d fv, KJ d fv → ∃ pc' fp', g ^ pc' = d.limb 0 ∧ g ^ fp' = fv.limb 0 ∧
      pc' < X.C.ops.size ∧ fp' < maxCells) →
    (exit = true → ∀ x first dst, o = .slot x first dst → X.SelIn x first) →
    ∀ (en : List Ev) (nb nxt : ℕ) (a : Track), X.WInv en nb nxt st a →
      en ++ (IW.leadAtoms cs).map .atom <+: X.es → X.PairsAt pos nb →
      (IW.bufsOf (hintsAt X.cx pos) ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum) →
      ∃ as : List Atom, cs = as.map .atom ++ cs' ∧
        X.TOut (X.pc0 + pos) a (pos + 1)
          (fun a' => P ∧ X.WInv (en ++ as.map .atom) (nb + (IW.bufsOf (hintsAt X.cx pos)).length)
            (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx pos)).length).sum) st' a')
          (fun d fv a' => KJ d fv ∧ X.WInv (en ++ as.map .atom)
            (nb + (IW.bufsOf (hintsAt X.cx pos)).length)
            (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx pos)).length).sum) st' a')
          (fun _ => False) (fun _ => False)

/-- **A control statement's head**: the atoms up to it passed (`drain`), the hints at its first
instruction fire (`fireH`, none a callee frame's reservation): the executor's hints there find
what they need from the track `a` holding `WInv`, and leave a track holding `WInv` of the state
after them. -/
def HeadTrackedStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (pos : ℕ), pos < X.l.code.size → ∀ (cs cs1 : List Stmt) (st st1 st2 : MSt),
    drain X.cx st cs = some (st1, cs1) → fireH X.cx st1 (hintsAt X.cx pos) = some st2 →
    (hintsAt X.cx pos).all opHint = true →
    ∀ (en : List Ev) (nb nxt : ℕ) (a : Track), X.WInv en nb nxt st a →
      en ++ (IW.leadAtoms cs).map .atom <+: X.es → X.PairsAt pos nb →
      (IW.bufsOf (hintsAt X.cx pos) ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum) →
      ∃ (as : List Atom) (a2 : Track), cs = as.map .atom ++ cs1 ∧
        LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a2 ∧
        LeanVM.Compiler.Grows a a2 ∧
        X.WInv (en ++ as.map .atom) (nb + (IW.bufsOf (hintsAt X.cx pos)).length)
          (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx pos)).length).sum) st2 a2

/-- **A straight-line instruction**, given what its executor's instruction does to the track
after its hints: one tracked step to the next instruction. -/
def InstrTrackedStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (pos : ℕ) (o : LOp), (blockOps X.pf.fn.body 0)[pos]? = some o →
    o.isJump = false → Holds X.L (X.pc0 + pos) (addressOfIndex X.fp) (X.Γ.R o) →
    ∀ (a a1 a2 : Track),
      LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a1 →
      (∀ op, LeanVM.Compiler.OpOf o op → LeanVM.Prover.Exec.OpAt X.M X.fp a1 op a2) →
      TSeg X.prog X.L X.C 1 (X.pc0 + pos) X.fp a (X.pc0 + pos + 1) X.fp a2

/-- **A `JUMP`**, its cells written on the track after its hints: one tracked step, to the next
instruction at a zero condition, else to its target words. -/
def JumpTrackedStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (pos oc od of : ℕ), (blockOps X.pf.fn.body 0)[pos]? = some (.jump oc od of) →
    ∀ (fall : Prop) (taken : E → E → Prop), JumpAt X.Γ (addressOfIndex X.fp) oc od of fall taken →
    (∀ d fv, taken d fv → ∃ pc' fp', g ^ pc' = d.limb 0 ∧ g ^ fp' = fv.limb 0 ∧
      pc' < X.C.ops.size ∧ fp' < maxCells) →
    ∀ (a a1 : Track),
      LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a1 →
      a1.W (X.fp + oc) → a1.W (X.fp + od) → a1.W (X.fp + of) →
      (fall ∧ TSeg X.prog X.L X.C 1 (X.pc0 + pos) X.fp a (X.pc0 + pos + 1) X.fp a1) ∨
      ∃ d fv pc' fp', taken d fv ∧ g ^ pc' = d.limb 0 ∧ g ^ fp' = fv.limb 0 ∧
        TSeg X.prog X.L X.C 1 (X.pc0 + pos) X.fp a pc' fp' a1

end
end LeanVM.Compiler.Complete
