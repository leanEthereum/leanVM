/-
  LeanVM.Compiler.Complete.Program

  Whole-program completeness of the back end, for every program: the honest memory at the back
  end's own frame sizes, cells, frame words and callee headers, the budget summed over the call
  tree from the back end's own path maxima, and the statement `ProgramCompleteStmt`.
-/

module

public import LeanVM.Compiler.Complete.Spec
public import LeanVM.Compiler.Moded
public import LeanVM.Core.Memory
public import LeanVM.Guest.Memory.HonestX

/-!
# Whole-program completeness

`FnCompleteStmt`, `FSOk` and `PathOpsStmt` speak of one function at a time. This
file states their composition over a whole run, for any compiled program `W`.

**The run of the core IR** is a call tree `T` of `main` in the form `Memory.HonestAt` takes: valid
on some reader, placed by the bump allocator from `main`'s frame at word `0` and its cursor after
its block, its `HeapBuf`s those of its paths, its `frameAddr`s at the back end's cells, at most
`2^30` words.

**The honest memory** is `Memory.honest` at the back end's own data:
* the frame size of `f` is its frame in the layout, `World.fsB` (`main`'s with the jump tables);
  at the tail key of a function (`Memory.tailKey`, the frame of its phantom) the words a loop's
  untaken call reserves, its header, arguments and own pointer (`emitCall`'s `allocLoopFrames`);
* the cell of value `v` of `f` is where the back end places it, `World.cellB`;
* an instance of `f` that runs holds in its frame the words of a frame family as
  `FSOk` asks one at its frame, callee frames and header (`World.famB`, chosen once
  for every memory), and `main`'s frame the jump tables' words past its own cells
  (`World.cellsB`); a phantom holds what its caller writes: its arguments and a registered loop
  helper's own pointer;
* the header of a callee is the frame family's (`World.hdrB`).

**The budget** (`World.progCost`): each instance that runs costs its function's placed path
maxima `pmaxP` and the separately counted arms its path passes (`armsCost`), summed over the call
tree. Which functions count their arms separately is a free choice `keyed`; a choice whose arms
are not on distinct selectors is ignored (`World.keyedB`). A function whose placed body does not
pair up with its core body (`alL`)
costs its path's instructions `pathOps` instead, so that the statement asks no alignment.

**The statement** (`ProgramCompleteStmt`): for a compiled program whose every function passes the
decidable per-function conditions, on the honest memory of every such run, the emitted bytecode
runs from `main`'s entry at frame `g^0` to the final registers within the budget.
-/

namespace LeanVM.Core.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

variable {P : Core.Program} {fs : FnId → ℕ} {H : Inst → ℕ → E × E} {C : Inst → List (ℕ × E)}
  {hdr : E × E} {T : Tree} {rd : Reader} {args rets : List E}

/-- **Every instance is valid on a memory covering the honest writes** (the honest memory, or an
extension of it), or a phantom. -/
theorem _root_.LeanVM.Guest.Memory.Covers.inst_good (h : Honest P fs H C hdr T rd args rets) {κ : ℕ}
    {L : MemoryImage κ} (hL : LeanVM.Guest.Memory.Covers P fs H C hdr T L) {I : Inst}
    (hI : I ∈ honestInsts P fs H hdr T) : I.Good P L.read :=
  insts_good T _ hdr (hL.valid h) I hI

end
end LeanVM.Core.Memory

namespace LeanVM.Compiler.World

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Compiler.Complete

@[expose] public section

/-! ## The back end's data of a function -/

variable {κ₀ : ℕ} (W : World κ₀)

/-- The traced function named `f` and its placement. -/
def fnOf (f : FnId) : Option (TracedFn × Placed) :=
  match W.p.find? (·.core.id == f), W.placed.find? (·.fn.id == f) with
  | some tf, some pf => some (tf, pf)
  | _, _ => none

/-- The words an untaken call of `tf` reserves (`emitCall`'s `allocLoopFrames` tail): its header,
its arguments and a loop helper's own pointer. -/
def tailB (tf : TracedFn) : ℕ := 2 + tf.core.params.length + 1

/-- **The back end's frame size** of `f`: a function's frame in the layout; at the tail key of a
function (`Memory.tailKey`, its phantom's frame), the words its untaken call reserves. -/
def fsB (f : FnId) : ℕ :=
  match W.p.find? (·.core.id == f) with
  | some _ => W.layout.frame.getD f 0
  | none =>
      match W.p.find? (fun tf => tailKey tf.core.id == f) with
      | some tf => tailB tf
      | none => 0

/-- **The back end's cell** of value `v` of function `f`. -/
def cellB (f : FnId) (v : V) : ℕ := (cellP (W.locs f) v).getD 0

variable {W} in
/-- At a function's name, `World.fsB` is the layout's frame. -/
theorem fsB_of_find {f : FnId} (h : ∃ tf ∈ W.p, tf.core.id = f) :
    W.fsB f = W.layout.frame.getD f 0 := by
  obtain ⟨tf, htf, rfl⟩ := h
  unfold World.fsB
  cases hf : W.p.find? (·.core.id == tf.core.id) with
  | none =>
    have := List.find?_eq_none.mp hf tf htf
    simp at this
  | some _ => rfl

end
end LeanVM.Compiler.World

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **The frame of an instance is consistent**, of function `tf` placed as `pf` at frame `fp`, callee frames
`kfps` and header `hdr`: a frame family `FS`. -/
def FSOk {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (fp : ℕ) (kfps : List ℕ)
    (hdr : E × E) (FS : Val → FrameSpec) : Prop :=
  FrameCongr tf pf FS ∧
    ∀ (σ : Val) (es : List Ev) (vs : List V), walk σ tf.core.body = .ret es vs →
      (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0))) →
      (∀ rd : Reader, (∀ e ∈ es, e.Holds rd σ) →
        FrameClauses (loopTable W.p) tf pf fp σ es vs hdr (FS σ)) ∧
      ∀ {κ : ℕ} (L : MemoryImage κ) (ck : List (Opcode → ℕ)),
        FrameOK L (loopTable W.p) tf pf.fn.frameSize fp (FS σ) σ es kfps hdr →
        (∀ e ∈ es, e.Holds L.read σ) → JTHolds L W.layout W.slots →
        World.KidsRunP (World.withL W L) σ es kfps ck →
        World.CplBody (World.withL W L) tf pf fp σ (kfps.zip ck)

/-- One cell per offset, the first. -/
def dedupB : List (ℕ × E) → List (ℕ × E)
  | [] => []
  | q :: qs => q :: (dedupB qs).filter fun q' => !(q'.1 == q.1)

/-- A frame's cells from candidates: those in `[2, n)`, one per offset, the first. -/
def frameB (n : ℕ) (L : List (ℕ × E)) : List (ℕ × E) :=
  dedupB (L.filter fun q => Nat.ble 2 q.1 && Nat.blt q.1 n)

mutual
/-- A call tree's cost, each instance that runs costing `ω f σ`. -/
def treeCost (ω : FnId → Val → ℕ) : Tree → ℕ
  | .node f σ _ kids => ω f σ + treeCostKids ω kids
  | .phantom .. => 0

/-- The cost of a list of call trees. -/
def treeCostKids (ω : FnId → Val → ℕ) : List Tree → ℕ
  | [] => 0
  | k :: ks => treeCost ω k + treeCostKids ω ks
end

end
end LeanVM.Compiler.Complete

namespace LeanVM.Compiler.World

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Compiler.Complete

@[expose] public section

variable {κ₀ : ℕ} (W : World κ₀)

open Classical in
/-- **The frame family** of function `tf` placed as `pf` at frame `fp`, callee frames `kfps`,
header `hdr`: one `FSOk` admits, chosen once for every memory. -/
noncomputable def famB (tf : TracedFn) (pf : Placed) (fp : ℕ) (kfps : List ℕ) (hdr : E × E) :
    Val → FrameSpec :=
  if h : ∃ FS, FSOk W tf pf fp kfps hdr FS then Classical.choose h
  else fun _ => ⟨fun _ => 0, fun _ => (0, 0)⟩

/-- The frame words of an instance that runs, with its function and placement. -/
noncomputable def wordsB (I : Inst) : Option (TracedFn × Placed × FrameSpec) :=
  match I.t with
  | .node f σ _ _ => (W.fnOf f).map fun p => (p.1, p.2, W.famB p.1 p.2 I.fp I.kidFps I.hdr σ)
  | .phantom .. => none

open Classical in
/-- **The header of callee `k`** of an instance: the frame family's, if it is of `K`. -/
noncomputable def hdrB (I : Inst) (k : ℕ) : E × E :=
  match W.wordsB I with
  | some (_, _, FS) => if IsInK (FS.kh k).1 ∧ IsInK (FS.kh k).2 then FS.kh k else (0, 0)
  | none => (0, 0)

/-- The word `__jump_tables`' `SET` writes for a slot: its value resolved at that function (entry
`0`, frame `tablesBase + slots.size`). -/
def slotWordB (k : KVal) : E :=
  Core.OffsetInstruction.immediateWord (resolveK W.layout 0 (W.layout.tablesBase + W.slots.size) k).1
    (resolveK W.layout 0 (W.layout.tablesBase + W.slots.size) k).2.1
    (resolveK W.layout 0 (W.layout.tablesBase + W.slots.size) k).2.2

/-- The jump tables' cells, in `main`'s frame from `tablesBase`: every slot's `SET` word. -/
def tableB : List (ℕ × E) :=
  W.slots.toList.zipIdx.map fun q => (W.layout.tablesBase + q.2, W.slotWordB q.1)

/-- **The cells of each frame of the honest memory**: an instance that runs, its frame family's
words over its placed frame (`main`: then the jump tables); a phantom, its arguments and a
registered loop helper's own pointer. -/
noncomputable def cellsB (I : Inst) : List (ℕ × E) :=
  match I.t with
  | .node f σ _ _ =>
      match W.fnOf f with
      | some (tf, pf) =>
          frameB (W.fsB f) ((List.range pf.fn.frameSize).map
              (fun n => (n, (W.famB tf pf I.fp I.kidFps I.hdr σ).Ψ n)) ++
            (if f = 1 then W.tableB else []))
      | none => []
  | .phantom f σ =>
      match W.fnOf f with
      | some (tf, _) =>
          frameB (W.fsB (tailKey f)) (tf.core.params.mapIdx (fun k v => (2 + k, σ v)) ++
            (if ((loopTable W.p)[f]?).any (·.registered) then
              [(2 + tf.core.params.length, ofK (addressOfIndex I.fp))] else []))
      | none => []

/-- **The honest memory** of the run `T` with `main`'s header `hdr`, at the back end's frame
sizes, headers and cells. -/
noncomputable abbrev honestB (hdr : E × E) (T : Tree) : MemoryImage (logMem (T.total W.fsB)) :=
  honest W.core W.fsB W.hdrB W.cellsB hdr T

/-! ## The budget -/

/-- Whether function `tf` placed as `pf` counts its arms separately: `keyed` asks it and its
separately counted stages are on distinct selectors. -/
def keyedB (keyed : FnId → Bool) (tf : TracedFn) (pf : Placed) : Bool :=
  keyed tf.core.id && decide (((armsP true tf pf).map (·.1)).Nodup)

/-- **What an instance of `f` with valuation `σ` costs** of opcode `op`, besides its callees: its
placed path maxima and the separately counted arms its path passes; its path's instructions if
its placed body does not pair up with its core body. -/
noncomputable def fnCost (keyed : FnId → Bool) (f : FnId) (σ : Val) (op : Opcode) : ℕ :=
  match W.fnOf f with
  | some (tf, pf) =>
      if alL pf.fn.body tf.core.body then
        pmaxP (keyedB keyed tf pf) pf op +
          armsCost (armsP (keyedB keyed tf pf) tf pf) σ tf.core.body op
      else pathOps σ tf pf op
  | none => 0

/-- **The budget** of opcode `op` for the run `T`. -/
noncomputable def progCost (keyed : FnId → Bool) (T : Tree) (op : Opcode) : ℕ :=
  treeCost (fun f σ => W.fnCost keyed f σ op) T

end
end LeanVM.Compiler.World

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The statement -/

/-- The run of a `frameAddr` is in consecutive cells, its pointer placed, and if kept shifted then
shifted by the run's first cell (a run of some value). -/
def RunIn (p : V) (run : List V) (locs : VMap Loc) : Prop :=
  ∃ b, (∀ k (hk : k < run.length), locs[run[k]]? = some (.cell (b + k))) ∧
    ∃ l, locs[p]? = some l ∧ ∀ n e, l = .shifted n e → e = b ∧ run ≠ []

/-- **What completeness takes of a function** besides `PlacedOk`: a loop helper exactly when named
one, an index below the tail keys', and of its placed function: the temporaries apart and in the
frame, every `frameAddr`'s run in consecutive cells with its pointer (`RunIn`) and a shifted
pointer's cells in the frame, and at every frame a frame family (`FSOk`): the frame's words, chosen
before any memory, on which the placed code runs. -/
structure FnConds {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) : Prop where
  loopNamed : isLoopName tf.name = tf.core.loop
  short : tf.core.id < 2048
  tmps : ∀ pf, World.PlacedAs W tf pf → TmpsApart tf pf
  tmpIn : ∀ pf, World.PlacedAs W tf pf → ∀ t ∈ Stmt.tmpsList tf.core.body, ∀ n,
    cellP pf.locs t = some n → 2 ≤ n ∧ n < pf.fn.frameSize
  runs : ∀ pf, World.PlacedAs W tf pf → ∀ p run, Atom.frameAddr p run ∈ atomsOfL tf.core.body →
    RunIn p run pf.locs ∧ ∀ n e, pf.locs[p]? = some (.shifted n e) →
      2 ≤ n ∧ n < pf.fn.frameSize ∧ e < pf.fn.frameSize
  frame : ∀ pf, World.PlacedAs W tf pf → ∀ fp, (tf.core.id = 1 → fp = 0) →
    ∀ (kfps : List ℕ) (hdr : E × E), ∃ FS, FSOk W tf pf fp kfps hdr FS

/-- **Whole-program completeness**: for a compiled program whose every function passes the
per-function conditions, on the honest memory of every run `T` of `main` at the back end's frame
sizes and cells, the emitted bytecode runs from `main`'s entry at frame `g^0` to the final
registers, executing at most the budget of each opcode. -/
def ProgramCompleteStmt : Prop :=
  ∀ {κ₀ : ℕ} (W : World κ₀), W.Compiled → (∀ tf ∈ W.p, FnConds W tf) →
    ∀ (keyed : FnId → Bool) (hdr : E × E) (rd : Reader) (T : Tree), T.name = 1 →
      HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [] →
      ∃ c : Opcode → ℕ,
        RunC W.prog (W.honestB hdr T) ⟨addressOfIndex (W.ent 1), 1⟩
          (Registers.final W.prog) c ∧
        ∀ op, c op ≤ W.progCost keyed T op

end
end LeanVM.Compiler.Complete
