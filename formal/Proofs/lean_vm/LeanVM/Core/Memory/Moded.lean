/-
  LeanVM.Core.Memory.Moded

  A moded evaluation: in execution order, every load of a value not yet known reads a written
  address, every heap cell a hint reads is written, every back-solved product has a nonzero
  factor. The core half of the executor's completeness (`GuestExecutionComplete`, hypothesis (a)).
-/

module

public import LeanVM.Core.Memory.Fresh

/-!
# Moded evaluations

The executor writes a cell once, in program order, and fails on reading an unwritten one; a
`DEREF` of two unwritten cells links them. So the compiled code runs only if every value it reads
was written before. For frame cells the back end checks this itself, per function
(`Compiler.modedB`); for the heap it cannot, so it is this hypothesis on the evaluation.

**Order.** `Tree.steps` lists a tree's events in execution order: each instance's path events
(`walk`), a callee's events (depth first) just before the event of its call, which comes after
them since its returned values are known only then. Each step carries its instance (`id`, the
path of call indices from the root), its valuation and parameters, and the events of its instance
before it.

**Known values.** A value is *named before* a step when it is a parameter of the instance or a
value an earlier event of the instance names (`Ev.names`: an atom's values but the range checks'
and touches' temporaries and a `frameAddr`'s run, a condition, a call's arguments and returns).
This is purely syntactic: the compiled code writes the cells of the values an event names when
it runs (the back end's check makes sure of it).

**Written addresses** before a step (`Written`): the header of `main` (cells `0`, `1`), the cell
of every earlier store (a `load` of a value named before it), every cell of an earlier heap hint
destination, and the cell `k` of an earlier `frameAddr p run` once `run[k]` is named in its
instance.

**Moded** (`Tree.Moded`): at every step, a `load d p off` of a `d` not named before reads a
written address; a `log2Ceil` hint over heap bits reads written ones; a `mul d a b` with `a` (or
`b`) not named before has the other factor nonzero, so that the executor can solve the product
for it.
-/

namespace LeanVM.Core.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## Names -/

/-- The values an atom names: `atomUses` but a `frameAddr`'s run, which the address does not
write, and a dynamic `HeapBuf`'s size, which its defining event names (the back end may fold a
constant size into the reservation, which then fires before the size's cell is written). -/
def atomNames : Atom → List V
  | .frameAddr p _ => [p]
  | .hint (.allocDyn d _) => [d]
  | a => atomUses a

/-- The values an event names. -/
def Ev.names : Ev → List V
  | .atom a => atomNames a
  | e => e.uses

/-- The address a `DEREF` through the word of `p` at offset `off` names (`LoadHolds`). -/
def cellAt (σ : Val) (p : V) (off : ℕ) : K := (σ p).limb 0 * addressOfIndex off

/-- The run of memory words a hint writes, if it writes the heap: pointer, offset, length. -/
def Hint.heapDest : Core.Hint → Option (V × ℕ × ℕ)
  | .witness _ (.heap p off len) => some (p, off, len)
  | .bits _ _ nbits (.heap p off _) => some (p, off, nbits)
  | .bitsExp _ nbits (.heap p off _) => some (p, off, nbits)
  | .digitsExp _ _ ndigits _ _ _ (.heap p off _) => some (p, off, ndigits)
  | .windowsExp _ _ _ count (.heap p off _) => some (p, off, count)
  | _ => none

/-- A heap hint destination's pointer is a value the hint names. -/
theorem heapDest_uses {h : Hint} {p : V} {off len : ℕ} (hd : Hint.heapDest h = some (p, off, len)) :
    p ∈ hintUses h := by
  unfold Hint.heapDest at hd
  split at hd <;> simp_all [hintUses, destUses]

/-! ## Steps in execution order -/

/-- One event of an evaluation in execution order, in its instance. -/
structure Step where
  /-- The instance: the call indices from the root. -/
  id : List ℕ
  σ : Val
  params : List V
  /-- The events of the instance before this one. -/
  pre : List Ev
  ev : Ev

/-- The path events of a block under `σ`. -/
noncomputable def pathEvs (σ : Val) (body : List Stmt) : List Ev :=
  match walk σ body with
  | .fall es => es
  | .ret es _ => es
  | .stuck => []

/-- The steps of an instance's events `es` (after `pre`), the steps of its callees in call order
`kss` woven in before their calls. -/
def weave (id : List ℕ) (σ : Val) (params : List V) :
    List Ev → List Ev → List (List Step) → List Step
  | [], _, _ => []
  | e :: es, pre, kss =>
      match e.call? with
      | some _ => kss.headD [] ++ ⟨id, σ, params, pre, e⟩ :: weave id σ params es (pre ++ [e]) kss.tail
      | none => ⟨id, σ, params, pre, e⟩ :: weave id σ params es (pre ++ [e]) kss

mutual
/-- **The steps of a tree in execution order**, its instance at `id`. A phantom runs nothing. -/
noncomputable def Tree.steps (P : Core.Program) (id : List ℕ) : Tree → List Step
  | .node f σ _ kids =>
      match P.find? f with
      | some fn => weave id σ fn.params (pathEvs σ fn.body) [] (Tree.stepsKids P id 0 kids)
      | none => []
  | .phantom .. => []

/-- The steps of the callees, from call index `c`. -/
noncomputable def Tree.stepsKids (P : Core.Program) (id : List ℕ) : ℕ → List Tree → List (List Step)
  | _, [] => []
  | c, k :: ks => k.steps P (id ++ [c]) :: Tree.stepsKids P id (c + 1) ks
end

/-! ## Known values and written addresses -/

/-- **Named before** the step: a parameter, or a value an earlier event of the instance names. -/
def Step.Named (s : Step) (v : V) : Prop := v ∈ s.params ∨ ∃ e ∈ s.pre, v ∈ e.names

/-- Named in instance `id` (parameters `params`) by the steps `ss`. -/
def NamedIn (ss : List Step) (id : List ℕ) (params : List V) (v : V) : Prop :=
  v ∈ params ∨ ∃ s ∈ ss, s.id = id ∧ v ∈ s.ev.names

/-- The heap addresses a step writes: a store's (a `load` of a value named before), a heap hint
destination's. -/
def Step.Writes (s : Step) (x : K) : Prop :=
  match s.ev with
  | .atom (.load d p off) => s.Named d ∧ x = cellAt s.σ p off
  | .atom (.hint h) => ∃ p off len, Hint.heapDest h = some (p, off, len) ∧ ∃ k < len,
      x = cellAt s.σ p (off + k)
  | _ => False

/-- **Written after the steps `ss`**: `main`'s header, a write of a step, or the cell of a frame
run's value named by then. -/
def Written (ss : List Step) (x : K) : Prop :=
  x = addressOfIndex 0 ∨ x = addressOfIndex 1 ∨ (∃ s ∈ ss, s.Writes x) ∨
    ∃ s ∈ ss, ∃ p run k, s.ev = .atom (.frameAddr p run) ∧ ∃ hk : k < run.length,
      NamedIn ss s.id s.params run[k] ∧ x = cellAt s.σ p k

/-- **What a step needs of the steps before it.** -/
structure Step.Moded (ss : List Step) (s : Step) : Prop where
  /-- A load of a value not named before reads a written address. -/
  load : ∀ d p off, s.ev = .atom (.load d p off) → ¬ s.Named d → Written ss (cellAt s.σ p off)
  /-- The heap bits a `log2Ceil` hint reads are written. -/
  bits : ∀ p off len nbits floor dst,
    s.ev = .atom (.hint (.log2Ceil (.heap p off len) nbits floor dst)) →
      ∀ k < nbits, Written ss (cellAt s.σ p (off + k))
  /-- A product solved for a factor not named before has the other factor nonzero. -/
  mulL : ∀ d a b, s.ev = .atom (.mul d a b) → ¬ s.Named a → s.σ b ≠ 0
  mulR : ∀ d a b, s.ev = .atom (.mul d a b) → ¬ s.Named b → s.σ a ≠ 0

/-- **A moded evaluation** (hypothesis (a)): every step is moded after the steps before it. -/
def Tree.Moded (P : Core.Program) (T : Tree) : Prop :=
  ∀ (i : ℕ) (s : Step), (T.steps P [])[i]? = some s → s.Moded ((T.steps P []).take i)

end
end LeanVM.Core.Memory
