/-
  LeanVM.Compiler.Complete.ExecTrack

  The tracked run of a whole program from its instances' tracked runs: what an instance's run
  needs of the track at its entry and gives at its return (`InstPre`, `InstPost`), the statement
  that each function's placed code gives it from its callees' (`FnTrackedStmt`, piece A), and
  the composition over the call tree (`inst_tracked`, piece F).
-/

module

public import LeanVM.Compiler.Complete.ExecSeg
public import LeanVM.Compiler.Complete.ProgramDone

/-!
# Tracked instances

On a memory `L` covering the honest writes of a run `T` (its temporaries already re-chosen; the
honest memory extended by its hints' words), with
the executor's table `C`, each running call instance `I` (`honestInsts`) runs its function's code
from its entry at its frame to its return registers (`main`: the final registers). Its run is
tracked (`InstTracked I id pre pops`) when, for every track at its entry holding `InstPre`, there
is a tracked segment (`TSeg`) to its return whose track holds `InstPost`:

* the bump pointer at the instance's cursor (its frame block reserved by its caller), and after
  its subtree past its subtree's words (`Tree.total` less its block);
* every stream's cursor past the pops before it (`pops`), and after it past its own (`Tree.pops`);
* its header and its function's entry cells written (`entryS`, the modedness check's start), the
  cells of the jump tables the function finds written;
* every address written by the steps before it (`Written pre`, in execution order `Tree.steps`)
  is on the track, and after it those of its own steps too;
* (but `main`) its return registers, which its caller sets, within the program and the cells;
* after it, its returned values' cells written, the track only grown.

`pre` and `pops` are the instance's place in the run's steps and pops: the instance's steps
(`Tree.steps` at its call path `id`) follow `pre` in `T.steps`, its pops follow `pops`.

**A** (`FnTrackedStmt`): an instance's run is tracked if its callees' are, for any place of
theirs. **F** (`inst_tracked`): then every running instance's is, by induction on the words its
subtree allocates.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec
open LeanVM.Guest.Memory (Covers)

@[expose] public section

/-- **A function's entry cells** are a run from cell `0`: `main`'s return target; any other
function's return target, own frame pointer and arguments. -/
theorem entryS_has {tf : TracedFn} {c : ℕ} :
    (entryS tf).has c = true ↔ c < if tf.core.id == 1 then selfFp else argBase + tf.core.params.length := by
  unfold entryS
  rw [MSt.has_addRun, show ({} : MSt).has c = false from rfl]
  simp

/-- **A function's entry cells are those its caller writes**: what holds of the return target's
cells `0` and `1`, of the cell `selfFp` of the frame's own frame pointer and of the argument cells holds of every
entry cell. -/
theorem entryS_of {tf : TracedFn} {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P selfFp)
    (ha : ∀ i < tf.core.params.length, P (argBase + i)) {c : ℕ} (h : (entryS tf).has c = true) : P c := by
  have hc : c < argBase + tf.core.params.length := by
    have := entryS_has.mp h
    split at this
    · exact lt_of_lt_of_le this (by simp only [selfFp, argBase]; omega)
    · exact this
  rcases Nat.lt_or_ge c argBase with hlt | hge
  · have : c = 0 ∨ c = 1 ∨ c = selfFp := by simp only [argBase, selfFp] at hlt ⊢; omega
    rcases this with rfl | rfl | rfl <;> assumption
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hge
    exact ha i (by omega)

section Inst

variable {κ₀ : ℕ} (W : World κ₀) (T : Tree) (L : MemoryImage (logMem (T.total W.fsB)))
  (C : LeanVM.Prover.Exec.Ctx)

/-- **What an instance's run needs of the track at its entry.** -/
structure InstPre (I : Memory.Inst) (pre : List Step) (pops : List Pop) (a : Track) : Prop where
  next : a.next = I.cur
  cur : ∀ s, a.cur s = (pops.filter (·.1 == s)).length
  entry : ∀ tf ∈ W.p, tf.core.id = I.t.name → ∀ c, (entryS tf).has c = true → a.W (I.fp + c)
  tables : ∀ s < W.slots.size, W.slots.sees (W.slots.keys.fn I.t.name) s = true → a.W (W.layout.tablesBase + s)
  written : ∀ x b, Written pre x → x = addressOfIndex b → b < 2 ^ logMem (T.total W.fsB) → a.W b
  /-- Its return registers (but `main`'s), the caller's place to go on, within the program and the
  cells. -/
  ret : I.t.name ≠ 1 → ∃ rpc rfp, retRegs L (addressOfIndex I.fp) =
    some ⟨g ^ rpc, g ^ rfp⟩ ∧ rpc < C.ops.size ∧ rfp < maxCells

/-- **What an instance's run gives at its return**, from the track `a` at its entry. -/
structure InstPost (I : Memory.Inst) (id : List ℕ) (pre : List Step) (pops : List Pop) (a a' : Track) :
    Prop where
  grows : ∀ c, a.W c → a'.W c
  next : a'.next = I.cur + (I.t.total W.fsB - I.t.block W.fsB W.core.loop)
  cur : ∀ s, a'.cur s = ((pops ++ I.t.pops W.core L.read).filter (·.1 == s)).length
  written : ∀ x b, Written (pre ++ I.t.steps W.core id) x → x = addressOfIndex b →
    b < 2 ^ logMem (T.total W.fsB) → a'.W b
  rets : ∀ fn, W.core.find? I.t.name = some fn → ∀ es vs, walk I.t.val fn.body = .ret es vs →
    ∀ k < vs.length, a'.W (I.fp + (argBase + fn.params.length + k))

/-- **An instance's run is tracked** at its place `pre`, `pops` of the run's steps and pops (no
step before it its own or its subtree's). -/
def InstTracked (I : Memory.Inst) (id : List ℕ) (pre : List Step) (pops : List Pop) : Prop :=
  (∀ s ∈ pre, ¬ id <+: s.id) →
  (∃ post, T.steps W.core [] = pre ++ I.t.steps W.core id ++ post) →
  (∃ post, T.pops W.core L.read = pops ++ I.t.pops W.core L.read ++ post) →
  ∀ a, InstPre W T L C I pre pops a →
    ∃ n pc' fp' a', TSeg W.prog L C n (W.ent I.t.name) I.fp a pc' fp' a' ∧
      (if I.t.name = 1 then (⟨g ^ pc', g ^ fp'⟩ : Registers K) = Registers.final W.prog
        else retRegs L (addressOfIndex I.fp) = some ⟨g ^ pc', g ^ fp'⟩) ∧
      InstPost W T L I id pre pops a a'

end Inst

/-- **A. An instance's run is tracked if its callees' are**: for a checked program and its code with hints,
given B, C and D/E, on a memory `L` covering the honest writes of a run `T` of `main` that is
moded, exact on `L`, whose pops on `L` are the streams and whose heap hint runs are within the
memory, with the executor's table `C` of the program and the advice, every running instance `I` is
tracked at any place, if each of its entered callees `J` is at any place. -/
def FnTrackedStmt : Prop :=
  HintTableStmt → ReserveStmt → HintWordsStmt →
  ∀ (a : Assembled) {κ₀ : ℕ} (W : World κ₀), W.Hoists a → W.Checked →
    ∀ (hdr : E × E) (rd : Reader) (T : Tree) (L : MemoryImage (logMem (T.total W.fsB)))
      (streams : List (String × List (List E))) (C : LeanVM.Prover.Exec.Ctx), T.name = 1 →
    HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [] →
    Covers W.core W.fsB W.hdrB W.cellsB hdr T L → logMem (T.total W.fsB) ≤ 28 →
    T.total W.fsB < 2 ^ 28 →
    T.Moded W.core → T.PlacedZero W.core → T.Exact W.core L.read → StreamsOf (T.pops W.core L.read) streams →
    HeapRunsIn W.core T (2 ^ logMem (T.total W.fsB)) → DynBufsPow W.core T →
    LeanVM.Prover.Exec.Ctx.of (a.program W.logSize W.hl) (advOf a streams) = .ok C →
    ∀ I ∈ honestInsts W.core W.fsB W.hdrB hdr T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ id pre pops,
      (∀ (i : ℕ) (k : Tree) (J : Memory.Inst), kids[i]? = some k → J ∈ honestInsts W.core W.fsB W.hdrB hdr T →
        J.t = k → I.kidFps[i]? = some J.fp → (∃ g σ' bufs' kids', k = .node g σ' bufs' kids') →
        ∀ pre' pops', InstTracked W T L C J (id ++ [i]) pre' pops') →
      InstTracked W T L C I id pre pops

/-- **F. Every running instance's run is tracked**, by induction on the words its subtree
allocates, from A. -/
theorem inst_tracked (hA : FnTrackedStmt) (hB : HintTableStmt) (hC : ReserveStmt)
    (hD : HintWordsStmt) {a : Assembled} {κ₀ : ℕ} {W : World κ₀} (hp : W.Hoists a) (hW : W.Checked)
    {hdr : E × E} {rd : Reader} {T : Tree}
    {L : MemoryImage (logMem (T.total W.fsB))}
    {streams : List (String × List (List E))} {C : LeanVM.Prover.Exec.Ctx} (hT : T.name = 1)
    (hH : HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [])
    (hL : Covers W.core W.fsB W.hdrB W.cellsB hdr T L)
    (h28 : logMem (T.total W.fsB) ≤ 28) (ht28 : T.total W.fsB < 2 ^ 28) (hm : T.Moded W.core)
    (hpz : T.PlacedZero W.core)
    (hx : T.Exact W.core L.read)
    (hst : StreamsOf (T.pops W.core L.read) streams)
    (hhr : HeapRunsIn W.core T (2 ^ logMem (T.total W.fsB))) (hdy : DynBufsPow W.core T)
    (hCtx : LeanVM.Prover.Exec.Ctx.of (a.program W.logSize W.hl) (advOf a streams) = .ok C) :
    ∀ n, ∀ I ∈ honestInsts W.core W.fsB W.hdrB hdr T, I.t.total W.fsB < n →
      ∀ f σ bufs kids, I.t = .node f σ bufs kids → ∀ id pre pops, InstTracked W T L C I id pre pops
  | 0, _, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, I, hI, hn, f, σ, bufs, kids, hIt, id, pre, pops => by
      refine hA hB hC hD a W hp hW hdr rd T L streams C hT hH hL h28 ht28 hm hpz hx hst hhr hdy hCtx I hI f σ
        bufs kids hIt id pre pops fun i k J hk hJ hJt _ hnode pre' pops' => ?_
      obtain ⟨g, σ', bufs', kids', rfl⟩ := hnode
      have h2 : 2 ≤ W.fsB f := by
        have := hH.toHonest.cells.two_le I hI
        rwa [hIt] at this
      have hlt : J.t.total W.fsB < n := by
        have := total_lt_of_kidW (σ := σ) (bufs := bufs) (by omega : 1 ≤ W.fsB f) hk
        rw [hIt] at hn
        rw [hJt]
        omega
      exact inst_tracked hA hB hC hD hp hW hT hH hL h28 ht28 hm hpz hx hst hhr hdy hCtx n J hJ hlt g σ' bufs'
        kids' hJt (id ++ [i]) pre' pops'

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.inst_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.inst_tracked
