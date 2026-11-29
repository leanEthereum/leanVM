/-
  LeanVM.Compiler.Complete.ExecFn

  Piece A (`FnTrackedStmt`): an instance's run is tracked if its callees' are, from the block
  induction on its placed body, given its calls tracked (`CtlStmt`) and the frame words of its
  heap pointers kept shifted (`FrameWordsStmt`).
-/

module

public import LeanVM.Compiler.Complete.ExecFnOk
public import LeanVM.Compiler.Complete.ExecEnv
public import LeanVM.Compiler.Complete.ExecCall

/-!
# An instance's run tracked

`ok_of_env`: an instance in its run (`IW.Env`) at its place in the run's steps and pops holds
`IW.Ok`: the hoisted code laid out (`code_table`), the executor's table and hints (B), the frame
words (the frame family of the honest memory, `famB_ok`, `frame_honestB`), C's reservations,
D/E, the instance's steps and pops woven with its callees'.

`fn_tracked_of`: from the track at the instance's entry (`InstPre`) the walk's state at the body's
start holds (`At` at `entryS`), its `HeapBuf` hints pair with its path's (`bufs_pair`), the body
runs tracked (`block_tracked`, `kret` its frame's return but in `main`, `khalt` `main`'s end) on
the instructions' meaning on the honest memory (`CplBody` of the frame family, its callees
counted by their runs, `inst_runsW`), and the run done (`IW.Fin`) is `InstPost`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest

@[expose] public section

/-! ## Lemmas -/

theorem sigTable_some : ∀ (p : List TracedFn) (m : SMap (ℕ × ℕ)) (g : String),
    ((m[g]?).isSome ∨ ∃ tf ∈ p, tf.core.name = g) →
    ((p.foldl (fun m tf => m.insert tf.core.name (sigOf tf)) m)[g]?).isSome
  | [], m, g, h => by simpa using h
  | tf :: p, m, g, h => by
      refine sigTable_some p _ g ?_
      rcases h with h | ⟨tf', htf', hn⟩
      · left
        rw [KMap.getElem?_insert]
        split
        · rfl
        · exact h
      · rcases List.mem_cons.mp htf' with rfl | htf'
        · left
          rw [KMap.getElem?_insert]
          split
          · rfl
          · next hne => exact absurd hn hne
        · exact Or.inr ⟨tf', htf', hn⟩

/-- A function's signature in the program's table is its own. -/
theorem sigTable_self {p : List TracedFn} (hnd : (p.map (·.core.name)).Nodup) {tf : TracedFn}
    (htf : tf ∈ p) : (sigTable p)[tf.core.name]? = some (sigOf tf) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (sigTable_some p {} tf.core.name (Or.inr ⟨tf, htf, rfl⟩))
  obtain ⟨tf', htf', hn, rfl⟩ := sigTable_get hs
  rw [hs, eq_of_name hnd htf' htf hn]

mutual
/-- The steps of a tree at call path `id` are its subtree's. -/
theorem steps_id (P : Core.Program) : ∀ (t : Tree) (id : List ℕ) (s : Step), s ∈ t.steps P id →
    id <+: s.id
  | .node f σ bufs kids, id, s, h => by
      simp only [Tree.steps] at h
      split at h
      · rcases weave_mem _ _ _ _ _ _ s h with ⟨l, hl, hs⟩ | ⟨hid, -⟩
        · obtain ⟨j, hj⟩ := stepsKids_id P kids id 0 l hl s hs
          exact (List.prefix_append id [j]).trans hj
        · rw [hid]
      · simp at h
  | .phantom .., _, _, h => by simp [Tree.steps] at h

/-- The steps of callees from call index `c` are the callees' subtrees'. -/
theorem stepsKids_id (P : Core.Program) : ∀ (ks : List Tree) (id : List ℕ) (c : ℕ)
    (l : List Step), l ∈ Tree.stepsKids P id c ks → ∀ s ∈ l, ∃ j, id ++ [j] <+: s.id
  | [], _, _, _, h, _, _ => by simp [Tree.stepsKids] at h
  | k :: ks, id, c, l, h, s, hs => by
      simp only [Tree.stepsKids, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨c, steps_id P k (id ++ [c]) s hs⟩
      · exact stepsKids_id P ks id (c + 1) l h s hs
end

theorem exactKids_mem {P : Core.Program} {rd : Reader} :
    ∀ {ks : List Tree}, Tree.ExactKids P rd ks → ∀ k ∈ ks, k.Exact P rd
  | [], _, _, h => (List.not_mem_nil h).elim
  | k :: ks, h, k', hk' => by
      rw [Tree.ExactKids] at h
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact h.1
      · exact exactKids_mem h.2 k' hk'

/-- An event of the path that is no call is a step of the weave, at its valuation. -/
theorem weave_ev_mem (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (ed pre : List Ev) (kss : List (List Step)) (e : Ev), e ∈ ed →
      ∃ s ∈ weave id σ ps ed pre kss, s.σ = σ ∧ s.ev = e
  | [], _, _, _, h => absurd h List.not_mem_nil
  | e' :: ed, pre, kss, e, h => by
      unfold weave
      rcases List.mem_cons.mp h with rfl | h
      · split
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      · split
        · obtain ⟨s, hs, h1, h2⟩ := weave_ev_mem id σ ps ed _ _ e h
          exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ hs), h1, h2⟩
        · obtain ⟨s, hs, h1, h2⟩ := weave_ev_mem id σ ps ed _ _ e h
          exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩

theorem ctx_streams {prog : LeanIsaProgram} {adv : LeanVM.Prover.Exec.Advice}
    {C : LeanVM.Prover.Exec.Ctx} (h : LeanVM.Prover.Exec.Ctx.of prog adv = .ok C) :
    C.streams = Std.HashMap.ofList (adv.streams.map fun q => (q.1, q.2.toArray)) := by
  simp only [LeanVM.Prover.Exec.Ctx.of, LeanVM.Prover.Exec.bind_ok, LeanVM.Prover.Exec.pure_ok] at h
  obtain ⟨ops, -, rfl⟩ := h
  rfl

/-! ## The walk's assumptions -/

/-- **The frame words of the heap pointers kept shifted**, at an instance in its run. -/
def FrameWordsStmt : Prop :=
  ∀ (X : IW) (ck : List (Opcode → ℕ)), X.Env ck →
    (∀ (a : Atom) (v : V), Ev.atom a ∈ X.es → ptrOf a = some v → ∀ n e,
      X.pf.locs[v]? = some (.shifted n e) →
      n < X.frame ∧ X.σ v = X.M (X.fp + n) * ofK (addressOfIndex e) ∧
        ∃ b', X.M (X.fp + n) = ofK (g ^ b') ∧ b' + e < maxCells) ∧
    (∀ pos (h : pos < X.l.code.size), ∀ q c, LHint.resolved (.cellAddress q c) ∈ X.l.code[pos].hints →
      X.fp + c < maxCells ∧ X.fp + q < X.U ∧ X.M (X.fp + q) = ofK (g ^ (X.fp + c)))

end
end LeanVM.Compiler.Complete
