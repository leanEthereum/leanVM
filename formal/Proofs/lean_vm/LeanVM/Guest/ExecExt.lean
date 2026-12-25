/-
  LeanVM.Guest.ExecExt

  The guest's `ExecHyps.ext`: a run of the guest's core IR exact on the memory it is valid on, whose
  pops there are the honest pushes, its heap hints in its data, meets `ext_of_run` at the witness
  streams `guestStreams`.
-/

module

public import LeanVM.Compiler.Complete.ExecExt
public import LeanVM.Guest.ExecExtCheck
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.ProverGuest

/-!
# The guest's extension words

`guest_ext`: for a world whose core IR is the guest's (`coreProgram`) and a run `T` of it with
`RunHyps` on the memory `M`, its heap hints in its data or `main`'s header (`Tree.HintsIn`, B1's
`main_hintsIn`), every node exact on `M` (`Tree.Every (ExactAt …)`, B1's completeness) and its pops
on `M` the honest pushes stream by stream (`SameStreams`), `ExecHyps.ext` holds at the statement's
streams `guestStreams`. The pieces:

* `exact_of_every`: a tree every node of which is exact is exact (`Tree.Exact`).
* `streamsOf_group`: pops with the pushes' entries stream by stream are the grouped pushes
  (`Prover.group`, `StreamsOf`); `ProverGuest.honestPushes_eq` makes the statement's pushes the
  proofs'.
* `noHeapLog2_core` (`ExecExtCheck.lean`): no atom of the guest's core IR is a `log2Ceil` over heap
  bits (a kernel check), so none is on a path (`events_noHeapLog2`).
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler
open LeanVM.Compiler.Complete
open LeanVM.Guest.Memory (ExactAt)

@[expose] public section

/-! ## Exact trees -/

section Exact

variable {P : Core.Program} {rd : Reader}

mutual
/-- **A tree every node of which is exact is exact.** -/
theorem exact_of_every : ∀ t : Memory.Tree, t.Every (ExactAt P rd) → t.Exact P rd
  | .node f σ bufs kids, h => by
    rw [Tree.every_node] at h
    rw [Memory.Tree.Exact]
    exact ⟨fun e he ↦ h.1 e he, exactKids_of_every kids h.2⟩
  | .phantom .., _ => by rw [Memory.Tree.Exact]; trivial

/-- `exact_of_every` for the callees. -/
theorem exactKids_of_every : ∀ ks : List Memory.Tree, Tree.EveryKids (ExactAt P rd) ks → Tree.ExactKids P rd ks
  | [], _ => by rw [Tree.ExactKids]; trivial
  | k :: ks, h => by
    rw [Tree.EveryKids] at h
    rw [Tree.ExactKids]
    exact ⟨exact_of_every k h.1, exactKids_of_every ks h.2⟩
end

end Exact

/-! ## Streams -/

section Streams

/-- The names of the pushes, in the order of their first push (`Prover.group`'s). -/
def pushNames (pushes : List (String × List E)) (acc : List String) : List String :=
  pushes.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) acc

theorem pushNames_spec : ∀ (pushes : List (String × List E)) (acc : List String), acc.Nodup →
    (pushNames pushes acc).Nodup ∧ ∀ n, n ∈ pushNames pushes acc ↔ n ∈ acc ∨ ∃ p ∈ pushes, p.1 = n
  | [], acc, h => ⟨h, fun n ↦ by simp [pushNames]⟩
  | p :: ps, acc, h => by
    have hstep : (if acc.contains p.1 then acc else acc ++ [p.1]).Nodup ∧
        ∀ n, n ∈ (if acc.contains p.1 then acc else acc ++ [p.1]) ↔ n ∈ acc ∨ n = p.1 := by
      by_cases hc : acc.contains p.1 = true
      · simp only [hc, ↓reduceIte]
        refine ⟨h, fun n ↦ ⟨Or.inl, ?_⟩⟩
        rintro (hn | rfl)
        · exact hn
        · simpa using hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨List.nodup_append.mpr ⟨h, List.nodup_singleton _, ?_⟩, fun n ↦ by simp⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb hab
        exact hc (by simpa using ha)
    obtain ⟨hnd, hmem⟩ := pushNames_spec ps _ hstep.1
    refine ⟨by simpa [pushNames] using hnd, fun n ↦ ?_⟩
    have := hmem n
    simp only [pushNames, List.foldl_cons] at this ⊢
    rw [this, hstep.2 n]
    constructor
    · rintro ((hn | rfl) | ⟨q, hq, rfl⟩)
      · exact Or.inl hn
      · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · rintro (hn | ⟨q, hq, rfl⟩)
      · exact Or.inl (Or.inl hn)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨q, hq, rfl⟩

theorem lookup_map_self {β : Type} (v : String → β) (s : String) :
    ∀ ns : List String, (ns.map fun n ↦ (n, v n)).lookup s = if s ∈ ns then some (v s) else none
  | [] => by simp
  | n :: ns => by
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : s = n
    · subst h; simp
    · have hb : (s == n) = false := by simpa using h
      simp only [hb, h, false_or]
      exact lookup_map_self v s ns

/-- **Pops with the pushes' entries stream by stream are the grouped pushes.** -/
theorem streamsOf_group {ps : List Pop} {pushes : List (String × List E)} (h : Memory.SameStreams ps pushes) :
    StreamsOf ps (Prover.group pushes) := by
  obtain ⟨hnd, hmem⟩ := pushNames_spec pushes [] List.nodup_nil
  have hg : Prover.group pushes = (pushNames pushes []).map fun n ↦ (n, (pushes.filter (·.1 == n)).map (·.2)) :=
    rfl
  rw [hg]
  refine ⟨by simp only [List.map_map, Function.comp_def, List.map_id']; exact hnd, fun s ↦ ?_⟩
  rw [lookup_map_self, h s]
  split
  · rfl
  · rename_i hs
    have hnil : pushes.filter (·.1 == s) = [] := by
      refine List.filter_eq_nil_iff.mpr fun p hp hps ↦ hs ((hmem s).mpr (Or.inr ⟨p, hp, ?_⟩))
      simpa using hps
    rw [hnil]
    rfl

end Streams

/-! ## No `log2Ceil` over heap bits -/

/-- A tree's paths have no `log2Ceil` over heap bits when its program's bodies have none. -/
theorem events_noHeapLog2 {P : Core.Program}
    (hP : P.all (fun fn ↦ (blockAtoms fn.body).all fun a ↦ !heapLog2 a) = true) (t : Memory.Tree) {a : Atom}
    (ha : Ev.atom a ∈ t.events P) : heapLog2 a = false := by
  unfold Memory.Tree.events at ha
  split at ha
  · rename_i fn hf
    split at ha
    · rename_i es vs hw
      have hfn : fn ∈ P := by unfold Program.find? at hf; exact List.mem_of_find?_eq_some hf
      have hat := walk_blockAtoms (σ := t.val) fn.body (a := a) (by rw [hw]; exact ha)
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp hP fn hfn) a hat
      simpa using h2
    · simp at ha
  · simp at ha

/-! ## The guest's extension words -/

/-- **The guest's `ExecHyps.ext`**: a world whose core IR is the guest's, a run with `RunHyps` on
`M`, its heap hints in its data or `main`'s header, every node exact on `M`, its pops on `M` the
honest pushes stream by stream; at the witness streams `guestStreams`. -/
theorem guest_ext {κ₀ : ℕ} {W : World κ₀} (hW : W.Compiled) (hC : ∀ tf ∈ W.p, FnConds W tf)
    (hcore : W.core = coreProgram) {hdr : E × E} {T : Memory.Tree} {M : MemoryImage (logMem (T.total W.fsB))}
    (hR : RunHyps W hdr T M)
    (hhint : T.HintsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop))
    (hex : T.Every (ExactAt coreProgram M.read)) {bytecode : List K} {seed : LeanVM.Protocol.Digest256}
    {s : LeanVM.Node.NodeStatement} {w : LeanVM.Node.NodeWitness}
    (hss : Memory.SameStreams (T.pops coreProgram M.read) (Hints.honestPushes bytecode seed s w)) :
    ∃ X : List Write, (∀ q ∈ X, (∃ i, q.1 = addressOfIndex i ∧
      (T.Data W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) i ∨ i < 2)) ∧ M.read q.1 = some q.2) ∧
    ∀ ν (rd : Reader), LeanVM.Guest.Memory.HonestX W.core W.fsB W.hdrB W.cellsB hdr (reT W T ν) rd [] [] X →
      (reT W T ν).Exact W.core (honestXT W hdr T ν X).read ∧
      StreamsOf ((reT W T ν).pops W.core (honestXT W hdr T ν X).read) (guestStreams bytecode seed s w) := by
  have hx : T.Exact W.core M.read := by rw [hcore]; exact exact_of_every T hex
  have hst : StreamsOf (T.pops W.core M.read) (guestStreams bytecode seed s w) := by
    rw [hcore, guestStreams, ProverGuest.honestPushes_eq]
    exact streamsOf_group hss
  exact ext_of_run hW hC hR hhint
    (fun I _ a ha ↦ events_noHeapLog2 (hcore ▸ noHeapLog2_core) I.t ha) hx hst

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.guest_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.guest_ext
