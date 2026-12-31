/-
  LeanVM.Guest.CoreMode.Fam.SlotPops

  The offsets of slots a run pops: a node's hinted offsets and gaps in a claim table, whole slots at every node of a
  tree whose pops are so.
-/

module

public import LeanVM.Guest.Pops
public import LeanVM.Guest.Exact.Every
public import LeanVM.Core.Memory
public import LeanVM.Core.Memory.Retemp
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreMode.Fam.CmReads
public import LeanVM.Protocol.Verifier

/-!
# Offsets of whole slots

A child's claim is read at a hinted offset into a claim table (`child_claim_index`), or past the claim before it by a
hinted gap (`child_claim_gap`). The guest does not check that an offset is a slot's: its soundness does not need it. An
honest run hints whole slots, and the core route reads the table by slots: `SlotPop p` says it of an entry popped,
`SlotQ f σ` of the entries a node of `f` pops into its frame at the valuation `σ`, and `every_slotQ` carries it from a
valid tree's pops to its nodes.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.CoreMode (slotStride)

@[expose] public section

/-- **An entry of whole slots**: a word of a slot's offset, or of a gap between two, is `g^(slotStride·k)`. -/
def SlotPop (p : Pop) : Prop :=
  p.1 = "child_claim_gap" ∨ p.1 = "child_claim_index" → ∀ x ∈ p.2, ∃ k < 2 ^ 32, x = gen ^ (slotStride * k)

/-- **A node's entries popped into its frame are of whole slots.** -/
def SlotQ (f : FnId) (σ : Val) : Prop :=
  ∀ fn, coreProgram.find? f = some fn → ∀ es rets, walk σ fn.body = .ret es rets →
    ∀ n vs, Ev.atom (.hint (.witness n (.stack vs))) ∈ es → SlotPop (n, vs.map σ)

/-- Entries that agree stream by stream with entries of whole slots are of whole slots. -/
theorem slotPop_of_same {a b : List Pop} (h : SameStreams a b) (hb : ∀ p ∈ b, SlotPop p) : ∀ p ∈ a, SlotPop p := by
  intro p hp
  have h1 : p ∈ a.filter (·.1 == p.1) := List.mem_filter.mpr ⟨hp, by simp⟩
  rw [h p.1] at h1
  exact hb p (List.mem_filter.mp h1).1

variable {rd : Reader} {σ : Val}

private theorem mem_splice_atom {a : Atom} {p : Pop} (hp : p ∈ a.pops rd σ) :
    ∀ (es : List Ev) (ks : List (List Pop)), Ev.atom a ∈ es → p ∈ splice rd σ es ks
  | [], _, h => absurd h List.not_mem_nil
  | .atom b :: es, ks, h => by
    rw [splice]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (mem_splice_atom hp es ks h)
  | .inK _ :: es, ks, h => by
    rw [splice]; exact mem_splice_atom hp es ks (List.mem_of_ne_of_mem (by simp) h)
  | .call .. :: es, ks, h | .skip .. :: es, ks, h => by
    rw [splice]; exact List.mem_append_right _ (mem_splice_atom hp es _ (List.mem_of_ne_of_mem (by simp) h))

private theorem mem_splice_kid {ps : List Pop} {p : Pop} (hp : p ∈ ps) :
    ∀ (es : List Ev) (ks : List (List Pop)), ks.length ≤ (calls es).length → ps ∈ ks → p ∈ splice rd σ es ks
  | _, [], _, h => absurd h List.not_mem_nil
  | [], _ :: _, hl, _ => by simp [calls] at hl
  | .atom _ :: es, k :: ks, hl, h => by
    rw [splice]; exact List.mem_append_right _ (mem_splice_kid hp es _ hl h)
  | .inK _ :: es, k :: ks, hl, h => by
    rw [splice]; exact mem_splice_kid hp es _ hl h
  | .call .. :: es, k :: ks, hl, h | .skip .. :: es, k :: ks, hl, h => by
    rw [splice]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (mem_splice_kid hp es ks (Nat.le_of_succ_le_succ hl) h)

private theorem kidsValid_length {P : Core.Program} : ∀ (ks : List Tree) (cs : List Call),
    Tree.KidsValid P rd σ cs ks → ks.length = cs.length
  | [], [], _ => rfl
  | _ :: ks, _ :: cs, ⟨_, _, h⟩ => by rw [List.length_cons, List.length_cons, kidsValid_length ks cs h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem popsKids_eq {P : Core.Program} : ∀ ks : List Tree, Tree.popsKids P rd ks = ks.map (Tree.pops P rd)
  | [] => by rw [Tree.popsKids]; rfl
  | k :: ks => by rw [Tree.popsKids, popsKids_eq ks]; rfl

mutual
/-- **A valid tree whose pops are of whole slots**: every node's are. -/
theorem every_slotQ : ∀ (t : Tree) {args rets : List E}, t.Valid coreProgram rd args rets →
    (∀ p ∈ t.pops coreProgram rd, SlotPop p) → t.Every SlotQ
  | .node f σ _ kids, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩, h => by
    rw [Tree.pops_node hf hw] at h
    rw [Tree.every_node]
    refine ⟨fun fn' hf' es' rets' hw' n ws he ↦ ?_, everyKids_slotQ kids σ (calls es) hk fun k hk' p hp ↦ h p ?_⟩
    · obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
      rw [hw] at hw'
      obtain ⟨rfl, -⟩ := Out.ret.inj hw'
      exact h _ (mem_splice_atom (a := .hint (.witness n (.stack ws)))
        (by simp [Atom.pops, Core.Hint.pops, Dest.words]) es _ he)
    · refine mem_splice_kid hp es _ ?_ (by rw [popsKids_eq]; exact List.mem_map_of_mem hk')
      rw [popsKids_eq, List.length_map, kidsValid_length kids _ hk]
  | .phantom .., _, _, h, _ => h.elim

/-- `every_slotQ` for the callees. -/
theorem everyKids_slotQ : ∀ (ks : List Tree) (σ : Val) (cs : List Call), Tree.KidsValid coreProgram rd σ cs ks →
    (∀ k ∈ ks, ∀ p ∈ k.pops coreProgram rd, SlotPop p) → Tree.EveryKids SlotQ ks
  | [], _, _, _, _ => by rw [Tree.EveryKids]; trivial
  | k :: ks, σ, c :: cs, ⟨_, hc, hks⟩, h => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_slotQ ks σ cs hks fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')⟩
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc
      exact every_slotQ k hc (h k List.mem_cons_self)
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
      exact Tree.every_phantom
  | _ :: _, _, [], h, _ => h.elim
end

section Retemp

variable {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E}

mutual
/-- **A re-choice of the temporaries keeps the nodes' entries of whole slots**: a hint fills no temporary. -/
theorem every_slotQ_retemp (hF : coreProgram.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ), t.Every SlotQ →
    (t.retemp coreProgram fs ν pos).Every SlotQ
  | .node f σ bufs kids, pos, h => by
    rw [Tree.every_node] at h
    rw [retemp_node, Tree.every_node]
    refine ⟨fun fn hf es rets hw n vs he ↦ ?_, everyKids_slotQ_retemp hF kids _ h.2⟩
    rw [walk_retemp hF hf] at hw
    have hag := evAgree_retemp (ν := ν) hF hf (fp := pos.1) hw _ he
    rw [List.map_congr_left fun v hv ↦ hag v (by simpa [Ev.uses, atomUses, hintUses, destUses] using hv)]
    exact h.1 fn hf es rets hw n vs he
  | .phantom .., _, _ => by rw [retemp_phantom]; exact Tree.every_phantom

/-- `every_slotQ_retemp` for the callees. -/
theorem everyKids_slotQ_retemp (hF : coreProgram.Fresh) : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)),
    Tree.EveryKids SlotQ ks → Tree.EveryKids SlotQ (Tree.retempKids coreProgram fs ν ps ks)
  | [], _, _ => by rw [retempKids_nil]; trivial
  | _ :: _, [], h => by rw [Tree.retempKids]; exact h
  | k :: ks, p :: ps, h => by
    rw [Tree.EveryKids] at h
    rw [retempKids_cons, Tree.EveryKids]
    exact ⟨every_slotQ_retemp hF k p h.1, everyKids_slotQ_retemp hF ks ps h.2⟩
end

end Retemp

section Insts

variable {Q : FnId → Val → Prop} {fs : FnId → ℕ} {lp : FnId → Bool} {H : Inst → ℕ → E × E}

mutual
/-- **A predicate of every node of a tree is one of every node of an instance's.** -/
theorem every_insts : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E), t.Every Q → ∀ I ∈ t.insts fs lp H p hdr, I.t.Every Q
  | .node f σ bufs kids, p, hdr, h, I, hI => by
    rw [insts_node, List.mem_cons] at hI
    rcases hI with rfl | hI
    · exact h
    · exact everyKids_insts kids _ 0 _ (Tree.every_node.mp h).2 I hI
  | .phantom .., _, _, _, I, hI => by
    rw [insts_phantom, List.mem_singleton] at hI
    rw [hI]; exact Tree.every_phantom

/-- `every_insts` for the callees. -/
theorem everyKids_insts : ∀ (ks : List Tree) (I : Inst) (j : ℕ) (ps : List (ℕ × ℕ)), Tree.EveryKids Q ks →
    ∀ J ∈ Tree.instsKids fs lp H I j ps ks, J.t.Every Q
  | [], _, _, _, _, J, hJ => by rw [instsKids_nil] at hJ; exact absurd hJ List.not_mem_nil
  | _ :: _, _, _, [], _, J, hJ => by rw [instsKids_nil_left] at hJ; exact absurd hJ List.not_mem_nil
  | k :: ks, I, j, p :: ps, h, J, hJ => by
    rw [Tree.EveryKids] at h
    rw [instsKids_cons, List.mem_append] at hJ
    rcases hJ with hJ | hJ
    · exact every_insts k _ _ h.1 J hJ
    · exact everyKids_insts ks I (j + 1) ps h.2 J hJ
end

end Insts

end

end LeanVM.Guest.EndExec
