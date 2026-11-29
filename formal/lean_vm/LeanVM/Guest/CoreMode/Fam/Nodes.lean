/-
  LeanVM.Guest.CoreMode.Fam.Nodes

  Every node of a tree is an instance's: a fact of every placed call instance holds at every node
  (`Tree.AllNodes`).
-/

module

public import LeanVM.Core.Memory.ModedCompose
public import LeanVM.Core.Memory.Retemp
public import LeanVM.Core.Memory

namespace LeanVM.Core.Memory

open LeanVM.Parameters LeanVM.Core

@[expose] public section

variable {fs : String → ℕ} {lp : String → Bool} {H : Inst → ℕ → E × E}

mutual
/-- **Every node is an instance's**: a fact of the trees of a subtree's instances holds at its nodes. -/
theorem allNodes_of_insts {p : Tree → Prop} : ∀ (t : Tree) (q : ℕ × ℕ) (hdr : E × E),
    (∀ I ∈ t.insts fs lp H q hdr, p I.t) → t.AllNodes p
  | .node f σ bufs kids, q, hdr, h => by
      rw [insts_node] at h
      dsimp only at h
      refine ⟨h _ List.mem_cons_self, allKids_of_insts kids _ _ _ ?_ fun J hJ ↦ h J (List.mem_cons_of_mem _ hJ)⟩
      rw [length_kidPos, List.length_map]
  | .phantom f σ, q, hdr, h => by
      rw [insts_phantom] at h
      exact h _ List.mem_cons_self

/-- The callees' nodes. -/
theorem allKids_of_insts {p : Tree → Prop} : ∀ (ks : List Tree) (I : Inst) (i : ℕ) (ps : List (ℕ × ℕ)),
    ps.length = ks.length → (∀ J ∈ Tree.instsKids fs lp H I i ps ks, p J.t) → Tree.AllKids p ks
  | [], _, _, _, _, _ => trivial
  | k :: ks, I, i, q :: ps, hl, h => by
      simp only [Tree.instsKids, List.mem_append] at h
      exact ⟨allNodes_of_insts k q _ fun J hJ ↦ h J (Or.inl hJ),
        allKids_of_insts ks I (i + 1) ps (by simpa using hl) fun J hJ ↦ h J (Or.inr hJ)⟩
  | _ :: _, _, _, [], hl, _ => by simp at hl
end

/-- **Every node of the run is an honest instance's.** -/
theorem allNodes_of_honestInsts {P : Core.Program} {hdr : E × E} {T : Tree} {p : Tree → Prop}
    (h : ∀ I ∈ honestInsts P fs H hdr T, p I.t) : T.AllNodes p :=
  allNodes_of_insts (lp := P.loop) T _ hdr h

end

end LeanVM.Core.Memory
