/-
  LeanVM.Guest.B1.KeccakGkr.ReoutAccs

  A re-chosen tree keeps its token accesses and its `HeapBuf` cells, so an owner stays one.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Reout
public import LeanVM.Guest.Memory.RetokScope

/-!
# Token ownership of a re-chosen tree

A re-choice of values each function reads only as `KECCAK` outputs (`outOnly`) keeps every path, and the values a
load's pointer and an allocation's destination name. So it keeps the token accesses (`accs_reout`), the `HeapBuf`
cells (`bufAddrs_reout`) and an owner (`tokOwn_reout`), on any tree.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {U : FnId → List V} {ν : FnId → Val → V → E}

theorem evAccs_congrK {f : FnId} {σ σ' : Val} : ∀ (es : List Ev) (D : List V) (ks : List (List TokAcc)),
    (∀ e ∈ es, ∀ v ∈ e.kept, σ' v = σ v) → evAccs tk f σ' D es ks = evAccs tk f σ D es ks
  | [], _, _, _ => by rw [evAccs, evAccs]
  | e :: es, D, ks, h => by
      have he : evAcc tk f σ' D e ks = evAcc tk f σ D e ks := by
        cases e with
        | atom a =>
            cases a with
            | load d p off =>
                have hp := h _ List.mem_cons_self p (by simp [Ev.kept, atomKept])
                simp only [evAcc, ldAddr, hp]
            | _ => rfl
        | _ => cases ks <;> rfl
      rw [evAccs, evAccs, he, evAccs_congrK es _ _ fun e' he' => h e' (List.mem_cons_of_mem _ he')]

mutual
/-- **A re-chosen tree keeps the token accesses.** -/
theorem accs_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ t : Tree, (t.reout U ν).accs P tk = t.accs P tk
  | .node f σ bufs kids => by
      rw [reout_node', Tree.accs, Tree.accs, events_reout hU (bufs' := bufs) (ks' := kids),
        evAccs_congrK _ _ _ (events_agree hU), accsKids_reout hU kids]
  | .phantom .. => by rw [reout_phantom]

/-- `accs_reout` of the callees. -/
theorem accsKids_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ ks : List Tree, Tree.accsKids P tk (Tree.reoutKids U ν ks) = Tree.accsKids P tk ks
  | [] => by rw [Tree.reoutKids]
  | k :: ks => by rw [Tree.reoutKids, accsKids_cons, accsKids_cons, accs_reout hU k, accsKids_reout hU ks]
end

mutual
/-- **A re-chosen tree keeps the `HeapBuf` cells.** -/
theorem bufAddrs_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (t : Tree) (A : K), (t.reout U ν).BufAddrs P A ↔ t.BufAddrs P A
  | .node f σ bufs kids, A => by
      rw [reout_node', bufAddrs_node, bufAddrs_node, events_reout hU (bufs' := bufs) (ks' := kids),
        bufAddrsKids_reout hU kids A]
      refine or_congr_left ?_
      unfold ownBufAddrs
      refine exists_congr fun q => and_congr_right fun hq => ?_
      obtain ⟨e, he, hd⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
      have hk : q.1 ∈ e.kept := by
        cases e with
        | atom a =>
            cases a with
            | hint h =>
                cases h <;> simp_all [Ev.allocDst?, Ev.kept, atomKept, hintUses]
            | _ => simp [Ev.allocDst?] at hd
        | _ => simp [Ev.allocDst?] at hd
      rw [events_agree hU e he q.1 hk]
  | .phantom .., A => by rw [reout_phantom]

/-- `bufAddrs_reout` of the callees. -/
theorem bufAddrsKids_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (ks : List Tree) (A : K),
    Tree.BufAddrsKids P (Tree.reoutKids U ν ks) A ↔ Tree.BufAddrsKids P ks A
  | [], _ => by rw [Tree.reoutKids]
  | k :: ks, A => by
      rw [Tree.reoutKids, Tree.BufAddrsKids, Tree.BufAddrsKids, bufAddrs_reout hU k A, bufAddrsKids_reout hU ks A]
end

/-- **A re-chosen owner is an owner.** -/
theorem tokOwn_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) {t : Tree} (h : t.TokOwn P tk) :
    (t.reout U ν).TokOwn P tk := by
  unfold Tree.TokOwn
  rw [accs_reout hU]
  exact ⟨fun a ha => (bufAddrs_reout hU t a.2).mpr (h.1 a ha), h.2⟩

end

end LeanVM.Guest.Memory
