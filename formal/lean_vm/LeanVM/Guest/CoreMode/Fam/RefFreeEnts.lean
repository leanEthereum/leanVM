/-
  LeanVM.Guest.CoreMode.Fam.RefFreeEnts

  The free entries of `main`'s tree (`FreeEnts`): each free occurrence's entry is the honest push its hint pops. The
  re-tokened reference built from the tree keeps its entries and its marks' shape, so its occurrences' entries are
  the streams' entries their hints pop (`kfEnts_ref`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefFills
public import LeanVM.Guest.CoreMode.Fam.RefRetokExists
public import LeanVM.Guest.FreeMachine
public import LeanVM.Guest.Start
import LeanVM.Guest.CoreMode.Fam.RefKSpecNamed
import LeanVM.Guest.EndExecYShape
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.HonestRead

/-!
# The free entries of the reference

`FreeEnts iv s w t rd d`: `FreeEntsH` of the honest pushes. Trees of one shape whose nodes take the same paths
(`Tree.Twin` of `WalkEq`) have the same entries (`kEnts_twin`) and the same marks but for the words of their entries
(`marks_erase_twin`, `Mark.erase`), so the same occurrences follow the same hints (`KfAt.of_erase`). Re-choosing
temporaries (`twin_retemp_self`) or token values (`twin_retok_self`) keeps the paths, and the re-tokened reference
built from a tree is the tree with its temporaries, then its token values, then its temporaries re-chosen; its
streams are the honest pushes' (`streams_guest`), so `FreeEnts` of the tree gives each occurrence of the reference
the entry of the stream its hint pops (`kfEnts_ref`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **Two valuations taking one path** in the function `f`. -/
def WalkEq (P : Core.Program) (_ : Bool) (f : FnId) (σ σ' : Val) : Prop :=
  ∀ fn, P.find? f = some fn → walk σ' fn.body = walk σ fn.body

/-- An entry's words forgotten but for their number. -/
def erasePop (p : Pop) : Pop := (p.1, p.2.map fun _ => 0)

/-- A mark with its entry's words forgotten but for their number. -/
def Mark.erase : Mark → Mark
  | .pop p fl => .pop (erasePop p) fl
  | .kec b => .kec b

end

public section

variable {P : Core.Program}

theorem events_walkEq {b : Bool} {f : FnId} {σ σ' : Val} (h : WalkEq P b f σ σ') {bufs bufs' : List ℕ}
    {ks ks' : List Tree} : (Tree.node f σ' bufs' ks').events P = (Tree.node f σ bufs ks).events P := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => rfl
  | some fn => dsimp only; rw [h fn hf]

/-! ## The entries -/

mutual
/-- **Trees taking the same paths have the same entries.** -/
theorem kEnts_twin : ∀ (t t' : Tree) (d : KDec), t.Twin (WalkEq P) t' → t'.kEnts P d = t.kEnts P d
  | .node f σ bufs kids, .node f' σ' bufs' kids', .node sp fe ds, h => by
    rw [twin_node] at h
    obtain ⟨rfl, rfl, hs, hk⟩ := h
    rw [Tree.kEnts, Tree.kEnts, events_walkEq hs (bufs := bufs') (ks := kids)]
    congr 1
    funext i
    exact kEntsKids_twin kids kids' ds hk i
  | .phantom .., .phantom .., _, _ => by simp [Tree.kEnts]
  | .node .., .phantom .., _, h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., _, h => absurd h (by simp [Tree.Twin])

theorem kEntsKids_twin : ∀ (ks ks' : List Tree) (ds : List KDec), Tree.TwinKids (WalkEq P) ks ks' → ∀ i,
    (Tree.kEntsKids P ks' ds).getD i [] = (Tree.kEntsKids P ks ds).getD i []
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _ => by simp [Tree.kEntsKids]
  | k :: ks, k' :: ks', d :: ds, h, 0 => by
    rw [twinKids_cons] at h
    simp only [Tree.kEntsKids, List.getD_cons_zero]
    exact kEnts_twin k k' d h.1
  | k :: ks, k' :: ks', d :: ds, h, i + 1 => by
    rw [twinKids_cons] at h
    simp only [Tree.kEntsKids, List.getD_cons_succ]
    exact kEntsKids_twin ks ks' ds h.2 i
  | [], _ :: _, _, h, _ => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], _, h, _ => absurd h (by simp [Tree.TwinKids])
end

/-! ## The marks -/

/-- An atom's entries but for their words read neither the reader nor the valuation. -/
theorem pops_erase (rd rd' : Reader) (σ σ' : Val) (a : Atom) :
    (a.pops rd σ).map erasePop = (a.pops rd' σ').map erasePop := by
  cases a with
  | hint h =>
    cases h with
    | witness s d =>
      cases d <;> simp [Atom.pops, Core.Hint.pops, erasePop, Dest.words, List.map_map, Function.comp_def]
    | _ => rfl
  | _ => rfl

theorem erase_atom (rd rd' : Reader) (σ σ' : Val) (a : Atom) (fl : Bool) :
    ((a.pops rd σ).map (fun p ↦ Mark.pop p fl) ++ kecM a).map Mark.erase =
      ((a.pops rd' σ').map (fun p ↦ Mark.pop p fl) ++ kecM a).map Mark.erase := by
  have h := congrArg (List.map fun p ↦ Mark.pop p fl) (pops_erase rd rd' σ σ' a)
  simp only [List.map_map] at h
  simp only [List.map_append, List.map_map]
  congr 1

theorem evML_erase {rd rd' : Reader} {σ σ' : Val} {Dk Dk' : ℕ → List Mark}
    (h : ∀ k, (Dk' k).map Mark.erase = (Dk k).map Mark.erase) :
    ∀ (n : ℕ) (es : List Ev), (evML rd' σ' Dk' n es).map Mark.erase = (evML rd σ Dk n es).map Mark.erase
  | _, [] => rfl
  | n, e :: es => by
    rw [evML, evML, List.map_append, List.map_append, evML_erase h _ es]
    congr 1
    cases e with
    | atom a => exact erase_atom rd' rd σ' σ a _
    | call => exact h n
    | inK | skip => rfl

mutual
/-- **Trees taking the same paths have the same marks**, but for their entries' words. -/
theorem marks_erase_twin {rd rd' : Reader} : ∀ (t t' : Tree), t.Twin (WalkEq P) t' →
    (t'.marks P rd').map Mark.erase = (t.marks P rd).map Mark.erase
  | .node f σ bufs kids, .node f' σ' bufs' kids', h => by
    rw [twin_node] at h
    obtain ⟨rfl, rfl, hs, hk⟩ := h
    rw [Tree.marks, Tree.marks, events_walkEq hs (bufs := bufs') (ks := kids)]
    exact evML_erase (fun i ↦ marksKids_erase_twin kids kids' hk i) 0 _
  | .phantom .., .phantom .., _ => by simp [Tree.marks]
  | .node .., .phantom .., h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., h => absurd h (by simp [Tree.Twin])

theorem marksKids_erase_twin {rd rd' : Reader} : ∀ (ks ks' : List Tree), Tree.TwinKids (WalkEq P) ks ks' → ∀ i,
    ((Tree.marksKids P rd' ks').getD i []).map Mark.erase = ((Tree.marksKids P rd ks).getD i []).map Mark.erase
  | [], [], _, _ => rfl
  | k :: ks, k' :: ks', h, 0 => by
    rw [twinKids_cons] at h
    simp only [Tree.marksKids, List.getD_cons_zero]
    exact marks_erase_twin k k' h.1
  | k :: ks, k' :: ks', h, i + 1 => by
    rw [twinKids_cons] at h
    simp only [Tree.marksKids, List.getD_cons_succ]
    exact marksKids_erase_twin ks ks' h.2 i
  | [], _ :: _, h, _ => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], h, _ => absurd h (by simp [Tree.TwinKids])
end

/-! ## The re-choices keep the paths -/

mutual
theorem twin_walkEq_refl : ∀ t : Tree, t.Twin (WalkEq P) t
  | .node f σ b ks => by rw [twin_node]; exact ⟨rfl, rfl, fun _ _ ↦ rfl, twinKids_walkEq_refl ks⟩
  | .phantom f σ => by rw [twin_phantom]; exact ⟨rfl, fun _ _ ↦ rfl⟩

theorem twinKids_walkEq_refl : ∀ ks : List Tree, Tree.TwinKids (WalkEq P) ks ks
  | [] => by rw [Tree.TwinKids]; trivial
  | k :: ks => by rw [twinKids_cons]; exact ⟨twin_walkEq_refl k, twinKids_walkEq_refl ks⟩
end

/-- **Re-choosing a tree's temporaries keeps its paths.** -/
theorem twin_retemp_self (hF : P.Fresh) {fs : FnId → ℕ} (ν : ℕ → FnId → Val → V → E) (t : Tree) (pos : ℕ × ℕ) :
    t.Twin (WalkEq P) (t.retemp P fs ν pos) := by
  have h := twin_retemp (P := P) (fs := fs) (ν := fun _ _ σ v ↦ σ v) (ν' := ν) (S := WalkEq P) (S' := WalkEq P)
    (fun fp f σ σ' hs fn hf ↦ by rw [walk_retemp hF hf, walk_retemp hF hf]; exact hs fn hf)
    (fun _ _ _ hs ↦ hs) t t pos (twin_walkEq_refl t)
  rwa [retemp_keep] at h

mutual
theorem twin_of_sameOff {tk : FnId → V → Bool} (hW : WalkOff P tk) :
    ∀ (t t' : Tree), t.SameOff tk t' → t.Twin (WalkEq P) t'
  | .node f σ b ks, .node f' σ' b' ks', h => by
    obtain ⟨rfl, rfl, hoff, hk⟩ := h
    rw [twin_node]
    exact ⟨rfl, rfl, fun fn hf ↦ hW _ fn σ σ' hf hoff, twinKids_of_sameOff hW ks ks' hk⟩
  | .phantom f σ, .phantom f' σ', h => by
    obtain ⟨rfl, hoff⟩ := h
    rw [twin_phantom]
    exact ⟨rfl, fun fn hf ↦ hW _ fn σ σ' hf hoff⟩
  | .node .., .phantom .., h => h.elim
  | .phantom .., .node .., h => h.elim

theorem twinKids_of_sameOff {tk : FnId → V → Bool} (hW : WalkOff P tk) :
    ∀ (ks ks' : List Tree), Tree.SameOffKids tk ks ks' → Tree.TwinKids (WalkEq P) ks ks'
  | [], [], _ => by rw [Tree.TwinKids]; trivial
  | k :: ks, k' :: ks', h => by
    rw [twinKids_cons]; exact ⟨twin_of_sameOff hW k k' h.1, twinKids_of_sameOff hW ks ks' h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
end

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover.Exec (Ctx)

@[expose] public section

/-- **The free entries of a tree**: each free occurrence's entry is the honest push its hint pops (`FreeEntsH`). -/
def FreeEnts (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) (rd : Reader) (d : KDec) : Prop :=
  FreeEntsH (Hints.honestPushes End.bytecode iv s w) t rd d

end

public section

theorem kecF_erase : ∀ M : List Mark, (M.map Mark.erase).filterMap Mark.kecF = M.filterMap Mark.kecF
  | [] => rfl
  | .pop .. :: M => by
    rw [List.map_cons, List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]; exact kecF_erase M
  | .kec _ :: M => by
    rw [List.map_cons, List.filterMap_cons_some (f := Mark.kecF) rfl, List.filterMap_cons_some (f := Mark.kecF) rfl,
      kecF_erase M]

theorem count_erase (S : String) : ∀ M : List Mark,
    ((((M.map Mark.erase).filterMap Mark.popF).map Prod.fst).filter (·.1 == S)).length =
      (((M.filterMap Mark.popF).map Prod.fst).filter (·.1 == S)).length
  | [] => rfl
  | .kec _ :: M => by
    rw [List.map_cons, List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]; exact count_erase S M
  | .pop p fl :: M => by
    have ih := count_erase S M
    rw [List.map_cons, List.filterMap_cons_some (f := Mark.popF) rfl, List.filterMap_cons_some (f := Mark.popF) rfl,
      List.map_cons, List.map_cons, List.filter_cons, List.filter_cons, show (erasePop p).1 = p.1 from rfl]
    split
    · rw [List.length_cons, List.length_cons, ih]
    · exact ih

/-- **Marks equal but for their entries' words have their hints at the same occurrences.** -/
theorem KfAt.of_erase {T T' : Tree} {rd rd' : Reader}
    (hE : (T'.marks coreProgram rd').map Mark.erase = (T.marks coreProgram rd).map Mark.erase) {j : ℕ} {S : String}
    {i : ℕ} (h : KfAt T rd j S i) : KfAt T' rd' j S i := by
  obtain ⟨M1, M2, fl, hM, hj, hi⟩ := h
  rw [hM, List.map_append, List.map_cons, List.map_cons] at hE
  obtain ⟨A, B, hAB, hA, hB⟩ := List.map_eq_append_iff.mp hE
  obtain ⟨x, B', rfl, hx, hB'⟩ := List.map_eq_cons_iff.mp hB
  obtain ⟨y, M2', rfl, hy, -⟩ := List.map_eq_cons_iff.mp hB'
  have ex : x = .pop (S, []) fl := by
    cases x with
    | pop p fl' =>
      simp only [Mark.erase, erasePop, Mark.pop.injEq, Prod.mk.injEq, List.map_nil, List.map_eq_nil_iff] at hx
      obtain ⟨⟨h1, h2⟩, rfl⟩ := hx
      rw [show p = (S, []) from Prod.ext h1 h2]
    | kec => simp [Mark.erase] at hx
  have ey : y = .kec true := by
    cases y with
    | pop => simp [Mark.erase] at hy
    | kec b => simpa [Mark.erase] using hy
  subst ex ey
  refine ⟨A, M2', fl, hAB, ?_, ?_⟩
  · rw [← kecF_erase, hA, kecF_erase, hj]
  · rw [← count_erase, hA, count_erase, hi]

/-- **Trees whose nodes take the same paths have the same entries and marks**, but for the marks' entries' words. -/
theorem same_of_twin {t t' : Tree} (h : t.Twin (WalkEq coreProgram) t') (rd rd' : Reader) :
    (∀ d, t'.kEnts coreProgram d = t.kEnts coreProgram d) ∧
      (t'.marks coreProgram rd').map Mark.erase = (t.marks coreProgram rd).map Mark.erase :=
  ⟨fun d ↦ kEnts_twin _ _ d h, marks_erase_twin _ _ h⟩

theorem same_trans {t t' t'' : Tree} (rd rd' rd'' : Reader)
    (h : (∀ d, t'.kEnts coreProgram d = t.kEnts coreProgram d) ∧
      (t'.marks coreProgram rd').map Mark.erase = (t.marks coreProgram rd).map Mark.erase)
    (h' : (∀ d, t''.kEnts coreProgram d = t'.kEnts coreProgram d) ∧
      (t''.marks coreProgram rd'').map Mark.erase = (t'.marks coreProgram rd').map Mark.erase) :
    (∀ d, t''.kEnts coreProgram d = t.kEnts coreProgram d) ∧
      (t''.marks coreProgram rd'').map Mark.erase = (t.marks coreProgram rd).map Mark.erase :=
  ⟨fun d ↦ (h'.1 d).trans (h.1 d), h'.2.trans h.2⟩

/-- **The re-tokened reference built from a tree** is the tree with its temporaries re-chosen twice, its token values,
then its temporaries re-chosen. -/
theorem refRetok_T (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) {κ : ℕ} (M : MemoryImage κ) :
    ∃ ν0 pos0 ν1 pos1 W ν2 pos2, (refRetok (refOf iv s w t M)).T =
      (((t.retemp coreProgram B2C.fs ν0 pos0).retemp coreProgram B2C.fs ν1 pos1).retok coreProgram guestTk W).retemp
        coreProgram B2C.fs ν2 pos2 :=
  ⟨_, _, _, _, _, _, _, rfl⟩

/-- **The re-tokened reference's entries and marks are the tree's**, but for the marks' entries' words. -/
theorem refRetok_same (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) {κ : ℕ}
    (M : MemoryImage κ) (rd rd' : Reader) :
    (∀ d, (refRetok (refOf iv s w t M)).T.kEnts coreProgram d = t.kEnts coreProgram d) ∧
      ((refRetok (refOf iv s w t M)).T.marks coreProgram rd').map Mark.erase =
        (t.marks coreProgram rd).map Mark.erase := by
  obtain ⟨ν0, pos0, ν1, pos1, W, ν2, pos2, hT⟩ := refRetok_T iv s w t M
  rw [hT]
  have tm := fun (ν : ℕ → FnId → Val → V → E) (u : Tree) (pos : ℕ × ℕ) ↦
    same_of_twin (twin_retemp_self coreProgram_fresh (fs := B2C.fs) ν u pos) rd rd
  have tk := fun (u : Tree) ↦ same_of_twin (twin_of_sameOff (walkOff_of_typed coreProgram_tokTyped) _ _
    (sameOff_retok (P := coreProgram) (tk := guestTk) (W := W) u)) rd rd
  have h3 := same_of_twin (twin_retemp_self coreProgram_fresh (fs := B2C.fs) ν2
    (((t.retemp coreProgram B2C.fs ν0 pos0).retemp coreProgram B2C.fs ν1 pos1).retok coreProgram guestTk W) pos2) rd rd'
  exact same_trans rd rd rd' (same_trans rd rd rd (same_trans rd rd rd (tm ν0 t pos0) (tm ν1 _ pos1)) (tk _)) h3

/-- **The reference's free occurrences take the entries their hints pop**, from the tree's free entries on the
reader of the memory it is built on. -/
theorem kfEnts_ref {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {t : Tree} {κ : ℕ} {M : MemoryImage κ}
    {d : KDec} (h : FreeEnts iv s w t (Reader.freeOf M.read) d) {C : Ctx}
    (hC : Prover.Exec.Ctx.of guestProgram (refRetok (refOf iv s w t M)).adv = .ok C) :
    ∀ j e, ((refRetok (refOf iv s w t M)).T.kEnts coreProgram d)[j]? = some (some e) →
      ∃ S i, KfAt (refRetok (refOf iv s w t M)).T (refRetok (refOf iv s w t M)).rd0 j S i ∧
        e = streamEntry C S i := by
  intro j e hj
  obtain ⟨hK, hM⟩ := refRetok_same iv s w t M (Reader.freeOf M.read) (refRetok (refOf iv s w t M)).rd0
  rw [hK] at hj
  obtain ⟨S, i, hk, hH⟩ := h j e hj
  refine ⟨S, i, hk.of_erase hM, ?_⟩
  rw [pushShape iv s w] at hH
  have hmem := List.mem_of_getElem? hH
  rw [List.mem_filter] at hmem
  have hC' : Prover.Exec.Ctx.of guestProgram (honestAdvice iv s w) = .ok C := hC
  rw [streamEntry, streams_guest hC' ⟨_, hmem.1, rfl⟩, Option.getD_some, List.getElem?_toArray, List.getElem?_map,
    hH]
  rfl

end

end LeanVM.Guest.EndExec
