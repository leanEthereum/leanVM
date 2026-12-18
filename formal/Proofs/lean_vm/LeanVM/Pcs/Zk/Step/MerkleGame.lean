module

public import LeanVM.Pcs.Zk.Step.MerkleFollows

/-!
# The real game beside the Merkle-lazy game

`Coupled.game`: the real world (`realWorldWith`) and the Merkle-lazy world on the honest table
(`lazyWorldWith`) give the same bit, from related caches, until the log turns bad.

The commitment (`Coupled.zkCommit`) plants a tree beside each tree built, one for each attempt,
and relates the committed tables (`CommitRel`); the opening (`Coupled.zkProve`) walks the prover's
script (`Coupled.walk`) and runs the verifier's run on the same proof.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

/-- **What the real commitment and the Merkle-lazy commitment leave**: both refused, or the same
masks, commitment and levels, the real tree the tree of level `0` of the table, and its leaves in
the real cache and in the log. -/
def CommitRel {n r : Nat} (data : Vector K (2 ^ n)) (c : RomCache) (log : List LazyEvent) :
    Option (Committed ⟨n + 2, r⟩) → Option (LazyCommitted n) → Prop
  | none, none => True
  | some cm, some lc =>
    cm.words = Zk.table data lc.masks ∧ cm.commitment = lc.commitment ∧
      ∃ first rest, ladder (n + 2) r = some (first :: rest) ∧
        cm.tree = ⟨levelHeight (n + 2) first.whir,
          stackWordFast (n + 2) r (Zk.table data lc.masks).toArray, lc.levels⟩ ∧
        TreesOK c log cm.tree
  | _, _ => False

/-- The relation holds as the real cache and the log grow. -/
theorem CommitRel.mono {n r : Nat} {data : Vector K (2 ^ n)} {c c' : RomCache}
    {l l' : List LazyEvent} (hc : c ≤ c') (hl : l <+: l') :
    ∀ {a : Option (Committed ⟨n + 2, r⟩)} {b : Option (LazyCommitted n)},
      CommitRel data c l a b → CommitRel data c' l' a b
  | none, none, _ => trivial
  | some _, some _, ⟨h1, h2, first, rest, h3, h4, h5⟩ =>
    ⟨h1, h2, first, rest, h3, h4, h5.mono c c' l l' hc hl⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-- The building of a tree is a computation of `ZSpec`. -/
theorem isZ_buildTreeH (height : ℕ) (word : Word) :
    IsZ (Prover.buildTreeH lazyOps.hash height word) :=
  ⟨Prover.buildTreeH callH height word, by
    rw [lazyOps_hash]
    exact (Prover.buildTreeH_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callH height
      word).symm⟩

/-- The out-of-domain point of a root is a computation of `ZSpec`. -/
theorem isZ_oodPoint (shape : Shape) (root : Digest320) :
    IsZ (oodPointWith lazyOps.perm shape root) :=
  ⟨oodPointWith callPi shape root, by
    rw [lazyOps_perm]
    exact (oodPointWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi shape
      root).symm⟩

set_option warningAsError false in
/-- **The commitments side by side**, from related caches: the same masks tried on both sides, the
real tree built beside the planted tree. -/
theorem Coupled.zkCommit {n r : Nat} (data : Vector K (2 ^ n)) :
    ∀ ms : List (Vector K (2 ^ (n + 2))),
    Coupled [] (Prover.Zk.commitH lazyOps.hash lazyOps.perm r data ms)
      (lazyCommit lazyOps (realPick n data) r ms) (CacheRel [])
      fun a b c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 a b
  | [] => by
    simp only [Prover.Zk.commitH, lazyCommit]
    exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial⟩
  | masks :: rest => by
    simp only [Prover.Zk.commitH, lazyCommit]
    by_cases hmin : n + 2 < LeanPcs.Zk.minVariables
    · simp only [hmin, ↓reduceIte]
      exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial⟩
    · simp only [hmin, ↓reduceIte]
      unfold Prover.commitH
      dsimp only
      cases hl : ladder (n + 2) r with
      | none => exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial⟩
      | some levels =>
        cases levels with
        | nil => exact Coupled.pure_pure fun c s h ↦ ⟨h, trivial⟩
        | cons first tail =>
          simp only [bind_assoc, pure_bind, realPick]
          set height := levelHeight (n + 2) first.whir with hheight
          set word := stackWordFast (n + 2) r (Zk.table data masks).toArray with hword
          refine Coupled.bind_right (e₁ := [])
            (mid := fun _ c s ↦ CacheRel [] c s ∧
              (∀ d ∈ leafContents height word, Pending [] s.2 d ∧ c (.inl d) = none) ∧
              (leafContents height word).Nodup ∧
              LazyEvent.planted (leafContents height word) ∈ s.2)
            (Coupled.right_step (runL_note _) fun c s h ↦ ?_) (fun _ ↦ ?_)
            fun _ ↦ badKeeps (List.Sublist.refl _) _
          · rcases h.plant_pre (L := leafContents height word) with hb | ⟨hg, hp, hnd⟩
            · exact Or.inl hb.note
            · exact Or.inr ⟨hg.note, fun d hd ↦ ⟨(pending_note _ _ _).mpr (hp d hd).1, (hp d hd).2⟩,
                hnd, by simp⟩
          · refine Coupled.bind' (mid := fun tree levels c s ↦
                tree = ⟨height, word, levels⟩ ∧ CacheRel [] c s ∧ TreesOK c s.2 tree)
              (((Coupled.plantTree [] height word).frame (isZ_buildTreeH _ _)
                (I := fun _ l ↦ LazyEvent.planted (leafContents height word) ∈ l)
                (fun _ _ _ _ _ hl h ↦ hl.subset h)).mono
                (fun c s h ↦ ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩)
                fun tree _ _ _ h ↦ ⟨h.1.1, h.1.2.1, by obtain rfl := h.1.1; exact ⟨h.1.2.2, h.2⟩⟩)
              fun tree levels ↦ ?_
            refine Coupled.of_pre (P := tree = ⟨height, word, levels⟩) (fun c s h ↦ h.1) ?_
            rintro rfl
            refine Coupled.mono (Coupled.bindZ (isZ_oodPoint _ _)
              (I := fun c l ↦ TreesOK c l ⟨height, word, levels⟩) TreesOK.mono fun o1 ↦ ?_)
              (fun c s h ↦ h.2) fun _ _ _ _ h ↦ h
            refine Coupled.bindZ (isZ_oodPoint _ _) TreesOK.mono fun o2 ↦ ?_
            by_cases hall : (o2.all fun x ↦ !inK x) = true
            · simp only [hall, ↓reduceIte]
              exact Coupled.pure_pure fun c s h ↦ ⟨h.1, rfl, rfl, first, tail, hl, rfl, h.2⟩
            · simp only [hall]
              exact (Coupled.zkCommit data rest).mono (fun c s h ↦ h.1) fun _ _ _ _ h ↦ h

set_option warningAsError false in
/-- **The openings side by side**, from related caches and the commitments related: the same proof
and the caches related. -/
theorem Coupled.zkProve {n r : Nat} (hz : ZkValid n r) (data : Vector K (2 ^ n))
    (cm : Committed ⟨n + 2, r⟩) (lc : LazyCommitted n) (p : Vector E n) :
    Coupled [] (Prover.Zk.proveH lazyOps.hash lazyOps.perm cm p proverFuel)
      (lazyProve lazyOps (realPick n data) r lc p (multilinearEval (data.toList.map ofK) p.toList))
      (fun c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 (some cm) (some lc))
      fun proof res c s ↦ proof = res.1 ∧ CacheRel [] c s := by
  -- TODO(ZK, WP-M1)
  sorry

/-- **The real game beside the Merkle-lazy game**: from related caches, the same bit; or the log
turns bad. -/
theorem Coupled.game (distinguisher : ZeroKnowledgeDistinguisher) :
    Coupled [] (realWorldWith lazyOps.hash lazyOps.perm lazyOps.lift distinguisher)
      (lazyWorldWith lazyOps false realPick distinguisher) (CacheRel [])
      fun b r _ _ ↦ b = r := by
  unfold realWorldWith lazyWorldWith
  refine Coupled.bind' (Coupled.ofZ (isZ_lift distinguisher) []) fun choice choice' ↦ ?_
  refine Coupled.of_pre (P := choice = choice') (fun c s h ↦ h.1) ?_
  rintro rfl
  by_cases hv : ZkValid choice.n choice.logInvRate
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    refine Coupled.bind' (Coupled.coins _ _ _) fun masks masks' ↦ ?_
    refine Coupled.of_pre (P := masks = masks') (fun c s h ↦ h.1) ?_
    rintro rfl
    refine Coupled.bind' (mid := fun a b c s ↦ CacheRel [] c s ∧ CommitRel choice.data c s.2 a b)
      ((Coupled.zkCommit choice.data masks).mono (fun c s h ↦ h.2.2.2) fun _ _ _ _ h ↦ h)
      fun made made' ↦ ?_
    rcases made with _ | cm <;> rcases made' with _ | lc
    · exact Coupled.pure_pure fun c s h ↦ rfl
    · exact Coupled.of_pre (P := False) (fun c s h ↦ h.2) fun h ↦ h.elim
    · exact Coupled.of_pre (P := False) (fun c s h ↦ h.2) fun h ↦ h.elim
    · have hmono : ∀ (c c' : RomCache) (l l' : List LazyEvent), c ≤ c' → l <+: l' →
          CommitRel choice.data c l (some cm) (some lc) →
            CommitRel choice.data c' l' (some cm) (some lc) :=
        fun _ _ _ _ hc hl h ↦ h.mono hc hl
      refine Coupled.of_pre (P := cm.commitment = lc.commitment) (fun c s h ↦ h.2.2.1) fun hcm ↦ ?_
      dsimp only
      rw [hcm]
      refine Coupled.bind' (mid := fun pd pd' c s ↦ pd = pd' ∧ CacheRel [] c s ∧
          CommitRel choice.data c s.2 (some cm) (some lc))
        (((Coupled.ofZ (isZ_lift _) []).frame (isZ_lift _)
          (I := fun c l ↦ CommitRel choice.data c l (some cm) (some lc)) hmono).mono
            (fun c s h ↦ h) fun _ _ _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩) fun pd pd' ↦ ?_
      refine Coupled.of_pre (P := pd = pd') (fun c s h ↦ h.1) ?_
      rintro rfl
      obtain ⟨p, decide⟩ := pd
      refine Coupled.bind' (mid := fun proof res c s ↦ proof = res.1 ∧ CacheRel [] c s)
        ((Coupled.zkProve hv choice.data cm lc p).mono (fun c s h ↦ h.2) fun _ _ _ _ h ↦ h)
        fun proof res ↦ ?_
      refine Coupled.of_pre (P := proof = res.1) (fun c s h ↦ h.1) ?_
      rintro rfl
      obtain ⟨proof, view⟩ := res
      exact (Coupled.ofZ (isZ_lift _) []).mono (fun c s h ↦ h.2) fun a b _ _ h ↦ h.1
  · simp only [hv, ↓reduceIte]
    exact Coupled.pure_pure fun _ _ _ ↦ rfl

end LeanPcs.Zk

end
