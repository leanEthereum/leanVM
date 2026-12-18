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

set_option warningAsError false in
/-- **The commitments side by side**, from related caches: the same masks tried on both sides, the
real tree built beside the planted tree. -/
theorem Coupled.zkCommit {n r : Nat} (data : Vector K (2 ^ n)) :
    ∀ ms : List (Vector K (2 ^ (n + 2))),
    Coupled [] (Prover.Zk.commitH lazyOps.hash lazyOps.perm r data ms)
      (lazyCommit lazyOps (realPick n data) r ms) (CacheRel [])
      fun a b c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 a b := by
  -- TODO(ZK, WP-M1)
  sorry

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
