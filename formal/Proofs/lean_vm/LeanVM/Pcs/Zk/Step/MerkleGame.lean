module

public import LeanVM.Pcs.Zk.Step.MerkleFollows
public import LeanVM.Pcs.Zk.Stop.Program
public import LeanVM.Pcs.Zk.Alg.Layout

/-!
# The real game beside the Merkle-lazy game

`Coupled.game`: the real world with the stopped opening (`realWorldStopWith`) and the Merkle-lazy world on the honest table
(`lazyWorldWith`) give the same bit, from related caches, until the log turns bad.

The commitment (`Coupled.zkCommit`) plants a tree beside each tree built, one for each attempt,
and relates the committed tables (`CommitRel`); the opening (`Coupled.zkProve`) walks the prover's
script (`Coupled.walk`) and runs the verifier's run on the same proof.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {α γ δ : Type}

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

/-- The seed of an opening is a computation of `ZSpec`. -/
theorem isZ_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    IsZ (claimSeedWith lazyOps.perm shape commitment claim) :=
  ⟨claimSeedWith callPi shape commitment claim, by
    rw [lazyOps_perm]
    exact (claimSeedWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi shape commitment
      claim).symm⟩

/-- The verifier's folds are a computation of `ZSpec`. -/
theorem isZ_verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : IsZ (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof) :=
  ⟨verifyFoldsH callH callPi shape commitment claim proof, by
    rw [lazyOps_hash, lazyOps_perm]
    exact (verifyFoldsH_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callH callPi shape
      commitment claim proof).symm⟩

/-- The out-of-domain point has `n` coordinates. -/
theorem length_oodPointWith {shape : Shape} {root : Digest320} {point : List E}
    (h : point ∈ support (oodPointWith lazyOps.perm shape root)) : point.length = shape.n := by
  simpa using length_of_mem_support_mapM _ _ point h

/-- **The same computation of `ZSpec` on both sides, then both sides**, as `Coupled.bindZ`, the
possible values of the computation known. -/
theorem Coupled.bindZ_mem {e : List Bytes} {X : OracleComp LSpec α} (hX : IsZ X)
    {f : α → OracleComp LSpec γ} {g : α → OracleComp LSpec δ}
    {I : RomCache → List LazyEvent → Prop}
    (hI : ∀ c c' l l', c ≤ c' → l <+: l' → I c l → I c' l')
    {post : γ → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h : ∀ a ∈ support X, Coupled e (f a) (g a) (fun c s ↦ CacheRel e c s ∧ I c s.2) post) :
    Coupled e (X >>= f) (X >>= g) (fun c s ↦ CacheRel e c s ∧ I c s.2) post := by
  refine Coupled.bind' ((Coupled.ofZ hX e).frame hX hI).of_support fun a b ↦ ?_
  refine Coupled.of_pre (P := a = b ∧ b ∈ support X) (fun c s h ↦ ⟨h.1.1.1, h.2⟩) ?_
  rintro ⟨rfl, hb⟩
  exact (h a hb).mono (fun c s h ↦ ⟨h.1.1.2, h.1.2⟩) fun _ _ _ _ h ↦ h

/-- The value of the layout's table at its point is the data's value at the data's point, on at
least five variables. -/
theorem multilinearEval_table_point' {n : Nat} (h5 : 5 ≤ n) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (p : Vector E n) :
    multilinearEval ((Zk.table data masks).toList.map ofK) (Zk.point p).toList =
      multilinearEval (data.toList.map ofK) p.toList := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by omega⟩
  exact multilinearEval_table_point data masks p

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
              (∀ d ∈ leafContents height word, Pending [] s.2 d ∧ c (.inl (hKey d)) = none) ∧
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

/-- **The openings side by side**: from related caches and the commitments related, the same proof
and the caches related. -/
theorem Coupled.zkProve {n r : Nat} (hz : ZkValid n r) (data : Vector K (2 ^ n))
    (cm : Committed ⟨n + 2, r⟩) (lc : LazyCommitted n) (p : Vector E n) :
    Coupled [] (zkProveStopH lazyOps.hash lazyOps.perm cm p proverFuel)
      (lazyProve lazyOps (realPick n data) r lc p
        (multilinearEval (data.toList.map ofK) p.toList))
      (fun c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 (some cm) (some lc))
      fun proof res c s ↦ proof = res.1 ∧ CacheRel [] c s := by
  refine Coupled.of_pre (P := cm.words = Zk.table data lc.masks ∧
      cm.commitment = lc.commitment ∧ ∃ first rest, ladder (n + 2) r = some (first :: rest) ∧
        cm.tree = ⟨levelHeight (n + 2) first.whir,
          stackWordFast (n + 2) r (Zk.table data lc.masks).toArray, lc.levels⟩)
    (fun c s h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2.imp fun first h ↦ h.imp fun rest h ↦ ⟨h.1, h.2.1⟩⟩) ?_
  rintro ⟨hw, hcomm, first, rest, hl, htree⟩
  refine Coupled.mono (pre := fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 cm.tree) ?_
    (fun c s h ↦ ⟨h.1, by obtain ⟨-, -, f, r, -, -, hT⟩ := h.2; exact hT⟩) fun _ _ _ _ h ↦ h
  unfold zkProveStopH lazyProve
  by_cases hh : (!Zk.hides p) = true
  · simp only [hh, ↓reduceIte]
    exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    unfold proveStopH
    dsimp only
    simp only [hl, bind_assoc]
    have h5 : 5 ≤ n := by
      have := hz.2
      simp only [minVariables] at this
      omega
    have hv : cm.claimAt (Zk.point p) =
        ⟨Zk.point p, multilinearEval (data.toList.map ofK) p.toList⟩ := by
      unfold Committed.claimAt
      rw [hw, multilinearEval_table_point' h5]
    rw [hv, hw, hcomm, htree]
    simp only [realPick, List.head?_cons, Option.map_some, Option.getD_some]
    refine Coupled.bindZ_mem (isZ_oodPoint _ _) (I := fun c l ↦ TreesOK c l
      ⟨levelHeight (n + 2) first.whir, stackWordFast (n + 2) r (Zk.table data lc.masks).toArray,
        lc.levels⟩) TreesOK.mono fun oodPoint hood ↦ ?_
    refine Coupled.bindZ (isZ_claimSeed _ _ _) TreesOK.mono fun seed ↦ ?_
    have hF := weakFollows_stopScript _ _ 1 Whir.initialFold _
      (proveWhir_weakFollows (shape := ⟨n + 2, r⟩) hz.1 hl (Zk.table data lc.masks)
        (Zk.point p).toList oodPoint (by simp) (length_oodPointWith hood)
        (multilinearEval (data.toList.map ofK) p.toList) lc.commitment.oodValue)
    have hwalk := Coupled.walk proverFuel (fun _ ↦ ((0 : ℕ), ([] : List ℕ)))
      (stopScript 1 Whir.initialFold
        (proveWhir (first :: rest) (n + 2) (Zk.table data lc.masks).toArray (Zk.point p).toList
          oodPoint))
      (⟨levelHeight (n + 2) first.whir, stackWordFast (n + 2) r (Zk.table data lc.masks).toArray,
        lc.levels⟩, (⟨n + 2, r⟩ : Shape).lanes)
      (stopInK 1 Whir.initialFold
        (verifyWhir (first :: rest) (n + 2) (Zk.point p).toList
          (multilinearEval (data.toList.map ofK) p.toList) oodPoint lc.commitment.oodValue))
      ⟨seed, [], none⟩ [] [] [] [] (by simpa using hF)
    refine Coupled.bind' (mid := fun rb res c s ↦ CacheRel [] c s ∧ res.2.proof = rb)
      (hwalk.mono (fun c s h ↦ h) fun r res c s h ↦ ⟨h.1, by simpa using h.2⟩) fun rb res ↦ ?_
    refine Coupled.of_pre (P := res.2.proof = rb) (fun c s h ↦ h.2) fun hproof ↦ ?_
    rw [hproof]
    cases rb with
    | none => exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
    | some proof =>
      refine (Coupled.bindZ (isZ_verifyFoldsH _ _ _ _) (I := fun _ _ ↦ True)
        (fun _ _ _ _ _ _ _ ↦ trivial) fun folds ↦ ?_).mono (fun c s h ↦ ⟨h.1, trivial⟩)
        fun _ _ _ _ h ↦ h
      rcases folds with _ | folds
      · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
      · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩

/-- **The real game beside the Merkle-lazy game**: from related caches, the same bit; or the log
turns bad. -/
theorem Coupled.game (distinguisher : ZeroKnowledgeDistinguisher) :
    Coupled [] (realWorldStopWith lazyOps.hash lazyOps.perm lazyOps.lift distinguisher)
      (lazyWorldWith lazyOps false realPick distinguisher) (CacheRel [])
      fun b r _ _ ↦ b = r := by
  unfold realWorldStopWith lazyWorldWith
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
