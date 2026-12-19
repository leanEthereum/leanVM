module

public import LeanVM.Pcs.Zk.Step.MerkleCoupled

/-!
# The prover's run beside the Merkle-lazy run of its moves

`Coupled.walk`: the real run of a script against the verifier's program (`runFromH`) and the
Merkle-lazy run of the script's moves (`driveLazy`) give the same proof, the caches staying
related, until the log turns bad. By induction on the script, a move at a time: a commitment
builds its tree in both runs, and an opening of the planted tree programs `H` at the opened
leaves (`Coupled.programLeaves`), whose digests the real cache holds (`TreesOK`).

The real run goes on with the verifier's program when the script stops following it, and the
Merkle-lazy run stops: the two agree when the script follows the program until the program
returns or fails (`WeakFollows`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural findNonceBelow_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

variable {α β γ δ : Type}

/-! ## A script that follows a program until the program ends -/

/-- **The script follows the program until the program ends**, from the committed matrices `cs`,
each with its height: while the program neither returns nor fails, the script's next move is the
program's next step, an opening at the rows of the committed matrix. -/
def WeakFollows {A B : Type} : Script B → VerifierProgram A → List (ℕ × Word) → Prop
  | _, .ret _, _ => True
  | _, .fail, _ => True
  | .send x k, .read k', cs => WeakFollows k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, WeakFollows (k c) (k' c) cs
  | .grind k, .grind _ k', cs => WeakFollows k k' cs
  | .commit W k, .commit height _ _ k', cs => WeakFollows k k' (cs ++ [(height, W)])
  | .query k, .query i ps k', cs => ∀ C, cs[i]? = some C →
    WeakFollows (k (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) (k' (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) cs
  | _, _, _ => False

/-! ## More coupling rules -/

namespace Coupled

variable {e e₁ e₂ : List Bytes} {X : OracleComp LSpec α} {Y : OracleComp LSpec β}
  {pre : RomCache → RomCache × List LazyEvent → Prop}
  {post : α → β → RomCache → RomCache × List LazyEvent → Prop}

/-- The value of the real side mapped. -/
theorem map_left (h : Coupled e X Y pre post) (f : α → γ)
    {post' : γ → β → RomCache → RomCache × List LazyEvent → Prop}
    (hpost : ∀ a b c s, post a b c s → post' (f a) b c s) :
    Coupled e (X >>= fun a ↦ pure (f a)) Y pre post' := by
  have := Coupled.bind' h fun a b ↦
    Coupled.pure_pure (e := e) (a := f a) (b := b) (post := post') (hpost a b)
  rwa [bind_pure] at this

/-- A step of the logged run alone, then both sides. -/
theorem bind_right {X : OracleComp LSpec α} {Y : OracleComp LSpec β}
    {g : β → OracleComp LSpec δ} {mid : β → RomCache → RomCache × List LazyEvent → Prop}
    {post : α → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h₁ : Coupled e₁ (pure ()) Y pre fun _ b ↦ mid b) (h₂ : ∀ b, Coupled e₂ X (g b) (mid b) post)
    (hbad : ∀ b, BadKeeps e₁ e₂ (g b)) : Coupled e₂ X (Y >>= g) pre post := by
  have := Coupled.bind h₁ (fun _ b ↦ h₂ b) hbad
  rwa [pure_bind] at this

/-- **The same computation of `ZSpec` on both sides, then both sides**, a fact of the real cache
and of the log that stays as they grow kept. -/
theorem bindZ {X : OracleComp LSpec α} (hX : IsZ X) {f : α → OracleComp LSpec γ}
    {g : α → OracleComp LSpec δ} {I : RomCache → List LazyEvent → Prop}
    (hI : ∀ c c' l l', c ≤ c' → l <+: l' → I c l → I c' l')
    {post : γ → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h : ∀ a, Coupled e (f a) (g a) (fun c s ↦ CacheRel e c s ∧ I c s.2) post) :
    Coupled e (X >>= f) (X >>= g) (fun c s ↦ CacheRel e c s ∧ I c s.2) post := by
  refine Coupled.bind' ((Coupled.ofZ hX e).frame hX hI) fun a b ↦ ?_
  refine Coupled.of_pre (P := a = b) (fun c s h ↦ h.1.1) fun hab ↦ ?_
  subst hab
  exact (h a).mono (fun c s h ↦ ⟨h.1.2, h.2⟩) fun _ _ _ _ h ↦ h

end Coupled

/-! ## Computations of `ZSpec` of the run -/

/-- An absorption is a computation of `ZSpec`. -/
theorem isZ_absorb (sp : Sponge) (x : E) (t : ℕ) : IsZ (absorb lazyOps.perm sp x t) :=
  ⟨absorb callPi sp x t, by
    rw [lazyOps_perm]
    exact (absorb_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi sp x t).symm⟩

/-- A squeeze is a computation of `ZSpec`. -/
theorem isZ_squeeze (sp : Sponge) : IsZ (squeeze lazyOps.perm sp) :=
  ⟨squeeze callPi sp, by
    rw [lazyOps_perm]
    exact (squeeze_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi sp).symm⟩

/-- The absorption of a nonce is a computation of `ZSpec`. -/
theorem isZ_absorbNonce (sp : Sponge) (x : E) : IsZ (absorbNonce lazyOps.perm sp x) :=
  ⟨absorbNonce callPi sp x, by
    rw [lazyOps_perm]
    exact (absorbNonce_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi sp x).symm⟩

/-- A proof-of-work search is a computation of `ZSpec`. -/
theorem isZ_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    IsZ (findNonceBelow lazyOps.perm bits sp fuel) :=
  ⟨findNonceBelow callPi bits sp fuel, by
    rw [lazyOps_perm]
    exact (findNonceBelow_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callPi bits sp
      fuel).symm⟩

/-- The levels of the tree of a matrix. -/
def treeLevels {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (height : ℕ) (word : Word) :
    M (Array (Array Digest320)) := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ hashLeafH H (word x)
  let levels ← Prover.levelsH H height leaves
  pure levels.toArray

/-- The tree of a matrix is its levels, with the matrix. -/
theorem buildTreeH_eq {M : Type → Type} [Monad M] [LawfulMonad M] (H : Bytes → M Digest320)
    (height : ℕ) (word : Word) :
    Prover.buildTreeH H height word =
      (fun levels ↦ (⟨height, word, levels⟩ : LeanPcs.Prover.Tree)) <$> treeLevels H height word := by
  simp [Prover.buildTreeH, treeLevels, map_eq_bind_pure_comp]

/-- The levels of the tree of a matrix are a computation of `ZSpec`. -/
theorem isZ_treeLevels (height : ℕ) (word : Word) : IsZ (treeLevels lazyOps.hash height word) := by
  unfold treeLevels
  refine IsZ.bind ?_ fun leaves ↦ (isZ_levelsH height leaves).bind fun levels ↦ IsZ.pure _
  rw [Array.mapM_eq_mapM_toList]
  exact (IsZ.mapM _ fun x ↦ isZ_hash _).map _

/-! ## The Merkle-lazy environment, a move at a time -/

section Lazy

variable {A : Type} (fuel : ℕ) (fallback : History → ℕ × List ℕ)

/-- Once the script's moves count no more, a move changes nothing but the history. -/
theorem driveLazy_stopped (q : Move Word) (d : LazyDriver A) (h : d.stopped = true) :
    ∃ (r : q.Answer) (heard : History), (driveLazy lazyOps fuel fallback q).run d =
      pure (r, { d with heard := heard }) := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  subst h
  cases q <;> exact ⟨_, _, rfl⟩

/-- Once the script's moves count no more, the script changes nothing but the history. -/
theorem interp_driveLazy_stopped (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A)
    (h : d.stopped = true) :
    ∃ (a : α) (heard : History), (c.interp (driveLazy lazyOps fuel fallback)).run d =
      pure (a, { d with heard := heard }) := by
  induction c generalizing d with
  | pure a => exact ⟨a, d.heard, rfl⟩
  | query q k ih =>
    obtain ⟨r, heard, hr⟩ := driveLazy_stopped fuel fallback q d h
    obtain ⟨a, heard', ha⟩ := ih r { d with heard := heard } h
    exact ⟨a, heard', by rw [Rpm.Free.interp, StateT.run_bind, hr, pure_bind, ha]⟩

/-- A move at a program that has ended stops the script's moves from counting. -/
theorem driveLazy_done (q : Move Word) (d : LazyDriver A)
    (h : (∃ a, d.program = .ret a) ∨ d.program = .fail) :
    ∃ (r : q.Answer) (heard : History), (driveLazy lazyOps fuel fallback q).run d =
      pure (r, { d with heard := heard, stopped := true }) := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  rcases h with ⟨a, rfl⟩ | rfl <;> cases q <;> cases stopped <;> cases awaiting <;>
    exact ⟨_, _, rfl⟩

/-- At a program that has ended, the script changes nothing but the history, and its moves count
no more. -/
theorem interp_driveLazy_done (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A)
    (h : (∃ a, d.program = .ret a) ∨ d.program = .fail) :
    ∃ (a : α) (d' : LazyDriver A), (c.interp (driveLazy lazyOps fuel fallback)).run d =
      pure (a, d') ∧ d'.proof = d.proof := by
  cases c with
  | pure a => exact ⟨a, d, rfl, rfl⟩
  | query q k =>
    obtain ⟨r, heard, hr⟩ := driveLazy_done fuel fallback q d h
    obtain ⟨a, heard', ha⟩ := interp_driveLazy_stopped fuel fallback (k r)
      { d with heard := heard, stopped := true } rfl
    refine ⟨a, { d with heard := heard', stopped := true }, ?_, rfl⟩
    rw [Rpm.Free.interp, StateT.run_bind, hr, pure_bind, ha]

/-- A scalar sent at a program that reads: absorbed. -/
theorem driveLazy_send (x : E) (k' : E → VerifierProgram A) (sp : Sponge)
    (trees : List (Tree × ℕ)) (front back : Bytes) (heard : History) :
    (driveLazy lazyOps fuel fallback (.send x)).run
        ⟨.read k', sp, trees, front, back, heard, false, false, false⟩ =
      (absorb lazyOps.perm sp x dsObserve >>= fun sponge ↦
        pure ((), LazyDriver.hear ⟨k' x, sponge, trees, front ++ x.toBytes, back, heard, false,
          false, false⟩ (.send x) ()) :
        OracleComp LSpec (Move.Answer (Move.send x : Move Word) × LazyDriver A)) := rfl

/-- A challenge asked at a program that samples: squeezed. -/
theorem driveLazy_sample (k' : E → VerifierProgram A) (sp : Sponge) (trees : List (Tree × ℕ))
    (front back : Bytes) (heard : History) :
    (driveLazy lazyOps fuel fallback .sample).run
        ⟨.sample k', sp, trees, front, back, heard, false, false, false⟩ =
      (squeeze lazyOps.perm sp >>= fun p ↦
        pure (p.1, LazyDriver.hear ⟨k' p.1, p.2, trees, front, back, heard, false, false, false⟩
          .sample p.1) :
        OracleComp LSpec (Move.Answer (Move.sample : Move Word) × LazyDriver A)) := rfl

/-- A proof of work at a program that asks one: the nonce searched and absorbed, or the run
failed. -/
theorem driveLazy_grind (bits : ℕ) (k' : VerifierProgram A) (sp : Sponge)
    (trees : List (Tree × ℕ)) (front back : Bytes) (heard : History) :
    (driveLazy lazyOps fuel fallback .grind).run
        ⟨.grind bits k', sp, trees, front, back, heard, false, false, false⟩ =
      (findNonceBelow lazyOps.perm bits sp fuel >>= fun r ↦ match r with
        | none => pure ((), LazyDriver.hear ⟨.grind bits k', sp, trees, front, back, heard, false,
            true, true⟩ .grind ())
        | some n => absorbNonce lazyOps.perm sp n >>= fun p ↦
          pure ((), LazyDriver.hear ⟨k', p.2, trees, front ++ n.toBytes, back, heard, false, false,
            false⟩ .grind ()) :
        OracleComp LSpec (Move.Answer (Move.grind : Move Word) × LazyDriver A)) := rfl

/-- A matrix committed at a program that reads a commitment: its tree built, its root absorbed. -/
theorem driveLazy_commit (word : Word) (height width row : ℕ) (k' : VerifierProgram A)
    (sp : Sponge) (trees : List (Tree × ℕ)) (front back : Bytes) (heard : History) :
    (driveLazy lazyOps fuel fallback (.commit word)).run
        ⟨.commit height width row k', sp, trees, front, back, heard, false, false, false⟩ =
      (Prover.buildTreeH lazyOps.hash height word >>= fun tree ↦
        absorb lazyOps.perm sp (rootScalars tree.root).1 dsObserve >>= fun sp0 ↦
        absorb lazyOps.perm sp0 (rootScalars tree.root).2 dsObserve >>= fun sp1 ↦
        pure ((), LazyDriver.hear ⟨k', sp1, trees ++ [(tree, row)],
          front ++ ((rootScalars tree.root).1.toBytes ++ (rootScalars tree.root).2.toBytes), back,
          heard, false, false, false⟩ (.commit word) ()) :
        OracleComp LSpec (Move.Answer (Move.commit word) × LazyDriver A)) := rfl

/-- An opening of a missing commitment stops the script's moves from counting. -/
theorem driveLazy_query_none (i : ℕ) (ps : List ℕ) (k' : List (List K) → VerifierProgram A)
    (sp : Sponge) (trees : List (Tree × ℕ)) (front back : Bytes) (heard : History)
    (h : trees[i]? = none) :
    (driveLazy lazyOps fuel fallback .query).run
        ⟨.query i ps k', sp, trees, front, back, heard, false, false, false⟩ =
      (pure (fallback heard, LazyDriver.hear ⟨.query i ps k', sp, trees, front, back,
          heard, false, true, false⟩ .query (fallback heard)) :
        OracleComp LSpec (Move.Answer (Move.query : Move Word) × LazyDriver A)) := by
  simp only [driveLazy, StateT.run, h]
  rfl

/-- An opening asked at a program that opens: the positions named, the rows awaited. -/
theorem driveLazy_query_some (i : ℕ) (ps : List ℕ) (k' : List (List K) → VerifierProgram A)
    (sp : Sponge) (trees : List (Tree × ℕ)) (front back : Bytes) (heard : History) (tree : Tree)
    (row : ℕ) (h : trees[i]? = some (tree, row)) :
    (driveLazy lazyOps fuel fallback .query).run
        ⟨.query i ps k', sp, trees, front, back, heard, false, false, false⟩ =
      (pure ((i, ps.map (· % 2 ^ tree.height)), ⟨.query i ps k', sp,
          trees, front, back, heard ++ [⟨.query, (i, ps.map (· % 2 ^ tree.height))⟩], true, false,
          false⟩) :
        OracleComp LSpec (Move.Answer (Move.query : Move Word) × LazyDriver A)) := by
  simp only [driveLazy, StateT.run, h]
  rfl

/-- The rows sent at an awaited opening: `H` programmed at each if it is the planted tree's, the
opening's bytes kept. -/
theorem driveLazy_rows (opened : List (List K)) (i : ℕ) (ps : List ℕ)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge)
    (trees : List (Tree × ℕ)) (front back : Bytes) (heard : History) (tree : Tree) (row : ℕ)
    (h : trees[i]? = some (tree, row)) :
    (driveLazy lazyOps fuel fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, false⟩ =
      ((if i = 0 then
          ((ps.map (· % 2 ^ tree.height)).zip opened).forM fun p ↦
            lazyOps.program (p.2.flatMap K.toBytes) ((tree.levels.getD 0 #[]).getD p.1 default)
        else pure ()) >>=
        fun _ ↦ pure ((), LazyDriver.hear ⟨k' opened, sp, trees, front,
          Tree.openingBytes { tree with word := fun x ↦
            ((((ps.map (· % 2 ^ tree.height)).zip opened).lookup x).getD []) } row ps ++
              back, heard, false, false, false⟩ (.rows opened) ()) :
        OracleComp LSpec (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  by_cases hi : i = 0
  · subst hi
    simp [driveLazy, StateT.run, h]
  · simp [driveLazy, StateT.run, h, hi]

end Lazy

/-! ## The trees of the real run -/

/-- **The planted tree of the real run is in the real cache and in the log**: the real cache holds
the leaf digests of the tree, and the log records its leaves. -/
def TreesOK (c : RomCache) (log : List LazyEvent) (t : Tree) : Prop :=
  LeavesIn c t.height t.word t.levels ∧ LazyEvent.planted (leafContents t.height t.word) ∈ log

/-- The planted tree stays in the real cache and in the log as these grow. -/
theorem TreesOK.mono {t : Tree} (c c' : RomCache) (l l' : List LazyEvent)
    (hc : c ≤ c') (hl : l <+: l') (h : TreesOK c l t) : TreesOK c' l' t :=
  ⟨h.1.mono hc, hl.subset h.2⟩

/-- The trees of the Merkle-lazy run: those of the real run, the matrix of the planted tree
unknown. -/
def eraseTrees (t : Tree × ℕ) (rest : List (Tree × ℕ)) : List (Tree × ℕ) :=
  (⟨t.1.height, fun _ ↦ [], t.1.levels⟩, t.2) :: rest

/-- A list zipped with its image is looked up at an entry: the entry's image. -/
theorem lookup_zip_map {β : Type} (f : ℕ → β) : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs →
    (xs.zip (xs.map f)).lookup x = some (f x)
  | y :: ys, x, hx => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (x == y) = false := by simpa using hxy
      rw [this]
      exact lookup_zip_map f ys x (by simpa [hxy] using hx)

/-- The opening of a tree reads its matrix at the opened rows only. -/
theorem openingBytes_congr (height : ℕ) (levels : Array (Array Digest320)) (word word' : Word)
    (row : ℕ) (ps : List ℕ) (hw : ∀ q ∈ ps, word (q % 2 ^ height) = word' (q % 2 ^ height)) :
    Tree.openingBytes ⟨height, word, levels⟩ row ps =
      Tree.openingBytes ⟨height, word', levels⟩ row ps := by
  simp only [Tree.openingBytes]
  congr 3
  refine List.map_congr_left fun q hq ↦ ?_
  have hq' : q ∈ ps := by
    simpa [List.mem_mergeSort, List.mem_eraseDups] using hq
  rw [hw q hq']

/-- **The opened leaves programmed**: the logged run programs `H` at the opened rows of the
planted tree of the real run with their leaf digests, and the caches stay related. -/
theorem Coupled.programLeaves (tree : Tree) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < 2 ^ tree.height) →
    Coupled [] (pure ())
      ((xs.zip (xs.map tree.word)).forM fun p ↦
        lazyOps.program (p.2.flatMap K.toBytes) ((tree.levels.getD 0 #[]).getD p.1 default))
      (fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 tree)
      fun _ _ c s ↦ CacheRel [] c s ∧ TreesOK c s.2 tree
  | [], _ => by
    simp only [List.map_nil, List.zip_nil_right]
    exact Coupled.pure_pure fun c s h ↦ h
  | x :: xs, hx => by
    simp only [List.map_cons, List.zip_cons_cons]
    refine Coupled.bind_right (mid := fun _ c s ↦ CacheRel [] c s ∧ TreesOK c s.2 tree)
      (Coupled.right_step (runL_program _ _) fun c s h ↦ Or.inr ?_)
      (fun _ ↦ Coupled.programLeaves tree xs fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
      fun _ ↦ badKeeps (List.Sublist.refl _) _
    have ht := h.2
    exact ⟨h.1.program (ht.1 x (hx x List.mem_cons_self))
      ⟨_, ht.2, List.mem_map.mpr ⟨x, List.mem_range.mpr (hx x List.mem_cons_self), rfl⟩⟩,
      h.2.mono c c _ _ le_rfl (List.prefix_append _ _)⟩

/-! ## The walk -/

section Walk

variable {A B : Type} (fuel : ℕ) (fallback : History → ℕ × List ℕ)

/-- Beside a real run that has ended, a script whose moves count no more. -/
theorem Coupled.stopped (c : Rpm.Free (Move Word) Move.Answer B) (d : LazyDriver A)
    (h : d.stopped = true) (rest : Option Bytes)
    (pre : RomCache → RomCache × List LazyEvent → Prop) :
    Coupled [] (pure rest) ((c.interp (driveLazy lazyOps fuel fallback)).run d) pre
      fun rest' r c s ↦ pre c s ∧ rest' = rest ∧ r.2.proof = d.proof := by
  obtain ⟨a, heard, ha⟩ := interp_driveLazy_stopped fuel fallback c d h
  rw [ha]
  exact Coupled.pure_pure fun c s h ↦ ⟨h, rfl, rfl⟩

/-- Beside a real run that has ended, a script at a program that has ended. -/
theorem Coupled.walk_ended (S : Script B) (P : VerifierProgram A)
    (hP : (∃ a, P = .ret a) ∨ P = .fail) (sp : Sponge) (T : Tree × ℕ)
    (rest : List (Tree × ℕ)) (front back : Bytes) (heard : History) :
    Coupled [] (runFromH lazyOps.hash lazyOps.perm fuel P (some S) sp (T :: rest))
      (((S.moves id ((T :: rest).map (·.1.word))).interp (driveLazy lazyOps fuel fallback)).run
        ⟨P, sp, eraseTrees T rest, front, back, heard, false, false, false⟩)
      (fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 T.1)
      fun r res c s ↦ CacheRel [] c s ∧
        res.2.proof = r.map fun bytes ↦ front ++ bytes ++ back := by
  obtain ⟨a, d', hrun, hproof⟩ := interp_driveLazy_done fuel fallback
    (S.moves id ((T :: rest).map (·.1.word)))
    (⟨P, sp, eraseTrees T rest, front, back, heard, false, false, false⟩ : LazyDriver A) hP
  rw [hrun]
  have hreal : runFromH lazyOps.hash lazyOps.perm fuel P (some S) sp (T :: rest) =
      pure (some []) := by
    rcases hP with ⟨a, rfl⟩ | rfl <;> rfl
  rw [hreal]
  refine Coupled.pure_pure fun c s h ↦ ⟨h.1, ?_⟩
  rw [hproof]
  simp [LazyDriver.proof]

/-- **The prover's run beside the Merkle-lazy run of its moves.** For a script that follows the
program until the program ends, from related caches with the planted tree of the real run in the
real cache and in the log, the real run of the script against the program and the Merkle-lazy run
of the script's moves, from the same program, sponge and trees, give the same proof, and the caches
stay related; or the log turns bad. -/
theorem Coupled.walk (S : Script B) (T : Tree × ℕ) :
    ∀ (P : VerifierProgram A) (sp : Sponge) (rest : List (Tree × ℕ)) (front back : Bytes)
      (heard : History),
      WeakFollows S P ((T :: rest).map fun t ↦ (t.1.height, t.1.word)) →
      Coupled [] (runFromH lazyOps.hash lazyOps.perm fuel P (some S) sp (T :: rest))
        (((S.moves id ((T :: rest).map (·.1.word))).interp
          (driveLazy lazyOps fuel fallback)).run
          ⟨P, sp, eraseTrees T rest, front, back, heard, false, false, false⟩)
        (fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 T.1)
        fun r res c s ↦ CacheRel [] c s ∧
          res.2.proof = r.map fun bytes ↦ front ++ bytes ++ back := by
  induction S with
  | ret a =>
    intro P sp rest front back heard hF
    cases P with
    | ret a =>
      exact Coupled.walk_ended fuel fallback _ _ (Or.inl ⟨a, rfl⟩) sp T rest front back heard
    | fail => exact Coupled.walk_ended fuel fallback _ _ (Or.inr rfl) sp T rest front back heard
    | read k' => simp [WeakFollows] at hF
    | sample k' => simp [WeakFollows] at hF
    | grind bits k' => simp [WeakFollows] at hF
    | commit h w r k' => simp [WeakFollows] at hF
    | query i ps k' => simp [WeakFollows] at hF
  | send x k ih =>
    intro P sp rest front back heard hF
    cases P with
    | ret a =>
      exact Coupled.walk_ended fuel fallback _ _ (Or.inl ⟨a, rfl⟩) sp T rest front back heard
    | fail => exact Coupled.walk_ended fuel fallback _ _ (Or.inr rfl) sp T rest front back heard
    | read k' =>
      simp only [WeakFollows] at hF
      simp only [runFromH, Script.msgOf, Script.afterSend, Script.moves, Rpm.Free.interp,
        StateT.run_bind, driveLazy_send, bind_assoc, pure_bind]
      refine Coupled.bindZ (isZ_absorb _ _ _) (I := fun c l ↦ TreesOK c l T.1) TreesOK.mono
        fun sponge ↦ ?_
      refine (ih (k' x) sponge rest (front ++ x.toBytes) back _ hF).map_left _
        fun r res c s h ↦ ⟨h.1, ?_⟩
      rw [h.2]
      simp [Option.map_map, Function.comp_def, List.append_assoc]
    | sample k' => simp [WeakFollows] at hF
    | grind bits k' => simp [WeakFollows] at hF
    | commit h w r k' => simp [WeakFollows] at hF
    | query i ps k' => simp [WeakFollows] at hF
  | sample k ih =>
    intro P sp rest front back heard hF
    cases P with
    | ret a =>
      exact Coupled.walk_ended fuel fallback _ _ (Or.inl ⟨a, rfl⟩) sp T rest front back heard
    | fail => exact Coupled.walk_ended fuel fallback _ _ (Or.inr rfl) sp T rest front back heard
    | read k' => simp [WeakFollows] at hF
    | sample k' =>
      simp only [WeakFollows] at hF
      simp only [runFromH, Script.afterSample, Script.moves, Rpm.Free.interp,
        StateT.run_bind, driveLazy_sample, bind_assoc, pure_bind]
      refine Coupled.bindZ (isZ_squeeze _) (I := fun c l ↦ TreesOK c l T.1) TreesOK.mono
        fun p ↦ ?_
      exact ih p.1 (k' p.1) p.2 rest front back _ (hF p.1)
    | grind bits k' => simp [WeakFollows] at hF
    | commit h w r k' => simp [WeakFollows] at hF
    | query i ps k' => simp [WeakFollows] at hF
  | grind k ih =>
    intro P sp rest front back heard hF
    cases P with
    | ret a =>
      exact Coupled.walk_ended fuel fallback _ _ (Or.inl ⟨a, rfl⟩) sp T rest front back heard
    | fail => exact Coupled.walk_ended fuel fallback _ _ (Or.inr rfl) sp T rest front back heard
    | read k' => simp [WeakFollows] at hF
    | sample k' => simp [WeakFollows] at hF
    | grind bits k' =>
      simp only [WeakFollows] at hF
      simp only [runFromH, Script.afterGrind, Script.moves, Rpm.Free.interp,
        StateT.run_bind, driveLazy_grind, bind_assoc]
      refine Coupled.bindZ (isZ_findNonceBelow _ _ _) (I := fun c l ↦ TreesOK c l T.1) TreesOK.mono
        fun r ↦ ?_
      cases r with
      | none =>
        simp only [pure_bind]
        exact (Coupled.stopped fuel fallback _ _ rfl none _).mono (fun _ _ h ↦ h)
          fun r res c s h ↦ ⟨h.1.1, by rw [h.2.2, h.2.1]; rfl⟩
      | some n =>
        simp only [bind_assoc, pure_bind]
        refine Coupled.bindZ (isZ_absorbNonce _ _) (I := fun c l ↦ TreesOK c l T.1) TreesOK.mono
          fun p ↦ ?_
        refine (ih k' p.2 rest (front ++ n.toBytes) back _ hF).map_left _
          fun r res c s h ↦ ⟨h.1, ?_⟩
        rw [h.2]
        simp [Option.map_map, Function.comp_def, List.append_assoc]
    | commit h w r k' => simp [WeakFollows] at hF
    | query i ps k' => simp [WeakFollows] at hF
  | commit word k ih =>
    intro P sp rest front back heard hF
    cases P with
    | ret a =>
      exact Coupled.walk_ended fuel fallback _ _ (Or.inl ⟨a, rfl⟩) sp T rest front back heard
    | fail => exact Coupled.walk_ended fuel fallback _ _ (Or.inr rfl) sp T rest front back heard
    | read k' => simp [WeakFollows] at hF
    | sample k' => simp [WeakFollows] at hF
    | grind bits k' => simp [WeakFollows] at hF
    | commit height width row k' =>
      simp only [WeakFollows] at hF
      simp only [runFromH, Script.wordOf, Script.afterCommit, Script.moves,
        Rpm.Free.interp, StateT.run_bind, driveLazy_commit, bind_assoc, pure_bind, id_eq,
        buildTreeH_eq, map_eq_bind_pure_comp]
      refine Coupled.bindZ (isZ_treeLevels height word) (I := fun c l ↦ TreesOK c l T.1)
        TreesOK.mono fun levels ↦ ?_
      refine Coupled.bindZ (isZ_absorb _ _ _) (I := fun c l ↦ TreesOK c l T.1) TreesOK.mono
        fun sp0 ↦ Coupled.bindZ (isZ_absorb _ _ _) TreesOK.mono fun sp1 ↦ ?_
      have ih' := ih k' sp1 (rest ++ [(⟨height, word, levels⟩, row)])
        (front ++ ((rootScalars (Tree.root ⟨height, word, levels⟩)).1.toBytes ++
          (rootScalars (Tree.root ⟨height, word, levels⟩)).2.toBytes)) back
        (heard ++ [⟨.commit word, ()⟩]) (by simpa using hF)
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
        eraseTrees] at ih' ⊢
      refine (ih'.map_left _ fun r res c s h ↦ ⟨h.1, ?_⟩)
      rw [h.2]
      simp [Option.map_map, Function.comp_def, List.append_assoc]
    | query i ps k' => simp [WeakFollows] at hF
  | query k ih =>
    intro P sp rest front back heard hF
    cases P with
    | ret a =>
      exact Coupled.walk_ended fuel fallback _ _ (Or.inl ⟨a, rfl⟩) sp T rest front back heard
    | fail => exact Coupled.walk_ended fuel fallback _ _ (Or.inr rfl) sp T rest front back heard
    | read k' => simp [WeakFollows] at hF
    | sample k' => simp [WeakFollows] at hF
    | grind bits k' => simp [WeakFollows] at hF
    | commit h w r k' => simp [WeakFollows] at hF
    | query i ps k' =>
      simp only [WeakFollows] at hF
      cases hc : (T :: rest)[i]? with
      | none =>
        have hl : (eraseTrees T rest)[i]? = none := by
          cases i with
          | zero => simp at hc
          | succ i => simpa [eraseTrees] using hc
        simp only [runFromH, hc, Script.moves]
        rw [Rpm.Free.interp_query, StateT.run_bind, driveLazy_query_none _ _ _ _ _ _ _ _ _ _ hl,
          pure_bind]
        exact (Coupled.stopped fuel fallback _ _ rfl (some []) _).mono (fun _ _ h ↦ h)
          fun r res c s h ↦ ⟨h.1.1, by rw [h.2.2, h.2.1]; simp [LazyDriver.proof, LazyDriver.hear]⟩
      | some tr =>
        obtain ⟨tree, row⟩ := tr
        have hword : ((T :: rest).map (·.1.word)).getD i (fun _ ↦ []) = tree.word := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hc]
          rfl
        have hF' := hF (tree.height, tree.word) (by rw [List.getElem?_map, hc]; rfl)
        have hrows : (ps.map (· % 2 ^ tree.height)).map tree.word =
            ps.map fun x ↦ tree.word (x % 2 ^ tree.height) := by
          rw [List.map_map]
          rfl
        have hob : Tree.openingBytes tree row ps = Tree.openingBytes
            { tree with word := fun x ↦ ((((ps.map (· % 2 ^ tree.height)).zip
              (ps.map fun x ↦ tree.word (x % 2 ^ tree.height))).lookup x).getD []) } row ps := by
          refine openingBytes_congr tree.height tree.levels tree.word _ row ps fun q hq ↦ ?_
          rw [← hrows, lookup_zip_map tree.word (ps.map (· % 2 ^ tree.height))
            (q % 2 ^ tree.height) (List.mem_map.mpr ⟨q, hq, rfl⟩)]
          rfl
        have hlt : ∃ tl : Tree, (eraseTrees T rest)[i]? = some (tl, row) ∧
            tl.height = tree.height ∧ tl.levels = tree.levels := by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
            subst hc
            exact ⟨⟨tree.height, fun _ ↦ [], tree.levels⟩, by simp [eraseTrees], rfl, rfl⟩
          | succ i => exact ⟨tree, by simpa [eraseTrees] using hc, rfl, rfl⟩
        obtain ⟨tl, hl, hth, htl⟩ := hlt
        simp only [runFromH, hc, Script.afterQuery, Script.moves]
        rw [Rpm.Free.interp_query, StateT.run_bind,
          driveLazy_query_some _ _ _ _ _ _ _ _ _ _ _ _ hl, pure_bind]
        simp only [hword, hth]
        rw [Rpm.Free.interp_query, StateT.run_bind,
          driveLazy_rows _ _ _ _ _ _ _ _ _ _ _ _ _ hl, bind_assoc]
        simp only [hword, hth, htl]
        by_cases hi : i = 0
        · subst hi
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          obtain rfl : T = (tree, row) := hc
          have hprog := Coupled.programLeaves tree (ps.map (· % 2 ^ tree.height)) fun x hx ↦ by
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
            exact Nat.mod_lt _ (by positivity)
          simp only [ite_true]
          refine Coupled.bind_right (e₁ := [])
            (mid := fun _ c s ↦ CacheRel [] c s ∧ TreesOK c s.2 tree) hprog (fun _ ↦ ?_)
            fun _ ↦ badKeeps (List.Sublist.refl _) _
          simp only [pure_bind, hrows]
          refine (ih _ (k' _) sp rest front _ _ hF').map_left _ fun r res c s h ↦ ⟨h.1, ?_⟩
          rw [h.2, ← hob]
          simp [Option.map_map, Function.comp_def, List.append_assoc]
        · simp only [hi, ite_false, pure_bind, hrows]
          refine (ih _ (k' _) sp rest front _ _ hF').map_left _ fun r res c s h ↦ ⟨h.1, ?_⟩
          rw [h.2, ← hob]
          simp [Option.map_map, Function.comp_def, List.append_assoc]

end Walk

end LeanPcs.Zk

end
