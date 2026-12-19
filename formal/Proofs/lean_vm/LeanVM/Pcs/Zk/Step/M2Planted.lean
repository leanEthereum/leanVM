module

public import LeanVM.Pcs.Zk.Step.M2Defs
public import LeanVM.Pcs.Zk.Step.MerkleDefs
public import LeanVM.Pcs.Zk.Shapes

/-!
# The planted leaves of the logged world are those of the masks

`prEvent_m2_le`: in the Merkle-lazy world on the honest table, the leaves of the planted trees
of the log are, in order, those of the first masks the commitment tries, so two of them are equal
(`M2`) with at most the probability that two leaves among those of all the masks are
(`PlantedCollide`).

* **The logged run** (`M2.run`) of a computation of the game, and what it plants (`M2.Plants`):
  the leaves it appends to those of the log, from every state. A computation that plants nothing
  is `M2.Quiet`.
* **The quiet computations are a monad** (`M2.QuietComp`), so what commutes with a monad morphism
  is quiet once its calls are: the sponge, the trees, the verifier's run.
* **The game**: nothing but the commitment plants leaves, and the commitment plants those of the
  first masks it tries (`M2.plants_lazyCommit`, `M2.plants_afterMasks`).
* **The masks of the game have the masks' law** (`M2.map_run_liftCoins`).
-/

@[expose] public section

namespace LeanPcs.Zk.M2

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural arrayMapM_natural claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-! ## The logged run -/

/-- The state of the logged random oracles: the cache and the log. -/
abbrev Logged : Type := RomCache × List LazyEvent

/-- **The logged run** of a computation of the game, from a state of the indifferentiability
simulator and a state of the logged random oracles. -/
noncomputable def run (x : OracleComp LSpec α) (σ : RomSim) (s : Logged) :
    ProbComp ((α × RomSim) × Logged) :=
  ((simulateQ (lazyImpl loggedBase) x).run σ).run s

/-- The logged run of a returned value. -/
theorem run_pure (a : α) (σ : RomSim) (s : Logged) :
    run (pure a : OracleComp LSpec α) σ s = pure ((a, σ), s) := by
  simp [run]

/-- The logged run of a sequence. -/
theorem run_bind (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) (σ : RomSim) (s : Logged) :
    run (x >>= f) σ s = run x σ s >>= fun z ↦ run (f z.1.1) z.1.2 z.2 := by
  simp [run, StateT.run_bind]

/-- The logged run of a query. -/
theorem run_query (t : LSpec.Domain) (σ : RomSim) (s : Logged) :
    run (liftM (LSpec.query t)) σ s = ((lazyImpl loggedBase t).run σ).run s := by
  simp only [run, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]

/-- The leaves of the planted trees of a log, in order. -/
def planted (log : List LazyEvent) : List Bytes := log.flatMap LazyEvent.leaves

/-- The planted leaves of two logs in a row. -/
theorem planted_append (a b : List LazyEvent) : planted (a ++ b) = planted a ++ planted b :=
  List.flatMap_append

/-- A query of the two random oracles plants nothing. -/
theorem planted_hashedEvent (t : HFSpec.Domain) : planted (hashedEvent t) = [] := by
  rcases t with _ | _ | _ <;> rfl

/-! ## What a computation plants -/

/-- **A computation plants leaves within `R`**: from every state, its logged run appends to the
planted leaves of the log some leaves `w` with `R a w`, `a` the value it returns. -/
def Plants (x : OracleComp LSpec α) (R : α → List Bytes → Prop) : Prop :=
  ∀ σ s, ∀ z ∈ support (run x σ s), ∃ w, planted z.2.2 = planted s.2 ++ w ∧ R z.1.1 w

/-- **A computation plants nothing.** -/
abbrev Quiet (x : OracleComp LSpec α) : Prop := Plants x fun _ w ↦ w = []

/-- A computation that plants within `R` plants within what `R` implies. -/
theorem Plants.mono {x : OracleComp LSpec α} {R S : α → List Bytes → Prop} (h : Plants x R)
    (hRS : ∀ a w, R a w → S a w) : Plants x S := fun σ s z hz ↦
  let ⟨w, hw, hR⟩ := h σ s z hz
  ⟨w, hw, hRS _ _ hR⟩

/-- A returned value plants nothing. -/
theorem quiet_pure (a : α) : Quiet (pure a : OracleComp LSpec α) := by
  intro σ s z hz
  rw [run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨[], (List.append_nil _).symm, rfl⟩

/-- **A sequence plants** what its first computation plants, then what the second does. -/
theorem Plants.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {R : α → List Bytes → Prop} {S : α → β → List Bytes → Prop} {T : β → List Bytes → Prop}
    (hx : Plants x R) (hf : ∀ a, Plants (f a) (S a))
    (h : ∀ a w₁ b w₂, R a w₁ → S a b w₂ → T b (w₁ ++ w₂)) : Plants (x >>= f) T := by
  intro σ s z hz
  rw [run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨w₁, hw₁, hR⟩ := hx σ s y hy
  obtain ⟨w₂, hw₂, hS⟩ := hf _ _ _ z hz
  exact ⟨w₁ ++ w₂, by rw [hw₂, hw₁, List.append_assoc], h _ _ _ _ hR hS⟩

/-- After a computation that plants nothing, a sequence plants what its second computation
does. -/
theorem Quiet.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {T : β → List Bytes → Prop} (hx : Quiet x) (hf : ∀ a, Plants (f a) T) :
    Plants (x >>= f) T :=
  Plants.bind hx hf fun _ _ _ _ h₁ h₂ ↦ by subst h₁; exact h₂

/-- A mapped computation that plants nothing plants nothing. -/
theorem Quiet.map {x : OracleComp LSpec α} (hx : Quiet x) (f : α → β) : Quiet (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun a ↦ quiet_pure _

/-! ## The calls -/

/-- A query of `ZSpec` plants nothing. -/
theorem quiet_inl (t : ZSpec.Domain) :
    Quiet (liftM (LSpec.query (.inl t)) : OracleComp LSpec (LSpec.Range (.inl t))) := by
  intro σ s z hz
  rw [run_query] at hz
  have h : (lazyImpl loggedBase (.inl t)).run σ = simulateQ loggedBase.oracle
      ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run σ) := rfl
  rw [h] at hz
  have hinv : ∀ (t : HFSpec.Domain) (s' : Logged), planted s'.2 = planted s.2 →
      ∀ y ∈ support ((loggedBase.oracle t).run s'), planted y.2.2 = planted s.2 := by
    intro t s' hs' y hy
    have hrun : (loggedBase.oracle t).run s' =
        (fun r ↦ (r.1, (r.2, s'.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s'.1 := rfl
    rw [hrun, support_map] at hy
    obtain ⟨r, -, rfl⟩ := hy
    show planted (s'.2 ++ hashedEvent t) = _
    rw [planted_append, planted_hashedEvent, List.append_nil, hs']
  have hz' := simulateQ_run_preserves_inv_of_query loggedBase.oracle
    (fun s' : Logged ↦ planted s'.2 = planted s.2) hinv _ s rfl z hz
  exact ⟨[], by rw [hz', List.append_nil], rfl⟩

/-- The logged run of the programming of a point. -/
theorem run_program (data : Bytes) (digest : Digest320) (σ : RomSim) (s : Logged) :
    run (lazyOps.program data digest) σ s =
      pure (((), σ), (s.1.cacheQuery (.inl (hKey data)) (digest320Equiv digest),
        s.2 ++ [.opened data])) :=
  rfl

/-- The logged run of a record of leaves. -/
theorem run_note (leaves : List Bytes) (σ : RomSim) (s : Logged) :
    run (lazyOps.note leaves) σ s = pure (((), σ), (s.1, s.2 ++ [.planted leaves])) :=
  rfl

/-- The programming of a point plants nothing. -/
theorem quiet_program (data : Bytes) (digest : Digest320) :
    Quiet (lazyOps.program data digest) := by
  intro σ s z hz
  rw [run_program, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨[], by simp [planted, LazyEvent.leaves], rfl⟩

/-- **A record of leaves plants them.** -/
theorem plants_note (leaves : List Bytes) :
    Plants (lazyOps.note leaves) fun _ w ↦ w = leaves := by
  intro σ s z hz
  rw [run_note, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨leaves, by simp [planted, LazyEvent.leaves], rfl⟩

/-- A call of the tree hash plants nothing. -/
theorem quiet_hash (data : Bytes) : Quiet (lazyOps.hash data) := quiet_inl _

/-- A call of the permutation plants nothing. -/
theorem quiet_perm (x : KeccakState) : Quiet (lazyOps.perm x) := quiet_inl _

/-- A computation of the statement's model plants nothing. -/
theorem quiet_lift (c : Rpm.Comp α) : Quiet (lazyOps.lift c) := by
  show Quiet (c.interp askL)
  induction c with
  | pure a => exact quiet_pure a
  | query q k ih =>
    rw [Rpm.Free.interp_query]
    refine Quiet.bind ?_ ih
    rcases q with n | x | y <;> exact quiet_inl _

/-! ## The coins -/

/-- The logged run of a coin. -/
theorem run_coin (n : Nat) (σ : RomSim) (s : Logged) :
    run (askL (.coin n)) σ s = (fun a ↦ ((a, σ), s)) <$> ($[0..n] : ProbComp _) := by
  have hu : (HFS.romImpl (.inl n)).run s.1 =
      (fun u ↦ (u, s.1)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
    simpa using unifFwdImpl.simulateQ_run (hashSpec := HFS)
      (unifSpec.query n : ProbComp (Fin (n + 1))) s.1
  have hq : simulateQ loggedBase.oracle
      (liftM (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) :
        OracleComp HFSpec (Fin (n + 1))) = loggedBase.oracle (.inl n) := by
    rw [← OracleComp.liftComp_eq_liftM,
      QueryImpl.simulateQ_liftComp_left_eq_of_apply loggedBase.oracle
        (fun m ↦ loggedBase.oracle (.inl m)) (fun _ ↦ rfl)]
    simp
  have hrun : (loggedBase.oracle (.inl n)).run s =
      (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent (.inl n)))) <$> (HFS.romImpl (.inl n)).run s.1 :=
    rfl
  simp only [run, askL, lazyImpl, toRSpec, Common.advImpl2, simulateQ_query,
    OracleQuery.cont_query, OracleQuery.input_query, id_map, StateT.run_mk, StateT.run_monadLift,
    monadLift_self, bind_pure_comp, simulateQ_map, hq, hrun, hu, Functor.map_map, hashedEvent,
    List.append_nil, StateT.run_map]
  rfl

/-- **Coins of the game are VCVio's coins**, from every state. -/
theorem map_run_liftCoins (c : Rpm.Coins α) (σ : RomSim) (s : Logged) :
    (fun z ↦ z.1.1) <$> run (lazyOps.lift (Rpm.liftCoins c)) σ s = c.toProbComp := by
  have h1 : lazyOps.lift (Rpm.liftCoins c) = c.interp fun n ↦ askL (.coin n) := by
    simp only [lazyOps, Rpm.liftCoins]
    rw [Rpm.Free.map_interp _ (fun x ↦ x.interp askL) (fun _ ↦ rfl)
      (fun x f ↦ Rpm.Free.interp_bind askL x f) c]
    simp only [Rpm.Free.interp_ask]
  rw [h1]
  clear h1
  induction c generalizing σ s with
  | pure a =>
    rw [Rpm.Free.interp_pure, run_pure, map_pure]
    rfl
  | query n k ih =>
    rw [Rpm.Free.interp_query, run_bind, run_coin, bind_map_left, map_bind]
    simp only [ih]
    rfl

/-! ## The quiet computations, a monad -/

/-- **The computations of the game that plant nothing.** -/
def QuietComp (α : Type) : Type := {x : OracleComp LSpec α // Quiet x}

instance : Monad QuietComp where
  pure a := ⟨pure a, quiet_pure a⟩
  bind x f := ⟨x.1 >>= fun a ↦ (f a).1, Quiet.bind x.2 fun a ↦ (f a).2⟩

/-- The computation of a quiet computation. -/
def QuietComp.val (q : QuietComp α) : OracleComp LSpec α := q.1

instance : LawfulMonad QuietComp := LawfulMonad.mk'
  (id_map := fun x ↦ Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f ↦ Subtype.ext (pure_bind a fun a ↦ (f a).1))
  (bind_assoc := fun x f g ↦ Subtype.ext (bind_assoc x.1 (fun a ↦ (f a).1) fun b ↦ (g b).1))

/-- A computation that is one of `QuietComp` plants nothing. -/
theorem QuietComp.quiet {x : OracleComp LSpec α} (q : QuietComp α) (h : q.val = x) : Quiet x :=
  h ▸ q.2

/-- The tree hash, quiet. -/
def hashQ (data : Bytes) : QuietComp Digest320 := ⟨lazyOps.hash data, quiet_hash data⟩

/-- The permutation, quiet. -/
def permQ (x : KeccakState) : QuietComp KeccakState := ⟨lazyOps.perm x, quiet_perm x⟩

/-- An absorption plants nothing. -/
theorem quiet_absorb (sp : Sponge) (x : E) (t : Nat) : Quiet (absorb lazyOps.perm sp x t) :=
  QuietComp.quiet _ (absorb_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permQ sp x t)

/-- A squeeze plants nothing. -/
theorem quiet_squeeze (sp : Sponge) : Quiet (squeeze lazyOps.perm sp) :=
  QuietComp.quiet _ (squeeze_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permQ sp)

/-- The absorption of a nonce plants nothing. -/
theorem quiet_absorbNonce (sp : Sponge) (x : E) : Quiet (absorbNonce lazyOps.perm sp x) :=
  QuietComp.quiet _ (absorbNonce_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permQ sp x)

/-- A proof-of-work search plants nothing. -/
theorem quiet_findNonceBelow (bits : Nat) (sp : Sponge) (fuel : Nat) :
    Quiet (findNonceBelow lazyOps.perm bits sp fuel) :=
  QuietComp.quiet _ (findNonceBelow_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permQ bits sp fuel)

/-- An array of computations that plant nothing plants nothing. -/
theorem quiet_arrayMapM {γ δ : Type} (f : γ → OracleComp LSpec δ) (hf : ∀ a, Quiet (f a))
    (arr : Array γ) : Quiet (arr.mapM f) :=
  QuietComp.quiet _ (arrayMapM_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun a ↦ (⟨f a, hf a⟩ : QuietComp δ)) arr)

/-- The levels of a tree plant nothing. -/
theorem quiet_levelsH (k : Nat) (level : Array Digest320) :
    Quiet (levelsH lazyOps.hash k level) :=
  QuietComp.quiet _ (levelsH_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashQ k level)

/-- The building of a tree plants nothing. -/
theorem quiet_buildTreeH (height : Nat) (word : Word) :
    Quiet (buildTreeH lazyOps.hash height word) :=
  QuietComp.quiet _ (buildTreeH_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashQ height word)

/-- The out-of-domain point plants nothing. -/
theorem quiet_oodPointWith (shape : Shape) (root : Digest320) :
    Quiet (oodPointWith lazyOps.perm shape root) :=
  QuietComp.quiet _ (oodPointWith_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permQ shape root)

/-- The claim's seed plants nothing. -/
theorem quiet_claimSeedWith (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) : Quiet (claimSeedWith lazyOps.perm shape commitment claim) :=
  QuietComp.quiet _ (claimSeedWith_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permQ shape commitment claim)

/-- The verifier's folds plant nothing. -/
theorem quiet_verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Quiet (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof) :=
  QuietComp.quiet _ (verifyFoldsH_natural (m := QuietComp) (n := OracleComp LSpec) QuietComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashQ permQ shape commitment claim proof)

/-- A list of computations that plant nothing, run for their effects, plants nothing. -/
theorem quiet_forM {γ : Type} (f : γ → OracleComp LSpec PUnit) (hf : ∀ a, Quiet (f a)) :
    ∀ l : List γ, Quiet (l.forM f)
  | [] => quiet_pure _
  | a :: l => (hf a).bind fun _ ↦ quiet_forM f hf l

/-! ## The Merkle-lazy prover -/

/-- A planted tree's levels plant nothing. -/
theorem quiet_plantLevels (height : Nat) : Quiet (plantLevels lazyOps height) := by
  unfold plantLevels
  exact (quiet_arrayMapM _ (fun _ ↦ quiet_lift _) _).bind fun leaves ↦
    (quiet_levelsH _ _).bind fun _ ↦ quiet_pure _

/-- Steps of a proof that a computation plants nothing: the pieces, sequences and cases. -/
local macro "quiet_steps" : tactic => `(tactic| repeat' first
  | exact quiet_pure _
  | exact quiet_absorb _ _ _
  | exact quiet_squeeze _
  | exact quiet_absorbNonce _ _
  | exact quiet_findNonceBelow _ _ _
  | exact quiet_buildTreeH _ _
  | exact quiet_oodPointWith _ _
  | exact quiet_claimSeedWith _ _ _
  | exact quiet_verifyFoldsH _ _ _ _
  | exact quiet_lift _
  | exact quiet_forM _ (fun ⟨_, _⟩ ↦ quiet_program _ _) _
  | refine Quiet.bind ?_ fun _ ↦ ?_
  | split)

/-- A move of the Merkle-lazy environment plants nothing. -/
theorem quiet_driveLazy (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type}
    (q : Move Word) (d : LazyDriver A) :
    Quiet ((driveLazy lazyOps fuel fallback q).run d) := by
  cases q <;> simp only [driveLazy, StateT.run] <;> quiet_steps

/-- A strategy run in an environment whose moves plant nothing plants nothing. -/
theorem quiet_interp {Q σ : Type} {Ans : Q → Type}
    (env : (q : Q) → StateT σ (OracleComp LSpec) (Ans q)) (henv : ∀ q s, Quiet ((env q).run s)) :
    ∀ (c : Rpm.Free Q Ans α) (s : σ), Quiet ((c.interp env).run s)
  | .pure a, s => quiet_pure _
  | .query q k, s => by
    rw [Rpm.Free.interp_query, StateT.run_bind]
    exact (henv q s).bind fun r ↦ quiet_interp env henv (k r.1) r.2

/-- The Merkle-lazy opening plants nothing. -/
theorem quiet_lazyProve {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) :
    Quiet (lazyProve lazyOps pick logInvRate committed p value) := by
  unfold lazyProve
  split
  · exact quiet_pure _
  · dsimp only
    split
    · refine (quiet_oodPointWith _ _).bind fun oodPoint ↦
        (quiet_claimSeedWith _ _ _).bind fun seed ↦ ?_
      refine (quiet_interp _ (quiet_driveLazy _ _) _ _).bind fun ⟨_, driver⟩ ↦ ?_
      dsimp only
      split
      · refine (quiet_verifyFoldsH _ _ _ _).bind fun r ↦ ?_
        split <;> exact quiet_pure _
      · exact quiet_pure _
    · exact quiet_pure _

/-! ## The game -/

/-- A computation that plants nothing plants the first leaves of any list. -/
theorem Quiet.prefix {x : OracleComp LSpec α} (hx : Quiet x) (l : List Bytes) :
    Plants x fun _ w ↦ w <+: l :=
  hx.mono fun _ _ hw ↦ hw ▸ List.nil_prefix

/-- **The commitment plants the leaves of the first masks it tries.** -/
theorem plants_lazyCommit {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Plants (lazyCommit lazyOps pick logInvRate masks) fun _ w ↦
        w <+: masks.flatMap fun m ↦ leafContents (n - 4 + logInvRate)
          (stackWordFast (n + 2) logInvRate (pick.committed m).toArray)
  | [] => (quiet_pure _).prefix _
  | m :: rest => by
    obtain ⟨first, tail, hl, -⟩ := ladder_zkValid hv
    have hh := levelHeight_first hv hl
    unfold lazyCommit
    split
    · exact (quiet_pure _).prefix _
    · split
      · rename_i first' tail' heq
        obtain rfl : first' = first := (List.cons.inj (Option.some.inj (heq.symm.trans hl))).1
        dsimp only
        rw [hh]
        refine Plants.bind (plants_note _)
          (S := fun _ _ w ↦ w <+: rest.flatMap fun m ↦ leafContents (n - 4 + logInvRate)
            (stackWordFast (n + 2) logInvRate (pick.committed m).toArray))
          (fun _ ↦ ?_) (fun _ w₁ _ w₂ h₁ h₂ ↦ by
            subst h₁
            rw [List.flatMap_cons]
            exact (List.prefix_append_right_inj _).2 h₂)
        refine (quiet_plantLevels _).bind fun levels ↦ (quiet_oodPointWith _ _).bind fun _ ↦
          (quiet_oodPointWith _ _).bind fun oodPoint ↦ ?_
        split
        · exact (quiet_pure _).prefix _
        · exact plants_lazyCommit hv pick rest
      · exact (quiet_pure _).prefix _

/-- **The game after the masks**: the commitment, the distinguisher's point, the opening and the
distinguisher's bit. -/
def afterMasks (choice : ZeroKnowledgeChoice) (masks : List (Vector K (2 ^ (choice.n + 2)))) :
    OracleComp LSpec Bool := do
  let made ← lazyCommit lazyOps (realPick choice.n choice.data) choice.logInvRate masks
  match made with
  | none => pure false
  | some committed =>
    let (p, decide) ← lazyOps.lift (choice.choosePoint committed.commitment)
    let value := multilinearEval (choice.data.toList.map ofK) p.toList
    let (proof, _) ←
      lazyProve lazyOps (realPick choice.n choice.data) choice.logInvRate committed p value
    lazyOps.lift (decide proof)

/-- The Merkle-lazy game on the honest table: the choice, the masks, and the game after them. -/
theorem lazyGame_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyGame false realPick distinguisher = (do
      let choice ← lazyOps.lift distinguisher
      if ZkValid choice.n choice.logInvRate then
        lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))) >>=
          afterMasks choice
      else pure false) :=
  rfl

/-- **The game after the masks plants the leaves of the first masks the commitment tries.** -/
theorem plants_afterMasks (choice : ZeroKnowledgeChoice)
    (hv : ZkValid choice.n choice.logInvRate) (masks : List (Vector K (2 ^ (choice.n + 2)))) :
    Plants (afterMasks choice masks) fun _ w ↦
      w <+: masks.flatMap (plantedLeaves choice.n choice.logInvRate choice.data) := by
  unfold afterMasks
  refine Plants.bind (plants_lazyCommit hv _ masks) (S := fun _ _ w ↦ w = []) (fun made ↦ ?_)
    (fun _ w₁ _ w₂ h₁ h₂ ↦ by subst h₂; rw [List.append_nil]; exact h₁)
  split
  · exact quiet_pure _
  · exact (quiet_lift _).bind fun ⟨p, decide⟩ ↦
      (quiet_lazyProve _ _ _ _ _).bind fun ⟨proof, _⟩ ↦ quiet_lift _


end LeanPcs.Zk.M2

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol
open OracleComp
open scoped ENNReal

/-- **`M2` from the masks**: a bound on the probability that two leaves among those of all the
masks are equal, at every shape of the layout, bounds the probability of `M2`. -/
theorem prEvent_m2_le {ε : ℝ≥0∞}
    (h : ∀ (n logInvRate : Nat) (data : Vector K (2 ^ n)), ZkValid n logInvRate →
      Pr{let masks ← masksLaw (n + 2)}[PlantedCollide n logInvRate data masks] ≤ ε)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let z ← lazyWorldLogged distinguisher}[M2 z.2] ≤ ε := by
  have hrun : lazyWorldLogged distinguisher = (fun z ↦ (z.1.1, z.2.2)) <$>
      M2.run (lazyGame false realPick distinguisher) (Common.SimState.init Common.KState320.zero)
        (∅, []) := by
    simp only [lazyWorldLogged, M2.run, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [hrun, prEvent_map, M2.lazyGame_eq, M2.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z₁ hz₁ ↦ ?_
  obtain ⟨w₁, hw₁, rfl⟩ := M2.quiet_lift distinguisher _ _ z₁ hz₁
  have h₁ : M2.planted z₁.2.2 = [] := hw₁
  by_cases hv : ZkValid z₁.1.1.n z₁.1.1.logInvRate
  · simp only [hv, ↓reduceIte, M2.run_bind]
    refine (prEvent_bind_le_prEvent_of_support _ _
      (fun z₂ ↦ PlantedCollide z₁.1.1.n z₁.1.1.logInvRate z₁.1.1.data z₂.1.1) _
      fun z₂ hz₂ hnd ↦ ?_).trans ?_
    · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z₃ hz₃ hM ↦ hM ?_
      obtain ⟨w₂, hw₂, rfl⟩ := M2.quiet_lift _ _ _ z₂ hz₂
      obtain ⟨w₃, hw₃, hpre⟩ := M2.plants_afterMasks _ hv _ _ _ z₃ hz₃
      show (M2.planted z₃.2.2).Nodup
      rw [hw₃, hw₂, h₁, List.append_nil, List.nil_append]
      exact (not_not.1 hnd).sublist hpre.sublist
    · have hm := M2.map_run_liftCoins (draws zkAttempts (uniformTable (z₁.1.1.n + 2))) z₁.1.2 z₁.2
      have hε := h z₁.1.1.n z₁.1.1.logInvRate z₁.1.1.data hv
      rw [masksLaw, ← hm, prEvent_map] at hε
      exact hε
  · simp only [hv, ↓reduceIte, M2.run_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hM ↦ hM ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    show (M2.planted z₁.2.2).Nodup
    rw [h₁]
    exact List.nodup_nil

end LeanPcs.Zk

end
