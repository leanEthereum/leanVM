module

public import LeanVM.Pcs.Zk.Step.M1Defs

/-!
# What the environment over `quietBase` writes in the log

The facts on the environment of the game's moves that the bound on `M1` reads, each on the
support of one move.

* `EnvInv`: every row a history sends for the tree of level `0` is opened in the log, and after a
  `query` answered by the matrix `0` at some positions the run awaits their rows.
* `envInv_step`: a move keeps `EnvInv` and appends to the log queries of `H` only, or programmed
  points only.
* `gamePost_log`: the end of the game appends queries of `H` only.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural arrayMapM_natural claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- The log of a state of the strategy's run. -/
def logOf {n : Nat} (s : GameState n × (RomSim × QState)) : List LazyEvent := s.2.2.2

/-- Events that are all queries of `H`. -/
def AllHashed (w : List LazyEvent) : Prop := ∀ e ∈ w, ∃ data, e = LazyEvent.hashed data

/-- Events that are all programmed points. -/
def AllOpened (w : List LazyEvent) : Prop := ∀ e ∈ w, ∃ data, e = LazyEvent.opened data

/-- **The run of an opening awaits the rows of the matrix `0` at the positions `ps`**: it has not
stopped, and the verifier's program is at a query of the tree `0` whose positions, reduced to the
tree's height, are `ps`. -/
def Awaiting (d : LazyDriver (List E)) (ps : List Nat) : Prop :=
  d.stopped = false ∧ d.awaiting = true ∧
    ∃ (ps₀ : List Nat) (k : List (List K) → VerifierProgram (List E)) (tree : Tree) (row : Nat),
      d.program = .query 0 ps₀ k ∧ d.trees[0]? = some (tree, row) ∧
        ps = ps₀.map (· % 2 ^ tree.height)

/-- **What the environment keeps along a history**: every row the history sends for the tree of
level `0` is opened in the log, and if the history ends with a `query` answered by the matrix `0`
at some positions, the run of the opening awaits their rows. -/
def EnvInv {n : Nat} (τ : GHistory n) (s : GameState n × (RomSim × QState)) : Prop :=
  (∀ g, SentRow τ g → LazyEvent.opened g ∈ logOf s) ∧
    ∀ (τ₀ : GHistory n) (ps : List Nat),
      τ = τ₀ ++ [(⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer)] →
        ps = [] ∨ Awaiting s.1.driver ps

/-- The empty history keeps `EnvInv` at every state. -/
theorem envInv_nil {n : Nat} (s : GameState n × (RomSim × QState)) : EnvInv [] s := by
  refine ⟨?_, fun τ₀ ps h ↦ absurd h (by simp)⟩
  rintro g ⟨before, after, ps, opened, row, h, -⟩
  exact absurd h (by simp)

/-! ## What a computation of the game appends to the log -/

theorem allHashed_nil : AllHashed [] := fun _ h ↦ absurd h List.not_mem_nil

theorem allOpened_nil : AllOpened [] := fun _ h ↦ absurd h List.not_mem_nil

theorem AllHashed.append {a b : List LazyEvent} (ha : AllHashed a) (hb : AllHashed b) :
    AllHashed (a ++ b) := fun e he ↦ (List.mem_append.mp he).elim (ha e) (hb e)

theorem allHashed_hashedEvent (t : HFSpec.Domain) : AllHashed (hashedEvent t) := by
  rcases t with _ | _ | _ <;> simp [hashedEvent, AllHashed]

/-- **A computation of the game appends events within `R`**: from every state, its run over
`quietBase` appends to the log some events `w` with `R a w`, `a` the value it returns. -/
def Logs {α : Type} (x : OracleComp LSpec α) (R : α → List LazyEvent → Prop) : Prop :=
  ∀ s : RomSim × QState, ∀ z ∈ support ((inRom quietBase x).run s),
    ∃ w, z.2.2.2 = s.2.2 ++ w ∧ R z.1 w

/-- **A computation of the game appends queries of `H` only.** -/
abbrev HashOnly {α : Type} (x : OracleComp LSpec α) : Prop := Logs x fun _ w ↦ AllHashed w

variable {α β : Type}

theorem Logs.mono {x : OracleComp LSpec α} {R S : α → List LazyEvent → Prop} (h : Logs x R)
    (hRS : ∀ a w, R a w → S a w) : Logs x S := fun s z hz ↦
  let ⟨w, hw, hR⟩ := h s z hz
  ⟨w, hw, hRS _ _ hR⟩

/-- A returned value appends nothing. -/
theorem logs_pure (a : α) : Logs (pure a : OracleComp LSpec α) fun b w ↦ b = a ∧ w = [] := by
  intro s z hz
  rw [inRom_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨[], (List.append_nil _).symm, rfl, rfl⟩

/-- **A sequence appends** what its first computation appends, then what the second does. -/
theorem Logs.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {R : α → List LazyEvent → Prop} {S : α → β → List LazyEvent → Prop}
    {T : β → List LazyEvent → Prop} (hx : Logs x R) (hf : ∀ a, Logs (f a) (S a))
    (h : ∀ a w₁ b w₂, R a w₁ → S a b w₂ → T b (w₁ ++ w₂)) : Logs (x >>= f) T := by
  intro s z hz
  rw [inRom_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨w₁, hw₁, hR⟩ := hx s y hy
  obtain ⟨w₂, hw₂, hS⟩ := hf _ _ z hz
  exact ⟨w₁ ++ w₂, by rw [hw₂, hw₁, List.append_assoc], h _ _ _ _ hR hS⟩

/-- A mapped computation appends what the computation appends. -/
theorem Logs.map {x : OracleComp LSpec α} {R : α → List LazyEvent → Prop} (hx : Logs x R)
    (f : α → β) : Logs (f <$> x) fun b w ↦ ∃ a, f a = b ∧ R a w := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind (fun a ↦ logs_pure (f a)) fun a w₁ b w₂ h₁ h₂ ↦
    ⟨a, h₂.1.symm, by rw [h₂.2, List.append_nil]; exact h₁⟩

theorem hashOnly_pure (a : α) : HashOnly (pure a : OracleComp LSpec α) :=
  (logs_pure a).mono fun _ _ h ↦ h.2 ▸ allHashed_nil

theorem HashOnly.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β} (hx : HashOnly x)
    (hf : ∀ a, HashOnly (f a)) : HashOnly (x >>= f) :=
  Logs.bind hx hf fun _ _ _ _ h₁ h₂ ↦ h₁.append h₂

theorem HashOnly.map {x : OracleComp LSpec α} (hx : HashOnly x) (f : α → β) :
    HashOnly (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun a ↦ hashOnly_pure _

/-- A query of `ZSpec` appends queries of `H` only. -/
theorem hashOnly_inl (t : ZSpec.Domain) :
    HashOnly (liftM (LSpec.query (.inl t)) : OracleComp LSpec (LSpec.Range (.inl t))) := by
  intro s z hz
  have hrun : (inRom quietBase (liftM (LSpec.query (.inl t)) :
      OracleComp LSpec (LSpec.Range (.inl t)))).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (simulateQ loggedBase.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run s.1)).run s.2 := by
    rw [inRom_run]
    simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rfl
  rw [hrun, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hinv : ∀ (t : HFSpec.Domain) (s' : QState), (∃ w, s'.2 = s.2.2 ++ w ∧ AllHashed w) →
      ∀ y ∈ support ((loggedBase.oracle t).run s'), ∃ w, y.2.2 = s.2.2 ++ w ∧ AllHashed w := by
    rintro t s' ⟨w, hw, hall⟩ y hy
    have hrun : (loggedBase.oracle t).run s' =
        (fun r ↦ (r.1, (r.2, s'.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s'.1 := rfl
    rw [hrun, support_map] at hy
    obtain ⟨r, -, rfl⟩ := hy
    exact ⟨w ++ hashedEvent t, by rw [hw, List.append_assoc],
      hall.append (allHashed_hashedEvent t)⟩
  exact simulateQ_run_preserves_inv_of_query loggedBase.oracle
    (fun s' : QState ↦ ∃ w, s'.2 = s.2.2 ++ w ∧ AllHashed w) hinv _ s.2
    ⟨[], (List.append_nil _).symm, allHashed_nil⟩ r hr

/-- The programming of a point appends the point. -/
theorem logs_program (data : Bytes) (digest : Digest320) :
    Logs (lazyOps.program data digest) fun _ w ↦ w = [LazyEvent.opened data] := by
  intro s z hz
  have hrun : (inRom quietBase (lazyOps.program data digest)).run s =
      pure ((), (s.1, (s.2.1.cacheQuery (.inl (hKey data)) (digest320Equiv digest),
        s.2.2 ++ [.opened data]))) := rfl
  rw [hrun, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨_, rfl, rfl⟩

theorem hashOnly_hash (data : Bytes) : HashOnly (lazyOps.hash data) := hashOnly_inl _

theorem hashOnly_perm (x : KeccakState) : HashOnly (lazyOps.perm x) := hashOnly_inl _

/-- A computation of the statement's model appends queries of `H` only. -/
theorem hashOnly_lift (c : Rpm.Comp α) : HashOnly (lazyOps.lift c) := by
  show HashOnly (c.interp askL)
  induction c with
  | pure a => exact hashOnly_pure a
  | query q k ih =>
    rw [Rpm.Free.interp_query]
    refine HashOnly.bind ?_ ih
    rcases q with n | x | y <;> exact hashOnly_inl _

/-! ## The computations that append queries of `H` only, a monad -/

/-- **The computations of the game that append queries of `H` only.** -/
def HashComp (α : Type) : Type := {x : OracleComp LSpec α // HashOnly x}

instance : Monad HashComp where
  pure a := ⟨pure a, hashOnly_pure a⟩
  bind x f := ⟨x.1 >>= fun a ↦ (f a).1, HashOnly.bind x.2 fun a ↦ (f a).2⟩

/-- The computation of one that appends queries of `H` only. -/
def HashComp.val (q : HashComp α) : OracleComp LSpec α := q.1

instance : LawfulMonad HashComp := LawfulMonad.mk'
  (id_map := fun x ↦ Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f ↦ Subtype.ext (pure_bind a fun a ↦ (f a).1))
  (bind_assoc := fun x f g ↦ Subtype.ext (bind_assoc x.1 (fun a ↦ (f a).1) fun b ↦ (g b).1))

theorem HashComp.hashOnly {x : OracleComp LSpec α} (q : HashComp α) (h : q.val = x) :
    HashOnly x :=
  h ▸ q.2

/-- The tree hash, among the computations that append queries of `H` only. -/
def hashH (data : Bytes) : HashComp Digest320 := ⟨lazyOps.hash data, hashOnly_hash data⟩

/-- The permutation, among the computations that append queries of `H` only. -/
def permH (x : KeccakState) : HashComp KeccakState := ⟨lazyOps.perm x, hashOnly_perm x⟩

theorem hashOnly_absorb (sp : Sponge) (x : E) (t : Nat) :
    HashOnly (absorb lazyOps.perm sp x t) :=
  HashComp.hashOnly _ (absorb_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH sp x t)

theorem hashOnly_squeeze (sp : Sponge) : HashOnly (squeeze lazyOps.perm sp) :=
  HashComp.hashOnly _ (squeeze_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH sp)

theorem hashOnly_absorbNonce (sp : Sponge) (x : E) : HashOnly (absorbNonce lazyOps.perm sp x) :=
  HashComp.hashOnly _ (absorbNonce_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH sp x)

theorem hashOnly_findNonceBelow (bits : Nat) (sp : Sponge) (fuel : Nat) :
    HashOnly (findNonceBelow lazyOps.perm bits sp fuel) :=
  HashComp.hashOnly _ (findNonceBelow_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH bits sp fuel)

theorem hashOnly_arrayMapM {γ δ : Type} (f : γ → OracleComp LSpec δ) (hf : ∀ a, HashOnly (f a))
    (arr : Array γ) : HashOnly (arr.mapM f) :=
  HashComp.hashOnly _ (arrayMapM_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun a ↦ (⟨f a, hf a⟩ : HashComp δ)) arr)

theorem hashOnly_levelsH (k : Nat) (level : Array Digest320) :
    HashOnly (levelsH lazyOps.hash k level) :=
  HashComp.hashOnly _ (levelsH_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashH k level)

theorem hashOnly_buildTreeH (height : Nat) (word : Word) :
    HashOnly (buildTreeH lazyOps.hash height word) :=
  HashComp.hashOnly _ (buildTreeH_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashH height word)

theorem hashOnly_oodPointWith (shape : Shape) (root : Digest320) :
    HashOnly (oodPointWith lazyOps.perm shape root) :=
  HashComp.hashOnly _ (oodPointWith_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH shape root)

theorem hashOnly_claimSeedWith (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) : HashOnly (claimSeedWith lazyOps.perm shape commitment claim) :=
  HashComp.hashOnly _ (claimSeedWith_natural (m := HashComp) (n := OracleComp LSpec)
    HashComp.val (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH shape commitment claim)

theorem hashOnly_verifyFoldsH (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    HashOnly (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof) :=
  HashComp.hashOnly _ (verifyFoldsH_natural (m := HashComp) (n := OracleComp LSpec)
    HashComp.val (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashH permH shape commitment claim proof)

theorem hashOnly_plantLevels (height : Nat) : HashOnly (plantLevels lazyOps height) := by
  unfold plantLevels
  exact (hashOnly_arrayMapM _ (fun _ ↦ hashOnly_lift _) _).bind fun leaves ↦
    (hashOnly_levelsH _ _).bind fun _ ↦ hashOnly_pure _

/-- Steps of a proof that a computation appends queries of `H` only: the pieces, sequences and
cases. -/
local macro "hash_steps" : tactic => `(tactic| repeat' first
  | with_reducible exact hashOnly_pure _
  | with_reducible exact hashOnly_absorb _ _ _
  | with_reducible exact hashOnly_squeeze _
  | with_reducible exact hashOnly_absorbNonce _ _
  | with_reducible exact hashOnly_findNonceBelow _ _ _
  | with_reducible exact hashOnly_buildTreeH _ _
  | with_reducible refine HashOnly.bind ?_ fun _ ↦ ?_
  | split)

/-! ## The moves -/

/-- A move of the script other than `query` and `rows` appends queries of `H` only. -/
theorem hashOnly_driveLazy (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type}
    (q : Move Word) (hq : q ≠ .query) (hrows : ∀ opened, q ≠ .rows opened) (d : LazyDriver A) :
    HashOnly ((driveLazy lazyOps fuel fallback q).run d) := by
  cases q with
  | query => exact absurd rfl hq
  | rows opened => exact absurd rfl (hrows opened)
  | send x => simp only [driveLazy, StateT.run]; hash_steps
  | sample => simp only [driveLazy, StateT.run]; hash_steps
  | grind => simp only [driveLazy, StateT.run]; hash_steps
  | commit word => simp only [driveLazy, StateT.run]; hash_steps

/-- **A `query` is answered without a call**, and if it is answered by the matrix `0` at some
positions the run awaits their rows. -/
theorem driveLazy_query (fuel : Nat) (d : LazyDriver (List E)) :
    ∃ v : Move.Answer (Move.query : Move Word) × LazyDriver (List E),
      (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .query).run d = pure v ∧
        ∀ ps : List Nat, v.1 = ((0, ps) : Move.Answer (Move.query : Move Word)) →
          ps = [] ∨ Awaiting v.2 ps := by
  simp only [driveLazy, StateT.run]
  split
  · split
    · exact ⟨_, rfl, fun ps h ↦ .inl (Prod.mk.inj h).2.symm⟩
    · refine ⟨_, rfl, fun ps' h ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr ⟨by assumption, rfl, _, _, _, _, by assumption, by assumption, rfl⟩
  · exact ⟨_, rfl, fun ps h ↦ .inl (Prod.mk.inj h).2.symm⟩

/-- Programming a list of points appends them. -/
theorem logs_forM {γ : Type} (f : γ → OracleComp LSpec PUnit) (data : γ → Bytes)
    (hf : ∀ a, Logs (f a) fun _ w ↦ w = [LazyEvent.opened (data a)]) :
    ∀ l : List γ, Logs (l.forM f) fun _ w ↦ w = l.map fun a ↦ LazyEvent.opened (data a)
  | [] => (logs_pure _).mono fun _ _ h ↦ h.2
  | a :: l => Logs.bind (hf a) (fun _ ↦ logs_forM f data hf l) fun _ _ _ _ h₁ h₂ ↦ by
    rw [h₁, h₂]
    rfl

/-- **A `rows` move programs points only**, and if the run awaits the rows of the matrix `0` at
some positions, the rows paired with them are among the programmed points. -/
theorem logs_rows (fuel : Nat) (opened : List (List K)) (d : LazyDriver (List E)) :
    Logs ((driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.rows opened)).run d) fun _ w ↦
      AllOpened w ∧ ∀ ps, Awaiting d ps → ∀ row ∈ (ps.zip opened).map Prod.snd,
        LazyEvent.opened (rowBytes row) ∈ w := by
  simp only [driveLazy, StateT.run]
  split
  · rename_i i ps k hstop hawait hprog
    split
    · rename_i htree
      refine (logs_pure _).mono fun _ w h ↦ ⟨h.2 ▸ allOpened_nil, ?_⟩
      rintro ps' ⟨-, -, ps₀, k', tree', row', hprog', htree', -⟩
      rw [hprog] at hprog'
      obtain ⟨rfl, -, -⟩ := VerifierProgram.query.inj hprog'
      rw [htree] at htree'
      exact absurd htree' (by simp)
    · rename_i tree row htree
      split
      · rename_i hi
        refine Logs.bind (logs_forM _ (fun y ↦ rowBytes y.2) (fun ⟨_, _⟩ ↦ logs_program _ _) _)
          (fun _ ↦ logs_pure _) ?_
        rintro _ w₁ _ w₂ hw₁ ⟨-, rfl⟩
        rw [List.append_nil, hw₁]
        refine ⟨fun e he ↦ ?_, ?_⟩
        · obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
          exact ⟨_, rfl⟩
        · rintro ps' ⟨-, -, ps₀, k', tree', row', hprog', htree', rfl⟩ leaf hleaf
          rw [hprog] at hprog'
          obtain ⟨-, rfl, -⟩ := VerifierProgram.query.inj hprog'
          subst hi
          rw [htree] at htree'
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj htree')
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hleaf
          exact List.mem_map.mpr ⟨y, hy, rfl⟩
      · rename_i hi
        refine (logs_pure _).mono fun _ w h ↦ ⟨h.2 ▸ allOpened_nil, ?_⟩
        rintro ps' ⟨-, -, ps₀, k', tree', row', hprog', -, -⟩
        rw [hprog] at hprog'
        obtain ⟨rfl, -, -⟩ := VerifierProgram.query.inj hprog'
        exact absurd rfl hi
  · rename_i hne
    refine (logs_pure _).mono fun _ w h ↦ ⟨h.2 ▸ allOpened_nil, ?_⟩
    rintro ps' ⟨hstop, hawait, ps₀, k', tree', row', hprog', -, -⟩
    exact absurd hprog' (hne _ _ _ hstop hawait)

theorem hashOnly_plantStep (n logInvRate : Nat) : HashOnly (plantStep n logInvRate) := by
  unfold plantStep
  exact (hashOnly_plantLevels _).bind fun _ ↦ (hashOnly_oodPointWith _ _).bind fun _ ↦
    (hashOnly_oodPointWith _ _).bind fun _ ↦ hashOnly_pure _

theorem hashOnly_openStep (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n)
    (value : E) : HashOnly (openStep n logInvRate commitment p value) := by
  unfold openStep
  exact (hashOnly_oodPointWith _ _).bind fun _ ↦ (hashOnly_claimSeedWith _ _ _).bind fun _ ↦
    hashOnly_pure _

/-- **A move of the script in the game appends what it appends in the run of the opening.** -/
theorem logs_gameMove_iop (choice : ZeroKnowledgeChoice) (mv : Move Word)
    (g : GameState choice.n) {R : mv.Answer × LazyDriver (List E) → List LazyEvent → Prop}
    (h : Logs ((driveLazy lazyOps grindTries (fun _ ↦ (0, [])) mv).run g.driver) R) :
    Logs ((gameMove choice (.iop mv)).run g) fun y w ↦
      ∃ a, (a.1, { g with driver := a.2 }) = y ∧ R a w := by
  show Logs ((fun y ↦ (y.1, { g with driver := y.2 })) <$>
    (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) mv).run g.driver) _
  exact h.map _

/-- A move of the game other than a `query` and a `rows` move of the script appends queries of
`H` only. -/
theorem hashOnly_gameMove (choice : ZeroKnowledgeChoice) (q : GMove choice.n)
    (hq : q ≠ .iop .query) (hrows : ∀ opened, q ≠ .iop (.rows opened))
    (g : GameState choice.n) : HashOnly ((gameMove choice q).run g) := by
  cases q with
  | plant =>
    rw [gameMove_plant_run]
    exact (hashOnly_plantStep _ _).bind fun _ ↦ hashOnly_pure _
  | announce o =>
    rw [gameMove_announce_run]
    refine (hashOnly_lift _).bind fun pd ↦ ?_
    split
    · exact (hashOnly_openStep _ _ _ _ _).bind fun _ ↦ hashOnly_pure _
    · exact hashOnly_pure _
  | iop mv =>
    exact (logs_gameMove_iop choice mv g (hashOnly_driveLazy _ _ mv (fun h ↦ hq (congrArg _ h))
      (fun opened h ↦ hrows opened (congrArg _ h)) g.driver)).mono fun _ _ ⟨_, _, h⟩ ↦ h

theorem hashOnly_lazyEnd (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n)
    (value : E) (driver : LazyDriver (List E)) :
    HashOnly (lazyEnd n logInvRate commitment p value driver) := by
  unfold lazyEnd
  split
  · exact hashOnly_pure _
  · refine (hashOnly_verifyFoldsH _ _ _ _).bind fun r ↦ ?_
    split <;> exact hashOnly_pure _

/-- The end of the game appends queries of `H` only. -/
theorem hashOnly_gameEnd (choice : ZeroKnowledgeChoice) (g : GameState choice.n) :
    HashOnly (gameEnd choice g) := by
  unfold gameEnd
  split
  · exact hashOnly_pure _
  · split
    · exact hashOnly_lift _
    · exact (hashOnly_lazyEnd _ _ _ _ _ _).bind fun _ ↦ hashOnly_lift _

/-! ## The environment -/

/-- **A `query` of the script in the game** returns one answer and state, with no call. -/
theorem gameMove_query_run (choice : ZeroKnowledgeChoice) (g : GameState choice.n) :
    ∃ v : Move.Answer (Move.query : Move Word) × LazyDriver (List E),
      (gameMove choice (.iop .query)).run g = pure (v.1, { g with driver := v.2 }) ∧
        ∀ ps : List Nat, v.1 = ((0, ps) : Move.Answer (Move.query : Move Word)) →
          ps = [] ∨ Awaiting v.2 ps := by
  obtain ⟨v, hv, hprop⟩ := driveLazy_query grindTries g.driver
  refine ⟨v, ?_, hprop⟩
  show (fun y ↦ (y.1, { g with driver := y.2 })) <$>
    (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) .query).run g.driver = _
  rw [hv]
  rfl

/-- The support of a move of the environment over `quietBase`. -/
theorem mem_support_gameEnv {choice : ZeroKnowledgeChoice} {q : GMove choice.n}
    {s : GameState choice.n × (RomSim × QState)}
    {z : q.Answer × GameState choice.n × (RomSim × QState)}
    (hz : z ∈ support ((gameEnv quietBase choice q).run s)) :
    ((z.1, z.2.1), z.2.2) ∈ support ((inRom quietBase ((gameMove choice q).run s.1)).run s.2) := by
  rw [gameEnv, inRomS_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact hr

/-- **A move of the environment keeps `EnvInv` and appends to the log** queries of `H` only, or
programmed points only. -/
theorem envInv_step (choice : ZeroKnowledgeChoice) (τ : GHistory choice.n) (q : GMove choice.n)
    (s : GameState choice.n × (RomSim × QState)) (h : EnvInv τ s) :
    ∀ z ∈ support ((gameEnv quietBase choice q).run s),
      EnvInv (τ ++ [⟨q, z.1⟩]) z.2 ∧
        ∃ w, logOf z.2 = logOf s ++ w ∧ (AllHashed w ∨ AllOpened w) := by
  intro z hz
  have hz' := mem_support_gameEnv hz
  -- what the move appends
  have hkind : ∃ w, logOf z.2 = logOf s ++ w ∧ (AllHashed w ∨ AllOpened w) := by
    by_cases hq : q = .iop .query
    · subst hq
      obtain ⟨v, hrun, -⟩ := gameMove_query_run choice s.1
      rw [hrun] at hz'
      obtain ⟨w, hw, -, rfl⟩ := logs_pure _ _ _ hz'
      exact ⟨[], hw, .inl allHashed_nil⟩
    by_cases hrows : ∃ opened, q = .iop (.rows opened)
    · obtain ⟨opened, rfl⟩ := hrows
      obtain ⟨w, hw, -, -, hall, -⟩ :=
        logs_gameMove_iop choice _ s.1 (logs_rows grindTries opened s.1.driver) _ _ hz'
      exact ⟨w, hw, .inr hall⟩
    · obtain ⟨w, hw, hall⟩ := hashOnly_gameMove choice q hq
        (fun opened h ↦ hrows ⟨opened, h⟩) s.1 _ _ hz'
      exact ⟨w, hw, .inl hall⟩
  refine ⟨⟨fun g hg ↦ ?_, fun τ₀ ps hlast ↦ ?_⟩, hkind⟩
  · obtain ⟨w, hw, -⟩ := hkind
    rw [hw]
    rcases (sentRow_concat_iff τ q z.1 g).mp hg with
      hsent | ⟨τ₀, ps, opened, row, hτ, rfl, hrow, rfl⟩
    · exact List.mem_append_left _ (h.1 g hsent)
    · rcases h.2 τ₀ ps hτ with rfl | hawait
      · simp at hrow
      · obtain ⟨w', hw', -, -, -, hmem⟩ :=
          logs_gameMove_iop choice _ s.1 (logs_rows grindTries opened s.1.driver) _ _ hz'
        have hww : w = w' := List.append_cancel_left (hw.symm.trans hw')
        rw [hww]
        exact List.mem_append_right _ (hmem ps hawait row hrow)
  · obtain ⟨-, hlast'⟩ := List.append_inj' hlast rfl
    obtain ⟨hq, hans⟩ := Sigma.mk.inj (List.singleton_inj.mp hlast')
    subst hq
    obtain ⟨v, hrun, hprop⟩ := gameMove_query_run choice s.1
    rw [hrun] at hz'
    obtain ⟨-, -, hval, -⟩ := logs_pure _ _ _ hz'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hval
    rcases hprop ps (h1.symm.trans (eq_of_heq hans)) with hnil | hawait
    · exact .inl hnil
    · refine .inr ?_
      rw [h2]
      exact hawait

/-- **The end of the game appends queries of `H` only.** -/
theorem gamePost_log (choice : ZeroKnowledgeChoice)
    (z : Unit × GameState choice.n × (RomSim × QState)) :
    ∀ out ∈ support (gamePost quietBase choice z),
      ∃ w, out.2.2.2 = logOf z.2 ++ w ∧ AllHashed w :=
  fun out hout ↦ hashOnly_gameEnd choice z.2.1 z.2.2 out hout

end LeanPcs.Zk

end
