module

public import LeanVM.Pcs.Zk.Step.MerkleUntilBad

/-!
# The oracles of the Merkle-lazy run answer a repeated call alike

In the run of the Merkle-lazy game over the two random oracles lazily sampled (`runR`), the tree
hash `H` is answered from a cache and the permutation by the indifferentiability simulator, which
keeps the edges it answered. A call made twice is answered alike, as long as no point of `H` is
programmed over another digest and no inverse call draws a state the simulator already answered
a forward call at.

* `EdgesLe`, `PermExt`, `HashExt`: the forward calls the simulator holds stay, and a permutation
  and a hash in `Id` answer as the simulator's edges and as the cache of `H`.
* `mem_support_runR_hash`, `mem_support_runR_perm`: a call is held after it is made, and what
  was held before stays.
* `runR_edges_suffix`, `edgesLe_of_suffix`: any computation of the game only adds edges, so the
  forward calls stay if the sources of the edges at the end are distinct (`SrcNodup`).
* `frozen`: a computation of calls of `H` and of forward calls of the permutation (`HPSpec`)
  returns what it returns in `Id` over any hash and permutation that answer as the oracles do at
  its end.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

variable {α β : Type}

/-! ## What the oracles hold -/

/-- **The forward calls the simulator holds stay**: every forward call that the edges of `σ`
answer, the edges of `σ'` answer alike. -/
def EdgesLe (σ σ' : RomSim) : Prop :=
  ∀ x y, Common.forwardLookup σ.edges x = some y → Common.forwardLookup σ'.edges x = some y

theorem EdgesLe.refl (σ : RomSim) : EdgesLe σ σ := fun _ _ h ↦ h

theorem EdgesLe.trans {σ₁ σ₂ σ₃ : RomSim} (h₁ : EdgesLe σ₁ σ₂) (h₂ : EdgesLe σ₂ σ₃) :
    EdgesLe σ₁ σ₃ := fun x y h ↦ h₂ x y (h₁ x y h)

/-- **A permutation in `Id` answers as the simulator**: at every forward call the edges answer. -/
def PermExt (σ : RomSim) (π : KeccakState → Id KeccakState) : Prop :=
  ∀ (x : KeccakState) (y : Common.KState320),
    Common.forwardLookup σ.edges (state320Equiv x) = some y → π x = state320Equiv.symm y

/-- **A hash in `Id` answers as the cache of `H`**: at every point whose input of the hash the
cache answers. -/
def HashExt (c : RomCache) (H : Bytes → Id Digest320) : Prop :=
  ∀ (data : Bytes) (u : Common.DigestBytes320),
    c (.inl (hKey data)) = some u → H data = digest320Equiv.symm u

theorem PermExt.mono {σ σ' : RomSim} {π : KeccakState → Id KeccakState} (h : PermExt σ' π)
    (hle : EdgesLe σ σ') : PermExt σ π := fun x y hx ↦ h x y (hle _ _ hx)

theorem HashExt.mono {c c' : RomCache} {H : Bytes → Id Digest320} (h : HashExt c' H)
    (hle : c ≤ c') : HashExt c H := fun data u hu ↦ h data u (hle hu)

/-- Some hash and some permutation in `Id` answer as the oracles. -/
theorem exists_ext (σ : RomSim) (c : RomCache) :
    ∃ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState), HashExt c H ∧ PermExt σ π := by
  refine ⟨fun data ↦ (((c (.inl (hKey data)) : Option Common.DigestBytes320).map
      digest320Equiv.symm).getD default : Digest320),
    fun x ↦ (((Common.forwardLookup σ.edges (state320Equiv x)).map
      state320Equiv.symm).getD default : KeccakState), fun data u hu ↦ ?_, fun x y hx ↦ ?_⟩
  · show ((c (.inl (hKey data)) : Option Common.DigestBytes320).map
      digest320Equiv.symm).getD default = _
    rw [hu]
    rfl
  · show ((Common.forwardLookup σ.edges (state320Equiv x)).map state320Equiv.symm).getD default = _
    rw [hx]
    rfl

/-! ## The edges -/

/-- The newest edge answers its source, and the older edges the other states. -/
theorem forwardLookup_cons (a b : Common.KState320)
    (edges : Common.PermutationEdges Common.KState320) (x : Common.KState320) :
    Common.forwardLookup ((a, b) :: edges) x =
      if a = x then some b else Common.forwardLookup edges x := by
  rw [Common.forwardLookup]

/-- An edge at a state that had none keeps every forward call. -/
theorem edgesLe_cons {σ σ' : RomSim} {a b : Common.KState320}
    (hnone : Common.forwardLookup σ.edges a = none) (he : σ'.edges = (a, b) :: σ.edges) :
    EdgesLe σ σ' := by
  intro x y h
  have hne : a ≠ x := fun e ↦ by rw [e, h] at hnone; cases hnone
  rw [he, forwardLookup_cons]
  simp only [hne, ↓reduceIte]
  exact h

/-- **The sources of the simulator's edges are distinct**: no inverse call drew a state that a
forward call was answered at. -/
def SrcNodup (σ : RomSim) : Prop := (σ.edges.map Prod.fst).Nodup

/-- An answered forward call is an edge. -/
theorem mem_of_forwardLookup : ∀ (edges : Common.PermutationEdges Common.KState320)
    (x y : Common.KState320), Common.forwardLookup edges x = some y → (x, y) ∈ edges
  | [], _, _, h => by simp [Common.forwardLookup] at h
  | (a, b) :: edges, x, y, h => by
    rw [forwardLookup_cons] at h
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte, Option.some.injEq] at h
      rw [hax, h]
      exact List.mem_cons_self
    · simp only [hax, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_forwardLookup edges x y h)

/-- A forward call answered by a suffix of edges whose sources are distinct is answered alike by
all of them. -/
theorem forwardLookup_of_suffix : ∀ (ext edges : Common.PermutationEdges Common.KState320)
    (x y : Common.KState320), ((ext ++ edges).map Prod.fst).Nodup →
    Common.forwardLookup edges x = some y → Common.forwardLookup (ext ++ edges) x = some y
  | [], _, _, _, _, h => h
  | (a, b) :: ext, edges, x, y, hnd, h => by
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    have ih := forwardLookup_of_suffix ext edges x y hnd.2 h
    have hne : a ≠ x := by
      rintro rfl
      exact hnd.1 (List.mem_map.mpr ⟨(a, y), mem_of_forwardLookup _ _ _ ih, rfl⟩)
    rw [List.cons_append, forwardLookup_cons]
    simp only [hne, ↓reduceIte]
    exact ih

/-- **The forward calls stay under edges added with distinct sources.** -/
theorem edgesLe_of_suffix {σ σ' : RomSim} (hs : σ.edges <:+ σ'.edges) (hnd : SrcNodup σ') :
    EdgesLe σ σ' := by
  obtain ⟨ext, he⟩ := hs
  intro x y h
  rw [← he]
  exact forwardLookup_of_suffix ext σ.edges x y (by rw [he]; exact hnd) h

/-- Edges with distinct sources have distinct sources at every suffix. -/
theorem SrcNodup.of_suffix {σ σ' : RomSim} (hnd : SrcNodup σ') (hs : σ.edges <:+ σ'.edges) :
    SrcNodup σ :=
  List.Nodup.sublist (List.Sublist.map _ hs.sublist) hnd

/-- A replayed step of the simulator only adds an edge. -/
theorem replayStep_suffix (σ : RomSim)
    (e : Common.PermutationQuery Common.KState320 × Common.KState320) :
    σ.edges <:+ (Common.replayStep σ e).edges := by
  obtain ⟨q, a⟩ := e
  cases q with
  | forward x =>
    simp only [Common.replayStep]
    split
    · exact List.suffix_refl _
    · split <;> exact List.suffix_cons _ _
  | inverse y =>
    simp only [Common.replayStep]
    split
    · exact List.suffix_refl _
    · exact List.suffix_cons _ _

/-- A call of the adversary's oracles only adds an edge. -/
theorem advImpl2_suffix (t : RSpec.Domain) (σ : RomSim) {z}
    (hz : z ∈ support ((Common.advImpl2 Common.padding320 t).run σ)) :
    σ.edges <:+ z.2.edges := by
  rcases t with n | m | q
  · rw [Common.snd_eq_of_mem_support_liftM _ σ hz]
  · rw [Common.snd_eq_of_mem_support_liftM _ σ hz]
  · rw [Common.simulator2_step_replay Common.padding320 q σ hz]
    exact replayStep_suffix _ _

/-- **Any computation of the game only adds edges to the simulator's.** -/
theorem runR_edges_suffix (X : OracleComp LSpec α) (σ : RomSim) (c : RomCache) :
    ∀ z ∈ support (runR X σ c), σ.edges <:+ z.1.2.edges := by
  induction X using OracleComp.inductionOn generalizing σ c with
  | pure a =>
    intro z hz
    simp only [runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact List.suffix_refl _
  | query_bind t k ih =>
    intro w hw
    rw [runR_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    refine List.IsSuffix.trans ?_ (ih _ _ _ w hw)
    rcases t with t | ⟨data, digest⟩ | leaves
    · have hz' : z ∈ support (runR (liftM (LSpec.query (.inl t))) σ c) := hz
      rw [runR_query_inl] at hz'
      exact forall_mem_support_simulateQ_run_of_bad (Common.advImpl2 Common.padding320)
        (fun σ' ↦ σ.edges <:+ σ'.edges) (fun q s hs y hy ↦ hs.trans (advImpl2_suffix q s hy)) _
        (List.suffix_refl _) z.1 (Common.fst_mem_support_of_mem_support_rom hz')
    · have hz' : z ∈ support (runR (lazyOps.program data digest) σ c) := hz
      rw [runR_program, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact List.suffix_refl _
    · have hz' : z ∈ support (runR (lazyOps.note leaves) σ c) := hz
      rw [runR_note, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact List.suffix_refl _

/-! ## A call of `H` and a forward call of the permutation -/

/-- **A call of `H` in the run**: the simulator is untouched, the cache keeps what it held, and
holds the answer. -/
theorem mem_support_runR_hash {data : Bytes} {σ : RomSim} {c : RomCache}
    {z : (Digest320 × RomSim) × RomCache} (hz : z ∈ support (runR (lazyOps.hash data) σ c)) :
    z.1.2 = σ ∧ c ≤ z.2 ∧ z.2 (.inl (hKey data)) = some (digest320Equiv z.1.1) := by
  rw [runR_hash, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨hle, hat, -⟩ := Common.roStep_support (hs := HFS) (.inl (hKey data)) c hr
  refine ⟨rfl, hle, ?_⟩
  rw [hat, digest320Equiv.apply_symm_apply]

/-- A forward step of the simulator: its edges answer the call, and keep every forward call they
answered. -/
theorem simulator2_forward_support (x : Common.KState320) (σ : RomSim)
    {z : Common.KState320 × RomSim}
    (hz : z ∈ support ((Common.simulator2 Common.padding320 (.forward x)).run σ)) :
    Common.forwardLookup z.2.edges x = some z.1 ∧ EdgesLe σ z.2 := by
  simp only [Common.simulator2, StateT.run_mk] at hz
  split at hz
  · next y hy =>
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hy, EdgesLe.refl _⟩
  · next hy =>
    split at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact ⟨by rw [forwardLookup_cons]; simp only [↓reduceIte], edgesLe_cons hy rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact ⟨by rw [forwardLookup_cons]; simp only [↓reduceIte], edgesLe_cons hy rfl⟩

/-- **A forward call of the permutation in the run**: the simulator keeps every forward call it
answered and holds the answer, and the cache keeps what it held. -/
theorem mem_support_runR_perm {x : KeccakState} {σ : RomSim} {c : RomCache}
    {z : (KeccakState × RomSim) × RomCache} (hz : z ∈ support (runR (lazyOps.perm x) σ c)) :
    EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∃ y, Common.forwardLookup z.1.2.edges (state320Equiv x) = some y ∧
        z.1.1 = state320Equiv.symm y := by
  have hz' : z ∈ support (runR (liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))) σ c) := hz
  rw [runR_query_inl] at hz'
  have hc := Common.le_of_mem_support_run _ c hz'
  have h1 := Common.fst_mem_support_of_mem_support_rom hz'
  simp only [toRSpec, RpmVcv.mapQ, simulateQ_map, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_map, support_map,
    Set.mem_image] at h1
  obtain ⟨p, hp, hpz⟩ := h1
  obtain ⟨h2, h3⟩ := simulator2_forward_support _ σ hp
  rw [← hpz]
  exact ⟨h3, hc, p.1, h2, rfl⟩

/-! ## Computations of calls of `H` and of forward calls of the permutation -/

/-- **The tree hash and the forward permutation as oracles.** -/
abbrev HPSpec := (Bytes →ₒ Digest320) + (KeccakState →ₒ KeccakState)

/-- A call of the tree hash. -/
def hpHash (data : Bytes) : OracleComp HPSpec Digest320 := liftM (HPSpec.query (.inl data))

/-- A forward call of the permutation. -/
def hpPerm (x : KeccakState) : OracleComp HPSpec KeccakState := liftM (HPSpec.query (.inr x))

/-- The two calls in the game. -/
def hpImplL : QueryImpl HPSpec (OracleComp LSpec)
  | .inl data => lazyOps.hash data
  | .inr x => lazyOps.perm x

/-- The two calls in `Id`, a hash and a permutation given. -/
def hpImplId (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) : QueryImpl HPSpec Id
  | .inl data => H data
  | .inr x => π x

/-- A computation of the two calls, in the game. -/
def hpGame (X : OracleComp HPSpec α) : OracleComp LSpec α := simulateQ hpImplL X

/-- A computation of the two calls, in `Id`. -/
def hpId (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (X : OracleComp HPSpec α) :
    Id α :=
  simulateQ (hpImplId H π) X

theorem hpGame_pure (a : α) : hpGame (pure a : OracleComp HPSpec α) = pure a := by
  simp [hpGame]

theorem hpGame_bind (X : OracleComp HPSpec α) (f : α → OracleComp HPSpec β) :
    hpGame (X >>= f) = hpGame X >>= fun a ↦ hpGame (f a) := by
  simp [hpGame]

theorem hpGame_hash (data : Bytes) : hpGame (hpHash data) = lazyOps.hash data := by
  simp [hpGame, hpHash, hpImplL]

theorem hpGame_perm (x : KeccakState) : hpGame (hpPerm x) = lazyOps.perm x := by
  simp [hpGame, hpPerm, hpImplL]

theorem hpId_pure (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (a : α) :
    hpId H π (pure a : OracleComp HPSpec α) = pure a := by
  simp [hpId]

theorem hpId_bind (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)
    (X : OracleComp HPSpec α) (f : α → OracleComp HPSpec β) :
    hpId H π (X >>= f) = hpId H π X >>= fun a ↦ hpId H π (f a) := by
  simp [hpId]

theorem hpId_hash (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (data : Bytes) :
    hpId H π (hpHash data) = H data := by
  simp [hpId, hpHash, hpImplId]

theorem hpId_perm (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)
    (x : KeccakState) : hpId H π (hpPerm x) = π x := by
  simp [hpId, hpPerm, hpImplId]

/-- A call in the run: the oracles keep what they held, and every hash and permutation in `Id`
that answer as they do then give the call's answer. -/
theorem mem_support_runR_hpImplL (t : HPSpec.Domain) {σ : RomSim} {c : RomCache}
    {z : (HPSpec.Range t × RomSim) × RomCache} (hz : z ∈ support (runR (hpImplL t) σ c)) :
    EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧ ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
      HashExt z.2 H → PermExt z.1.2 π → hpImplId H π t = z.1.1 := by
  rcases t with data | x
  · obtain ⟨h1, h2, h3⟩ := mem_support_runR_hash (data := data) hz
    refine ⟨by rw [h1]; exact EdgesLe.refl _, h2, fun H π hH _ ↦ ?_⟩
    exact (hH data _ h3).trans (digest320Equiv.symm_apply_apply _)
  · obtain ⟨h1, h2, y, h3, h4⟩ := mem_support_runR_perm (x := x) hz
    exact ⟨h1, h2, fun H π _ hπ ↦ (hπ x y h3).trans h4.symm⟩

/-- **A computation of calls of `H` and of forward calls of the permutation, in the run**: the
oracles keep what they held, and the computation returns what it returns in `Id` over every hash
and permutation that answer as the oracles do at its end. -/
theorem frozen (X : OracleComp HPSpec α) : ∀ (σ : RomSim) (c : RomCache),
    ∀ z ∈ support (runR (hpGame X) σ c), EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
        HashExt z.2 H → PermExt z.1.2 π → hpId H π X = z.1.1 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro σ c z hz
    simp only [hpGame_pure, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨EdgesLe.refl _, le_rfl, fun H π _ _ ↦ hpId_pure H π a⟩
  | query_bind t k ih =>
    intro σ c w hw
    simp only [hpGame, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at hw
    rw [runR_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    obtain ⟨he, hc, hfr⟩ := ih z.1.1 z.1.2 z.2 w hw
    obtain ⟨he', hc', hstep⟩ := mem_support_runR_hpImplL t hz
    refine ⟨he'.trans he, hc'.trans hc, fun H π hH hπ ↦ ?_⟩
    have h1 := hstep H π (hH.mono hc) (hπ.mono he)
    have h2 := hfr H π hH hπ
    simp only [hpId, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at h2 ⊢
    rw [← h2, ← h1]
    rfl

end LeanPcs.Zk

end
