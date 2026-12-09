module

public import Common.KeccakEncoding
public import Common.Keccak
public import Common.HashOracle

@[expose] public section

/-!
# Lanes and bytes

The statement holds a Keccak state as `25` lanes of `64` bits (`LeanVM.Semantics.KeccakState`) and
Keccak-256 as `keccak256With` over a permutation of the lanes; the proofs of `common` hold a state
as bytes (`Common.KState`: 32 digest bytes, 104 more bytes of the rate, 64 bytes of capacity) and
Keccak-256 as the sponge over a permutation of the bytes (`Common.keccak256With`). Byte `8i + k`
is byte `k` of lane `i`, little-endian (`KState.toRpm`, `Digest256.ofRpm`).

* `stateEquiv`, `digestEquiv`: the two bijections.
* `keccak256With_rpm`: Keccak-256 over a permutation `π` of the lane states is `common`'s sponge
  over `π` read on bytes, in every monad; the deployed Keccak-256 is `common`'s sponge over the
  deployed Keccak-f[1600] read on bytes (`keccak256_eq_rpm`).
* `lazyPerm_relabel`: the lazily sampled permutation of the lane states is the one of the byte
  states read through `stateEquiv` (a fresh answer is uniform among the unused points on either
  side, `uniformAvoiding_map`).
* `Common.relabel`, `Common.runK_relabel`, `Common.isWeightBound_relabel`: a game of the model
  with the hash oracle (`KSpecH`, on lanes) is the game with its permutation queries read on
  bytes (`KSpecB`), with the same distribution against the lazily sampled permutation and the
  same permutation calls.
* `keccakNF_of_keep`: a state keeping lanes `16..24` of another keeps its capacity and its byte
  `135`, so the block that leads from one to the other is non-final (`Common.keccakNF`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## Keccak-256 over a permutation -/

section Sponge

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : Common.KState → m Common.KState)

/-- A permutation of the byte states, read on lane states. -/
def lanePerm : KeccakState → m KeccakState := fun s ↦ KState.ofRpm <$> π (KState.toRpm s)

omit [LawfulMonad m] in
theorem absorbBlockWith_lanePerm (s : KeccakState) (block : List UInt8) :
    absorbBlockWith (lanePerm π) s block =
      KState.ofRpm <$> π (Common.absorb (KState.toRpm s) (Common.KBlock.ofBytes block)) := by
  rw [absorbBlockWith, lanePerm, toRpm_absorbInput]

theorem absorbWith_lanePerm : ∀ (n : ℕ) (s : KeccakState) (data : List UInt8), data.length / 136 = n →
    absorbWith (lanePerm π) n s data =
      KState.ofRpm <$> Common.absorbAll π (KState.toRpm s)
        (Common.toBlocks (Common.keccakPadBytes data))
  | 0, s, data, h => by
    have hl : data.length < 136 := by omega
    rw [keccakPadBytes_eq_padBlock data hl, toBlocks_of_le _ (by rw [length_padBlock _ hl]),
      List.take_of_length_le (by rw [length_padBlock _ hl]),
      List.drop_of_length_le (by rw [length_padBlock _ hl])]
    simp only [absorbWith, absorbBlockWith_lanePerm, Common.absorbAll_cons, Common.toBlocks,
      Common.absorbAll_nil, bind_pure]
  | n + 1, s, data, h => by
    have hl : 136 ≤ data.length := by omega
    have hd : (data.drop 136).length / 136 = n := by rw [List.length_drop]; omega
    have h136 : (data.take 136).length = 136 := by rw [List.length_take]; omega
    rw [keccakPadBytes_of_le data hl,
      toBlocks_of_le _ (by rw [List.length_append, h136]; omega),
      List.take_append_of_le_length (by rw [h136]), List.take_take, Nat.min_self,
      List.drop_append_of_le_length (by rw [h136]),
      List.drop_of_length_le (by rw [h136]), List.nil_append]
    simp only [absorbWith, absorbBlockWith_lanePerm, Common.absorbAll_cons, bind_map_left,
      map_bind, rate]
    refine bind_congr fun y ↦ ?_
    rw [absorbWith_lanePerm n _ _ hd, toRpm_ofRpm]

/-- **Keccak-256 over a permutation is `common`'s Keccak-256 sponge over it**, in every
monad: the sponge of rate 136 bytes and capacity 512 bits, with the Keccak padding, from the zero
state, its first 32 bytes read as four little-endian lanes. -/
theorem keccak256With_rpm (data : List UInt8) :
    keccak256With (lanePerm π) data = Digest256.ofRpm <$> Common.keccak256With π data := by
  rw [keccak256With, absorbWith_lanePerm π (data.length / rate) _ data rfl, toRpm_zero, Common.keccak256With,
    Common.spongeWith, bind_map_left, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun y ↦ ?_
  have e : ∀ i (hi : i < 4), Keccak.lane (KState.ofRpm y) i = littleEndianLane y.1.1.toList i := by
    intro i hi
    rw [lane_eq_getElem _ _ (by omega), KState.ofRpm, Vector.getElem_ofFn]
    show littleEndianLane (y.1.1.toList ++ y.1.2.toList ++ y.2.toList) i = _
    rw [List.append_assoc, leLane_append_left _ _ _ (by simp only [Vector.length_toList]; omega)]
  have hv : (#v[Keccak.lane (KState.ofRpm y) 0, Keccak.lane (KState.ofRpm y) 1,
      Keccak.lane (KState.ofRpm y) 2, Keccak.lane (KState.ofRpm y) 3] : Digest256) =
        Digest256.ofRpm y.1.1 := by
    simp only [Digest256.ofRpm, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
      e 3 (by norm_num)]
  rw [hv]
  rfl

end Sponge

/-- Keccak-256 over `keccakF1600` is the deployed Keccak-256. -/
theorem keccak256With_keccakF (data : List UInt8) :
    keccak256With (m := Id) keccakF1600 data = keccak256 data := rfl

/-- **The deployed Keccak-256 is `common`'s Keccak-256 sponge** (`Common.keccak256With`) over
the deployed Keccak-f[1600] read on bytes. -/
theorem keccak256_eq_rpm (data : List UInt8) :
    keccak256 data = Digest256.ofRpm
      (Common.keccak256With (m := Id) (fun x ↦ KState.toRpm (keccakF1600 (KState.ofRpm x))) data) := by
  have h : lanePerm (m := Id) (fun x ↦ KState.toRpm (keccakF1600 (KState.ofRpm x))) =
      (keccakF1600 : KeccakState → Id KeccakState) := by
    funext s
    show KState.ofRpm (KState.toRpm (keccakF1600 (KState.ofRpm (KState.toRpm s)))) = keccakF1600 s
    rw [ofRpm_toRpm, ofRpm_toRpm]
  have e := keccak256With_rpm (m := Id) (fun x ↦ KState.toRpm (keccakF1600 (KState.ofRpm x))) data
  rw [h, keccak256With_keccakF] at e
  exact e.trans (Id.run_map _ _)

/-! ## Keeping the capacity -/

/-- A state keeping lanes `16..24` of another keeps its capacity (lanes `17..24`, bytes
`136..199`) and its byte `135` (the top byte of lane `16`). -/
theorem toRpm_keep (x y : KeccakState) (h : ∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) :
    (KState.toRpm x).2 = (KState.toRpm y).2 ∧
      (KState.toRpm x).1.2[103] = (KState.toRpm y).1.2[103] := by
  have h' : ∀ i (hi : 16 ≤ i) (hi' : i < 25), x[i] = y[i] := fun i hi hi' ↦ by
    simpa only [Fin.getElem_fin] using h ⟨i, hi'⟩ hi
  refine ⟨Vector.ext fun j hj ↦ ?_, ?_⟩
  · rw [toRpm_snd _ _ hj, toRpm_snd _ _ hj, h' _ (by omega) (by omega)]
  · rw [toRpm_fst_snd _ _ (by norm_num), toRpm_fst_snd _ _ (by norm_num),
      h' _ (by norm_num) (by norm_num)]

/-- **A duplexing that keeps lanes `16..24` absorbs a non-final block**: from `y` to `x`, the
capacity is kept and the block's last byte is zero (`Common.keccakNF_blockTo`). -/
theorem keccakNF_of_keep (x y : KeccakState) (h : ∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) :
    (KState.toRpm x).2 = (KState.toRpm y).2 ∧
      Common.keccakNF (Common.blockTo (KState.toRpm y) (KState.toRpm x)) :=
  ⟨(toRpm_keep x y h).1, Common.keccakNF_blockTo _ _ (toRpm_keep x y h).2⟩

/-! ## A fresh answer through a bijection -/

section Avoiding

variable {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [SampleableType S₁]
  [Fintype S₂] [DecidableEq S₂] [SampleableType S₂]

omit [Fintype S₁] [DecidableEq S₁] [SampleableType S₁] [Fintype S₂] [DecidableEq S₂]
  [SampleableType S₂] in
theorem mem_map_equiv (e : S₁ ≃ S₂) (l : List S₁) (y : S₂) : y ∈ l.map e ↔ e.symm y ∈ l := by
  constructor
  · rintro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    simpa using ha
  · intro hm
    exact List.mem_map.mpr ⟨e.symm y, hm, by simp⟩

/-- **A uniform draw avoiding a list, through a bijection**, is a uniform draw avoiding the
list's image. -/
theorem uniformAvoiding_map (e : S₁ ≃ S₂) (l : List S₁) :
    e <$> Common.uniformAvoiding l =ᵈ Common.uniformAvoiding (l.map e) := by
  by_cases h : ∃ y, y ∉ l
  · have h' : ∃ y, y ∉ l.map e := by
      obtain ⟨y, hy⟩ := h
      exact ⟨e y, fun hm ↦ hy (by simpa using hm)⟩
    have hcard : (Finset.univ.filter fun y ↦ y ∉ l.map e).card =
        (Finset.univ.filter fun y ↦ y ∉ l).card := by
      refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h)
        (fun y hy ↦ ⟨e y, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact fun hm ↦ hy (by simpa using List.mem_map_of_mem (f := e) hm)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa using hy
    refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun y ↦ ?_
    rw [prEvent_map]
    have e1 := Common.prEvent_uniformAvoiding h (fun x ↦ e x = y)
    have e2 := Common.prEvent_uniformAvoiding h' (fun x ↦ x = y)
    rw [e1, e2, hcard]
    congr 2
    by_cases hy : y ∈ l.map e
    · have hy' : e.symm y ∈ l := (mem_map_equiv e l y).mp hy
      rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
        refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_ <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      · exact hx.1 (hx.2 ▸ hy)
      · exact hx.1 (by rw [← e.symm_apply_apply x, hx.2]; exact hy')
    · have hy' : e.symm y ∉ l := fun hm ↦ hy ((mem_map_equiv e l y).mpr hm)
      rw [Finset.card_eq_one.mpr ⟨y, ?_⟩, Finset.card_eq_one.mpr ⟨e.symm y, ?_⟩]
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; simp
        · rintro rfl; exact ⟨hy', by simp⟩
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · rintro rfl; exact ⟨hy, rfl⟩
  · have h' : ¬ ∃ y, y ∉ l.map e := by
      rintro ⟨y, hy⟩
      exact h ⟨e.symm y, fun hm ↦ hy (by simpa using List.mem_map_of_mem (f := e) hm)⟩
    simp only [Common.uniformAvoiding, h, h', ↓reduceDIte]
    exact SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective

end Avoiding

/-! ## The lazily sampled permutation through a bijection -/

section Perm

variable {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [SampleableType S₁]
  [Fintype S₂] [DecidableEq S₂] [SampleableType S₂]

/-- The edges of a log, read through `f`. -/
def logMap (f : S₂ → S₁) (E : Common.PermutationEdges S₂) : Common.PermutationEdges S₁ :=
  E.map fun p ↦ (f p.1, f p.2)

/-- A query read through `e`. -/
def mapQ (e : S₁ ≃ S₂) : Common.PermutationQuery S₁ → Common.PermutationQuery S₂
  | .forward x => .forward (e x)
  | .inverse y => .inverse (e y)

omit [Fintype S₁] [SampleableType S₁] [Fintype S₂] [SampleableType S₂] in
theorem fwdLookup_logMap (e : S₁ ≃ S₂) (E : Common.PermutationEdges S₂) (x : S₁) :
    Common.forwardLookup (logMap e.symm E) x = (Common.forwardLookup E (e x)).map e.symm := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = e x
    · subst h; simp [logMap, Common.forwardLookup]
    · have h' : ¬ e.symm a = x := fun h' ↦ h (by rw [← h']; simp)
      simp only [logMap, List.map_cons, Common.forwardLookup, h, h', ↓reduceIte] at ih ⊢
      exact ih

omit [Fintype S₁] [SampleableType S₁] [Fintype S₂] [SampleableType S₂] in
theorem invLookup_logMap (e : S₁ ≃ S₂) (E : Common.PermutationEdges S₂) (y : S₁) :
    Common.inverseLookup (logMap e.symm E) y = (Common.inverseLookup E (e y)).map e.symm := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : b = e y
    · subst h; simp [logMap, Common.inverseLookup]
    · have h' : ¬ e.symm b = y := fun h' ↦ h (by rw [← h']; simp)
      simp only [logMap, List.map_cons, Common.inverseLookup, h, h', ↓reduceIte] at ih ⊢
      exact ih

/-- **The lazily sampled permutation through a bijection**: a query read through `e` against the
permutation on `S₂`, its answer and edges read back, is the query against the permutation on
`S₁` with the edges read back. -/
theorem lazyPerm_relabel (e : S₁ ≃ S₂) (q : Common.PermutationQuery S₁) (E : Common.PermutationEdges S₂) :
    Prod.map e.symm (logMap e.symm) <$> (Common.lazyRandomPermutation (mapQ e q)).run E =ᵈ
      (Common.lazyRandomPermutation q).run (logMap e.symm E) := by
  cases q with
  | forward x =>
    simp only [mapQ, Common.lazyRandomPermutation, StateT.run_mk, fwdLookup_logMap]
    rcases h : Common.forwardLookup E (e x) with _ | y
    · simp only [Option.map_none, Functor.map_map]
      have hl : (logMap e.symm E).map Prod.snd = (E.map Prod.snd).map e.symm := by
        simp [logMap, Function.comp_def]
      rw [hl]
      refine EvalDistEq.trans ?_ ((uniformAvoiding_map e.symm _).map
        fun y ↦ (y, (x, y) :: logMap e.symm E))
      rw [Functor.map_map]
      simp [logMap]
    · simp
  | inverse y =>
    simp only [mapQ, Common.lazyRandomPermutation, StateT.run_mk, invLookup_logMap]
    rcases h : Common.inverseLookup E (e y) with _ | x
    · simp only [Option.map_none, Functor.map_map]
      have hl : (logMap e.symm E).map Prod.fst = (E.map Prod.fst).map e.symm := by
        simp [logMap, Function.comp_def]
      rw [hl]
      refine EvalDistEq.trans ?_ ((uniformAvoiding_map e.symm _).map
        fun x ↦ (x, (x, y) :: logMap e.symm E))
      rw [Functor.map_map]
      simp [logMap]
    · simp

end Perm

/-! ## Stateful computations related through a projection of the state -/

section StRel

variable {σ₁ σ₂ α β : Type}

/-- Two stateful computations related through a projection of their states: run from any state
and its projection, they agree in distribution, the first's final state projected. -/
def StRel (proj : σ₁ → σ₂) (m₁ : StateT σ₁ ProbComp α) (m₂ : StateT σ₂ ProbComp α) : Prop :=
  ∀ s, Prod.map id proj <$> m₁.run s =ᵈ m₂.run (proj s)

theorem StRel.pure (proj : σ₁ → σ₂) (a : α) :
    StRel proj (pure a : StateT σ₁ ProbComp α) (pure a) := fun s ↦ by
  simp only [StateT.run_pure, map_pure, Prod.map_apply, id_eq]
  exact EvalDistEq.rfl

theorem StRel.bind {proj : σ₁ → σ₂} {m₁ : StateT σ₁ ProbComp α} {m₂ : StateT σ₂ ProbComp α}
    {k₁ : α → StateT σ₁ ProbComp β} {k₂ : α → StateT σ₂ ProbComp β} (h : StRel proj m₁ m₂)
    (hk : ∀ a, StRel proj (k₁ a) (k₂ a)) : StRel proj (m₁ >>= k₁) (m₂ >>= k₂) := fun s ↦ by
  simp only [StateT.run_bind, map_bind]
  calc (m₁.run s >>= fun z ↦ Prod.map id proj <$> (k₁ z.1).run z.2)
      =ᵈ (m₁.run s >>= fun z ↦ (k₂ z.1).run (proj z.2)) :=
        EvalDistEq.bind_right _ fun z ↦ hk z.1 z.2
    _ = ((Prod.map id proj <$> m₁.run s) >>= fun z ↦ (k₂ z.1).run z.2) := by
        rw [bind_map_left]; rfl
    _ =ᵈ (m₂.run (proj s) >>= fun z ↦ (k₂ z.1).run z.2) := EvalDistEq.bind_left (h s) _

theorem StRel.map {proj : σ₁ → σ₂} {m₁ : StateT σ₁ ProbComp α} {m₂ : StateT σ₂ ProbComp α}
    (h : StRel proj m₁ m₂) (f : α → β) : StRel proj (f <$> m₁) (f <$> m₂) := fun s ↦ by
  simp only [StateT.run_map, Functor.map_map]
  have := (h s).map (Prod.map f id)
  simp only [Functor.map_map] at this
  exact this

theorem absorbAll_rel {proj : σ₁ → σ₂} (π₁ : Common.KState → StateT σ₁ ProbComp Common.KState)
    (π₂ : Common.KState → StateT σ₂ ProbComp Common.KState) (h : ∀ x, StRel proj (π₁ x) (π₂ x)) :
    ∀ (st : Common.KState) (bs : List Common.KBlock),
      StRel proj (Common.absorbAll π₁ st bs) (Common.absorbAll π₂ st bs)
  | st, [] => StRel.pure proj st
  | st, B :: bs => by
    rw [Common.absorbAll_cons, Common.absorbAll_cons]
    exact StRel.bind (h _) fun y ↦ absorbAll_rel π₁ π₂ h y bs

end StRel

theorem ofRpm_zero : KState.ofRpm Common.KState.zero = Vector.replicate 25 0 := by
  rw [← toRpm_zero, ofRpm_toRpm]

/-! ## The model on lanes and on bytes -/

/-- The edges of a byte log, read on lanes. -/
abbrev projLog : Common.PermutationEdges Common.KState → Common.PermutationEdges KeccakState := logMap stateEquiv.symm

/-- A forward query on bytes is the forward query on lanes, read on bytes. -/
theorem fwd_rel (x : Common.KState) :
    StRel projLog (Common.lazyRandomPermutation (.forward x))
      (KState.toRpm <$> Common.lazyRandomPermutation (S := KeccakState) (.forward (KState.ofRpm x))) := by
  intro s
  have h := (lazyPerm_relabel stateEquiv (.forward (KState.ofRpm x)) s).map (Prod.map KState.toRpm id)
  simp only [mapQ, stateEquiv_apply, Functor.map_map] at h
  rw [toRpm_ofRpm] at h
  have e : (fun a ↦ Prod.map KState.toRpm id (Prod.map (⇑stateEquiv.symm)
      (logMap ⇑stateEquiv.symm) a)) = Prod.map id projLog := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Prod.map_apply, stateEquiv_symm_apply, toRpm_ofRpm, id_eq]
  rw [e] at h
  rw [StateT.run_map]
  exact h

end LeanVM.RpmVcv

namespace Common

open LeanVM LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.RpmVcv

/-- **A game of the model with its permutation queries read on bytes**: coins and Keccak-256 as
they are, a query `π x` or `π⁻¹ y` on lanes the query on the bytes of `x` or `y`, its answer read
back on lanes. -/
def relabel : QueryImpl KSpecH (OracleComp KSpecB)
  | .inl n => liftM (KSpecB.query (.inl n))
  | .inr (.inl m) => liftM (KSpecB.query (.inr (.inl m)))
  | .inr (.inr q) => KState.ofRpm <$> liftM (KSpecB.query (.inr (.inr (mapQ stateEquiv q))))

/-- The lanes' lazily sampled permutation, through the bytes. -/
theorem lazyPerm_eq_lanePerm :
    (fun x ↦ Common.lazyRandomPermutation (.forward x) : LeanVM.Semantics.KeccakState →
        StateT (PermutationEdges LeanVM.Semantics.KeccakState) ProbComp LeanVM.Semantics.KeccakState) =
      lanePerm (fun x ↦ KState.toRpm <$> Common.lazyRandomPermutation (S := LeanVM.Semantics.KeccakState)
        (.forward (KState.ofRpm x))) := by
  funext s
  simp only [lanePerm, Functor.map_map]
  rw [ofRpm_toRpm]
  simp only [ofRpm_toRpm, id_map']

/-- Each query of the model on lanes is its query on bytes, the edges read on lanes. -/
theorem relabel_step (t : KSpecH.Domain) (s : PermutationEdges KState) :
    Prod.map id projLog <$> ((realImpl keccakPadding KState.zero ∘ₛ relabel) t).run s =ᵈ
      (kImplH t).run (projLog s) := by
  rcases t with n | m | q
  · simp only [QueryImpl.apply_compose, relabel, simulateQ_spec_query, realImpl, kImplH]
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, map_bind, map_pure,
      Prod.map_apply, id_eq]
    exact EvalDistEq.rfl
  · simp only [QueryImpl.apply_compose, relabel, simulateQ_spec_query, realImpl, kImplH]
    rw [lazyPerm_eq_lanePerm, keccak256With_rpm, Functor.map_map]
    simp only [toBytes_ofRpm, id_map']
    exact (StRel.map (absorbAll_rel _ _ fwd_rel _ _) _) s
  · simp only [QueryImpl.apply_compose, relabel, simulateQ_map, simulateQ_spec_query, realImpl,
      kImplH]
    have h := lazyPerm_relabel stateEquiv q s
    rw [StateT.run_map, Functor.map_map]
    exact h

/-- **A game of the model is the game on bytes**: against the lazily sampled permutations, the
game with its permutation queries on lanes and the game with them read on bytes have one
distribution. -/
theorem runK_relabel {α : Type} (G : OracleComp KSpecH α) :
    runKH G =ᵈ runKB (simulateQ relabel G) := by
  have h := map_run_simulateQ_evalDistEq_of_inv (realImpl keccakPadding KState.zero ∘ₛ relabel)
    kImplH (fun _ ↦ True) projLog (fun _ _ _ _ _ ↦ trivial) (fun t s _ ↦ relabel_step t s) G []
    trivial
  have h2 := h.map Prod.fst
  simp only [Functor.map_map] at h2
  rw [runKH, runKB, realGame, StateT.run'_eq, StateT.run'_eq, ← QueryImpl.simulateQ_compose]
  exact h2.symm

/-- **A game on bytes weighs what the game on lanes weighs**, for weights that give each query
on bytes at most the weight of the query on lanes it reads. -/
theorem isWeightBound_relabel' (w : KSpecH.Domain → ℕ) (w' : KSpecB.Domain → ℕ)
    (h0 : ∀ n, w' (.inl n) ≤ w (.inl n)) (h1 : ∀ m, w' (.inr (.inl m)) ≤ w (.inr (.inl m)))
    (h2 : ∀ q, w' (.inr (.inr (mapQ stateEquiv q))) ≤ w (.inr (.inr q))) {α : Type}
    {G : OracleComp KSpecH α} {Q : ℕ} (h : QueryCostAtMost G w Q) :
    QueryCostAtMost (simulateQ relabel G) w' Q := by
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (KSpecB.query (.inl n)) >>= fun u ↦ simulateQ relabel (k u))
        w' Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(h0 n).trans h.1, fun u ↦ (ih u (h.2 u)).mono (by have := h0 n; omega)⟩
    · change QueryCostAtMost (liftM (KSpecB.query (.inr (.inl m))) >>= fun u ↦
        simulateQ relabel (k u)) w' Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(h1 m).trans h.1, fun u ↦ (ih u (h.2 u)).mono (by have := h1 m; omega)⟩
    · change QueryCostAtMost ((KState.ofRpm <$>
        liftM (KSpecB.query (.inr (.inr (mapQ stateEquiv q))))) >>= fun u ↦
          simulateQ relabel (k u)) w' Q
      rw [bind_map_left]
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(h2 q).trans h.1, fun u ↦ (ih _ (h.2 _)).mono (by have := h2 q; omega)⟩

/-- **A game on bytes makes the permutation calls of the game on lanes.** -/
theorem isWeightBound_relabel {α : Type} {G : OracleComp KSpecH α} {Q : ℕ}
    (h : QueryCostAtMost G permCallsH Q) : QueryCostAtMost (simulateQ relabel G) permCallsB Q :=
  isWeightBound_relabel' permCallsH permCallsB (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun q ↦ by cases q <;> exact le_rfl) h

/-- An adversary with its queries read on bytes. -/
def relabelAdv {X β : Type} (A : X → OracleComp KSpecH β) : X → OracleComp KSpecB β :=
  fun x ↦ simulateQ relabel (A x)

end Common
