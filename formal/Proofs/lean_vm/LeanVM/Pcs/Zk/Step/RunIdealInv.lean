module

public import LeanVM.Pcs.Zk.Step.RunIdealDefs

/-!
# The run against the ideal opening: the invariant of the simulator is kept

Every computation keeps the invariant of the simulator (`SimInv`) but for a coincidence of a
fresh answer (`simInv_kept_proved`), a call at a time.

* **The bytes of a state**: a squeeze-like state has a zero digest, a seed-like state a zero
  capacity, and two states of one last rate lane have the same last byte of the rate.
* **The coincidences** of a uniform state: its challenge, its digest, its capacity in a list.
* **The invariant after a new edge**: of an input of `π` whose answer has a capacity that no
  rooted state and no answer has (`simInv_forward`); of an answer of `π⁻¹` that is neither
  squeeze-like nor seed-like (`simInv_inverse`).
* **A step of the simulator** loses the invariant with probability at most `2^-192` and one more
  than its rooted states and edges over `2^512` (`simStep_inv_le`), and adds at most one rooted
  state (`simStep_chains`).
* **A call** (`query_inv`), and the sum over the calls (`stepErr_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The bytes of a state -/

/-- **A squeeze-like state has a zero digest.** -/
theorem digest_of_squeezeLike {x : Common.KState320} (h : SqueezeLike x) :
    x.1.1 = Vector.replicate 40 0 := by
  refine Vector.ext fun j hj ↦ ?_
  have h1 := state320_fst_fst (state320Equiv.symm x) j hj
  rw [state320Equiv.apply_symm_apply] at h1
  rw [h1, ← lane_eq_getElem (state320Equiv.symm x) (j / 8) (by omega), h (j / 8) (by omega),
    wordBytes_zero_getD, Vector.getElem_replicate]

/-- **A seed-like state has a zero capacity.** -/
theorem cap_of_seedLike {x : Common.KState320} (h : SeedLike x) : x.2 = Vector.replicate 64 0 := by
  refine Vector.ext fun j hj ↦ ?_
  have h1 := state320_snd (state320Equiv.symm x) j hj
  rw [state320Equiv.apply_symm_apply] at h1
  rw [h1, ← lane_eq_getElem (state320Equiv.symm x) ((136 + j) / 8) (by omega),
    h ((136 + j) / 8) (by omega) (by omega), wordBytes_zero_getD, Vector.getElem_replicate]

/-- **Two states of one last rate lane have the same last byte of the rate.** -/
theorem lastByte_of_lastRate {r x : Common.KState320} (h : lastRate r = lastRate x) :
    x.1.2[95] = r.1.2[95] := by
  have hx := state320_fst_snd (state320Equiv.symm x) 95 (by omega)
  have hr := state320_fst_snd (state320Equiv.symm r) 95 (by omega)
  rw [state320Equiv.apply_symm_apply] at hx hr
  rw [hx, hr, ← lane_eq_getElem (state320Equiv.symm x) ((40 + 95) / 8) (by omega),
    ← lane_eq_getElem (state320Equiv.symm r) ((40 + 95) / 8) (by omega)]
  exact congrArg (fun w ↦ (wordBytes w).getD ((40 + 95) % 8) 0) h.symm

/-! ## The coincidences of a uniform state -/

/-- **The challenge of a uniform state takes a value with probability at most `2^-192`.** -/
theorem prEvent_challengeOf_eq (c0 : E) :
    Pr{let y ← $ᵗ Common.KState320}[challengeOf (state320Equiv.symm y) = c0] ≤ 1 / 2 ^ 192 := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter fun y : Common.KState320 ↦
      challengeOf (state320Equiv.symm y) = c0).card =
        (Finset.univ.filter fun v : KeccakState ↦ challengeOf v = c0).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (state320Equiv.symm.subtypeEquiv fun _ ↦ Iff.rfl)
  have hsum : ∀ {γ : Type} [Fintype γ] (p : γ → Prop) [DecidablePred p],
      (∑ u : γ, Rom.ind (p u)) = ((Finset.univ.filter p).card : ℝ≥0∞) := by
    intro γ _ p _
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by unfold Rom.ind; split_ifs <;> simp
  have h := Rom.sum_challengeOf_div fun c ↦ Rom.ind (c = c0)
  rw [hsum, hsum, Rom.card_kstate, E.card] at h
  have h1 : (Finset.univ.filter fun c : E ↦ c = c0).card = 1 := by
    simp [Finset.filter_eq']
  rw [hcard, Common.card_kState320, h, h1, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

/-- **The digest of a uniform state takes a value with probability at most `2^-192`.** -/
theorem prEvent_digest_eq (d : Common.DigestBytes320) :
    Pr{let y ← $ᵗ Common.KState320}[y.1.1 = d] ≤ 1 / 2 ^ 192 := by
  have h1 : Pr{let y ← $ᵗ Common.KState320}[y.1.1 = d] =
      Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[z.1 = d] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
      (β := Common.KCap) fun z ↦ z.1 = d
  have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[z.1 = d] =
      Pr{let a ← $ᵗ Common.DigestBytes320}[a = d] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320)
      fun a ↦ a = d
  rw [h1, h2, SampleableType.prEvent_uniformSample_eq_singleton, Common.card_vector_uInt8,
    show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, one_div, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))

/-- **The capacity of a uniform state is in a list** with probability at most the length of the
list over `2^512`. -/
theorem prEvent_cap_mem (L : List Common.KCap) :
    Pr{let y ← $ᵗ Common.KState320}[y.2 ∈ L] ≤ L.length * (1 / 2 ^ 512) :=
  (prEvent_mono _ _ (fun y : Common.KState320 ↦ ∃ k ∈ L, y.2 = k) fun y hy ↦ ⟨y.2, hy, rfl⟩).trans
    (Common.Interactive.prEvent_exists_mem_list_le _ L (fun k (y : Common.KState320) ↦ y.2 = k)
      fun k _ ↦ prEvent_cap_eq k)

/-- **A uniform capacity beside a uniform rest of the rate is in a list** with probability at
most the length of the list over `2^512`. -/
theorem prEvent_snd_mem (L : List Common.KCap) :
    Pr{let ec ← $ᵗ (Common.KRest320 × Common.KCap)}[ec.2 ∈ L] ≤ L.length * (1 / 2 ^ 512) := by
  refine (prEvent_mono _ _ (fun ec : Common.KRest320 × Common.KCap ↦ ∃ k ∈ L, ec.2 = k)
    fun ec h ↦ ⟨ec.2, h, rfl⟩).trans
      (Common.Interactive.prEvent_exists_mem_list_le _ L
        (fun k (ec : Common.KRest320 × Common.KCap) ↦ ec.2 = k) fun k _ ↦ ?_)
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst (fun z ↦ z.2 = k) fun x ↦ ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Common.card_kCap, one_div, Nat.cast_pow,
    Nat.cast_ofNat]

/-- An event that holds on every possible value of a draw fails with probability zero. -/
theorem prEvent_not_le_of_support {α : Type} (mx : ProbComp α) (p : α → Prop)
    (h : ∀ a ∈ support mx, p a) (ε : ℝ≥0∞) : Pr{let a ← mx}[¬p a] ≤ ε :=
  (prEvent_eq_zero_of_forall_mem_support mx _ fun a ha ↦ not_not.mpr (h a ha)).le.trans zero_le

/-! ## The invariant after a new edge -/

/-- **The capacities that a new answer must avoid**: of the rooted states and of the answers of
the edges. -/
def capsOf (s : RomSim) : List Common.KCap := s.chains.map (·.1.2) ++ s.edges.map (·.2.2)

theorem length_capsOf (s : RomSim) : (capsOf s).length = s.chains.length + s.edges.length := by
  simp only [capsOf, List.length_append, List.length_map]

/-- The invariant of the simulator reads the cache at the points of `F` alone. -/
theorem simInv_congr {s : RomSim} {c c' : RomCache}
    (h : ∀ x : Common.KState320, c' (.inr x) = c (.inr x)) (hinv : SimInv s c) : SimInv s c' := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  refine ⟨fun x hx ↦ h1 x (by rw [← h x]; exact hx), h2,
    fun x y hl hsq hall ↦ (h x).trans (h3 x y hl hsq hall),
    fun x y hc hsq ↦ h4 x y ((h x).symm.trans hc) hsq⟩

/-- **The invariant after the answer to a new input of `π`**, if the capacity of the answer is
that of no rooted state and of no answer: the simulator holds the new edge and at most the answer
as a rooted state more, and either `F` answered, with a challenge that is not zero, or `F` holds
no answer at the input, which if squeeze-like shares its capacity with a rooted state of another
last rate lane. -/
theorem simInv_forward {s s' : RomSim} {c c' : RomCache} {x y : Common.KState320}
    (hinv : SimInv s c) (he : s'.edges = (x, y) :: s.edges)
    (hch : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hc : ∀ x' : Common.KState320, x' ≠ x → c' (.inr x') = c (.inr x'))
    (hcx : c' (.inr x) = some y ∧ challengeOf (state320Equiv.symm y) ≠ 0 ∨
      c' (.inr x) = none ∧
        (SqueezeLike x → ∃ r ∈ s.chains, r.1.2 = x.2 ∧ lastRate r.1 ≠ lastRate x))
    (hcap : y.2 ∉ capsOf s) : SimInv s' c' := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  have hfw : ∀ x', x' ≠ x → Common.forwardLookup s'.edges x' = Common.forwardLookup s.edges x' :=
    fun x' hne ↦ by rw [he, forwardLookup_cons_of_ne (Ne.symm hne)]
  have hfx : Common.forwardLookup s'.edges x = some y := by
    rw [he]
    exact forwardLookup_cons_self _ _ _
  have hmem : ∀ r ∈ s'.chains, r ∈ s.chains ∨ r.1 = y := by
    intro r hr
    rcases hch with hch | ⟨path, hch⟩
    · exact Or.inl (hch ▸ hr)
    · rw [hch] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      exacts [Or.inr rfl, Or.inl hr]
  have hsub : ∀ r ∈ s.chains, r ∈ s'.chains := by
    intro r hr
    rcases hch with hch | ⟨path, hch⟩
    · exact hch ▸ hr
    · rw [hch]
      exact List.mem_cons_of_mem _ hr
  have hcap1 : ∀ r ∈ s.chains, r.1.2 ≠ y.2 := fun r hr e ↦
    hcap (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, e⟩))
  have hcap2 : ∀ x1 y1, Common.forwardLookup s.edges x1 = some y1 → y1.2 ≠ y.2 :=
    fun x1 y1 hl e ↦ hcap (List.mem_append_right _
      (List.mem_map.mpr ⟨(x1, y1), Common.mem_of_fwdLookup_eq_some hl, e⟩))
  refine ⟨fun x1 hx1 ↦ ?_, fun x1 y1 hl hlike r hr hcapr ↦ ?_, fun x1 y1 hl hsq hall ↦ ?_,
    fun x1 y1 hl hsq ↦ ?_⟩
  · by_cases e : x1 = x
    · rw [e, hfx]
      exact Option.some_ne_none _
    · rw [hfw x1 e]
      exact h1 x1 (by rw [← hc x1 e]; exact hx1)
  · by_cases e : x1 = x
    · rw [e, hfx] at hl
      obtain rfl := Option.some.inj hl
      rcases hmem r hr with hr' | hr'
      · exact absurd hcapr (hcap1 r hr')
      · rw [hr']
    · rw [hfw x1 e] at hl
      rcases hmem r hr with hr' | hr'
      · exact h2 x1 y1 hl hlike r hr' hcapr
      · rw [hr'] at hcapr
        exact absurd hcapr.symm (hcap2 x1 y1 hl)
  · by_cases e : x1 = x
    · rw [e] at hl hsq hall ⊢
      rw [hfx] at hl
      obtain rfl := Option.some.inj hl
      rcases hcx with ⟨hcy, -⟩ | ⟨-, hno⟩
      · exact hcy
      · obtain ⟨r, hr, hrc, hrl⟩ := hno hsq
        exact absurd (hall r (hsub r hr) hrc) hrl
    · rw [hfw x1 e] at hl
      rw [hc x1 e]
      exact h3 x1 y1 hl hsq fun r hr hrc ↦ hall r (hsub r hr) hrc
  · by_cases e : x1 = x
    · rw [e] at hl
      rcases hcx with ⟨hcy, hne⟩ | ⟨hcn, -⟩
      · rw [hcy] at hl
        obtain rfl := Option.some.inj hl
        exact hne
      · rw [hcn] at hl
        exact absurd hl (by simp)
    · rw [hc x1 e] at hl
      exact h4 x1 y1 hl hsq

/-- **The invariant after a new answer of `π⁻¹`** that is neither squeeze-like nor seed-like:
the simulator holds the new edge. -/
theorem simInv_inverse {s s' : RomSim} {c : RomCache} {x y : Common.KState320} (hinv : SimInv s c)
    (he : s'.edges = (x, y) :: s.edges) (hch : s'.chains = s.chains) (hsq : ¬SqueezeLike x)
    (hseed : ¬SeedLike x) : SimInv s' c := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  refine ⟨fun x1 hx1 ↦ ?_, fun x1 y1 hl hlike ↦ ?_, fun x1 y1 hl hsq1 ↦ ?_, h4⟩
  · rw [he]
    by_cases e : x = x1
    · rw [e, forwardLookup_cons_self]
      exact Option.some_ne_none _
    · rw [forwardLookup_cons_of_ne e]
      exact h1 x1 hx1
  · rw [he] at hl
    rw [hch]
    by_cases e : x = x1
    · exact absurd (e ▸ hlike) (not_or.mpr ⟨hsq, hseed⟩)
    · rw [forwardLookup_cons_of_ne e] at hl
      exact h2 x1 y1 hl hlike
  · rw [he] at hl
    rw [hch]
    by_cases e : x = x1
    · exact absurd (e ▸ hsq1) hsq
    · rw [forwardLookup_cons_of_ne e] at hl
      exact h3 x1 y1 hl hsq1

/-! ## A step of the simulator -/

/-- **A step of the simulator adds at most one rooted state.** -/
theorem simStep_chains (q : Common.PermutationQuery Common.KState320) (s : RomSim) (c : RomCache)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) :
    w.1.2.chains.length ≤ s.chains.length + 1 := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      simp
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, -, rfl⟩ := hw
        simp
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, -, rfl⟩ := hw
          simp
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, -, ec, -, rfl⟩ := hw
          simp
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp

/-- **The answer of `F` to a new input** has a zero challenge, or a capacity of a rooted state or
of an answer, with probability at most `2^-192` and their number over `2^512`. -/
theorem prEvent_fresh_le (s : RomSim) :
    Pr{let y ← $ᵗ Common.KState320}[challengeOf (state320Equiv.symm y) = 0 ∨ y.2 ∈ capsOf s] ≤
      1 / 2 ^ 192 + (((capsOf s).length + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) :=
  (prEvent_or_le _ _ _).trans (add_le_add (prEvent_challengeOf_eq 0)
    ((prEvent_cap_mem _).trans (mul_le_mul' (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl)))

/-- **A step of the simulator loses the invariant** with probability at most `2^-192` and one
more than its rooted states and edges over `2^512`: the challenge of a fresh answer of `F` is
zero, or its capacity is that of a rooted state or of an answer; or a fresh answer of `π⁻¹` has a
zero digest or a zero capacity. -/
theorem simStep_inv_le (q : Common.PermutationQuery Common.KState320) {s : RomSim} {c : RomCache}
    (hinv : SimInv s c) :
    Pr{let w ← simStep q s c}[¬SimInv w.1.2 w.2] ≤
      1 / 2 ^ 192 + (((capsOf s).length + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy]
      simp only [bind_pure_comp]
      rw [prEvent_map]
      refine (prEvent_mono _ _ (fun x : Common.KState320 ↦
        x.1.1 = Vector.replicate 40 0 ∨ x.2 = Vector.replicate 64 0) fun x hx ↦ ?_).trans ?_
      · by_contra hn
        rw [not_or] at hn
        exact hx (simInv_inverse hinv rfl rfl (fun h ↦ hn.1 (digest_of_squeezeLike h))
          fun h ↦ hn.2 (cap_of_seedLike h))
      · refine (prEvent_or_le _ _ _).trans (add_le_add (prEvent_digest_eq _)
          ((prEvent_cap_eq _).trans ?_))
        exact le_mul_of_one_le_left zero_le
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (capsOf s).length))
    · rw [simStep_inverse_hit c hy]
      refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hinv
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · have hc0 : c (.inr x) = none := by
        by_contra h
        exact hinv.1 x h hx
      rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch, Common.roStep_of_none hc0]
        simp only [bind_pure_comp]
        rw [prEvent_map, prEvent_map]
        refine (prEvent_mono _ _ (fun y : Common.KState320 ↦
          challengeOf (state320Equiv.symm y) = 0 ∨ y.2 ∈ capsOf s) fun y hy ↦ ?_).trans
            (prEvent_fresh_le s)
        by_contra hn
        rw [not_or] at hn
        exact hy (simInv_forward hinv rfl (Or.inl rfl)
          (fun x' hne ↦ QueryCache.cacheQuery_of_ne (t := (.inr x : HFS.Domain)) c y
            fun h ↦ hne (Sum.inr.inj h))
          (Or.inl ⟨QueryCache.cacheQuery_self c (.inr x : HFS.Domain) y, hn.1⟩) hn.2)
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm, Common.roStep_of_none hc0]
          simp only [bind_pure_comp]
          rw [prEvent_map, prEvent_map]
          refine (prEvent_mono _ _ (fun y : Common.KState320 ↦
            challengeOf (state320Equiv.symm y) = 0 ∨ y.2 ∈ capsOf s) fun y hy ↦ ?_).trans
              (prEvent_fresh_le s)
          by_contra hn
          rw [not_or] at hn
          exact hy (simInv_forward hinv rfl (Or.inr ⟨_, rfl⟩)
            (fun x' hne ↦ QueryCache.cacheQuery_of_ne (t := (.inr x : HFS.Domain)) c y
              fun h ↦ hne (Sum.inr.inj h))
            (Or.inl ⟨QueryCache.cacheQuery_self c (.inr x : HFS.Domain) y, hn.1⟩) hn.2)
        · rw [simStep_of_unpad_some c hx hch hm]
          refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
          simp only [bind_pure_comp]
          rw [prEvent_map]
          refine (prEvent_mono _ _ (fun ec : Common.KRest320 × Common.KCap ↦ ec.2 ∈ capsOf s)
            fun ec hy ↦ ?_).trans ((prEvent_snd_mem _).trans
              ((mul_le_mul' (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl).trans le_add_self))
          by_contra hn
          have hw' := (Common.roStep_support _ c hw).2.2
          have hch' : s.chains.find? (fun p ↦ decide (p.1.2 = x.2)) = some (r, β) := hch
          have hp := List.find?_some hch'
          refine hy (simInv_forward hinv rfl (Or.inr ⟨_, rfl⟩)
            (fun x' _ ↦ hw' _ Sum.inr_ne_inl)
            (Or.inr ⟨(hw' _ Sum.inr_ne_inl).trans hc0, fun _ ↦
              ⟨(r, β), List.mem_of_find?_eq_some hch', of_decide_eq_true hp,
                fun hl ↦ ?_⟩⟩) hn)
          exact Common.not_keccakNF320_of_pad m β _ ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm)
            (Common.keccakNF320_blockTo r x (lastByte_of_lastRate hl))
    · rw [simStep_hit c hx]
      refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hinv

/-! ## A call -/

/-- **A call keeps the invariant of the simulator** but for a coincidence of a fresh answer:
from states of size `N` with the invariant, the states after it have size `N` and its cost, and
have lost the invariant with probability at most its cost times `2^-192 + (2 N + 2) / 2^512`. -/
theorem query_inv (t : LSpec.Domain) {N : Nat} {s : RomSim} {c : RomCache} (hs : Sized3 N s c)
    (hinv : SimInv s c) :
    (∀ w ∈ support (runS (liftM (LSpec.query t)) s c), Sized3 (N + callCost t) w.1.2 w.2) ∧
      Pr{let w ← runS (liftM (LSpec.query t)) s c}[¬SimInv w.1.2 w.2] ≤
        (callCost t : ℝ≥0∞) * (1 / 2 ^ 192 + ((2 * N + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) := by
  refine ⟨fun w hw ↦ ⟨sized_query hs.1 t w hw, ?_⟩, ?_⟩
  · have h2 := hs.2
    rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
    · rw [runS_coin] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact Nat.le_trans h2 (by omega)
    · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
        lazyOps.hash data from rfl, runS_hash] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨v, -, rfl⟩ := hw
      exact Nat.le_trans h2 (by omega)
    · rw [runS_permQuery] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have h3 := simStep_chains _ s c hv
      show v.1.2.chains.length ≤ N + 1 + 1
      omega
    · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
        lazyOps.program data digest from rfl, runS_program] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact Nat.le_trans h2 (by omega)
    · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
        lazyOps.note leaves from rfl, runS_note] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact Nat.le_trans h2 (by omega)
  · rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
    · refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
      rw [runS_coin] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact hinv
    · refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
      rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
        lazyOps.hash data from rfl, runS_hash] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact simInv_congr (fun x ↦ (Common.roStep_support _ c hv).2.2 _ Sum.inr_ne_inl) hinv
    · rw [runS_permQuery, prEvent_map]
      refine (simStep_inv_le _ hinv).trans ?_
      have hlen : (capsOf s).length + 1 ≤ 2 * N + 2 := by
        have h1 := hs.1.1
        have h2 := hs.2
        rw [length_capsOf]
        omega
      show _ ≤ ((1 : ℕ) : ℝ≥0∞) * _
      rw [Nat.cast_one, one_mul]
      exact add_le_add le_rfl (mul_le_mul' (Nat.cast_le.mpr hlen) le_rfl)
    · refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
      rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
        lazyOps.program data digest from rfl, runS_program] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact simInv_congr (fun x ↦ QueryCache.cacheQuery_of_ne c _ Sum.inr_ne_inl) hinv
    · refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
      rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
        lazyOps.note leaves from rfl, runS_note] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hinv

/-! ## The sum over the calls -/

/-- The error of a call and of the calls after it is at most the error of them all, the
denominators being any. -/
theorem invErr_step_real (P Q a N M : ℝ) (hQ : 0 < Q) (ha : 0 ≤ a) (hM : 0 ≤ M) :
    a * (1 / P + (2 * N + 2) * (1 / Q)) + (M / P + M * (2 * (N + a) + 2 * M + 3) / Q) ≤
      (a + M) / P + (a + M) * (2 * N + 2 * (a + M) + 3) / Q := by
  have e : (a + M) / P + (a + M) * (2 * N + 2 * (a + M) + 3) / Q -
      (a * (1 / P + (2 * N + 2) * (1 / Q)) + (M / P + M * (2 * (N + a) + 2 * M + 3) / Q)) =
        a * (2 * a + 2 * M + 1) / Q := by
    ring
  have h : 0 ≤ a * (2 * a + 2 * M + 1) / Q := by positivity
  linarith

/-- **The error of the calls of cost `a`** from states of size `N`, as a real number. -/
theorem callErr_eq_ofReal (a N : Nat) :
    (a : ℝ≥0∞) * (1 / 2 ^ 192 + ((2 * N + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) =
      ENNReal.ofReal ((a : ℝ) * (1 / 2 ^ 192 + (2 * (N : ℝ) + 2) * (1 / 2 ^ 512))) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg a), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat,
    show (2 * (N : ℝ) + 2) = ((2 * N + 2 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]

/-- **The error of a call and of the calls after it is at most the error of them all.** -/
theorem stepErr_le {N M a : Nat} (h : a ≤ M) :
    (a : ℝ≥0∞) * (1 / 2 ^ 192 + ((2 * N + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
        ENNReal.ofReal (invErr (N + a) (M - a)) ≤ ENNReal.ofReal (invErr N M) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
  have h0 : 0 ≤ invErr (N + a) M := by
    unfold invErr
    positivity
  rw [Nat.add_sub_cancel_left, callErr_eq_ofReal, ← ENNReal.ofReal_add (by positivity) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold invErr
  rw [Nat.cast_add N a, Nat.cast_add a M]
  exact invErr_step_real _ _ _ _ _ (by positivity) (Nat.cast_nonneg a) (Nat.cast_nonneg M)

/-! ## Every computation -/

/-- **Every computation keeps the invariant of the simulator** but for a coincidence of a fresh
answer: from states of size `N` with the invariant, a computation of cost at most `M` loses it
with probability at most `invErr N M`. -/
theorem simInv_kept_proved {α : Type} (X : OracleComp LSpec α) {N M : Nat} {s : RomSim}
    {c : RomCache} (hX : Common.QueryCostAtMost X callCost M) (hs : Sized3 N s c)
    (hinv : SimInv s c) :
    Pr{let w ← runS X s c}[¬SimInv w.1.2 w.2] ≤ ENNReal.ofReal (invErr N M) := by
  induction X using OracleComp.inductionOn generalizing M N s c with
  | pure a =>
    rw [runS_pure]
    refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hinv
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    obtain ⟨hsz, hq⟩ := query_inv t hs hinv
    rw [runS_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w ↦ ¬SimInv w.1.2 w.2) _
      (ε := ENNReal.ofReal (invErr (N + callCost t) (M - callCost t)))
      fun w hw hw' ↦ ih w.1.1 (hX.2 w.1.1) (hsz w hw) (not_not.mp hw')).trans ?_
    exact (add_le_add hq le_rfl).trans (stepErr_le hX.1)

end LeanPcs.Zk

end
