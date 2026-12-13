module

public import LeanSphincs.Proof.Unified.CoreWeight
public import LeanSphincs.Proof.Unified.Bellman

@[expose] public section

/-! Per-class step inequalities for `coreWeight` and `(Armed, contactCount)`:
  - `coreWeight_record_fleaf_fresh`
  - `coreWeight_readOutside_other`
  - `coreWeight_readOutside_fleaf_tracked` / `coreWeight_store_fleaf_untracked`
  - `coreWeight_readOutside_isA`
  - `coreWeight_readOutside_isB`
  - `coreWeight_readOutside_isEnc`
then the same for `coreWeightB` (`ccFactor`), and the bounds `CoreLB` and `JointDebtBound`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenReveal PotentialA PotentialA.Ctx EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable
attribute [local instance] saturationDecEqCoordinate

/-! ### Elementary `ENNReal` helpers for `meanD` and `coreWeight` -/

theorem nu_eq_one_div_space : ν = 1 / space := by
  unfold ν space
  rw [one_div]

theorem tsum_trunc_eq_meanD (G : Digest → ℝ≥0∞) :
    (∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] * G (truncateHash u)) = meanD G :=
  mean_trunc G

theorem meanD_ite_not_mem (S : Set Digest) (hS : S.Finite) (c : ℝ≥0∞) :
    meanD (fun t => if t ∈ S then 0 else c) = (1 - (S.encard : ℝ≥0∞) / space) * c := by
  have h1 : (fun t : Digest => if t ∈ S then (0 : ℝ≥0∞) else c) =
      fun t => if t ∉ S then c else 0 := funext fun t => by by_cases h : t ∈ S <;> simp [h]
  rw [h1, meanD_ite, ← mul_assoc]
  congr 1
  have hcompl : {t : Digest | t ∉ S} = ((Finset.univ \ hS.toFinset : Finset Digest) : Set Digest) := by
    ext t; simp [hS.mem_toFinset]
  rw [hcompl, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, ENNReal.natCast_sub, nu_eq_one_div_space, one_div, ← ENNReal.div_eq_inv_mul,
    Set.Finite.encard_eq_coe_toFinset_card hS, ENat.toENNReal_coe, space_eq,
    ENNReal.sub_div (fun _ _ => by simp), ENNReal.div_self (by simp) (by simp)]

theorem meanD_ite_not_mem_finset (S : Finset Digest) (c : ℝ≥0∞) :
    meanD (fun t => if t ∈ S then 0 else c) = (1 - (S.card : ℝ≥0∞) / space) * c := by
  have h := meanD_ite_not_mem (S : Set Digest) S.finite_toSet c
  simpa only [Finset.mem_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using h

theorem meanD_ite_not_eq (v : Digest) (c : ℝ≥0∞) :
    meanD (fun t => if t = v then 0 else c) = (1 - 1 / space) * c := by
  have h := meanD_ite_not_mem_finset ({v} : Finset Digest) c
  simpa only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one] using h

/-! ### Recording a guess -/

theorem coreWeight_record_fleaf_fresh (K : Ctx) {s : St} (F_arm : Set FIn) (f : FIn)
    (hx : s.cache (f.input K.p) = none)
    (hc : s.known f.inC = none) (probes : ℕ)
    (hcnt : (debts K.tg K.initial s f.inC).encard ≤ probes) (hp : (probes : ℝ) < spaceReal) :
    probeFactor probes * coreWeight K s F_arm ≤ coreWeight K (s.record (f.inC, f.v)) F_arm ∧
    probeFactor probes * coreWeight K s F_arm ≤ coreWeight K (s.record (f.inC, f.v)) (insert f F_arm) := by
  have hw := jointWeight_record_fleaf_fresh K s F_arm f hx hc probes hcnt hp
  have hwots : K.WotsBad (s.record (f.inC, f.v)) ↔ K.WotsBad s := Iff.rfl
  constructor
  · unfold coreWeight; rw [uaSurvival_record]; simp only [hwots]
    calc probeFactor probes * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
        = (probeFactor probes * jointWeight K s F_arm) * (if K.WotsBad s then 0 else 1) * uaSurvival K s := by ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left hw.1 _) _
  · unfold coreWeight; rw [uaSurvival_record]; simp only [hwots]
    calc probeFactor probes * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
        = (probeFactor probes * jointWeight K s F_arm) * (if K.WotsBad s then 0 else 1) * uaSurvival K s := by ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left hw.2 _) _

/-! ### `IsOther` (neither WOTS nor FORS leaf) -/

theorem coreWeight_readOutside_other (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn)
    (hx : s.cache x = none) (hprep : Prepared K.initial s)
    (hAB : ∀ l, Retained l → (∀ i, ¬K.IsA l i x) ∧ ∀ i v, ¬K.IsB l i v x)
    (hE : ∀ l (msg : HashInput) ctr, Retained l → msg.length = hashBytes → x ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr)
    (hF : ∀ f : FIn, x ≠ f.input K.p) :
    (1 - 1 / space) * coreWeight K s F_arm ≤
      ∑' r, Pr{let y ← readOutside x s}[y = r] * coreWeight K r.2 F_arm := by
  have hi := initial_none_of_fresh K.initial s hprep x hx
  have hpt : ∀ u, coreWeight K (s.store x u) F_arm =
      jointWeight K (s.store x u) F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s := fun u => by
    have hsame : ∀ l, Retained l → K.SameLeaf s (s.store x u) l := fun l hl =>
      K.sameLeaf_store u hx hi l (hAB l hl).1 (hAB l hl).2 (fun msg ctr => hE l msg ctr hl)
    have hW := (K.wots_of_allSame hsame).1
    have hUA : K.UAset (s.store x u) = K.UAset s := by
      refine Set.Subset.antisymm (K.uaSet_store_of_not u hx hi fun l i hl => (hAB l hl).1 i) ?_
      rintro y ⟨l, i, w, hl, hA, hfr, hnb⟩
      refine ⟨l, i, w, hl, hA, K.fr_store_of u hx hi hfr, ?_⟩
      rw [K.bPay_store u hx hi]
      exact fun h => h.elim hnb ((hAB l hl).2 i _ )
    unfold coreWeight uaSurvival
    rw [hUA]
    simp only [hW]
  rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
  simp_rw [hpt]
  set C := (if K.WotsBad s then (0 : ℝ≥0∞) else 1) * uaSurvival K s
  have hrew : ∀ u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
      (jointWeight K (s.store x u) F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s) =
      (Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * jointWeight K (s.store x u) F_arm) * C :=
    fun u => by dsimp only [C]; ring
  simp_rw [hrew]
  rw [ENNReal.tsum_mul_right]
  have hw := jointWeight_store_other_mean K F_arm hx hi hF
  unfold coreWeight
  calc (1 - 1 / space) * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
      = ((1 - 1 / space) * jointWeight K s F_arm) * C := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_left hw C

/-! ### `IsFleafIn` (tracked vs untracked) -/

theorem wots_ua_store_fleaf (K : Ctx) {s : St} (f : FIn) (u : HashOutput)
    (hx : s.cache (f.input K.p) = none) (hi : K.initial (f.input K.p) = none) :
    (K.WotsBad (s.store (f.input K.p) u) ↔ K.WotsBad s) ∧
    (K.Armed (s.store (f.input K.p) u) ↔ K.Armed s) ∧
    K.contactCount (s.store (f.input K.p) u) = K.contactCount s ∧
    K.UAset (s.store (f.input K.p) u) = K.UAset s := by
  have hnotA : ∀ l i, ¬K.IsA l i (f.input K.p) := fun l i hA => isA_ne_fleaf hA f rfl
  have hnotB : ∀ l i v, ¬K.IsB l i v (f.input K.p) := fun l i v hB => isB_ne_fleaf hB f rfl
  have hsame : ∀ l, Retained l → K.SameLeaf s (s.store (f.input K.p) u) l := fun l _ =>
    K.sameLeaf_store u hx hi l (hnotA l) (hnotB l) (fun msg ctr _ he => enc_ne_fleaf he.symm)
  obtain ⟨hW, hA, hC⟩ := K.wots_of_allSame hsame
  have hUA : K.UAset (s.store (f.input K.p) u) = K.UAset s := by
    refine Set.Subset.antisymm (K.uaSet_store_of_not u hx hi fun l i _ => hnotA l i) ?_
    rintro y ⟨l, i, w, hl, hA', hfr, hnb⟩
    refine ⟨l, i, w, hl, hA', K.fr_store_of u hx hi hfr, ?_⟩
    rw [K.bPay_store u hx hi]
    exact fun h => h.elim hnb (hnotB l i _)
  exact ⟨hW, hA, hC, hUA⟩

theorem coreWeight_store_fleaf_untracked (K : Ctx) {s : St} (F_arm : Set FIn) (f : FIn) (u : HashOutput)
    (hx : s.cache (f.input K.p) = none) (hi : K.initial (f.input K.p) = none)
    (hk : K.tg.kind (f.input K.p) = .none) (hnf : f ∉ F_arm) (hrec : Ctx.Recd s f) :
    coreWeight K (s.store (f.input K.p) u) F_arm = coreWeight K s F_arm := by
  obtain ⟨hW, -, -, hUA⟩ := wots_ua_store_fleaf K f u hx hi
  unfold coreWeight uaSurvival
  rw [jointWeight_store_fleaf_untracked K F_arm f u hx hi hk hnf hrec, hUA]
  simp only [hW]

theorem coreWeight_readOutside_fleaf_tracked (K : Ctx) {s : St} (F_arm : Set FIn) (f : FIn)
    (hx : s.cache (f.input K.p) = none) (hi : K.initial (f.input K.p) = none)
    (hk : K.tg.kind (f.input K.p) = .none) (htrack : f ∈ F_arm ∨ ¬Ctx.Recd s f) :
    (1 - 1 / space) * coreWeight K s F_arm ≤
      ∑' r, Pr{let y ← readOutside (f.input K.p) s}[y = r] * coreWeight K r.2 F_arm := by
  rw [readOutside_fresh _ s hx, OracleComp.tsum_prEvent_map_mul]
  set C := (if K.WotsBad s then (0 : ℝ≥0∞) else 1) * uaSurvival K s
  have hpt : ∀ u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
      coreWeight K (s.store (f.input K.p) u) F_arm =
      (Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
        jointWeight K (s.store (f.input K.p) u) F_arm) * C := fun u => by
    obtain ⟨hW, -, -, hUA⟩ := wots_ua_store_fleaf K f u hx hi
    unfold coreWeight uaSurvival
    rw [hUA]; simp only [hW]; dsimp only [C]; unfold uaSurvival; ring
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_right]
  have hf := jointWeight_store_fleaf_mean K F_arm f hx hi hk htrack
  unfold coreWeight
  calc (1 - 1 / space) * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
      = ((1 - 1 / space) * jointWeight K s F_arm) * C := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_left hf C

/-! ### `IsA` (two steps below WOTS word) -/

theorem coreWeight_readOutside_isA (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn)
    (hx : s.cache x = none) (hi : K.initial x = none)
    {l : OtsKey} {i : ChainIndex} (hl : Retained l) (hA : K.IsA l i x) (hk : K.tg.kind x = .none) :
    (∀ u, (K.Armed (s.store x u) → K.Armed s) ∧ K.contactCount (s.store x u) ≤ K.contactCount s) ∧
    (if K.Armed s then (1 - ((K.ContactB s l i).encard : ℝ≥0∞) / space) * uaFactor else uaFactor) *
        coreWeight K s F_arm ≤
      ∑' r, Pr{let y ← readOutside x s}[y = r] * coreWeight K r.2 F_arm := by
  have hnotB : ∀ l' i' v', ¬K.IsB l' i' v' x := fun l' i' v' hB => isA_not_isB hA hB
  have hnotE : ∀ (l' : OtsKey) (msg : HashInput) ctr, msg.length = hashBytes → x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr :=
    fun l' msg ctr _ => isA_ne_enc hA l' msg ctr
  have hnotF : ∀ f : FIn, x ≠ f.input K.p := isA_ne_fleaf hA
  have hfacts : ∀ u,
      (K.Armed (s.store x u) → K.Armed s) ∧
      K.contactCount (s.store x u) ≤ K.contactCount s ∧
      (K.WotsBad (s.store x u) → K.WotsBad s ∨ truncateHash u ∈ K.ContactB s l i) := by
    intro u
    set s' := s.store x u
    have hsame : ∀ l', Retained l' → l' ≠ l → K.SameLeaf s s' l' := fun l' _ hne =>
      K.sameLeaf_store u hx hi l' (fun i' hA' => hne (isA_unique hA' hA).1) (hnotB l') (hnotE l')
    have hCB : ∀ i', K.ContactB s' l i' = K.ContactB s l i' := fun i' => by
      rw [K.contactB_store u hx hi]
      exact Set.union_eq_left.2 fun v hv => absurd hv.1 (hnotB l i' v)
    have hMk : ∀ i', K.Marker s' l i' ↔ K.Marker s l i' := fun i' => by
      rw [K.marker_store u hx hi]
      exact ⟨fun h => h.resolve_right fun ⟨⟨msg, ctr, hlen, he⟩, _⟩ => hnotE l msg ctr hlen he, Or.inl⟩
    have hAA : ∀ i' w, w ∈ K.AAns s' l i' → w ∈ K.AAns s l i' ∨ (i' = i ∧ w = truncateHash u) := fun i' w hw => by
      rw [K.aAns_store u hx hi] at hw
      split_ifs at hw with hA'
      · rcases hw with rfl | hw
        · exact Or.inr ⟨(isA_unique hA' hA).2, rfl⟩
        · exact Or.inl hw
      · exact Or.inl hw
    have hmono : K.BadLeaf s l → K.BadLeaf s' l := K.badLeaf_store_of u hx hi
    have hbad : K.BadLeaf s' l → K.BadLeaf s l ∨ truncateHash u ∈ K.ContactB s l i := by
      rintro (⟨i₀, w, hw1, hw2⟩ | ⟨i₀, hne, hm⟩ | ⟨i₁, i₂, hne, h1, h2⟩)
      · rw [hCB] at hw1
        rcases hAA i₀ w hw2 with hw2 | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl ⟨i₀, w, hw1, hw2⟩)
        · exact Or.inr hw1
      · rw [hCB] at hne
        exact Or.inl (Or.inr (Or.inl ⟨i₀, hne, (hMk i₀).1 hm⟩))
      · rw [hCB] at h1 h2
        exact Or.inl (Or.inr (Or.inr ⟨i₁, i₂, hne, h1, h2⟩))
    refine ⟨?_, ?_, ?_⟩
    · intro ha
      rcases K.armed_of_same l hsame ha with ha | ⟨hl', ha⟩
      · exact ha
      · exact ⟨l, hl', K.armedAt_of_le hCB hMk hmono ha⟩
    · have hC := K.contactCount_of_same l hsame 0 fun _ => by rw [add_zero]; exact K.leafCount_le_of hCB hmono
      simpa using hC
    · intro hw
      rcases K.wotsBad_of_same l hsame hw with hw | ⟨-, hb⟩
      · exact Or.inl hw
      · rcases hbad hb with hb | ht
        · exact Or.inl ⟨l, hl, hb⟩
        · exact Or.inr ht
  refine ⟨fun u => ⟨(hfacts u).1, (hfacts u).2.1⟩, ?_⟩
  rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
  by_cases hw0 : K.WotsBad s
  · unfold coreWeight; rw [ite_eq_left hw0, mul_zero, zero_mul, mul_zero]; exact bot_le
  have hpt : ∀ u, (if truncateHash u ∈ K.ContactB s l i then 0 else uaFactor * coreWeight K s F_arm) ≤
      coreWeight K (s.store x u) F_arm := fun u => by
    split_ifs with hmem
    · exact bot_le
    · have hnw : ¬K.WotsBad (s.store x u) := fun hw =>
        ((hfacts u).2.2 hw).elim hw0 hmem
      unfold coreWeight
      rw [jointWeight_store_other_none K u F_arm hnotF hk, ite_eq_right hw0, ite_eq_right hnw]
      have hua := uaSurvival_insert K x (K.uaSet_store u hx hi)
      calc uaFactor * (jointWeight K s F_arm * 1 * uaSurvival K s)
          = jointWeight K s F_arm * 1 * (uaFactor * uaSurvival K s) := by ring
        _ ≤ _ := mul_le_mul_right hua _
  calc (if K.Armed s then (1 - ((K.ContactB s l i).encard : ℝ≥0∞) / space) * uaFactor else uaFactor) *
          coreWeight K s F_arm
      = (1 - ((K.ContactB s l i).encard : ℝ≥0∞) / space) * (uaFactor * coreWeight K s F_arm) := by
          split_ifs with harm
          · ring
          · have hemp : K.ContactB s l i = ∅ := by
              by_contra hne
              have hne' : (K.ContactB s l i).Nonempty := Set.nonempty_iff_ne_empty.2 hne
              have hnb : ¬K.BadLeaf s l := fun hb => hw0 ⟨l, hl, hb⟩
              exact harm (K.armed_of_contact hl hnb hne')
            rw [hemp, Set.encard_empty, ENat.toENNReal_zero, ENNReal.zero_div, tsub_zero, one_mul]
    _ = meanD (fun t => if t ∈ K.ContactB s l i then 0 else uaFactor * coreWeight K s F_arm) :=
          (meanD_ite_not_mem _ (Set.toFinite _) _).symm
    _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          (if truncateHash u ∈ K.ContactB s l i then 0 else uaFactor * coreWeight K s F_arm) :=
          (tsum_trunc_eq_meanD _).symm
    _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (hpt u) _

/-! ### `IsB` (one step below WOTS word) -/

theorem coreWeight_readOutside_isB (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn)
    (hx : s.cache x = none) (hi : K.initial x = none)
    {l : OtsKey} {i : ChainIndex} {v : Digest} (hl : Retained l) (hB : K.IsB l i v x) (hk : K.tg.kind x = .none) :
    let BL := K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
    (BL →
      (∀ u, (K.Armed (s.store x u) → K.Armed s) ∧ K.contactCount (s.store x u) ≤ K.contactCount s) ∧
      (if v ∈ K.AAns s l i then (1 - 1 / space) / uaFactor else (1 - 1 / space)) * coreWeight K s F_arm ≤
        ∑' r, Pr{let y ← readOutside x s}[y = r] * coreWeight K r.2 F_arm) ∧
    (¬BL →
      ∀ u,
        coreWeight K s F_arm ≤ coreWeight K (s.store x u) F_arm ∧
        (truncateHash u ≠ K.front l i →
          (K.Armed (s.store x u) ↔ K.Armed s) ∧ K.contactCount (s.store x u) = K.contactCount s) ∧
        K.contactCount (s.store x u) ≤ K.contactCount s + 1) := by
  intro BL
  have hnotA : ∀ l' i', ¬K.IsA l' i' x := fun l' i' hA => isA_not_isB hA hB
  have hnotE : ∀ (l' : OtsKey) (msg : HashInput) ctr, msg.length = hashBytes → x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr :=
    fun l' msg ctr _ => isB_ne_enc hB l' msg ctr
  have hnotF : ∀ f : FIn, x ≠ f.input K.p := isB_ne_fleaf hB
  have hUsub : ∀ u, K.UAset (s.store x u) ⊆ K.UAset s := fun u =>
    K.uaSet_store_of_not u hx hi fun l' i' _ => hnotA l' i'
  have hUA_strict : v ∈ K.AAns s l i → ∀ u, uaSurvival K s ≤ uaFactor * uaSurvival K (s.store x u) := by
    intro hobs u
    obtain ⟨y₁, u₁, hA₁, hfr₁, ht₁⟩ := hobs
    refine uaSurvival_strict K (hUsub u) (y := y₁) ?_ ?_
    · exact ⟨l, i, u₁, hl, hA₁, hfr₁, ht₁ ▸ not_mem_bPay hx hB⟩
    · rintro ⟨l₂, i₂, u₂, -, hA₂, hfr₂, hnot⟩
      obtain ⟨rfl, rfl⟩ := isA_unique hA₁ hA₂
      have hfr₁' := K.fr_store_of u hx hi hfr₁
      have hu : u₂ = u₁ := Option.some.inj (hfr₂.1.symm.trans hfr₁'.1)
      apply hnot
      rw [K.bPay_store u hx hi, hu, ht₁]
      exact Or.inr hB
  have hvCB : v ∉ K.ContactB s l i := fun h => not_mem_bPay hx hB (K.contactB_subset_bPay l i h)
  -- Per-u structural facts (identical to FreshAnswer.step_B)
  have hper : ∀ u,
      (truncateHash u ≠ K.front l i →
        (K.WotsBad (s.store x u) ↔ K.WotsBad s) ∧
        (K.Armed (s.store x u) ↔ K.Armed s) ∧
        K.contactCount (s.store x u) = K.contactCount s) ∧
      (truncateHash u = K.front l i →
        (BL → (K.Armed (s.store x u) → K.Armed s) ∧ K.contactCount (s.store x u) ≤ K.contactCount s) ∧
        (¬BL → (K.WotsBad (s.store x u) ↔ K.WotsBad s) ∧ K.contactCount (s.store x u) ≤ K.contactCount s + 1)) := by
    intro u
    set s' := s.store x u
    set t := truncateHash u
    have hsame : ∀ l', Retained l' → l' ≠ l → K.SameLeaf s s' l' := fun l' _ hne =>
      K.sameLeaf_store u hx hi l' (hnotA l') (fun i' v' hB' => hne (isB_unique hB' hB).1) (hnotE l')
    have hAAeq : ∀ i', K.AAns s' l i' = K.AAns s l i' := fun i' => by
      rw [K.aAns_store u hx hi, ite_eq_right (hnotA l i')]
    have hMk : ∀ i', K.Marker s' l i' ↔ K.Marker s l i' := fun i' => by
      rw [K.marker_store u hx hi]
      exact ⟨fun h => h.resolve_right fun ⟨⟨msg, ctr, hlen, he⟩, _⟩ => hnotE l msg ctr hlen he, Or.inl⟩
    have hCBne : ∀ i', i' ≠ i → K.ContactB s' l i' = K.ContactB s l i' := fun i' hne => by
      rw [K.contactB_store u hx hi]
      exact Set.union_eq_left.2 fun w hw => absurd (isB_unique hw.1 hB).2.1 hne
    have hCBi : K.ContactB s' l i = K.ContactB s l i ∪ {w | w = v ∧ t = K.front l i} := by
      rw [K.contactB_store u hx hi]
      congr 1; ext w; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(isB_unique h1 hB).2.2, h2⟩, fun ⟨h1, h2⟩ => ⟨h1 ▸ hB, h2⟩⟩
    have hmono : K.BadLeaf s l → K.BadLeaf s' l := K.badLeaf_store_of u hx hi
    constructor
    · intro hne
      have hCBi' : K.ContactB s' l i = K.ContactB s l i := by rw [hCBi]; ext w; simp [hne]
      have hsameAll : ∀ l', Retained l' → K.SameLeaf s s' l' := fun l' hl' => by
        by_cases hll : l' = l
        · rw [hll]; refine ⟨fun i' => ?_, hAAeq, hMk⟩
          by_cases hii : i' = i
          · rw [hii]; exact hCBi'
          · exact hCBne i' hii
        · exact hsame l' hl' hll
      exact K.wots_of_allSame hsameAll
    · intro hfront
      have hCBi' : K.ContactB s' l i = insert v (K.ContactB s l i) := by
        rw [hCBi]; ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, hfront, and_true]; exact or_comm
      have hbl : K.BadLeaf s' l ↔ BL := by
        constructor
        · rintro (⟨i₀, w, hw1, hw2⟩ | ⟨i₀, hne, hm⟩ | ⟨i₁, i₂, hne, h1, h2⟩)
          · rw [hAAeq] at hw2
            by_cases hii : i₀ = i
            · rw [hii] at hw1 hw2; rw [hCBi'] at hw1
              rcases hw1 with rfl | hw1
              · exact Or.inr (Or.inl hw2)
              · exact Or.inl (Or.inl ⟨i, w, hw1, hw2⟩)
            · rw [hCBne i₀ hii] at hw1; exact Or.inl (Or.inl ⟨i₀, w, hw1, hw2⟩)
          · rw [hMk] at hm
            by_cases hii : i₀ = i
            · rw [hii] at hm; exact Or.inr (Or.inr (Or.inl hm))
            · rw [hCBne i₀ hii] at hne; exact Or.inl (Or.inr (Or.inl ⟨i₀, hne, hm⟩))
          · by_cases h1i : i₁ = i
            · rw [h1i] at hne; rw [hCBne i₂ (Ne.symm hne)] at h2
              exact Or.inr (Or.inr (Or.inr ⟨i₂, Ne.symm hne, h2⟩))
            · by_cases h2i : i₂ = i
              · rw [hCBne i₁ h1i] at h1; exact Or.inr (Or.inr (Or.inr ⟨i₁, h1i, h1⟩))
              · rw [hCBne i₁ h1i] at h1; rw [hCBne i₂ h2i] at h2
                exact Or.inl (Or.inr (Or.inr ⟨i₁, i₂, hne, h1, h2⟩))
        · rintro (hb | hobs | hm | ⟨i', hne, h'⟩)
          · exact hmono hb
          · exact Or.inl ⟨i, v, by rw [hCBi']; exact Set.mem_insert _ _, by rw [hAAeq]; exact hobs⟩
          · exact Or.inr (Or.inl ⟨i, ⟨v, by rw [hCBi']; exact Set.mem_insert _ _⟩, (hMk i).2 hm⟩)
          · exact Or.inr (Or.inr ⟨i, i', Ne.symm hne, ⟨v, by rw [hCBi']; exact Set.mem_insert _ _⟩,
              by rw [hCBne i' hne]; exact h'⟩)
      constructor
      · intro hBLc
        have hb' : K.BadLeaf s' l := hbl.2 hBLc
        refine ⟨fun ha => ?_, ?_⟩
        · rcases K.armed_of_same l hsame ha with ha | ⟨-, hn, -⟩
          · exact ha
          · exact absurd hb' hn
        · have hC := K.contactCount_of_same l hsame 0 fun _ => by
            rw [add_zero]; unfold leafCount; rw [ite_eq_left hb']; exact bot_le
          simpa using hC
      · intro hBLc
        have hnb' : ¬K.BadLeaf s' l := fun h => hBLc (hbl.1 h)
        have hnb : ¬K.BadLeaf s l := fun h => hBLc (Or.inl h)
        have hW : K.WotsBad s' ↔ K.WotsBad s := by
          constructor
          · intro hw
            rcases K.wotsBad_of_same l hsame hw with hw | ⟨-, hb⟩
            · exact hw
            · exact absurd hb hnb'
          · exact fun ⟨l', hl', hb⟩ => ⟨l', hl', K.badLeaf_store_of u hx hi hb⟩
        have hleaf : K.leafCount s' l = K.leafCount s l + 1 := by
          unfold leafCount
          rw [ite_eq_right hnb', ite_eq_right hnb, Fintype.sum_eq_add_sum_compl i,
            Fintype.sum_eq_add_sum_compl i (f := fun i₀ => ((K.ContactB s l i₀).encard : ℝ≥0∞)), hCBi',
            Set.encard_insert_of_notMem hvCB, ENat.toENNReal_add, ENat.toENNReal_one,
            Finset.sum_congr rfl fun i₀ hi₀ => by rw [hCBne i₀ (by simpa using hi₀)]]
          ring
        exact ⟨hW, K.contactCount_of_same l hsame 1 fun _ => le_of_eq hleaf⟩
  constructor
  · intro hBLc
    refine ⟨fun u => ?_, ?_⟩
    · by_cases hf : truncateHash u = K.front l i
      · exact ((hper u).2 hf).1 hBLc
      · obtain ⟨-, hA', hC'⟩ := (hper u).1 hf
        exact ⟨hA'.1, hC'.le⟩
    · rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
      set mult : ℝ≥0∞ := if v ∈ K.AAns s l i then (1 : ℝ≥0∞) / uaFactor else 1 with hmult
      have hpt : ∀ u, (if truncateHash u = K.front l i then 0 else mult * coreWeight K s F_arm) ≤
          coreWeight K (s.store x u) F_arm := fun u => by
        split_ifs with hf
        · exact bot_le
        · obtain ⟨hW, -, -⟩ := (hper u).1 hf
          unfold coreWeight
          rw [jointWeight_store_other_none K u F_arm hnotF hk]
          simp only [hW]
          by_cases hobs : v ∈ K.AAns s l i
          · rw [hmult, ite_eq_left hobs]
            have hua : (1 / uaFactor) * uaSurvival K s ≤ uaSurvival K (s.store x u) := by
              rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff_le_mul (Or.inl uaFactor_ne_zero)
                (Or.inl uaFactor_ne_top), mul_comm]
              exact hUA_strict hobs u
            calc (1 / uaFactor) * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
                = jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * ((1 / uaFactor) * uaSurvival K s) := by ring
              _ ≤ _ := mul_le_mul_right hua _
          · rw [hmult, ite_eq_right hobs, one_mul]
            exact mul_le_mul_right (uaSurvival_anti K (hUsub u)) _
      have heq_mult : (if v ∈ K.AAns s l i then (1 - 1 / space) / uaFactor else 1 - 1 / space) *
          coreWeight K s F_arm = (1 - 1 / space) * (mult * coreWeight K s F_arm) := by
        rw [hmult]
        split_ifs
        · simp only [div_eq_mul_inv]; ring
        · ring
      rw [heq_mult, ← meanD_ite_not_eq (K.front l i), ← tsum_trunc_eq_meanD]
      exact tsum_le_tsum fun u => mul_le_mul_right (hpt u) _
  · intro hBLc u
    have hW : K.WotsBad (s.store x u) ↔ K.WotsBad s := by
      by_cases hf : truncateHash u = K.front l i
      · exact (((hper u).2 hf).2 hBLc).1
      · exact ((hper u).1 hf).1
    refine ⟨?_, fun hf => ⟨((hper u).1 hf).2.1, ((hper u).1 hf).2.2⟩, ?_⟩
    · unfold coreWeight
      rw [jointWeight_store_other_none K u F_arm hnotF hk]
      simp only [hW]
      exact mul_le_mul_right (uaSurvival_anti K (hUsub u)) _
    · by_cases hf : truncateHash u = K.front l i
      · exact (((hper u).2 hf).2 hBLc).2
      · rw [((hper u).1 hf).2.2]; exact le_self_add

/-! ### `IsEnc` (WOTS encoding input) -/

theorem coreWeight_readOutside_isEnc (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn)
    (hx : s.cache x = none) (hprep : Prepared K.initial s) (_hfin : ∀ c, (debts K.tg K.initial s c).Finite)
    {l : OtsKey} {msg : HashInput} {ctr : Counter} (hl : Retained l) (hm : msg.length = hashBytes)
    (hxE : x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) :
    (∀ u, K.contactCount (s.store x u) ≤ K.contactCount s) ∧
    (∀ u, K.Armed (s.store x u) → K.Armed s ∨ truncateHash u ∈ K.markAll l) ∧
    ((∀ i, ¬(K.ContactB s l i).Nonempty) →
      (1 - 1 / space) * coreWeight K s F_arm ≤
        ∑' r, Pr{let y ← readOutside x s}[y = r] * coreWeight K r.2 F_arm ∧
      (¬K.Armed s →
        (1 - 1 / space - (neighborBound : ℝ≥0∞) * ν) * coreWeight K s F_arm ≤
          ∑' r, Pr{let y ← readOutside x s}[y = r] *
            (if K.Armed r.2 then 0 else coreWeight K r.2 F_arm))) ∧
    ((∃ i, (K.ContactB s l i).Nonempty) →
      (1 - 1 / space - (numChains : ℝ≥0∞) * K.contactCount s * ν) * coreWeight K s F_arm ≤
        ∑' r, Pr{let y ← readOutside x s}[y = r] * coreWeight K r.2 F_arm) := by
  have hi := initial_none_of_fresh K.initial s hprep x hx
  have htrunc : UniformTruncation (R := HashOutput) K.tg := by
    unfold UniformTruncation; rw [K.trunc_eq]; exact evalDist_truncateHash_uniform
  have hnotA : ∀ l' i', ¬K.IsA l' i' x := fun l' i' hA => isA_ne_enc hA l msg ctr hxE
  have hnotB : ∀ l' i' v, ¬K.IsB l' i' v x := fun l' i' v hB => isB_ne_enc hB l msg ctr hxE
  have hnotF : ∀ f : FIn, x ≠ f.input K.p := fun _ he => enc_ne_fleaf (hxE.symm.trans he)
  have hUA : ∀ u, K.UAset (s.store x u) = K.UAset s := fun u => by
    refine Set.Subset.antisymm (K.uaSet_store_of_not u hx hi fun l' i' _ => hnotA l' i') ?_
    rintro y ⟨l', i', w, hl', hA', hfr, hnb⟩
    refine ⟨l', i', w, hl', hA', K.fr_store_of u hx hi hfr, ?_⟩
    rw [K.bPay_store u hx hi]
    exact fun h => h.elim hnb (hnotB l' i' _)
  have hper : ∀ u,
      K.contactCount (s.store x u) ≤ K.contactCount s ∧
      (K.Armed (s.store x u) → K.Armed s ∨ truncateHash u ∈ K.markAll l) ∧
      (K.WotsBad (s.store x u) → K.WotsBad s ∨ ∃ i, (K.ContactB s l i).Nonempty ∧ truncateHash u ∈ K.markSet l i) := by
    intro u
    set s' := s.store x u
    set t := truncateHash u
    have hsame : ∀ l', Retained l' → l' ≠ l → K.SameLeaf s s' l' := fun l' _ hne =>
      K.sameLeaf_store u hx hi l' (hnotA l') (hnotB l')
        (fun msg' ctr' _ he => hne (enc_inj (hxE.symm.trans he)).1.symm)
    have hCB : ∀ i', K.ContactB s' l i' = K.ContactB s l i' := fun i' => by
      rw [K.contactB_store u hx hi]
      exact Set.union_eq_left.2 fun v hv => absurd hv.1 (hnotB l i' v)
    have hAAeq : ∀ i', K.AAns s' l i' = K.AAns s l i' := fun i' => by
      rw [K.aAns_store u hx hi, ite_eq_right (hnotA l i')]
    have hMk : ∀ i', K.Marker s' l i' ↔ K.Marker s l i' ∨ t ∈ K.markSet l i' := fun i' => by
      rw [K.marker_store u hx hi]
      exact ⟨fun h => h.imp_right fun h' => h'.2, fun h => h.imp_right fun h' => ⟨⟨msg, ctr, hm, hxE⟩, h'⟩⟩
    have hmono : K.BadLeaf s l → K.BadLeaf s' l := K.badLeaf_store_of u hx hi
    have hbad : K.BadLeaf s' l → K.BadLeaf s l ∨ ∃ i, (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i := by
      rintro (⟨i₀, hw⟩ | ⟨i₀, hne, hm'⟩ | ⟨i₁, i₂, hne, h1, h2⟩)
      · rw [hCB, hAAeq] at hw; exact Or.inl (Or.inl ⟨i₀, hw⟩)
      · rw [hCB] at hne
        rcases (hMk i₀).1 hm' with hm' | hm'
        · exact Or.inl (Or.inr (Or.inl ⟨i₀, hne, hm'⟩))
        · exact Or.inr ⟨i₀, hne, hm'⟩
      · rw [hCB] at h1 h2; exact Or.inl (Or.inr (Or.inr ⟨i₁, i₂, hne, h1, h2⟩))
    have harm : K.ArmedAt s' l → K.ArmedAt s l ∨ t ∈ K.markAll l := by
      rintro ⟨hn, hr⟩
      have hn' : ¬K.BadLeaf s l := fun h => hn (hmono h)
      rcases hr with ⟨i₀, hm'⟩ | ⟨i₀, hc⟩
      · rcases (hMk i₀).1 hm' with hm' | hm'
        · exact Or.inl ⟨hn', Or.inl ⟨i₀, hm'⟩⟩
        · exact Or.inr (K.markSet_subset l i₀ hm')
      · rw [hCB] at hc; exact Or.inl ⟨hn', Or.inr ⟨i₀, hc⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · have hC := K.contactCount_of_same l hsame 0 fun _ => by rw [add_zero]; exact K.leafCount_le_of hCB hmono
      simpa using hC
    · intro ha
      rcases K.armed_of_same l hsame ha with ha | ⟨hl', ha⟩
      · exact Or.inl ha
      · rcases harm ha with ha | hmk
        · exact Or.inl ⟨l, hl', ha⟩
        · exact Or.inr hmk
    · intro hw
      rcases K.wotsBad_of_same l hsame hw with hw | ⟨-, hb⟩
      · exact Or.inl hw
      · rcases hbad hb with hb | hmk
        · exact Or.inl ⟨l, hl, hb⟩
        · exact Or.inr hmk
  have hw_mean := jointWeight_store_other_mean K F_arm hx hi hnotF
  have hw_le : ∀ u, jointWeight K (s.store x u) F_arm ≤ jointWeight K s F_arm := fun u => by
    unfold jointWeight
    by_cases hj : JointRealized K s F_arm
    · have hj' : JointRealized K (s.store x u) F_arm :=
        hj.elim (fun hr => Or.inl ((realized_store K.tg K.initial s x u hx hi).2 (Or.inl hr)))
          (fun hf => Or.inr ((fleaf_store_other_eq K u F_arm hnotF).1.2 hf))
      rw [ite_eq_left hj, ite_eq_left hj']
    · rw [ite_eq_right hj]
      by_cases hj' : JointRealized K (s.store x u) F_arm
      · rw [ite_eq_left hj']; exact bot_le
      · rw [ite_eq_right hj']
        unfold jointSurvival
        refine Finset.prod_le_prod fun c _ => ?_
        have hkn : (s.store x u).known c = s.known c := rfl
        rw [hkn]; split_ifs
        · unfold jointFactor jointDebts
          rw [(fleaf_store_other_eq K u F_arm hnotF).2 c]
          refine tsub_le_tsub_left (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_le_encard
            (Set.union_subset_union_left _ ?_))) _) 1
          rw [debts_store K.tg K.initial s x u hx hi]
          split_ifs
          · exact Set.subset_insert _ _
          · exact Set.Subset.rfl
        · exact le_rfl
  refine ⟨fun u => (hper u).1, fun u => (hper u).2.1, ?_, ?_⟩
  · intro hnoCB
    have hW_iff : ∀ u, K.WotsBad (s.store x u) ↔ K.WotsBad s := fun u =>
      ⟨fun hw => ((hper u).2.2 hw).elim id fun ⟨i, hne, _⟩ => absurd hne (hnoCB i),
       fun ⟨l', hl', hb⟩ => ⟨l', hl', K.badLeaf_store_of u hx hi hb⟩⟩
    have h1 : (1 - 1 / space) * coreWeight K s F_arm ≤
        ∑' r, Pr{let y ← readOutside x s}[y = r] * coreWeight K r.2 F_arm := by
      rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
      set C := (if K.WotsBad s then (0 : ℝ≥0∞) else 1) * uaSurvival K s
      have hpt : ∀ u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          coreWeight K (s.store x u) F_arm =
          (Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
            jointWeight K (s.store x u) F_arm) * C := fun u => by
        unfold coreWeight uaSurvival
        rw [hUA u]; simp only [hW_iff u]; dsimp only [C]; unfold uaSurvival; ring
      simp_rw [hpt]; rw [ENNReal.tsum_mul_right]
      unfold coreWeight
      calc (1 - 1 / space) * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
          = ((1 - 1 / space) * jointWeight K s F_arm) * C := by dsimp only [C]; ring
        _ ≤ _ := mul_le_mul_left hw_mean C
    refine ⟨h1, fun ha => ?_⟩
    rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
    have hpt : ∀ u, coreWeight K (s.store x u) F_arm ≤
        (if K.Armed (s.store x u) then 0 else coreWeight K (s.store x u) F_arm) +
        (if truncateHash u ∈ K.markAll l then coreWeight K s F_arm else 0) := fun u => by
      by_cases ha' : K.Armed (s.store x u)
      · rw [ite_eq_left ha', zero_add, ite_eq_left (((hper u).2.1 ha').resolve_left ha)]
        unfold coreWeight uaSurvival
        rw [hUA u]; simp only [hW_iff u]
        exact mul_le_mul_left (mul_le_mul_left (hw_le u) _) _
      · rw [ite_eq_right ha']; exact le_self_add
    have hsum : ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          coreWeight K (s.store x u) F_arm ≤
        (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          (if K.Armed (s.store x u) then 0 else coreWeight K (s.store x u) F_arm)) +
        ((neighborBound : ℝ≥0∞) * ν) * coreWeight K s F_arm := by
      calc _ ≤ ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
            ((if K.Armed (s.store x u) then 0 else coreWeight K (s.store x u) F_arm) +
              (if truncateHash u ∈ K.markAll l then coreWeight K s F_arm else 0)) :=
            tsum_le_tsum fun u => mul_le_mul_right (hpt u) _
        _ = (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
              (if K.Armed (s.store x u) then 0 else coreWeight K (s.store x u) F_arm)) +
            meanD (fun t => if t ∈ K.markAll l then coreWeight K s F_arm else 0) := by
            simp_rw [mul_add]; rw [tsum_add]; congr 1
            exact tsum_trunc_eq_meanD (fun t => if t ∈ K.markAll l then coreWeight K s F_arm else 0)
        _ ≤ _ := by
            refine add_le_add le_rfl ?_
            refine (meanD_ite_le _ (K.markAll l) (fun _ h => h) _).trans ?_
            calc ν * (((K.markAll l).card : ℝ≥0∞) * coreWeight K s F_arm)
                ≤ ν * ((neighborBound : ℝ≥0∞) * coreWeight K s F_arm) :=
                  mul_le_mul_right (mul_le_mul_left (K.markAll_card_le l) _) _
              _ = _ := by ring
    rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul] at h1
    have hsub := tsub_le_iff_right.2 (h1.trans hsum)
    refine le_trans ?_ hsub
    rw [ENNReal.sub_mul (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (coreWeight_le_one K s F_arm))]
  · intro _
    by_cases hw0 : K.WotsBad s
    · unfold coreWeight; rw [ite_eq_left hw0, mul_zero, zero_mul, mul_zero]; exact bot_le
    have hnb : ¬K.BadLeaf s l := fun hb => hw0 ⟨l, hl, hb⟩
    rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
    set C := uaSurvival K s
    set badU : Digest → Prop := fun t => ∃ i, (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i
    have hpt : ∀ u, jointWeight K (s.store x u) F_arm * C ≤
        coreWeight K (s.store x u) F_arm +
        (if badU (truncateHash u) then coreWeight K s F_arm else 0) := fun u => by
      by_cases hb : badU (truncateHash u)
      · rw [ite_eq_left hb]
        refine le_trans ?_ le_add_self
        unfold coreWeight; rw [ite_eq_right hw0, mul_one]
        exact mul_le_mul_left (hw_le u) C
      · rw [ite_eq_right hb, add_zero]
        have hnw : ¬K.WotsBad (s.store x u) := fun hw => ((hper u).2.2 hw).elim hw0 hb
        unfold coreWeight uaSurvival
        rw [hUA u, ite_eq_right hnw, mul_one]
        dsimp only [C]; unfold uaSurvival; exact le_rfl
    have hmean_bad : meanD (fun t => if badU t then coreWeight K s F_arm else 0) ≤
        ((numChains : ℝ≥0∞) * K.contactCount s * ν) * coreWeight K s F_arm := by
      have h1 : ∀ t, (if badU t then coreWeight K s F_arm else 0) ≤
          ∑ i : ChainIndex, if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then coreWeight K s F_arm else 0 := fun t => by
        by_cases hb : badU t
        · obtain ⟨i, hne, hmk⟩ := hb
          rw [ite_eq_left ⟨i, hne, hmk⟩]
          calc coreWeight K s F_arm = if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then coreWeight K s F_arm else 0 :=
                (ite_eq_left ⟨hne, hmk⟩).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun j : ChainIndex => if (K.ContactB s l j).Nonempty ∧ t ∈ K.markSet l j then coreWeight K s F_arm else 0)
                (fun _ _ => bot_le) (Finset.mem_univ i)
        · rw [ite_eq_right hb]; exact bot_le
      calc meanD (fun t => if badU t then coreWeight K s F_arm else 0)
          ≤ meanD (fun t => ∑ i : ChainIndex, if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then coreWeight K s F_arm else 0) :=
            meanD_mono h1
        _ = ∑ i : ChainIndex, meanD (fun t => if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then coreWeight K s F_arm else 0) :=
            meanD_sum _ _
        _ ≤ ∑ i : ChainIndex, (if (K.ContactB s l i).Nonempty then ν * ((unitNeighborBound : ℝ≥0∞) * coreWeight K s F_arm) else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hne : (K.ContactB s l i).Nonempty
            · rw [ite_eq_left hne]
              refine (meanD_ite_le _ (K.markSet l i) (fun _ h => h.2) _).trans ?_
              exact mul_le_mul_right (mul_le_mul_left (K.markSet_card_le l i) _) _
            · rw [ite_eq_right hne]
              have h0 : (fun t => if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then coreWeight K s F_arm else 0) =
                  fun _ => 0 := funext fun t => ite_eq_right fun h => hne h.1
              rw [h0, meanD_const]
        _ = (∑ i : ChainIndex, if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0) *
              (ν * ((unitNeighborBound : ℝ≥0∞) * coreWeight K s F_arm)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
        _ ≤ K.contactCount s * (ν * ((numChains : ℝ≥0∞) * coreWeight K s F_arm)) := by
            have hcc := (K.nonempty_le_leafCount s hnb).trans (K.leafCount_le_contactCount s hl)
            have hun : (unitNeighborBound : ℝ≥0∞) ≤ numChains := Nat.cast_le.2 (Nat.sub_le numChains 1)
            gcongr
        _ = _ := by ring
    have hsum : (1 - 1 / space) * coreWeight K s F_arm ≤
        (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) +
        ((numChains : ℝ≥0∞) * K.contactCount s * ν) * coreWeight K s F_arm := by
      calc (1 - 1 / space) * coreWeight K s F_arm
          = ((1 - 1 / space) * jointWeight K s F_arm) * C := by
              unfold coreWeight; rw [ite_eq_right hw0, mul_one]; dsimp only [C]; ring
        _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
              jointWeight K (s.store x u) F_arm) * C := mul_le_mul_left hw_mean C
        _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
              (jointWeight K (s.store x u) F_arm * C) := by
              rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
        _ ≤ ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
              (coreWeight K (s.store x u) F_arm +
                (if badU (truncateHash u) then coreWeight K s F_arm else 0)) :=
              tsum_le_tsum fun u => mul_le_mul_right (hpt u) _
        _ = (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) +
              meanD (fun t => if badU t then coreWeight K s F_arm else 0) := by
              simp_rw [mul_add]; rw [tsum_add]; congr 1
              exact tsum_trunc_eq_meanD (fun t => if badU t then coreWeight K s F_arm else 0)
        _ ≤ _ := add_le_add le_rfl hmean_bad
    have hsub := tsub_le_iff_right.2 hsum
    refine le_trans ?_ hsub
    rw [ENNReal.sub_mul (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (coreWeight_le_one K s F_arm))]

/-! ### Contact-capped core weight `coreWeightB` for `RouteBellman` -/

/-- Survival factor per remaining query once `contactCount = 1` (covers `IsEnc` `numChains * ν` + `1 * ν`). -/
noncomputable def ccStep : ℝ≥0∞ := 1 - ((numChains + 1 : ℕ) : ℝ≥0∞) * ν

theorem ccStep_le_one : ccStep ≤ 1 := tsub_le_self

noncomputable def ccFactor (K : Ctx) (s : St) (r : ℕ) : ℝ≥0∞ :=
  if K.contactCount s = 0 then 1
  else if K.contactCount s ≤ 1 then ccStep ^ r
  else 0

theorem ccFactor_le_one (K : Ctx) (s : St) (r : ℕ) : ccFactor K s r ≤ 1 := by
  unfold ccFactor
  split_ifs
  · exact le_rfl
  · exact pow_le_one' ccStep_le_one r
  · exact zero_le_one

theorem ccFactor_anti_r (K : Ctx) (s : St) (r : ℕ) : ccFactor K s (r + 1) ≤ ccFactor K s r := by
  unfold ccFactor
  split_ifs
  · exact le_rfl
  · rw [pow_succ']; exact mul_le_of_le_one_left' ccStep_le_one
  · exact le_rfl

theorem ccFactor_anti_cc (K : Ctx) {s s' : St} (hcc : K.contactCount s' ≤ K.contactCount s) (r : ℕ) :
    ccFactor K s r ≤ ccFactor K s' r := by
  unfold ccFactor
  by_cases h0 : K.contactCount s = 0
  · have h0' : K.contactCount s' = 0 := le_antisymm (hcc.trans h0.le) bot_le
    rw [ite_eq_left h0, ite_eq_left h0']
  · rw [ite_eq_right h0]
    by_cases h1 : K.contactCount s ≤ 1
    · rw [ite_eq_left h1]
      have h1' : K.contactCount s' ≤ 1 := hcc.trans h1
      split_ifs
      · exact pow_le_one' ccStep_le_one r
      · exact le_rfl
    · rw [ite_eq_right h1]; exact bot_le

theorem ccFactor_expose (K : Ctx) (s : St) (c : Coordinate) (v : Digest) (r : ℕ) :
    ccFactor K (s.expose c v) r = ccFactor K s r := rfl

theorem ccFactor_record (K : Ctx) (s : St) (g : Coordinate × Digest) (r : ℕ) :
    ccFactor K (s.record g) r = ccFactor K s r := rfl

theorem contactCount_eq_zero_of_not_armed (K : Ctx) {s : St} (hw : ¬K.WotsBad s) (ha : ¬K.Armed s) :
    K.contactCount s = 0 := by
  unfold Ctx.contactCount
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  · have hnb : ¬K.BadLeaf s l := fun hb => hw ⟨l, hl, hb⟩
    unfold Ctx.leafCount
    rw [ite_eq_right hnb]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hemp : K.ContactB s l i = ∅ := by
      by_contra hne
      exact ha (K.armed_of_contact hl hnb (Set.nonempty_iff_ne_empty.2 hne))
    rw [hemp, Set.encard_empty, ENat.toENNReal_zero]
  · rfl

theorem ccFactor_eq_one_of_not_armed (K : Ctx) {s : St} (hw : ¬K.WotsBad s) (ha : ¬K.Armed s) (r : ℕ) :
    ccFactor K s r = 1 := by
  unfold ccFactor
  rw [contactCount_eq_zero_of_not_armed K hw ha, ite_eq_left rfl]

noncomputable def coreWeightB (K : Ctx) (s : St) (F_arm : Set FIn) (r : ℕ) : ℝ≥0∞ :=
  coreWeight K s F_arm * ccFactor K s r

theorem coreWeightB_le_coreWeight (K : Ctx) (s : St) (F_arm : Set FIn) (r : ℕ) :
    coreWeightB K s F_arm r ≤ coreWeight K s F_arm :=
  mul_le_of_le_one_right' (ccFactor_le_one K s r)

theorem coreWeightB_le_one (K : Ctx) (s : St) (F_arm : Set FIn) (r : ℕ) :
    coreWeightB K s F_arm r ≤ 1 :=
  (coreWeightB_le_coreWeight K s F_arm r).trans (coreWeight_le_one K s F_arm)

theorem coreWeightB_eq_coreWeight_of_not_armed (K : Ctx) {s : St} (F_arm : Set FIn) (r : ℕ)
    (ha : ¬K.Armed s) : coreWeightB K s F_arm r = coreWeight K s F_arm := by
  by_cases hw : K.WotsBad s
  · unfold coreWeightB coreWeight; rw [ite_eq_left hw]; simp
  · unfold coreWeightB; rw [ccFactor_eq_one_of_not_armed K hw ha r, mul_one]

theorem coreWeightB_start (K : Ctx) (known : Knowledge Coordinate) (r : ℕ) :
    coreWeightB K (DebtState.start K.initial known) ∅ r = 1 := by
  set s := DebtState.start K.initial known
  have hfr : ∀ x u, ¬K.Fr s x u := by
    rintro x u ⟨hc, hi⟩; change K.initial x = some u at hc; rw [hi] at hc; cases hc
  have hcc : K.contactCount s = 0 := by
    unfold Ctx.contactCount
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · unfold Ctx.leafCount
      split_ifs
      · rfl
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hemp : K.ContactB s l i = ∅ := by
          ext v; simp only [Ctx.ContactB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, u, -, hf, -⟩; exact hfr x u hf
        rw [hemp, Set.encard_empty, ENat.toENNReal_zero]
    · rfl
  unfold coreWeightB ccFactor
  rw [coreWeight_start K known, hcc, ite_eq_left rfl, mul_one]

theorem coreWeightB_expose_mean (K : Ctx) (s : St) (F_arm : Set FIn) (r : ℕ)
    (c : Coordinate) (hc : s.known c = none) :
    (∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * coreWeightB K (s.expose c v) F_arm r) =
      coreWeightB K s F_arm r := by
  unfold coreWeightB
  simp_rw [ccFactor_expose, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, coreWeight_expose_mean K s F_arm c hc]

theorem coreWeightB_sample_mean (K : Ctx) (s : St) (F_arm : Set FIn) (r : ℕ)
    (c : Coordinate) :
    (∑' res, Pr{let x ← sampleCoordinate c s}[x = res] * coreWeightB K res.2 F_arm r) =
      coreWeightB K s F_arm r := by
  cases hc : s.known c with
  | some v => rw [sampleCoordinate_known c s v hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [sampleCoordinate_unknown c s hc, OracleComp.tsum_prEvent_map_mul]
      exact coreWeightB_expose_mean K s F_arm r c hc

theorem wots_store_digest (K : Ctx) {s : St} {x : HashInput} (u : HashOutput)
    (hx : s.cache x = none) (hi : K.initial x = none) (hd : ForsSigner.IsMsgInput x) :
    (K.WotsBad (s.store x u) ↔ K.WotsBad s) ∧
    (K.Armed (s.store x u) ↔ K.Armed s) ∧
    K.contactCount (s.store x u) = K.contactCount s := by
  have hsame : ∀ l, Retained l → K.SameLeaf s (s.store x u) l := fun l _ =>
    K.sameLeaf_store u hx hi l
      (fun i ⟨st, pay, _, he⟩ => msg_ne_chain hd he)
      (fun i v ⟨st, _, he⟩ => msg_ne_chain hd he)
      (fun msg ctr hm => msg_ne_enc hd hm)
  exact K.wots_of_allSame hsame

theorem coreWeightB_store_digest_any (K : Ctx) {s : St} {x : HashInput} (u : HashOutput) (F_arm : Set FIn) (r : ℕ)
    (hd : ForsSigner.IsMsgInput x) (hk : K.tg.kind x = .none) :
    coreWeightB K (s.store x u) F_arm r = coreWeightB K s F_arm r := by
  unfold coreWeightB ccFactor
  rw [coreWeight_store_digest_any K u F_arm hd hk, (wots_store_digest_any K u hd).2.2.1]

theorem coreWeightB_store_digest (K : Ctx) {s : St} {x : HashInput} (u : HashOutput) (F_arm : Set FIn) (r : ℕ)
    (_hx : s.cache x = none) (_hi : K.initial x = none) (hd : ForsSigner.IsMsgInput x)
    (hk : K.tg.kind x = .none) :
    coreWeightB K (s.store x u) F_arm r = coreWeightB K s F_arm r :=
  coreWeightB_store_digest_any K u F_arm r hd hk

theorem coreWeightB_record_fleaf_fresh (K : Ctx) {s : St} (F_arm : Set FIn) (r : ℕ) (f : FIn)
    (hx : s.cache (f.input K.p) = none)
    (hc : s.known f.inC = none) (probes : ℕ)
    (hcnt : (debts K.tg K.initial s f.inC).encard ≤ probes) (hp : (probes : ℝ) < spaceReal) :
    probeFactor probes * coreWeightB K s F_arm r ≤ coreWeightB K (s.record (f.inC, f.v)) F_arm r ∧
    probeFactor probes * coreWeightB K s F_arm r ≤ coreWeightB K (s.record (f.inC, f.v)) (insert f F_arm) r := by
  have h := coreWeight_record_fleaf_fresh K F_arm f hx hc probes hcnt hp
  constructor <;> (unfold coreWeightB; rw [ccFactor_record, ← mul_assoc])
  · exact mul_le_mul_left h.1 _
  · exact mul_le_mul_left h.2 _

/-! ### Per-class `coreWeightB` step lemmas -/

theorem coreWeightB_readOutside_other (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn) (r : ℕ)
    (hx : s.cache x = none) (hprep : Prepared K.initial s)
    (hAB : ∀ l, Retained l → (∀ i, ¬K.IsA l i x) ∧ ∀ i v, ¬K.IsB l i v x)
    (hE : ∀ l (msg : HashInput) ctr, Retained l → msg.length = hashBytes → x ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr)
    (hF : ∀ f : FIn, x ≠ f.input K.p) :
    (∀ u, (K.Armed (s.store x u) ↔ K.Armed s) ∧ K.contactCount (s.store x u) = K.contactCount s) ∧
    (1 - 1 / space) * coreWeightB K s F_arm (r + 1) ≤
      ∑' res, Pr{let y ← readOutside x s}[y = res] * coreWeightB K res.2 F_arm r := by
  have hi := initial_none_of_fresh K.initial s hprep x hx
  have hsame : ∀ u l, Retained l → K.SameLeaf s (s.store x u) l := fun u l hl =>
    K.sameLeaf_store u hx hi l (hAB l hl).1 (hAB l hl).2 (fun msg ctr => hE l msg ctr hl)
  have hwa : ∀ u, (K.Armed (s.store x u) ↔ K.Armed s) ∧ K.contactCount (s.store x u) = K.contactCount s :=
    fun u => ⟨(K.wots_of_allSame (hsame u)).2.1, (K.wots_of_allSame (hsame u)).2.2⟩
  refine ⟨hwa, ?_⟩
  rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
  have hcc : ∀ u, ccFactor K s (r + 1) ≤ ccFactor K (s.store x u) r := fun u =>
    (ccFactor_anti_r K s r).trans (by unfold ccFactor; rw [(hwa u).2])
  have hcw := coreWeight_readOutside_other K F_arm hx hprep hAB hE hF
  rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul] at hcw
  unfold coreWeightB
  calc (1 - 1 / space) * (coreWeight K s F_arm * ccFactor K s (r + 1))
      = ((1 - 1 / space) * coreWeight K s F_arm) * ccFactor K s (r + 1) := by ring
    _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
          ccFactor K s (r + 1) := mul_le_mul_left hcw _
    _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          (coreWeight K (s.store x u) F_arm * ccFactor K s (r + 1)) := by
          rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
    _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right (hcc u) _) _

theorem two_mul_space_ne_top : (2 : ℝ≥0∞) * space ≠ ⊤ := by
  unfold space
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

theorem nu_le_one : ν ≤ 1 := by
  rw [nu_eq_one_div_space, one_div]
  have h1 : (1 : ℝ≥0∞) ≤ space := by
    unfold space; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
  exact ENNReal.inv_le_one.2 h1

theorem coreWeightB_readOutside_isA (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn) (r : ℕ)
    (hx : s.cache x = none) (hi : K.initial x = none)
    {l : OtsKey} {i : ChainIndex} (hl : Retained l) (hA : K.IsA l i x) (hk : K.tg.kind x = .none) :
    (∀ u, (K.Armed (s.store x u) → K.Armed s) ∧ K.contactCount (s.store x u) ≤ K.contactCount s) ∧
    (if K.Armed s then (1 - 1 / space) else uaFactor) * coreWeightB K s F_arm (r + 1) ≤
      ∑' res, Pr{let y ← readOutside x s}[y = res] * coreWeightB K res.2 F_arm r := by
  obtain ⟨hfacts, hcw⟩ := coreWeight_readOutside_isA K F_arm hx hi hl hA hk
  refine ⟨hfacts, ?_⟩
  rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul] at hcw ⊢
  by_cases hw0 : K.WotsBad s
  · unfold coreWeightB coreWeight; rw [ite_eq_left hw0, mul_zero, zero_mul, zero_mul, mul_zero]; exact bot_le
  by_cases harm : K.Armed s
  · rw [ite_eq_left harm]
    by_cases hcc0 : K.contactCount s = 0
    · have hemp : K.ContactB s l i = ∅ := by
        have hnb : ¬K.BadLeaf s l := fun hb => hw0 ⟨l, hl, hb⟩
        have hle := ((K.encard_le_leafCount s hnb i).trans (K.leafCount_le_contactCount s hl)).trans hcc0.le
        have h0 : ((K.ContactB s l i).encard : ℝ≥0∞) = 0 := le_antisymm hle bot_le
        have h0' : (K.ContactB s l i).encard = 0 := by simpa [ENat.toENNReal_eq_zero] using h0
        exact Set.encard_eq_zero.1 h0'
      rw [ite_eq_left harm, hemp, Set.encard_empty, ENat.toENNReal_zero, ENNReal.zero_div, tsub_zero, one_mul] at hcw
      have hua_ge : (1 : ℝ≥0∞) - 1 / space ≤ uaFactor := by
        unfold uaFactor
        refine tsub_le_tsub_left ?_ 1
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top)]
        calc (1 : ℝ≥0∞) = (1 / space) * space := by
              rw [one_div, ENNReal.inv_mul_cancel (by unfold space; simp) (by unfold space; simp)]
          _ ≤ (1 / space) * (2 * space) := mul_le_mul_right (le_mul_of_one_le_left bot_le (by norm_num)) _
      have hcc_u : ∀ u, ccFactor K s (r + 1) ≤ ccFactor K (s.store x u) r := fun u =>
        (ccFactor_anti_r K s r).trans (ccFactor_anti_cc K (hfacts u).2 r)
      unfold coreWeightB
      calc (1 - 1 / space) * (coreWeight K s F_arm * ccFactor K s (r + 1))
          ≤ (uaFactor * coreWeight K s F_arm) * ccFactor K s (r + 1) := by
            rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left hua_ge _) _
        _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
              ccFactor K s (r + 1) := mul_le_mul_left hcw _
        _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
              (coreWeight K (s.store x u) F_arm * ccFactor K s (r + 1)) := by
              rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
        _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right (hcc_u u) _) _
    · by_cases hcc1 : K.contactCount s ≤ 1
      · have hnb : ¬K.BadLeaf s l := fun hb => hw0 ⟨l, hl, hb⟩
        have hcb_le1 : ((K.ContactB s l i).encard : ℝ≥0∞) ≤ 1 :=
          ((K.encard_le_leafCount s hnb i).trans (K.leafCount_le_contactCount s hl)).trans hcc1
        have hfac_ge : (1 - 1 / space) * ccStep ≤ (1 - ((K.ContactB s l i).encard : ℝ≥0∞) / space) * uaFactor := by
          refine mul_le_mul' (tsub_le_tsub_left (ENNReal.div_le_div_right hcb_le1 _) 1) ?_
          unfold ccStep uaFactor
          refine tsub_le_tsub_left ?_ 1
          rw [nu_eq_one_div_space]
          calc (1 : ℝ≥0∞) / (2 * space) ≤ 1 / space := by
                rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top)]
                calc (1 : ℝ≥0∞) = (1 / space) * space := by
                      rw [one_div, ENNReal.inv_mul_cancel (by unfold space; simp) (by unfold space; simp)]
                  _ ≤ (1 / space) * (2 * space) := mul_le_mul_right (le_mul_of_one_le_left bot_le (by norm_num)) _
            _ = 1 * (1 / space) := (one_mul _).symm
            _ ≤ ((numChains + 1 : ℕ) : ℝ≥0∞) * (1 / space) := mul_le_mul_left (by exact_mod_cast Nat.succ_pos _) _
        rw [ite_eq_left harm] at hcw
        have hcc_eq : ccFactor K s (r + 1) = ccStep * ccFactor K s r := by
          simp only [ccFactor, ite_eq_right hcc0, ite_eq_left hcc1, pow_succ']
        have hcc_u : ∀ u, ccFactor K s r ≤ ccFactor K (s.store x u) r := fun u =>
          ccFactor_anti_cc K (hfacts u).2 r
        unfold coreWeightB
        calc (1 - 1 / space) * (coreWeight K s F_arm * ccFactor K s (r + 1))
            = ((1 - 1 / space) * ccStep * coreWeight K s F_arm) * ccFactor K s r := by rw [hcc_eq]; ring
          _ ≤ ((1 - ((K.ContactB s l i).encard : ℝ≥0∞) / space) * uaFactor * coreWeight K s F_arm) *
                ccFactor K s r := mul_le_mul_left (mul_le_mul_left hfac_ge _) _
          _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
                ccFactor K s r := mul_le_mul_left hcw _
          _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
                (coreWeight K (s.store x u) F_arm * ccFactor K s r) := by
                rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
          _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right (hcc_u u) _) _
      · unfold coreWeightB ccFactor
        rw [ite_eq_right hcc0, ite_eq_right hcc1, mul_zero, mul_zero]; exact bot_le
  · rw [ite_eq_right harm] at hcw ⊢
    have hcc_u : ∀ u, ccFactor K s (r + 1) ≤ ccFactor K (s.store x u) r := fun u =>
      (ccFactor_anti_r K s r).trans (ccFactor_anti_cc K (hfacts u).2 r)
    unfold coreWeightB
    calc uaFactor * (coreWeight K s F_arm * ccFactor K s (r + 1))
        = (uaFactor * coreWeight K s F_arm) * ccFactor K s (r + 1) := by ring
      _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
            ccFactor K s (r + 1) := mul_le_mul_left hcw _
      _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
            (coreWeight K (s.store x u) F_arm * ccFactor K s (r + 1)) := by
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
      _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right (hcc_u u) _) _

theorem coreWeightB_readOutside_isB (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn) (r : ℕ)
    (hx : s.cache x = none) (hi : K.initial x = none)
    {l : OtsKey} {i : ChainIndex} {v : Digest} (hl : Retained l) (hB : K.IsB l i v x) (hk : K.tg.kind x = .none) :
    let BL := K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
    (BL →
      (∀ u, (K.Armed (s.store x u) → K.Armed s) ∧ K.contactCount (s.store x u) ≤ K.contactCount s) ∧
      (if v ∈ K.AAns s l i then (1 - 1 / space) / uaFactor else (1 - 1 / space)) * coreWeightB K s F_arm (r + 1) ≤
        ∑' res, Pr{let y ← readOutside x s}[y = res] * coreWeightB K res.2 F_arm r) ∧
    (¬BL →
      ((1 - (1 - ccStep ^ r) * ν) * (if K.contactCount s = 0 then 1 else 0) +
       (1 - 1 / space) * (if K.contactCount s = 0 then 0 else 1)) * coreWeightB K s F_arm (r + 1) ≤
        ∑' res, Pr{let y ← readOutside x s}[y = res] * coreWeightB K res.2 F_arm r ∧
      (¬K.Armed s →
        (1 - 1 / space) * coreWeightB K s F_arm (r + 1) ≤
          ∑' res, Pr{let y ← readOutside x s}[y = res] *
            (if K.Armed res.2 then 0 else coreWeightB K res.2 F_arm r))) := by
  intro BL
  obtain ⟨hBL, hNBL⟩ := coreWeight_readOutside_isB K F_arm hx hi hl hB hk
  constructor
  · intro hbl
    obtain ⟨hfacts, hcw⟩ := hBL hbl
    refine ⟨hfacts, ?_⟩
    rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul] at hcw ⊢
    have hcc_u : ∀ u, ccFactor K s (r + 1) ≤ ccFactor K (s.store x u) r := fun u =>
      (ccFactor_anti_r K s r).trans (ccFactor_anti_cc K (hfacts u).2 r)
    unfold coreWeightB
    calc _ = ((if v ∈ K.AAns s l i then (1 - 1 / space) / uaFactor else 1 - 1 / space) * coreWeight K s F_arm) *
              ccFactor K s (r + 1) := by ring
      _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
            ccFactor K s (r + 1) := mul_le_mul_left hcw _
      _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
            (coreWeight K (s.store x u) F_arm * ccFactor K s (r + 1)) := by
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
      _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right (hcc_u u) _) _
  · intro hnbl
    have hper := hNBL hnbl
    constructor
    · rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
      by_cases hcc0 : K.contactCount s = 0
      · simp only [hcc0, ite_true, ite_false, mul_one, mul_zero, add_zero]
        have hcc_s : ccFactor K s (r + 1) = 1 := by unfold ccFactor; rw [ite_eq_left hcc0]
        have hpt : ∀ u, (if truncateHash u = K.front l i then ccStep ^ r else 1) * coreWeight K s F_arm ≤
            coreWeightB K (s.store x u) F_arm r := fun u => by
          obtain ⟨hcw_u, hne_u, hle_u⟩ := hper u
          unfold coreWeightB
          by_cases hf : truncateHash u = K.front l i
          · rw [ite_eq_left hf]
            have hle1 : K.contactCount (s.store x u) ≤ 1 := by rw [hcc0, zero_add] at hle_u; exact hle_u
            have hccf : ccStep ^ r ≤ ccFactor K (s.store x u) r := by
              unfold ccFactor
              split_ifs
              · exact pow_le_one' ccStep_le_one r
              · exact le_rfl
            rw [mul_comm]
            exact mul_le_mul' hcw_u hccf
          · rw [ite_eq_right hf, one_mul]
            have h0' : K.contactCount (s.store x u) = 0 := (hne_u hf).2.trans hcc0
            have hccf : ccFactor K (s.store x u) r = 1 := by unfold ccFactor; rw [ite_eq_left h0']
            rw [hccf, mul_one]; exact hcw_u
        have hmean : meanD (fun t => if t = K.front l i then ccStep ^ r else 1) = 1 - (1 - ccStep ^ r) * ν := by
          have hdecomp : (fun t : Digest => if t = K.front l i then ccStep ^ r else (1 : ℝ≥0∞)) =
              fun t => ccStep ^ r + (if t = K.front l i then 0 else 1 - ccStep ^ r) := funext fun t => by
            split_ifs
            · simp
            · rw [add_tsub_cancel_of_le (pow_le_one' ccStep_le_one r)]
          rw [hdecomp, meanD_add, meanD_const, meanD_ite_not_eq (K.front l i)]
          have h1 : ccStep ^ r ≤ 1 := pow_le_one' ccStep_le_one r
          have h2 : (1 - ccStep ^ r) * ν ≤ 1 - ccStep ^ r := mul_le_of_le_one_right' nu_le_one
          have hne_top : (1 - ccStep ^ r) * ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h2.trans tsub_le_self)
          refine ENNReal.eq_sub_of_add_eq hne_top ?_
          calc ccStep ^ r + (1 - 1 / space) * (1 - ccStep ^ r) + (1 - ccStep ^ r) * ν
              = ccStep ^ r + ((1 - 1 / space) + 1 / space) * (1 - ccStep ^ r) := by
                rw [nu_eq_one_div_space]; ring
            _ = ccStep ^ r + (1 - ccStep ^ r) := by
                rw [tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one), one_mul]
            _ = 1 := add_tsub_cancel_of_le h1
        unfold coreWeightB
        rw [hcc_s, mul_one, ← hmean]
        have hmul : meanD (fun t => if t = K.front l i then ccStep ^ r else 1) * coreWeight K s F_arm =
            meanD (fun t => (if t = K.front l i then ccStep ^ r else 1) * coreWeight K s F_arm) := by
          unfold meanD; rw [mul_assoc, Finset.sum_mul]
        rw [hmul, ← tsum_trunc_eq_meanD]
        exact tsum_le_tsum fun u => mul_le_mul_right (hpt u) _
      · simp only [hcc0, ite_false, ite_true, mul_zero, mul_one, zero_add]
        have hpt : ∀ u, (if truncateHash u = K.front l i then 0 else coreWeightB K s F_arm (r + 1)) ≤
            coreWeightB K (s.store x u) F_arm r := fun u => by
          by_cases hf : truncateHash u = K.front l i
          · rw [ite_eq_left hf]; exact bot_le
          · rw [ite_eq_right hf]
            obtain ⟨hcw_u, hne_u, -⟩ := hper u
            unfold coreWeightB
            refine mul_le_mul' hcw_u ?_
            exact (ccFactor_anti_r K s r).trans (by unfold ccFactor; rw [(hne_u hf).2])
        rw [← meanD_ite_not_eq (K.front l i), ← tsum_trunc_eq_meanD]
        exact tsum_le_tsum fun u => mul_le_mul_right (hpt u) _
    · intro ha
      rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
      have hpt : ∀ u, (if truncateHash u = K.front l i then 0 else coreWeightB K s F_arm (r + 1)) ≤
          if K.Armed (s.store x u) then 0 else coreWeightB K (s.store x u) F_arm r := fun u => by
        by_cases hf : truncateHash u = K.front l i
        · rw [ite_eq_left hf]; exact bot_le
        · rw [ite_eq_right hf]
          obtain ⟨hcw_u, hne_u, -⟩ := hper u
          have ha' : ¬K.Armed (s.store x u) := fun h => ha ((hne_u hf).1.1 h)
          rw [ite_eq_right ha']
          unfold coreWeightB
          exact mul_le_mul' hcw_u ((ccFactor_anti_r K s r).trans (by unfold ccFactor; rw [(hne_u hf).2]))
      rw [← meanD_ite_not_eq (K.front l i), ← tsum_trunc_eq_meanD]
      exact tsum_le_tsum fun u => mul_le_mul_right (hpt u) _

theorem coreWeightB_readOutside_isEnc (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn) (r : ℕ)
    (hx : s.cache x = none) (hprep : Prepared K.initial s) (_hfin : ∀ c, (debts K.tg K.initial s c).Finite)
    {l : OtsKey} {msg : HashInput} {ctr : Counter} (hl : Retained l) (hm : msg.length = hashBytes)
    (hxE : x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) :
    (∀ u, K.contactCount (s.store x u) ≤ K.contactCount s) ∧
    (1 - 1 / space) * coreWeightB K s F_arm (r + 1) ≤
      ∑' res, Pr{let y ← readOutside x s}[y = res] * coreWeightB K res.2 F_arm r ∧
    (¬K.Armed s →
      (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * coreWeightB K s F_arm (r + 1) ≤
        ∑' res, Pr{let y ← readOutside x s}[y = res] *
          (if K.Armed res.2 then 0 else coreWeightB K res.2 F_arm r)) := by
  obtain ⟨hcc_u, harm_u, hnoCB, hhasCB⟩ := coreWeight_readOutside_isEnc K F_arm hx hprep _hfin hl hm hxE
  refine ⟨hcc_u, ?_, ?_⟩
  · rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
    by_cases hcb : ∃ i, (K.ContactB s l i).Nonempty
    · have hcw := hhasCB hcb
      rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul] at hcw
      by_cases hw0 : K.WotsBad s
      · unfold coreWeightB coreWeight; rw [ite_eq_left hw0, mul_zero, zero_mul, zero_mul, mul_zero]; exact bot_le
      have hnb : ¬K.BadLeaf s l := fun hb => hw0 ⟨l, hl, hb⟩
      have hcc_pos : K.contactCount s ≠ 0 := by
        intro h0
        obtain ⟨i, hne⟩ := hcb
        have h1 : (1 : ℝ≥0∞) ≤ ((K.ContactB s l i).encard : ℝ≥0∞) := by
          rw [← ENat.toENNReal_one, ENat.toENNReal_le]; exact Set.one_le_encard_iff_nonempty.2 hne
        have hle := (h1.trans (K.encard_le_leafCount s hnb i)).trans (K.leafCount_le_contactCount s hl)
        rw [h0] at hle; exact not_lt_of_ge hle zero_lt_one
      by_cases hcc1 : K.contactCount s ≤ 1
      · have hfac : (1 - 1 / space) * ccStep ≤ 1 - 1 / space - (numChains : ℝ≥0∞) * K.contactCount s * ν := by
          have hle1 : (numChains : ℝ≥0∞) * K.contactCount s * ν ≤ (numChains : ℝ≥0∞) * ν := by
            calc _ ≤ (numChains : ℝ≥0∞) * 1 * ν := mul_le_mul_left (mul_le_mul_right hcc1 _) _
              _ = _ := by rw [mul_one]
          refine le_trans ?_ (tsub_le_tsub_left hle1 _)
          unfold ccStep
          rw [nu_eq_one_div_space]
          have hsub : (1 : ℝ≥0∞) - 1 / space - (numChains : ℝ≥0∞) * (1 / space) =
              1 - ((numChains + 1 : ℕ) : ℝ≥0∞) * (1 / space) := by
            rw [tsub_tsub]; congr 1; push_cast; ring
          rw [hsub]
          exact mul_le_of_le_one_left' tsub_le_self
        have hcc_eq : ccFactor K s (r + 1) = ccStep * ccFactor K s r := by
          simp only [ccFactor, ite_eq_right hcc_pos, ite_eq_left hcc1, pow_succ']
        unfold coreWeightB
        calc (1 - 1 / space) * (coreWeight K s F_arm * ccFactor K s (r + 1))
            = ((1 - 1 / space) * ccStep * coreWeight K s F_arm) * ccFactor K s r := by rw [hcc_eq]; ring
          _ ≤ ((1 - 1 / space - (numChains : ℝ≥0∞) * K.contactCount s * ν) * coreWeight K s F_arm) *
                ccFactor K s r := mul_le_mul_left (mul_le_mul_left hfac _) _
          _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
                ccFactor K s r := mul_le_mul_left hcw _
          _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
                (coreWeight K (s.store x u) F_arm * ccFactor K s r) := by
                rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
          _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right (ccFactor_anti_cc K (hcc_u u) r) _) _
      · unfold coreWeightB ccFactor; rw [ite_eq_right hcc_pos, ite_eq_right hcc1, mul_zero, mul_zero]; exact bot_le
    · have hcw := (hnoCB fun i hne => hcb ⟨i, hne⟩).1
      rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul] at hcw
      unfold coreWeightB
      calc (1 - 1 / space) * (coreWeight K s F_arm * ccFactor K s (r + 1))
          = ((1 - 1 / space) * coreWeight K s F_arm) * ccFactor K s (r + 1) := by ring
        _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * coreWeight K (s.store x u) F_arm) *
              ccFactor K s (r + 1) := mul_le_mul_left hcw _
        _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
              (coreWeight K (s.store x u) F_arm * ccFactor K s (r + 1)) := by
              rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
        _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (mul_le_mul_right
            ((ccFactor_anti_r K s r).trans (ccFactor_anti_cc K (hcc_u u) r)) _) _
  · intro ha
    by_cases hw0 : K.WotsBad s
    · unfold coreWeightB coreWeight; rw [ite_eq_left hw0, mul_zero, zero_mul, zero_mul, mul_zero]; exact bot_le
    have hnb : ¬K.BadLeaf s l := fun hb => hw0 ⟨l, hl, hb⟩
    have hno : ∀ i, ¬(K.ContactB s l i).Nonempty := fun i hne => ha (K.armed_of_contact hl hnb hne)
    have hcw := (hnoCB hno).2 ha
    have hsub_eq : (1 : ℝ≥0∞) - 1 / space - (neighborBound : ℝ≥0∞) * ν =
        1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν := by
      rw [tsub_tsub, nu_eq_one_div_space]; congr 1; push_cast; ring
    rw [← hsub_eq, coreWeightB_eq_coreWeight_of_not_armed K F_arm (r + 1) ha]
    refine hcw.trans (tsum_le_tsum fun res => mul_le_mul_right ?_ _)
    split_ifs with ha'
    · exact le_rfl
    · rw [coreWeightB_eq_coreWeight_of_not_armed K F_arm r ha']

/-! ### `CoreLB` lower bound when `coreWeight` has no realized bad event -/

/-- Whenever no bad event is realized yet, `coreWeight` is at least `probeFactor x ^ m`. -/
def CoreLB (K : Ctx) (s : St) (F_arm : Set FIn) (m x : ℕ) : Prop :=
  (¬Realized K.tg K.initial s ∧ ¬K.WotsBad s ∧ ¬FleafRealized K s F_arm) →
    probeFactor x ^ m ≤ coreWeight K s F_arm

theorem coreLB_or (K : Ctx) {s : St} {F_arm : Set FIn} {m x : ℕ} (h : CoreLB K s F_arm m x) :
    coreWeight K s F_arm = 0 ∨ probeFactor x ^ m ≤ coreWeight K s F_arm := by
  by_cases h1 : Realized K.tg K.initial s
  · left; unfold coreWeight jointWeight JointRealized; rw [ite_eq_left (Or.inl h1)]; simp
  by_cases h2 : K.WotsBad s
  · left; unfold coreWeight; rw [ite_eq_left h2]; simp
  by_cases h3 : FleafRealized K s F_arm
  · left; unfold coreWeight jointWeight JointRealized; rw [ite_eq_left (Or.inr h3)]; simp
  exact Or.inr (h ⟨h1, h2, h3⟩)

theorem coreLB_mono_m (K : Ctx) {s : St} {F_arm : Set FIn} {m m' x : ℕ} (hm : m ≤ m') (hx : (x : ℝ) < spaceReal)
    (h : CoreLB K s F_arm m x) : CoreLB K s F_arm m' x := fun hok =>
  (pow_le_pow_of_le_one bot_le (probeFactor_le_one x hx) hm).trans (h hok)

theorem probeFactor_anti {p x : ℕ} (hpx : p ≤ x) (hx : (x : ℝ) < spaceReal) :
    probeFactor x ≤ probeFactor p := by
  unfold probeFactor
  apply ENNReal.ofReal_le_ofReal
  have hpos_x : (0 : ℝ) < spaceReal - x := by linarith
  have hle : (p : ℝ) ≤ x := by exact_mod_cast hpx
  have hinv : 1 / (spaceReal - p) ≤ 1 / (spaceReal - x) :=
    one_div_le_one_div_of_le hpos_x (by linarith)
  linarith

theorem probeFactor_le_fresh (x : ℕ) (hx : (x : ℝ) < spaceReal) :
    probeFactor x ≤ 1 - 1 / space := by
  unfold probeFactor
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hfresh : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_one]
    congr 1; unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [hfresh]
  apply ENNReal.ofReal_le_ofReal
  have hpos_x : (0 : ℝ) < spaceReal - x := by linarith
  have hinv : 1 / spaceReal ≤ 1 / (spaceReal - x) :=
    one_div_le_one_div_of_le hpos_x (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)])
  linarith

theorem probeFactor_le_uaFactor (x : ℕ) (hx : (x : ℝ) < spaceReal) :
    probeFactor x ≤ uaFactor := by
  refine (probeFactor_le_fresh x hx).trans ?_
  unfold uaFactor
  refine tsub_le_tsub_left ?_ 1
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top)]
  calc (1 : ℝ≥0∞) = (1 / space) * space := by
        rw [one_div, ENNReal.inv_mul_cancel (by unfold space; simp) (by unfold space; simp)]
    _ ≤ (1 / space) * (2 * space) := mul_le_mul_right (le_mul_of_one_le_left bot_le (by norm_num)) _

theorem coreLB_expose (K : Ctx) {s : St} {F_arm : Set FIn} {m x : ℕ} (c : Coordinate) (v : Digest)
    (hc : s.known c = none) (h : CoreLB K s F_arm m x) : CoreLB K (s.expose c v) F_arm m x := by
  rintro ⟨hr', hw', hf'⟩
  have hr : ¬Realized K.tg K.initial s := fun hr0 => hr' ((realized_expose K.tg K.initial s c v hc).2 (Or.inl hr0))
  have hw : ¬K.WotsBad s := hw'
  have hf : ¬FleafRealized K s F_arm := fun hf0 => hf' ((fleafRealized_expose K s F_arm c v hc).2 (Or.inl hf0))
  have hj : ¬JointRealized K s F_arm := fun h0 => h0.elim hr hf
  have hj' : ¬JointRealized K (s.expose c v) F_arm := fun h0 => h0.elim hr' hf'
  refine (h ⟨hr, hw, hf⟩).trans ?_
  unfold coreWeight jointWeight
  rw [ite_eq_right hj, ite_eq_right hj', ite_eq_right hw, ite_eq_right hw', uaSurvival_expose]
  have h1 : jointSurvival K s F_arm ≤ jointSurvival K (s.expose c v) F_arm := by
    rw [jointSurvival_expose K s F_arm c v hc]
    exact mul_le_of_le_one_left' (by unfold jointFactor; exact tsub_le_self)
  exact mul_le_mul_left (mul_le_mul_left h1 1) _

theorem coreLB_record_fleaf_fresh (K : Ctx) {s : St} {F_arm : Set FIn} {m p x : ℕ} (f : FIn)
    (hxf : s.cache (f.input K.p) = none) (hc : s.known f.inC = none)
    (hcnt : (debts K.tg K.initial s f.inC).encard ≤ p) (hpx : p ≤ x) (hx : (x : ℝ) < spaceReal)
    (h : CoreLB K s F_arm m x) :
    CoreLB K (s.record (f.inC, f.v)) F_arm (m + 1) x ∧
    CoreLB K (s.record (f.inC, f.v)) (insert f F_arm) (m + 1) x := by
  have hp : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hpx) hx
  have hrec := coreWeight_record_fleaf_fresh K F_arm f hxf hc p hcnt hp
  constructor
  · rintro ⟨hr', hw', hf'⟩
    have hr : ¬Realized K.tg K.initial s := fun hr0 => hr' ((realized_record K.tg K.initial s _ hc).2 hr0)
    have hw : ¬K.WotsBad s := hw'
    have hf : ¬FleafRealized K s F_arm := fun ⟨g, hga, u, w, hfr, hkn, ht⟩ => by
      have hne : g ≠ f := fun e => by subst e; have h1 := hfr.1; rw [hxf] at h1; cases h1
      apply hf'; refine ⟨g, ?_, u, w, hfr, hkn, ht⟩
      rcases hga with ha | hnr
      · exact Or.inl ha
      · exact Or.inr fun hmem => hnr (by
          simp only [Ctx.Recd, DebtState.record, List.mem_cons] at hmem
          refine hmem.resolve_left fun heq => hne ?_
          cases g; cases f
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          simp [FIn.inC] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; subst h2; rfl)
    calc probeFactor x ^ (m + 1) = probeFactor x * probeFactor x ^ m := pow_succ' _ m
      _ ≤ probeFactor p * coreWeight K s F_arm := mul_le_mul' (probeFactor_anti hpx hx) (h ⟨hr, hw, hf⟩)
      _ ≤ coreWeight K (s.record (f.inC, f.v)) F_arm := hrec.1
  · rintro ⟨hr', hw', hf'⟩
    have hr : ¬Realized K.tg K.initial s := fun hr0 => hr' ((realized_record K.tg K.initial s _ hc).2 hr0)
    have hw : ¬K.WotsBad s := hw'
    have hf : ¬FleafRealized K s F_arm := fun ⟨g, hga, u, w, hfr, hkn, ht⟩ => by
      have hne : g ≠ f := fun e => by subst e; have h1 := hfr.1; rw [hxf] at h1; cases h1
      apply hf'; refine ⟨g, ?_, u, w, hfr, hkn, ht⟩
      rcases hga with ha | hnr
      · exact Or.inl (Set.mem_insert_of_mem f ha)
      · exact Or.inr fun hmem => hnr (by
          simp only [Ctx.Recd, DebtState.record, List.mem_cons] at hmem
          refine hmem.resolve_left fun heq => hne ?_
          cases g; cases f
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          simp [FIn.inC] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; subst h2; rfl)
    calc probeFactor x ^ (m + 1) = probeFactor x * probeFactor x ^ m := pow_succ' _ m
      _ ≤ probeFactor p * coreWeight K s F_arm := mul_le_mul' (probeFactor_anti hpx hx) (h ⟨hr, hw, hf⟩)
      _ ≤ coreWeight K (s.record (f.inC, f.v)) (insert f F_arm) := hrec.2

/-- Pointwise factor ratio: inserting one debt into a set of size `≤ p` drops `1 - |S|/space` by at least `probeFactor p`. -/
theorem factor_insert_ge_probeFactor {S : Set Digest} (hfin : S.Finite) (t : Digest) {p : ℕ}
    (hcnt : S.encard ≤ p) (hp : (p : ℝ) < spaceReal) :
    probeFactor p * (1 - (S.encard : ℝ≥0∞) / space) ≤ 1 - ((insert t S).encard : ℝ≥0∞) / space := by
  by_cases ht : t ∈ S
  · rw [Set.insert_eq_of_mem ht]
    exact mul_le_of_le_one_left' (probeFactor_le_one p hp)
  · have heq : ((insert t S).encard : ℝ≥0∞) = (S.encard : ℝ≥0∞) + 1 := by
      rw [Set.encard_insert_of_notMem ht, ENat.toENNReal_add, ENat.toENNReal_one]
    rw [heq]
    set k := hfin.toFinset.card with hk
    have hcard : (S.encard : ℝ≥0∞) = (k : ℝ≥0∞) := by
      rw [Set.Finite.encard_eq_coe_toFinset_card hfin, ENat.toENNReal_coe]
    have hkp : k ≤ p := by
      have : (k : ℕ∞) ≤ (p : ℕ∞) := by rwa [← Set.Finite.encard_eq_coe_toFinset_card hfin]
      exact Nat.cast_le.1 this
    rw [hcard]
    have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
    have hkpR : (k : ℝ) ≤ p := by exact_mod_cast hkp
    have h1 : (1 : ℝ≥0∞) - (k : ℝ≥0∞) / space = ENNReal.ofReal (1 - (k : ℝ) / spaceReal) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp,
        ENNReal.ofReal_natCast]
      congr 1; unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have h2 : (1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1) / space = ENNReal.ofReal (1 - ((k : ℝ) + 1) / spaceReal) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp,
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      congr 1; unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h1, h2]
    unfold probeFactor
    have hpos_p : (0 : ℝ) < spaceReal - p := by linarith
    have hpf0 : (0 : ℝ) ≤ 1 - 1 / (spaceReal - p) := by
      have hp1 : (p : ℝ) + 1 ≤ spaceReal := by
        have hnat : p < 2 ^ digestBits := by
          have : (p : ℝ) < (2 ^ digestBits : ℕ) := by simpa [spaceReal] using hp
          exact_mod_cast this
        unfold spaceReal; exact_mod_cast (Nat.succ_le_of_lt hnat)
      rw [sub_nonneg, div_le_one hpos_p]; linarith
    rw [← ENNReal.ofReal_mul hpf0]
    apply ENNReal.ofReal_le_ofReal
    have hpos_k : (0 : ℝ) < spaceReal - k := by linarith
    have hle_rat : 1 - 1 / (spaceReal - p) ≤ (spaceReal - k - 1) / (spaceReal - k) := by
      have : (spaceReal - k - 1) / (spaceReal - k) = 1 - 1 / (spaceReal - k) := by
        field_simp [hpos_k.ne']
      rw [this]
      exact sub_le_sub_left (one_div_le_one_div_of_le hpos_p (by linarith)) 1
    have hfactor : (spaceReal - k - 1) / (spaceReal - k) * (1 - (k : ℝ) / spaceReal) =
        1 - ((k : ℝ) + 1) / spaceReal := by
      field_simp [hpos_k.ne', hsp.ne']; ring
    rw [← hfactor]
    have hnn : (0 : ℝ) ≤ 1 - (k : ℝ) / spaceReal := by
      rw [sub_nonneg, div_le_one hsp]; linarith
    exact mul_le_mul_of_nonneg_right hle_rat hnn

theorem coreLB_store_digest (K : Ctx) {s : St} {F_arm : Set FIn} {m x : ℕ} {q : HashInput} (u : HashOutput)
    (hq : s.cache q = none) (hi : K.initial q = none) (hd : ForsSigner.IsMsgInput q)
    (hk : K.tg.kind q = .none) (h : CoreLB K s F_arm m x) :
    CoreLB K (s.store q u) F_arm m x := by
  rintro ⟨hr', hw', hf'⟩
  have hr : ¬Realized K.tg K.initial s := fun hr0 => hr' ((realized_store_of_none K.tg K.initial s q u hq hi hk).2 hr0)
  have hw : ¬K.WotsBad s := fun hw0 => hw' ((wots_store_digest K u hq hi hd).2.1 |> fun _ =>
    (wots_store_digest K u hq hi hd).1.2 hw0)
  have hf : ¬FleafRealized K s F_arm := fun ⟨f, hfa, u', w, hfr, hkn, ht⟩ =>
    hf' ⟨f, hfa, u', w, K.fr_store_of u hq hi hfr, hkn, ht⟩
  rw [coreWeight_store_digest K u F_arm hq hi hd hk]
  exact h ⟨hr, hw, hf⟩

theorem coreLB_store_general (K : Ctx) {s : St} {F_arm : Set FIn} {m p x : ℕ} {q : HashInput} (u : HashOutput)
    (hq : s.cache q = none) (hi : K.initial q = none)
    (hjcnt : ∀ c, (jointDebts K s F_arm c).encard ≤ p)
    (hpx : p ≤ x) (hx : (x : ℝ) < spaceReal)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (h : CoreLB K s F_arm m x) :
    CoreLB K (s.store q u) F_arm (m + 1) x := by
  have hp : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hpx) hx
  rintro ⟨hr', hw', hf'⟩
  have hr : ¬Realized K.tg K.initial s := fun hr0 => hr' ((realized_store K.tg K.initial s q u hq hi).2 (Or.inl hr0))
  have hw : ¬K.WotsBad s := fun ⟨l, hl, hb⟩ => hw' ⟨l, hl, K.badLeaf_store_of u hq hi hb⟩
  have hf : ¬FleafRealized K s F_arm := fun ⟨f, hfa, u', w, hfr, hkn, ht⟩ =>
    hf' ⟨f, hfa, u', w, K.fr_store_of u hq hi hfr, hkn, ht⟩
  have hj : ¬JointRealized K s F_arm := fun h0 => h0.elim hr hf
  have hj' : ¬JointRealized K (s.store q u) F_arm := fun h0 => h0.elim hr' hf'
  have hbase := h ⟨hr, hw, hf⟩
  -- Split on whether q is IsFleafIn, IsA, or neither!
  by_cases hF : ∃ f : FIn, q = f.input K.p
  · obtain ⟨f, rfl⟩ := hF
    have hk : K.tg.kind (f.input K.p) = .none := hsec _ (Or.inr ⟨f.index, f.κ, f.leaf, f.v, rfl⟩)
    obtain ⟨hW, -, -, hUA⟩ := wots_ua_store_fleaf K f u hq hi
    have hj_drop : probeFactor x * jointWeight K s F_arm ≤ jointWeight K (s.store (f.input K.p) u) F_arm := by
      unfold jointWeight
      rw [ite_eq_right hj, ite_eq_right hj']
      by_cases htr : f ∈ F_arm ∨ ¬Ctx.Recd s f
      · have hfrg : ∀ (g : FIn) v, g ≠ f → (K.Fr (s.store (f.input K.p) u) (g.input K.p) v ↔ K.Fr s (g.input K.p) v) := by
          intro g v hne; rw [K.fr_store u hq hi]
          exact ⟨fun h0 => h0.resolve_right fun h' => hne (fleaf_inj h'.1), Or.inl⟩
        have hdebts : ∀ c, jointDebts K (s.store (f.input K.p) u) F_arm c =
            if c = f.outC then insert (truncateHash u) (jointDebts K s F_arm c) else jointDebts K s F_arm c := by
          intro c
          have hfdeb : fleafDebts K (s.store (f.input K.p) u) F_arm c =
              if c = f.outC then insert (truncateHash u) (fleafDebts K s F_arm c) else fleafDebts K s F_arm c := by
            ext t; split_ifs with hc
            · subst hc; simp only [Set.mem_insert_iff, fleafDebts, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨g, hga, hgc, v, hfrv, ht⟩
                by_cases hg : g = f
                · subst hg
                  rcases (K.fr_store u hq hi).1 hfrv with h0 | ⟨-, rfl⟩
                  · exact Or.inr ⟨g, hga, hgc, v, h0, ht⟩
                  · exact Or.inl ht.symm
                · exact Or.inr ⟨g, hga, hgc, v, (hfrg g v hg).1 hfrv, ht⟩
              · rintro (rfl | ⟨g, hga, hgc, v, hfrv, ht⟩)
                · exact ⟨f, htr, rfl, u, (K.fr_store u hq hi).2 (Or.inr ⟨rfl, rfl⟩), rfl⟩
                · exact ⟨g, hga, hgc, v, K.fr_store_of u hq hi hfrv, ht⟩
            · simp only [fleafDebts, Set.mem_ofPred_eq]
              constructor <;> rintro ⟨g, hga, hgc, v, hfrv, ht⟩
              · have hg : g ≠ f := fun e => hc (hgc.symm.trans (by rw [e]))
                exact ⟨g, hga, hgc, v, (hfrg g v hg).1 hfrv, ht⟩
              · exact ⟨g, hga, hgc, v, K.fr_store_of u hq hi hfrv, ht⟩
          unfold jointDebts
          rw [debts_store_untargeted K.tg K.initial s _ u hk c, hfdeb]
          split_ifs
          · simp [Set.union_insert]
          · rfl
        unfold jointSurvival
        rw [Fintype.prod_eq_mul_prod_compl f.outC, Fintype.prod_eq_mul_prod_compl f.outC (f := fun other =>
          if (s.store (f.input K.p) u).known other = none then jointFactor K (s.store (f.input K.p) u) F_arm other else 1)]
        have hrest : ∏ other ∈ ({f.outC}ᶜ : Finset Coordinate),
            (if (s.store (f.input K.p) u).known other = none then jointFactor K (s.store (f.input K.p) u) F_arm other else 1) =
            ∏ other ∈ ({f.outC}ᶜ : Finset Coordinate),
              (if s.known other = none then jointFactor K s F_arm other else 1) := by
          refine Finset.prod_congr rfl fun other hother => ?_
          have hne : other ≠ f.outC := by simpa using hother
          have hkn : (s.store (f.input K.p) u).known other = s.known other := rfl
          rw [hkn]; split_ifs
          · unfold jointFactor; rw [hdebts other, ite_eq_right hne]
          · rfl
        rw [hrest, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        have hkn : (s.store (f.input K.p) u).known f.outC = s.known f.outC := rfl
        rw [hkn]; split_ifs
        · unfold jointFactor; rw [hdebts f.outC, ite_eq_left rfl]
          exact (mul_le_mul_left (probeFactor_anti hpx hx) _).trans
            (factor_insert_ge_probeFactor (jointDebts_finite K s F_arm f.outC) (truncateHash u) (hjcnt f.outC) hp)
        · exact mul_le_of_le_one_left' (probeFactor_le_one x hx)
      · push Not at htr
        have heq := jointWeight_store_fleaf_untracked K F_arm f u hq hi hk htr.1 htr.2
        unfold jointWeight at heq; rw [ite_eq_right hj, ite_eq_right hj'] at heq
        rw [heq]; exact mul_le_of_le_one_left' (probeFactor_le_one x hx)
    calc probeFactor x ^ (m + 1) = probeFactor x * probeFactor x ^ m := pow_succ' _ m
      _ ≤ probeFactor x * coreWeight K s F_arm := mul_le_mul_right hbase _
      _ = (probeFactor x * jointWeight K s F_arm) * (if K.WotsBad s then 0 else 1) * uaSurvival K s := by
            unfold coreWeight; ring
      _ ≤ coreWeight K (s.store (f.input K.p) u) F_arm := by
          unfold coreWeight uaSurvival
          rw [hUA]; simp only [hW]
          exact mul_le_mul_left (mul_le_mul_left hj_drop _) _
  · push Not at hF
    by_cases hA : ∃ l i, Retained l ∧ K.IsA l i q
    · obtain ⟨l, i, hl, hA⟩ := hA
      have hk : K.tg.kind q = .none := hsec q (K.secondOrder_of_isA hA)
      calc probeFactor x ^ (m + 1) = probeFactor x * probeFactor x ^ m := pow_succ' _ m
        _ ≤ probeFactor x * coreWeight K s F_arm := mul_le_mul_right hbase _
        _ = jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * (probeFactor x * uaSurvival K s) := by
              unfold coreWeight; ring
        _ ≤ coreWeight K (s.store q u) F_arm := by
            unfold coreWeight
            rw [jointWeight_store_other_none K u F_arm hF hk, ite_eq_right hw, ite_eq_right hw']
            exact mul_le_mul_right ((mul_le_mul_left (probeFactor_le_uaFactor x hx) _).trans
              (uaSurvival_insert K q (K.uaSet_store u hq hi))) _
    · push Not at hA
      have hUsub : K.UAset (s.store q u) ⊆ K.UAset s := K.uaSet_store_of_not u hq hi fun l i hl => hA l i hl
      have hj_drop : probeFactor x * jointWeight K s F_arm ≤ jointWeight K (s.store q u) F_arm := by
        unfold jointWeight
        rw [ite_eq_right hj, ite_eq_right hj']
        cases hk : K.tg.kind q with
        | none =>
            have heq := jointWeight_store_other_none K (s := s) u F_arm hF hk
            unfold jointWeight at heq; rw [ite_eq_right hj, ite_eq_right hj'] at heq
            rw [heq]; exact mul_le_of_le_one_left' (probeFactor_le_one x hx)
        | fixed _ =>
            have hdebts : ∀ c, jointDebts K (s.store q u) F_arm c = jointDebts K s F_arm c := fun c => by
              unfold jointDebts
              rw [debts_store K.tg K.initial s q u hq hi, hk, ite_eq_right (by simp),
                (fleaf_store_other_eq K u F_arm hF).2 c]
            have heq : jointSurvival K (s.store q u) F_arm = jointSurvival K s F_arm := by
              unfold jointSurvival jointFactor; simp only [hdebts]; rfl
            rw [heq]; exact mul_le_of_le_one_left' (probeFactor_le_one x hx)
        | hidden c =>
            have hdebts : ∀ other, jointDebts K (s.store q u) F_arm other =
                if other = c then insert (K.tg.trunc u) (jointDebts K s F_arm other) else jointDebts K s F_arm other := by
              intro other; unfold jointDebts
              rw [debts_store K.tg K.initial s q u hq hi, hk, (fleaf_store_other_eq K u F_arm hF).2 other]
              by_cases hc : other = c
              · subst hc; simp [Set.insert_union]
              · rw [ite_eq_right (fun h => hc (HiddenDebt.TargetKind.hidden.inj h).symm), ite_eq_right hc]
            unfold jointSurvival
            rw [Fintype.prod_eq_mul_prod_compl c, Fintype.prod_eq_mul_prod_compl c (f := fun other =>
              if (s.store q u).known other = none then jointFactor K (s.store q u) F_arm other else 1)]
            have hrest : ∏ other ∈ ({c}ᶜ : Finset Coordinate),
                (if (s.store q u).known other = none then jointFactor K (s.store q u) F_arm other else 1) =
                ∏ other ∈ ({c}ᶜ : Finset Coordinate),
                  (if s.known other = none then jointFactor K s F_arm other else 1) := by
              refine Finset.prod_congr rfl fun other hother => ?_
              have hne : other ≠ c := by simpa using hother
              have hkn : (s.store q u).known other = s.known other := rfl
              rw [hkn]; split_ifs
              · unfold jointFactor; rw [hdebts other, ite_eq_right hne]
              · rfl
            rw [hrest, ← mul_assoc]
            refine mul_le_mul_left ?_ _
            have hkn : (s.store q u).known c = s.known c := rfl
            rw [hkn]; split_ifs
            · unfold jointFactor; rw [hdebts c, ite_eq_left rfl]
              exact (mul_le_mul_left (probeFactor_anti hpx hx) _).trans
                (factor_insert_ge_probeFactor (jointDebts_finite K s F_arm c) (K.tg.trunc u) (hjcnt c) hp)
            · exact mul_le_of_le_one_left' (probeFactor_le_one x hx)
      calc probeFactor x ^ (m + 1) = probeFactor x * probeFactor x ^ m := pow_succ' _ m
        _ ≤ probeFactor x * coreWeight K s F_arm := mul_le_mul_right hbase _
        _ = (probeFactor x * jointWeight K s F_arm) * (if K.WotsBad s then 0 else 1) * uaSurvival K s := by
              unfold coreWeight; ring
        _ ≤ coreWeight K (s.store q u) F_arm := by
            unfold coreWeight
            rw [ite_eq_right hw, ite_eq_right hw']
            exact mul_le_mul' (mul_le_mul_left hj_drop _) (uaSurvival_anti K hUsub)

/-- Bound on `jointDebts` cardinality at every coordinate. -/
def JointDebtBound (K : Ctx) (s : St) (F_arm : Set FIn) (p : ℕ) : Prop :=
  ∀ c, (jointDebts K s F_arm c).encard ≤ p

theorem jointDebtBound_mono (K : Ctx) {s : St} {F_arm : Set FIn} {p p' : ℕ} (h : p ≤ p')
    (hb : JointDebtBound K s F_arm p) : JointDebtBound K s F_arm p' := fun c =>
  (hb c).trans (by exact_mod_cast h)

theorem jointDebtBound_start (K : Ctx) (known : Knowledge Coordinate) :
    JointDebtBound K (DebtState.start K.initial known) ∅ 0 := fun c => by
  have hemp : jointDebts K (DebtState.start K.initial known) ∅ c = ∅ := by
    unfold jointDebts
    rw [debts_start K.tg K.initial known c, Set.empty_union]
    ext t; simp only [fleafDebts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, -, -, u, ⟨hc, hi⟩, -⟩
    change K.initial _ = some u at hc; rw [hi] at hc; cases hc
  rw [hemp, Set.encard_empty]; exact bot_le

theorem jointDebtBound_expose (K : Ctx) {s : St} {F_arm : Set FIn} {p : ℕ} (c : Coordinate) (v : Digest)
    (h : JointDebtBound K s F_arm p) : JointDebtBound K (s.expose c v) F_arm p := fun c' => by
  rw [jointDebts_expose]; exact h c'

theorem jointDebtBound_store_digest (K : Ctx) {s : St} {F_arm : Set FIn} {p : ℕ} {q : HashInput} (u : HashOutput)
    (hd : ForsSigner.IsMsgInput q) (hk : K.tg.kind q = .none) (h : JointDebtBound K s F_arm p) :
    JointDebtBound K (s.store q u) F_arm p := fun c => by
  unfold jointDebts
  rw [debts_store_untargeted K.tg K.initial s q u hk c, (fleaf_store_other_eq K u F_arm (fun f => msg_ne_fleaf hd)).2 c]
  exact h c

theorem jointDebtBound_record_any (K : Ctx) {s : St} {F_arm : Set FIn} {p : ℕ} (g : Coordinate × Digest)
    (h : JointDebtBound K s F_arm p) : JointDebtBound K (s.record g) F_arm (p + 1) := fun c => by
  have hsub : jointDebts K (s.record g) F_arm c ⊆ insert g.2 (jointDebts K s F_arm c) := by
    rintro t (hd | hf)
    · rw [debts_record] at hd
      split_ifs at hd
      · rcases hd with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (fleafDebts_record_sub K s F_arm g c hf))
  calc (jointDebts K (s.record g) F_arm c).encard
      ≤ (insert g.2 (jointDebts K s F_arm c)).encard := Set.encard_le_encard hsub
    _ ≤ (jointDebts K s F_arm c).encard + 1 := Set.encard_insert_le _ _
    _ ≤ (p : ℕ∞) + 1 := add_le_add (h c) le_rfl
    _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl

theorem jointDebtBound_store_any (K : Ctx) {s : St} {F_arm : Set FIn} {p : ℕ} {q : HashInput} (u : HashOutput)
    (hq : s.cache q = none) (hi : K.initial q = none)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (h : JointDebtBound K s F_arm p) : JointDebtBound K (s.store q u) F_arm (p + 1) := fun c => by
  by_cases hF : ∃ f : FIn, q = f.input K.p
  · obtain ⟨f, rfl⟩ := hF
    have hk : K.tg.kind (f.input K.p) = .none := hsec _ (Or.inr ⟨f.index, f.κ, f.leaf, f.v, rfl⟩)
    have hsub : jointDebts K (s.store (f.input K.p) u) F_arm c ⊆ insert (truncateHash u) (jointDebts K s F_arm c) := by
      rintro t (hd | ⟨g, hga, hgc, v, hfr, rfl⟩)
      · rw [debts_store_untargeted K.tg K.initial s _ u hk c] at hd
        exact Set.mem_insert_of_mem _ (Or.inl hd)
      · rcases (K.fr_store u hq hi).1 hfr with h0 | ⟨-, rfl⟩
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨g, hga, hgc, v, h0, rfl⟩)
        · exact Set.mem_insert _ _
    calc (jointDebts K (s.store (f.input K.p) u) F_arm c).encard
        ≤ (insert (truncateHash u) (jointDebts K s F_arm c)).encard := Set.encard_le_encard hsub
      _ ≤ (jointDebts K s F_arm c).encard + 1 := Set.encard_insert_le _ _
      _ ≤ (p : ℕ∞) + 1 := add_le_add (h c) le_rfl
      _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · push Not at hF
    have hsub : jointDebts K (s.store q u) F_arm c ⊆ insert (K.tg.trunc u) (jointDebts K s F_arm c) := by
      rintro t (hd | hf)
      · rw [debts_store K.tg K.initial s q u hq hi] at hd
        split_ifs at hd
        · rcases hd with rfl | hd
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inl hd)
      · rw [(fleaf_store_other_eq K u F_arm hF).2 c] at hf
        exact Or.inr (Or.inr hf)
    calc (jointDebts K (s.store q u) F_arm c).encard
        ≤ (insert (K.tg.trunc u) (jointDebts K s F_arm c)).encard := Set.encard_le_encard hsub
      _ ≤ (jointDebts K s F_arm c).encard + 1 := Set.encard_insert_le _ _
      _ ≤ (p : ℕ∞) + 1 := add_le_add (h c) le_rfl
      _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl

theorem jointDebtBound_record_store (K : Ctx) {s : St} {F_arm F_arm' : Set FIn} {p : ℕ}
    {q : HashInput} (addr : Address) (v : Digest) (u : HashOutput)
    (hq : s.cache q = none) (hi : K.initial q = none)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hrow : K.tg.kind q ≠ .hidden addr.inputCoordinate)
    (hF_sub : ∀ c, fleafDebts K (s.record (addr.inputCoordinate, v)) F_arm' c ⊆ fleafDebts K s F_arm c)
    (hF_in : ∀ f : FIn, q = f.input K.p → f.outC ≠ addr.inputCoordinate)
    (h : JointDebtBound K s F_arm p) :
    JointDebtBound K ((s.record (addr.inputCoordinate, v)).store q u) F_arm' (p + 1) := fun c => by
  set s1 := s.record (addr.inputCoordinate, v) with hs1
  by_cases hc : c = addr.inputCoordinate
  · subst hc
    have hsub : jointDebts K (s1.store q u) F_arm' addr.inputCoordinate ⊆
        insert v (jointDebts K s F_arm addr.inputCoordinate) := by
      rintro t (hd | hf)
      · rw [debts_store K.tg K.initial s1 q u hq hi, ite_eq_right hrow, hs1, debts_record, ite_eq_left rfl] at hd
        rcases hd with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hd)
      · obtain ⟨f, hfa, hfc, w, hfr, rfl⟩ := hf
        rcases (K.fr_store u hq hi).1 hfr with h0 | ⟨heq, -⟩
        · exact Or.inr (Or.inr (hF_sub _ ⟨f, hfa, hfc, w, h0, rfl⟩))
        · exact absurd hfc (hF_in f heq.symm)
    calc (jointDebts K (s1.store q u) F_arm' addr.inputCoordinate).encard
        ≤ (insert v (jointDebts K s F_arm addr.inputCoordinate)).encard := Set.encard_le_encard hsub
      _ ≤ (jointDebts K s F_arm addr.inputCoordinate).encard + 1 := Set.encard_insert_le _ _
      _ ≤ (p : ℕ∞) + 1 := add_le_add (h _) le_rfl
      _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · have hsub1 : jointDebts K s1 F_arm' c ⊆ jointDebts K s F_arm c := by
      rintro t (hd | hf)
      · rw [hs1, debts_record, ite_eq_right hc] at hd; exact Or.inl hd
      · exact Or.inr (hF_sub c hf)
    have h1 : (jointDebts K s1 F_arm' c).encard ≤ p := (Set.encard_le_encard hsub1).trans (h c)
    by_cases hF : ∃ f : FIn, q = f.input K.p
    · obtain ⟨f, rfl⟩ := hF
      have hk : K.tg.kind (f.input K.p) = .none := hsec _ (Or.inr ⟨f.index, f.κ, f.leaf, f.v, rfl⟩)
      have hsub : jointDebts K (s1.store (f.input K.p) u) F_arm' c ⊆
          insert (truncateHash u) (jointDebts K s1 F_arm' c) := by
        rintro t (hd | ⟨g, hga, hgc, w, hfr, rfl⟩)
        · rw [debts_store_untargeted K.tg K.initial s1 _ u hk c] at hd
          exact Set.mem_insert_of_mem _ (Or.inl hd)
        · rcases (K.fr_store u hq hi).1 hfr with h0 | ⟨-, rfl⟩
          · exact Set.mem_insert_of_mem _ (Or.inr ⟨g, hga, hgc, w, h0, rfl⟩)
          · exact Set.mem_insert _ _
      calc (jointDebts K (s1.store (f.input K.p) u) F_arm' c).encard
          ≤ (insert (truncateHash u) (jointDebts K s1 F_arm' c)).encard := Set.encard_le_encard hsub
        _ ≤ (jointDebts K s1 F_arm' c).encard + 1 := Set.encard_insert_le _ _
        _ ≤ (p : ℕ∞) + 1 := add_le_add h1 le_rfl
        _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    · push Not at hF
      have hsub : jointDebts K (s1.store q u) F_arm' c ⊆ insert (K.tg.trunc u) (jointDebts K s1 F_arm' c) := by
        rintro t (hd | hf)
        · rw [debts_store K.tg K.initial s1 q u hq hi] at hd
          split_ifs at hd
          · rcases hd with rfl | hd
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hd)
          · exact Or.inr (Or.inl hd)
        · rw [(fleaf_store_other_eq K u F_arm' hF).2 c] at hf
          exact Or.inr (Or.inr hf)
      calc (jointDebts K (s1.store q u) F_arm' c).encard
          ≤ (insert (K.tg.trunc u) (jointDebts K s1 F_arm' c)).encard := Set.encard_le_encard hsub
        _ ≤ (jointDebts K s1 F_arm' c).encard + 1 := Set.encard_insert_le _ _
        _ ≤ (p : ℕ∞) + 1 := add_le_add h1 le_rfl
        _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end leanSphincs.Security.Unified
