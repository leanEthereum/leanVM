module

public import X86.Pilot.NodeAggCallees
public import X86.Pilot.ADDefs
public import X86.Model.Aggregation.DeferredCongr

/-!
# The batching's callee contract (`NodeAggCallees.BatchH`) from `aggregate_deferred_claims`' (`ADDefs`)

Where `F.batch` is the Rust model (`Deferred.aggregateDeferredClaims F.count`), the values of `BatchH`'s entry and
`ADDefs`' agree, and the model being a value (`BatchH.A`) gives `ADDefs.Pre`'s value fields:

- `agree`: the model's input read from `BatchH`'s arguments agrees with the binary's (`ADDefs.inOf`) on what the
  batching reads, given the count and the label's lanes from the image (`ImgVals`);
- `dims_of_some`: the model a value gives its guard and its nonce;
- `values`: `ADDefs.Pre`'s value fields (`c2`, `s1024`, `ncPos`, `n32`, `pow2`, `v17`, `v40`, `ptLen`, `nonce`);
- `result`: `ADDefs.Post`'s result is `BatchH.R`'s, given the streams' names from the image.
-/

namespace X86.Pilot.BatchHAD

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.ADModel
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees
open X86.Model.Aggregation.Deferred (Agree Dims nonce inOf msgsName starName)

@[expose] public section

theorem add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem tbl_length (m : MachineData) : (BatchH.tbl m).length = ADDefs.nW m := by
  simp [BatchH.tbl, ADDefs.nW, a3]

theorem pis_length (m : MachineData) : (BatchH.pis m).length = ADDefs.npi m := by
  simp [BatchH.pis, ADDefs.npi, a5]

theorem cls_length (m : MachineData) : (BatchH.cls m).length = ADDefs.nc m := by
  simp [BatchH.cls, ADDefs.nc, BatchH.nc]

/-- The least passing nonce is unique. -/
theorem isNonce_unique {f : SampleVecModel.Fs} {bits n n' : Nat} (h : IsNonce f bits n)
    (h' : IsNonce f bits n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with hl | he | hg
  · exact absurd h.2.1 (h'.2.2 n hl)
  · exact he
  · exact absurd h'.2.1 (h.2.2 n' hg)

theorem getD_map_range {α : Type} (f : Nat → α) {n i : Nat} (d : α) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem tw_eq (m : MachineData) {j : Nat} (hj : j < ADDefs.nW m) :
    (BatchH.tbl m).getD j 0 = word m.dmem (ADDefs.tbP m + BitVec.ofNat 64 (8 * j)) :=
  getD_map_range (fun i => word m.dmem (a2 m + BitVec.ofNat 64 (8 * i))) 0 hj

theorem pi_eq (m : MachineData) {i : Nat} (hi : i < ADDefs.npi m) (h : Nat) (hh : h < 2) :
    ((BatchH.pis m).getD i []).getD h 0 = word128 m.dmem (ADDefs.piP m + BitVec.ofNat 64 (32 * i + 16 * h)) := by
  unfold BatchH.pis
  rw [getD_map_range (n := (a5 m).toNat) (fun i => elV m.dmem (a4 m + BitVec.ofNat 64 (32 * i)) 2) [] hi, elV,
    getD_map_range (fun t => word128 m.dmem (a4 m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (16 * t))) 0 hh,
    add_ofNat]
  rfl

theorem cls_eq (m : MachineData) {i : Nat} (hi : i < ADDefs.nc m) :
    (BatchH.cls m).getD i ([], 0) = (elV m.dmem (ADDefs.ptP m i) (ADDefs.ptN m i),
      word128 m.dmem (ADDefs.cla m i + 24#64)) := by
  unfold BatchH.cls
  rw [getD_map_range (n := BatchH.nc m) _ _ hi]
  show (vecV m.dmem (a6 m + BitVec.ofNat 64 (40 * i)), word128 m.dmem (a6 m + BitVec.ofNat 64 (40 * i + 24))) = _
  rw [← add_ofNat]
  rfl

section
variable [XHostV]

/-- **What the image gives the batching's values**: `g_pow`'s value is the count's model, `hash_from_state`'s lanes
are the label's Keccak-256 lanes, the streams' names are `bc_sumcheck_msgs` and `bc_star_hint`. -/
structure ImgVals (F : Fns) (m : MachineData) : Prop where
  cnt : ∀ n < 2 ^ 32, ofW (ADDefs.gpowAt m n) = F.count n
  lab : ∀ j < 4, ADDefs.labH m j =
    (Keccak.lane (X86.Pilot.HasherModel.keccak256L X86.Model.Aggregation.Deferred.label) j).toBitVec
  nm : ADDefs.nmB m = msgsName
  ns : ADDefs.nsB m = starName

/-- The model's input read from `BatchH`'s arguments. -/
def inV (F : Fns) (m : MachineData) : ADModel.In :=
  inOf F.count (BatchH.tbl m) (BatchH.pis m) (BatchH.cls m) (vecV m.dmem (BatchH.sv m))

/-- **The two inputs agree** where the model's guard holds and the image gives the values. -/
theorem agree {F : Fns} {m : MachineData} (hD : Dims (inV F m)) (hI : ImgVals F m) :
    Agree (inV F m) (ADDefs.inOf m) where
  nW := by
    simp only [inV, inOf, ADDefs.inOf]
    exact tbl_length m
  tw j hj := by
    simp only [inV, inOf, ADDefs.inOf] at hj ⊢
    exact tw_eq m (by rw [← tbl_length m]; exact hj)
  npi := by
    simp only [inV, inOf, ADDefs.inOf]
    exact pis_length m
  pi i hi := by
    simp only [inV, inOf, ADDefs.inOf] at hi ⊢
    have hi' : i < ADDefs.npi m := by rw [← pis_length m]; exact hi
    exact ⟨pi_eq m hi' 0 (by decide), pi_eq m hi' 1 (by decide)⟩
  nc := by
    simp only [inV, inOf, ADDefs.inOf]
    exact cls_length m
  nc2 := hD.1
  pt i hi := by
    simp only [inV, inOf, ADDefs.inOf] at hi ⊢
    exact congrArg Prod.fst (cls_eq m (by rw [← cls_length m]; exact hi))
  val i hi := by
    simp only [inV, inOf, ADDefs.inOf] at hi ⊢
    exact congrArg Prod.snd (cls_eq m (by rw [← cls_length m]; exact hi))
  sums := by simp only [inV, inOf, ADDefs.inOf, BatchH.sv, ADDefs.sv]
  cnt := by
    have h4 := hD.2.2.2.1
    simp only [inV, inOf] at h4
    rw [pis_length] at h4
    simp only [inV, inOf, ADDefs.inOf]
    rw [pis_length, hI.cnt _ h4]
  h j hj := by
    simp only [inV, inOf, ADDefs.inOf]
    exact (hI.lab j hj).symm

omit [XHostV] in
/-- **The model a value**: its guard holds and its nonce is found. -/
theorem dims_of_some {F : Fns} {m : MachineData}
    (hF : F.batch = X86.Model.Aggregation.Deferred.aggregateDeferredClaims F.count)
    (hs : (BatchH.val F m).isSome) : Dims (inV F m) ∧ ∃ n, nonce (f1 (inV F m)) lamBits = some n := by
  unfold BatchH.val at hs
  rw [hF] at hs
  exact X86.Model.Aggregation.Deferred.isSome_dims hs

/-- **`ADDefs.Pre`'s value fields** from the model being a value. -/
structure Values (m : MachineData) : Prop where
  c2 : ADDefs.nc m = 2 * ADDefs.npi m
  s1024 : lenAt m.dmem (ADDefs.sv m) = 1024 * ADDefs.nc m
  ncPos : 0 < ADDefs.nc m
  n32 : ADDefs.npi m < 2 ^ 32
  pow2 : ADDefs.nW m = 2 ^ ADDefs.vars m
  v17 : 17 ≤ ADDefs.vars m
  v40 : ADDefs.vars m ≤ 40
  ptLen : ∀ i < ADDefs.nc m, ADDefs.ptN m i = ADDefs.vars m
  nonce : ∃ n, IsNonce (f1 (ADDefs.inOf m)) lamBits n ∧ n + 1 < 2 ^ 64

theorem values {F : Fns} {m : MachineData}
    (hF : F.batch = X86.Model.Aggregation.Deferred.aggregateDeferredClaims F.count)
    (hs : (BatchH.val F m).isSome) (hI : ImgVals F m) : Values m := by
  obtain ⟨hDJ, n, hn⟩ := dims_of_some hF hs
  have A := agree hDJ hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := X86.Model.Aggregation.Deferred.dims_congr A hDJ
  rw [X86.Model.Aggregation.Deferred.f1_congr A] at hn
  obtain ⟨hN, hlt⟩ := X86.Model.Aggregation.Deferred.nonce_isNonce hn
  refine ⟨d1, ?_, d3, d4, d5, d6, d7, fun i hi => ?_, ⟨n, hN, hlt⟩⟩
  · have : (ADDefs.inOf m).sums.length = lenAt m.dmem (ADDefs.sv m) := by
      simp [ADDefs.inOf, vecV, elV]
    rw [← this]
    exact d2
  · have := d8 i hi
    simpa [ADDefs.inOf, elV, ADDefs.vars] using this

/-- **The result**: `ADDefs.Post`'s result is `BatchH.R`'s. -/
theorem result [AllocModel] {F : Fns} {K : Nat} {m m' : MachineData}
    (hF : F.batch = X86.Model.Aggregation.Deferred.aggregateDeferredClaims F.count)
    (hs : (BatchH.val F m).isSome) (hI : ImgVals F m) (hq : ADDefs.Post K m m') : BatchH.R F m m' := by
  obtain ⟨hDJ, n, hn⟩ := dims_of_some hF hs
  have A := agree hDJ hI
  obtain ⟨⟨n', hN', hout⟩, -⟩ := hq
  have hD := X86.Model.Aggregation.Deferred.dims_congr A hDJ
  have hagg := X86.Model.Aggregation.Deferred.agg_of_agree A.symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hD)] at hagg
  have hn2 := hn
  rw [X86.Model.Aggregation.Deferred.f1_congr A] at hn2
  have e : n = n' := isNonce_unique (X86.Model.Aggregation.Deferred.nonce_isNonce hn2).1 hN'
  subst e
  rw [hn2, Option.map_some] at hagg
  obtain ⟨h1, h2, h3, h4⟩ := hout
  have hv : BatchH.val F m = some (hPush (hPush [] msgsName (run gS (ADDefs.inOf m) n).msgs) starName
      [(run gS (ADDefs.inOf m) n).value], ((run gS (ADDefs.inOf m) n).chs, (run gS (ADDefs.inOf m) n).value)) := by
    unfold BatchH.val
    rw [hF]
    exact hagg
  refine ⟨_, _, hv, ?_, ?_⟩
  · rw [← hI.nm, ← hI.ns]
    exact h1
  · refine ⟨h2, h3, ?_⟩
    show word128 m'.dmem (ADDefs.outOf m + 24#64 + 24#64) = (run gS (ADDefs.inOf m) n).value
    rw [show ADDefs.outOf m + 24#64 + 24#64 = ADDefs.outOf m + 48#64 by rw [BitVec.add_assoc]; rfl]
    exact h4

end

end

end X86.Pilot.BatchHAD
