module

public import XmssSecurity.Proof.PackedSelectionReserve
public import XmssSecurity.Proof.PackedFirstRequest
import VCVio.OracleComp.QueryTracking.CountingOracle.FirstMoment
import all XmssSecurity.Proof.PackedSelectionReserve
import all XmssSecurity.Proof.PackedAdaptiveDigest

/-!
# Moments of the cache before a leaf's first signature

Under a budget on calls with one message header, passive trial and success
counts coincide with the occupied and accepted entries under that header.
-/

public section
namespace XmssSecurity.Bridge.PackedSelection
open HashSig.OverPermutation OracleComp OracleSpec BernoulliMoment Common Common.SufCma
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private abbrev Cache := HashSpec.QueryCache
private def Counted (h : Option Slice) (s : Cache × Nat × Nat) : Prop :=
  (occupiedAddresses h s.1).Finite ∧ s.2.1 = (occupiedAddresses h s.1).ncard ∧
    s.2.2 = (acceptedAddresses h s.1).ncard

private theorem occupied_update (h : Option Slice) (c : Cache) (a : HashInput) (w : HashOutput) :
    occupiedAddresses h (c.cacheQuery a w) =
      if header a = h then insert a (occupiedAddresses h c) else occupiedAddresses h c := by
  ext b
  by_cases same : header a = h <;> by_cases eq : b = a <;> simp_all [occupiedAddresses]

private theorem counted_step (h : Option Slice) (cap q : Nat) (t : World.Domain)
    (s : Cache × Nat × Nat) (ok : Counted h s) (room : s.2.1 + q ≤ cap) (fee : headerCost h t ≤ q)
    (z : World.Range t × Cache × Nat × Nat) (hz : z ∈ support ((observeHeader h cap t).run s)) :
    Counted h z.2 ∧ z.2.2.1 + (q - headerCost h t) ≤ cap := by
  rcases s with ⟨c,n,v⟩
  rcases z with ⟨y,d,m,u⟩
  obtain ⟨base,counts⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).mp hz
  change (y,d) ∈ support ((HashSpec.romImpl t).run c) at base
  change (m,u) = update cap (eligible h) acceptedReply t c y d (n,v) at counts
  change n + q ≤ cap at room
  rcases t with coin | x
  · change (y,d) ∈ support ((fun w ↦ (w,c)) <$> (liftM (unifSpec.query coin) : ProbComp _)) at base
    rw [support_map] at base
    obtain ⟨_,_,e⟩ := base
    cases e
    simp only [update,eligible,Bool.false_and,Bool.false_eq_true,ite_false,Prod.mk.injEq] at counts
    obtain ⟨rfl,rfl⟩ := counts
    exact ⟨ok,room⟩
  · cases hit : c x with
    | some w =>
      rw [show (HashSpec.romImpl (.inr x)).run c = pure (w,c) from QueryImpl.withCaching_run_some _ hit,
        support_pure,Set.mem_singleton_iff] at base
      cases base
      simp [update,eligible,hit] at counts
      obtain ⟨rfl,rfl⟩ := counts
      exact ⟨ok,(Nat.add_le_add_left (Nat.sub_le ..) _).trans room⟩
    | none =>
      rw [show (HashSpec.romImpl (.inr x)).run c = (fun w ↦ (w,c.cacheQuery x w)) <$> ($ᵗ HashOutput) from
        QueryImpl.withCaching_run_none _ hit,support_map] at base
      obtain ⟨w,_,e⟩ := base
      cases e
      obtain ⟨fin,hn,hv⟩ := ok
      dsimp only at fin hn hv
      have fa : (acceptedAddresses h c).Finite := fin.subset (by
        rintro a ⟨head,ans,eq,_⟩
        exact ⟨head,by simp [eq]⟩)
      have out : x ∉ occupiedAddresses h c := by simp [occupiedAddresses,hit]
      have outa : x ∉ acceptedAddresses h c := by simp [acceptedAddresses,hit]
      by_cases same : header x = h
      · have f : headerCost h (.inr x) = 1 := by simp [headerCost,same]
        have below : n < cap := by omega
        by_cases valid : y ∈ accepted <;>
          simp [update,eligible,acceptedReply,hit,same,below,valid] at counts <;>
          obtain ⟨rfl,rfl⟩ := counts <;>
          simp [Counted,occupied_update,addresses_update h c x y hit,same,valid,fin.insert x,
            Set.ncard_insert_of_notMem out fin,Set.ncard_insert_of_notMem outa fa,f] <;> omega
      · simp [update,eligible,same] at counts
        obtain ⟨rfl,rfl⟩ := counts
        simpa [Counted,occupied_update,addresses_update h c x y hit,same,headerCost] using
          And.intro (And.intro fin (And.intro hn hv)) room

private theorem counted_run {α : Type} (h : Option Slice) (cap : Nat) (x : OracleComp World α)
    (s : Cache × Nat × Nat) (q : Nat) (bound : QueryCostAtMost x (headerCost h) q)
    (ok : Counted h s) (room : s.2.1 + q ≤ cap) (z : α × Cache × Nat × Nat)
    (hz : z ∈ support ((simulateQ (observeHeader h cap) x).run s)) : Counted h z.2 := by
  induction x using OracleComp.inductionOn generalizing s q with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    exact hz ▸ ok
  | query_bind t k ih =>
    obtain ⟨fee,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨y,hy,rest⟩ := hz
    obtain ⟨counted,left⟩ := counted_step h cap q t s ok room fee y hy
    exact ih y.1 y.2 _ (tail y.1) counted left rest

private theorem clean_counted (h : Option Slice) (c : HashSpec.QueryCache) (clean : occupiedAddresses h c = ∅) :
    Counted h (c,0,0) := by
  have no : acceptedAddresses h c = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
    obtain ⟨hdr,w,entry,_⟩ := hx
    have mem : x ∈ occupiedAddresses h c := ⟨hdr,by simp [entry]⟩
    rw [clean] at mem
    exact mem
  simp [Counted,clean,no]

private theorem path_reserve (p root : PublicParameter) (k : LeafIndex) (ms : Finset Message)
    (c : Cache) (fin : (occupiedAddresses (leafHeader p root k) c).Finite) :
    let n := (occupiedAddresses (leafHeader p root k) c).ncard
    let v := (acceptedAddresses (leafHeader p root k) c).ncard
    let rate := ENNReal.ofReal codewordFraction
    v * cachedWeight p root k (ms ×ˢ Finset.univ) c / rate ≤
      ENNReal.ofReal ((v : ℝ)* (n + v*(1-codewordFraction)/codewordFraction)/codewordFraction) := by
  intro n v rate
  have h := cachedWeight_le_addresses p root k ms c fin
  rw [acceptance_eq] at h
  have hp : 0 < codewordFraction := by norm_num [codewordFraction]
  have hp1 : codewordFraction ≤ 1 := by norm_num [codewordFraction]
  have rp : rate ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have rt : rate ≠ ⊤ := ENNReal.ofReal_ne_top
  let w : ℝ≥0∞ := cachedWeight p root k (ms ×ˢ Finset.univ) c
  have weight : w ≤ (n : ℝ≥0∞) + v * (1-rate)/rate := by
    change rate * w ≤ rate*n + (1-rate)*v at h
    calc
      w = (rate*rate⁻¹)*w := by rw [ENNReal.mul_inv_cancel rp rt,one_mul]
      _ = (rate*w)*rate⁻¹ := by ac_rfl
      _ ≤ (rate*n + (1-rate)*v)*rate⁻¹ := mul_le_mul_left h _
      _ = (rate*rate⁻¹)*n + v*(1-rate)/rate := by rw [add_mul,div_eq_mul_inv]; ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel rp rt,one_mul]
  calc
    _ ≤ (v : ℝ≥0∞) * (n + v*(1-rate)/rate)/rate  := by exact ENNReal.div_le_div (mul_le_mul_right weight _) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_mul (Nat.cast_nonneg v),
        ENNReal.ofReal_add (Nat.cast_nonneg n) (by positivity [sub_nonneg.mpr hp1]),
        ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_mul (Nat.cast_nonneg v),
        ENNReal.ofReal_sub 1 hp.le]
      simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one, rate]

/-- The cache product controlling warm selection has an expected cost at most
one digest-space factor per occupied input under this header. The caller may
adapt all messages and hash queries to every answer and private coin. -/
theorem expected_cached_weight_le {α : Type} (p root : PublicParameter) (k : LeafIndex)
    (ms : Finset Message) (cap : Nat) (small : cap ≤ 2^143) (x : OracleComp World α)
    (budget : QueryCostAtMost x (headerCost (leafHeader p root k)) cap) (c : HashSpec.QueryCache) (clean : occupiedAddresses (leafHeader p root k) c = ∅) :
    let run := (simulateQ HashSpec.romImpl x).run c
    (∑' z, Pr{let u ← run}[u = z] * (((acceptedAddresses (leafHeader p root k) z.2).ncard : ℝ≥0∞) *
      cachedWeight p root k (ms ×ˢ Finset.univ) z.2 / ENNReal.ofReal codewordFraction)) ≤
      2^144 * ∑' z, Pr{let u ← run}[u = z] * ((occupiedAddresses (leafHeader p root k) z.2).ncard : ℝ≥0∞) := by
  intro run
  let h := leafHeader p root k
  let obs := (simulateQ (observeHeader h cap) x).run (c,0,0)
  have forget : Prod.map id Prod.fst <$> obs = run := extendState_run_proj_eq _ _ x _ _
  have agree (z) (hz : z ∈ support obs) := counted_run h cap x _ cap budget (clean_counted h c clean) (Nat.zero_add _).le z hz
  rw [← forget,tsum_prEvent_map_mul,tsum_prEvent_map_mul]
  refine le_trans (tsum_le_tsum (g := fun z ↦ Pr{let u ← obs}[u = z] * ENNReal.ofReal
    ((z.2.2.2 : ℝ)*(z.2.2.1 + z.2.2.2*(1-codewordFraction)/codewordFraction)/codewordFraction)) ?_)
    ((expected_header_product_le h cap small x c).trans_eq ?_)
  · intro z
    by_cases hz : z ∈ support obs
    · obtain ⟨fin,hn,hv⟩ := agree z hz
      dsimp only
      rw [hn,hv]
      exact mul_le_mul_right (path_reserve p root k ms z.2.1 fin) _
    · simp only [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,le_refl]
  · congr 1
    apply tsum_congr
    intro z
    by_cases hz : z ∈ support obs
    · rw [(agree z hz).2.1]
      rfl
    · change Pr{let u ← obs}[u = z] * _ = Pr{let u ← obs}[u = z] * _
      rw [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,zero_mul]

/-- Acceptance thins the actual expected occupied count by exactly the codeword
fraction even if the caller stops or chooses the header adaptively at each query. -/
theorem expected_accepted_eq_occupied {α : Type} (h : Option Slice) (cap : Nat)
    (x : OracleComp World α) (budget : QueryCostAtMost x (headerCost h) cap) (c : HashSpec.QueryCache) (clean : occupiedAddresses h c = ∅) :
    let run := (simulateQ HashSpec.romImpl x).run c
    (∑' z, Pr{let u ← run}[u = z] * ((acceptedAddresses h z.2).ncard : ℝ≥0∞)) =
      ENNReal.ofReal codewordFraction * ∑' z, Pr{let u ← run}[u = z] * ((occupiedAddresses h z.2).ncard : ℝ≥0∞) := by
  intro run
  let obs := (simulateQ (observeHeader h cap) x).run (c,0,0)
  have forget : Prod.map id Prod.fst <$> obs = run := extendState_run_proj_eq _ _ x _ _
  have agree (z) (hz : z ∈ support obs) :=
    counted_run h cap x _ cap budget (clean_counted h c clean) (Nat.zero_add _).le z hz
  rw [← forget,tsum_prEvent_map_mul,tsum_prEvent_map_mul]
  have iden := BernoulliMoment.expected_successes (header_trials h cap) x (c,0,0) rfl rfl
  refine Eq.trans (tsum_congr ?_) (iden.trans (congrArg (_ * ·) (tsum_congr ?_)))
  · intro z
    by_cases hz : z ∈ support obs
    ·
      rw [(agree z hz).2.2]
      rfl
    · change Pr{let u ← obs}[u = z] * _ = Pr{let u ← obs}[u = z] * _
      rw [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,zero_mul]
  · intro z
    by_cases hz : z ∈ support obs
    ·
      rw [(agree z hz).2.1]
      rfl
    · change Pr{let u ← obs}[u = z] * _ = Pr{let u ← obs}[u = z] * _
      rw [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,zero_mul]

end XmssSecurity.Bridge.PackedSelection
end
