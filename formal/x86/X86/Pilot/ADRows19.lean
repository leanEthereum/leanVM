module

public import X86.Pilot.ADRows18
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: a copy turn's memory (`cp_mem`)

The turn writes one 16-byte element of the rows' block: `Body`, `Heap`, the other vectors, the buffer and the frame
kept; the rows' header kept.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

theorem eq_off (x : BitVec 64) {a b : Nat} (hx : 0 < x.toNat) (hab : a < b) (hb : x.toNat + b ≤ 2 ^ 64) :
    CmpOp.apply .eq .W64 (x + BitVec.ofNat 64 a) (x + BitVec.ofNat 64 b) = false := by
  rw [eqN]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  have := x.isLt
  omega

theorem add16 (x : BitVec 64) (a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (x + BitVec.ofNat 64 a) = x + BitVec.ofNat 64 (a + 16) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] in
/-- The rows' block apart from the other vectors' blocks. -/
theorem blk128 {d : DataMem} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d (hs6 m) ex) {v : BitVec 64}
    (hv : v ∈ hs3 m ++ [fa m 208]) : (blkR d v 16).2 ≠ 0 → (blkR d (fa m 128) 16).2 ≠ 0 →
      Apart (blkR d v 16).1 (blkR d v 16).2 (blkR d (fa m 128) 16).1 (blkR d (fa m 128) 16).2 := by
  have hp := (List.pairwise_append.mp (List.pairwise_append.mp hH.sep).1).1
  rw [List.pairwise_map] at hp
  simp only [hs6, hs3, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hp
  simp only [hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  intro h1 h2
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact hp.1.2.2.2.1 h1 h2
  · exact hp.2.1.2.2.1 h1 h2
  · exact hp.2.2.1.2.1 h1 h2
  · exact hp.2.2.2.1.1 h1 h2
  · have := hp.2.2.2.2.1 h2 h1
    unfold Apart at this ⊢
    omega

/-- **A copy turn's memory**: from `L435 t`, a write of the rows' element `3 P + t`. -/
theorem cp_mem (hpre : Pre K Kc m) {k n t : Nat} {P : BitVec 64} {st : MachineState} (hA : L435 k K m n P t st)
    {st' : MachineState}
    (hf : SameOutside st.data.dmem st'.data.dmem (InRange (ptrAt st.data.dmem (fa m 128) +
      BitVec.ofNat 64 (16 * (3 * per m + t))) 16))
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m) :
    Body K m st' ∧ Heap K m st'.data.dmem (hs6 m) [(P, 208 * per m)] ∧
      (∀ v ∈ hs3 m ++ [fa m 208], vecV st'.data.dmem v = vecV st.data.dmem v) ∧
      (∀ q, (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ j < 208 * per m, st'.data.dmem.get? (P + BitVec.ofNat 64 j) = st.data.dmem.get? (P + BitVec.ofNat 64 j)) ∧
      (∀ r < 16 * per m, r ≠ 3 * per m + t → word128 st'.data.dmem (ptrAt st.data.dmem (fa m 128) +
        BitVec.ofNat 64 (16 * r)) =
          word128 st.data.dmem (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * r))) := by
  obtain ⟨h1, h2, h3, hw, -, hs', hr, h8⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hl := hA.tl
  have hm128 : fa m 128 ∈ hs6 m := List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨-, eN', eE, eW, eB⟩ := el_part hpre hA.hp hm128 (o := 0) (n := 256 * per m) (by omega) (by rw [hA.rl]; omega)
  rw [BitVec.add_zero] at eN' eE eB
  unfold NoWrap at eN'
  generalize hrp : ptrAt st.data.dmem (fa m 128) = rp at hf eN' eE eW eB ⊢
  have eX : ∀ q, InRange (rp + BitVec.ofNat 64 (16 * (3 * per m + t))) 16 q →
      rp.toNat + 16 * (3 * per m + t) ≤ q.toNat ∧ q.toNat < rp.toNat + 16 * (3 * per m + t) + 16 := fun q h => by
    have hl := hA.tl
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h
    exact h
  have hPx : (P, 208 * per m) ∈ [(P, 208 * per m)] := List.mem_singleton_self _
  have hV := hA.hp.vec (fa m 128) hm128
  have hcap := hV.le
  have hc0 : capAt st.data.dmem (fa m 128) ≠ 0 := by rw [hA.rl] at hcap; omega
  have eb : blkR st.data.dmem (fa m 128) 16 = (rp, capAt st.data.dmem (fa m 128) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0, hrp]
  have aRP := hs_ex hA.hp hm128 hPx
  rw [eb] at aRP
  have aRP' := aRP (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aRP'
  unfold Apart at aRP'
  have bn := AllocModel.base_nw
  unfold NoWrap at bn
  have aRB := heap_fix hA.hp hm128 (r := (base, size)) (by simp [fixL])
  rw [eb] at aRB
  have aRB' := aRB (by dsimp only; omega) (by have := hpre.szPos; dsimp only; omega)
  dsimp only at aRB'
  unfold Apart at aRB'
  rw [hA.rl] at hcap
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
    have := eX _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hB : Body K m st' := body_rd (pc := st'.pc) hpre hA.rc.bd hf (fun q h => by
      have hq := eX q h
      have e : q = rp + BitVec.ofNat 64 (16 * (3 * per m + t) + (q.toNat - (rp.toNat + 16 * (3 * per m + t)))) :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      rcases eB (16 * (3 * per m + t) + (q.toNat - (rp.toNat + 16 * (3 * per m + t)))) (by have := hA.tl; omega)
        with h | h
      · obtain ⟨r, hr', hq'⟩ := h
        rw [List.mem_singleton] at hr'
        subst hr'
        rw [← e] at hq'
        exact .inr (.inr (.inr (.inr hq')))
      · rw [← e] at h; exact .inr (.inr (.inr (.inl h))))
    (R := fun _ => False) (fun q _ h => hk q h) (fun _ h => h.elim) hdf hsp fun q _ _ => hlv q
  -- Bytes kept: everything outside the rows' block.
  have hkeep : ∀ q, ¬(rp.toNat ≤ q.toNat ∧ q.toNat < rp.toNat + 256 * per m) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h => hf q fun hx => by
    have := eX q hx; have := hA.tl; omega
  have aRW := heap_fix hA.hp hm128 (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aRS := heap_fix hA.hp hm128 (r := (sv m, 24)) (by simp [fixL])
  rw [eb] at aRW aRS
  have aRW' := aRW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aRS' := aRS (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aRW' aRS'
  unfold Apart at aRW' aRS'
  have hfr : ∀ q, (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q a b => hkeep q (by omega)
  have hpn := hA.pn
  unfold NoWrap at hpn
  have hP : ∀ j < 208 * per m, st'.data.dmem.get? (P + BitVec.ofNat 64 j) = st.data.dmem.get? (P + BitVec.ofNat 64 j) :=
    fun j hj => hkeep _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hrw : ∀ r < 16 * per m, r ≠ 3 * per m + t → word128 st'.data.dmem (rp + BitVec.ofNat 64 (16 * r)) =
      word128 st.data.dmem (rp + BitVec.ofNat 64 (16 * r)) := fun r hr hne => ADFam.word128_agree fun j hj =>
    hf _ fun hx => by
      have := eX _ hx
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
      omega
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have hhd : ∀ v ∈ hs6 m, ∀ i < 24, st'.data.dmem.get? (v + BitVec.ofNat 64 i) =
      st.data.dmem.get? (v + BitVec.ofNat 64 i) := fun v hv i hi => by
    rcases hs6_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkeep _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    all_goals exact hfr _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
  have hel : ∀ v ∈ hs3 m ++ [fa m 208], ∀ i < 16 * lenAt st.data.dmem v, st'.data.dmem.get? (ptrAt st.data.dmem v +
      BitVec.ofNat 64 i) = st.data.dmem.get? (ptrAt st.data.dmem v + BitVec.ofNat 64 i) := fun v hv i hi => by
    have hv6 : v ∈ hs6 m := by
      simp only [hs6, List.mem_append] at hv ⊢
      rcases hv with h | h
      · exact .inl (.inl h)
      · exact .inr h
    have hVv := hA.hp.vec v hv6
    have hle := hVv.le
    have hcv : capAt st.data.dmem v ≠ 0 := by omega
    obtain ⟨-, -, -, hbN, -, -⟩ := hVv.own hcv
    unfold NoWrap at hbN
    have ebv : blkR st.data.dmem v 16 = (ptrAt st.data.dmem v, capAt st.data.dmem v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right hcv]
    have a := blk128 hA.hp hv
    rw [ebv, eb] at a
    have a' := a (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at a'
    unfold Apart at a'
    exact hkeep _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hw2 : ∀ v ∈ hs6 m, ptrAt st'.data.dmem v = ptrAt st.data.dmem v ∧ lenAt st'.data.dmem v = lenAt st.data.dmem v ∧
      word st'.data.dmem v = word st.data.dmem v := fun v hv => by
    have h8 : ptrAt st'.data.dmem v = ptrAt st.data.dmem v := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhd v hv _ (by omega)
    have h16w : word st'.data.dmem (v + 16#64) = word st.data.dmem (v + 16#64) := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhd v hv (16 + i) (by omega)
    exact ⟨h8, by unfold lenAt; rw [h16w], word_congr fun i hi => hhd v hv i (by omega)⟩
  have hvk : ∀ v ∈ hs3 m ++ [fa m 208], vecV st'.data.dmem v = vecV st.data.dmem v := fun v hv => by
    have hv6 : v ∈ hs6 m := by
      simp only [hs6, List.mem_append] at hv ⊢
      rcases hv with h | h
      · exact .inl (.inl h)
      · exact .inr h
    obtain ⟨h8, h16, -⟩ := hw2 v hv6
    unfold vecV elV
    rw [h8, h16]
    refine List.map_congr_left fun t ht => ADFam.word128_agree fun j hj => ?_
    rw [List.mem_range] at ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hel v hv _ (by omega)
  have hH : Heap K m st'.data.dmem (hs6 m) [(P, 208 * per m)] := heap_walk hA.hp hk hlv fun v hv => by
    obtain ⟨h8, h16, h0⟩ := hw2 v hv
    exact ⟨h0, h8, by rw [h16]; exact (hA.hp.vec v hv).le⟩
  exact ⟨hB, hH, hvk, hfr, hP, hrw⟩

end

end

end X86.Pilot.ADRows
