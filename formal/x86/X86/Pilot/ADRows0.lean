module

public import X86.Pilot.ADLR7
public import X86.Pilot.ADWt5
public import X86.Pilot.ADWalks
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the kit

A vector with a fresh block joins the headers next to extra blocks (`heap_snocX`); after `from_elem` into a frame
header from a cut (`fe_gen`).
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A vector with a fresh block joins the headers**, next to extra blocks mapped and live as they were. -/
theorem heap_snocX (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hold : ∀ u ∈ hs, VecAt d' u 16 ∧ blkR d' u 16 = blkR d u 16)
    (hex : ∀ r ∈ ex, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ live d' r.1 = live d r.1) {v : BitVec 64}
    (hv : VecAt d' v 16) (hf : ∀ i < (blkR d' v 16).2, d.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) = none) :
    Heap K m d' (hs ++ [v]) ex := by
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left fun u hu => (hold u hu).2
  have hnw : NoWrap (blkR d' v 16).1 (blkR d' v 16).2 := by
    by_cases h0 : (blkR d' v 16).2 = 0
    · rw [h0]; unfold NoWrap; have := (blkR d' v 16).1.isLt; omega
    · exact (blk_map hv h0).2.1
  have hb : (blkR d' v 16).2 ≠ 0 → Apart (blkR d' v 16).1 (blkR d' v 16).2 base size := fun h0 =>
    (blk_map hv h0).2.2
  refine ⟨fun u hu => ?_, ?_, fun r hr => ?_, fun r hr h0 => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    · exact (hold u hu).1
    · rw [List.mem_singleton] at hu; subst hu; exact hv
  · have hsep := hH.sep
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, hmap]
    simp only [List.append_assoc] at hsep
    refine sep_insert hsep fun y hy hx0 hy0 => ?_
    have := fresh_heap hpre hH hk (fun r hr h0 => (hex r hr h0).1) hf hnw (hb hx0) y
      (by simpa [fixL, List.append_assoc] using hy) hx0 hy0
    exact this
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, hmap] at hr
    rcases hr with (hr | rfl) | hr
    · exact hH.new r (List.mem_append_left _ hr)
    · exact fresh_new hk hf
    · exact hH.new r (List.mem_append_right _ hr)
  · rw [(hex r hr h0).2]; exact hH.exLive r hr h0

/-- `from_elem`'s writes into the frame at `o`, as numbers. -/
theorem fe_fr2 (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) {o : Nat} (ho : o + 24 ≤ 1000)
    {q : BitVec 64}
    (h : InRange (fa m o) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W d) (stack + 296) q ∨
      d.dmem.get? q = none) :
    ((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) ∨ InRange base size q ∨
      ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) ∨ d.dmem.get? q = none := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (FromElemF128.W d).toNat = (R0 m).toNat - (stack + 296) := by
    unfold FromElemF128.W; rw [hsp, toNat_below (by omega_only [hr0, h1, h2])]
  rcases h with h | h | h | h
  · rw [inRange_iff (by omega_only [f0, hr0, h3, h1, h2, ho]), f0] at h
    exact .inl ⟨by omega_only [h], by omega_only [h]⟩
  · exact .inr (.inl h)
  · rw [inRange_iff (by omega_only [hW, hr0, h1, h2, h3]), hW] at h
    exact .inr (.inr (.inl ⟨by omega_only [h, hw, hw4, hr0, h1, h2], by omega_only [h, hr0, h1, h2]⟩))
  · exact .inr (.inr (.inr h))

/-- **After `from_elem` into the frame at `o`** (from a cut through a walk writing below the saves): the vector of
`n` zeros joins the headers; the other vectors and the frame's bytes above the return slot outside the header kept. -/
theorem fe_gen (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st) {hs : List (BitVec 64)}
    {o : Nat} (ho : o + 24 ≤ 488)
    (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o', v = fa m o' ∧ o' + 24 ≤ 488 ∧ (o' + 24 ≤ o ∨ o + 24 ≤ o'))
    (hH1 : Heap K m st1.data.dmem hs []) {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem X)
    (hX : ∀ q, X q → Lo K m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = fa m o) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : FeLv st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem (hs ++ [fa m o]) [] ∧
      lenAt st2.data.dmem (fa m o) = (reg st1.data .rsi).toNat ∧
      vecV st2.data.dmem (fa m o) = List.replicate (reg st1.data .rsi).toNat 0 ∧
      (∀ v ∈ hs, vecV st2.data.dmem v = vecV st1.data.dmem v) ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
        ¬((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) →
          st2.data.dmem.get? q = st1.data.dmem.get? q) ∧
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = st1.data.df := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  obtain ⟨⟨hlen2, hncap, hcapOk, hown, hz, -, hf2, hsv2⟩, hlv2⟩ := hq
  have hO : FromElemF128.outOf st1.data = fa m o := hdi1
  have hcapE : FromElemF128.capO st1.data st2.data = capAt st2.data.dmem (fa m o) := by
    unfold FromElemF128.capO ExtKit.capW; rw [hO]; rfl
  have hptrE : FromElemF128.ptrO st1.data st2.data = ptrAt st2.data.dmem (fa m o) := by
    unfold FromElemF128.ptrO ExtKit.ptrW; rw [hO]; rfl
  have hN : FromElemF128.nOf st1.data = (reg st1.data .rsi).toNat := rfl
  rw [hO] at hlen2 hf2
  rw [hN, hcapE] at hncap
  rw [hcapE] at hcapOk
  rw [hcapE, hptrE] at hown
  rw [hN, hptrE] at hz hlv2
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hB.ko.trans hk1
  have hwin1 := win_map hpre hko1
  -- What `from_elem` misses.
  have hnY : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) →
      ¬(InRange (fa m o) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W st1.data) (stack + 296) q ∨
        st1.data.dmem.get? q = none) := fun q a b c e h => by
    rcases fe_fr2 hpre hsp1 (by omega) h with h | h | h | h
    · exact c h
    · exact b h
    · exact e h
    · rw [h] at a; exact absurd a (by decide)
  have hwY : ∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) →
      ¬(InRange (fa m o) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W st1.data) (stack + 296) q ∨
        st1.data.dmem.get? q = none) := fun q a b c => by
    obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega_only [a, hw4]) b
    exact hnY q hm1 nb c (by omega_only [a])
  have hYb : ∀ q, (X q ∨ (InRange (fa m o) 24 q ∨ InRange base size q ∨
      InRange (FromElemF128.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h
    · exact .inl (hX q h)
    · rcases fe_fr2 hpre hsp1 (by omega) h with h | h | h | h
      · exact .inl (lo_nat hpre (by omega_only [h]) (by omega_only [h, ho]))
      · exact .inr (.inl h)
      · exact .inl ⟨h.1, by omega_only [h, hs', hr0]⟩
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
  have hlvP : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq1 => by
    refine hlv2 q (fun hn0 he => ?_) hq1
    have hc0 : capAt st2.data.dmem (fa m o) ≠ 0 := by omega_only [hncap, hn0]
    have := (hown hc0).2.1.2.1 0 (by omega_only [hc0])
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq1
    exact absurd hq1 (by decide)
  have hlvB : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlvP q (hk1 q hq)).trans (hlv1 q)
  have hf12 := hf1.trans hf2
  have hB2 : Body K m st2 :=
    body_alloc (pc := st2.pc) hpre hB hf12 hYb (hk1.trans hsv2.2.1) (hsv2.2.2.trans hdf1) hsp2' hlvB
  -- The new vector.
  obtain ⟨f0', f1', f2'⟩ := fa_win hpre (o := o) (n := 24) (by omega)
  have hMo := (win_part hpre hwin1 f1' f2').1
  have hlenA : lenAt st2.data.dmem (fa m o) = (reg st1.data .rsi).toNat := by
    unfold lenAt; rw [hlen2]
  have hvo : VecAt st2.data.dmem (fa m o) 16 := by
    refine ⟨by rw [hlenA]; exact hncap, hcapOk, fun hc0 => ?_⟩
    obtain ⟨hp0, hF, hl⟩ := hown hc0
    exact ⟨hp0, hl, hF.2.2.1, hF.1, hF.2.2.2, apart_fresh hF.2.1 hF.1 hMo (by omega_only [hc0]) (by decide)⟩
  have hfro : ∀ i < (blkR st2.data.dmem (fa m o) 16).2,
      st1.data.dmem.get? ((blkR st2.data.dmem (fa m o) 16).1 + BitVec.ofNat 64 i) = none := fun i hi => by
    have hc0 : capAt st2.data.dmem (fa m o) ≠ 0 := fun e => by
      unfold blkR blkAt at hi; rw [ite_eq_left e] at hi; omega
    unfold blkR blkAt at hi; rw [ite_eq_right hc0] at hi
    exact (hown hc0).2.1.2.1 i hi
  -- The headers.
  have hhd : ∀ v ∈ hs, ∀ i < 24, ¬(InRange (fa m o) 24 (v + BitVec.ofNat 64 i) ∨
      InRange base size (v + BitVec.ofNat 64 i) ∨
      InRange (FromElemF128.W st1.data) (stack + 296) (v + BitVec.ofNat 64 i) ∨
      st1.data.dmem.get? (v + BitVec.ofNat 64 i) = none) := fun v hv i hi h => by
    rcases hhs v hv with rfl | ⟨o', rfl, ho', hoo⟩
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 i) := by rw [inRange_iff hvn, e]; omega
      obtain ⟨hm0, -, hnb⟩ := sums_byte hpre (.inl hin)
      have hsm1 : (st1.data.dmem.get? (sv m + BitVec.ofNat 64 i)).isSome :=
        hk1 _ (fix_map hpre hB.ko (sv m, 24) (by simp [fixL]) (X86.Pilot.ADWt.sv_ne_base hpre) i hi)
      have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aSW
      exact hnY _ hsm1 hnb (by rw [e]; omega) (by rw [e]; omega) h
    · have e := faI_nat hpre (o := o') (i := i) (by omega)
      exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) h
  have hel : ∀ v ∈ hs, ∀ i < 16 * lenAt st1.data.dmem v,
      ¬(InRange (fa m o) 24 (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange base size (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange (FromElemF128.W st1.data) (stack + 296) (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        st1.data.dmem.get? (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) = none) := fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH1 hv hi
    exact hnY _ hm1 nb (by omega) (by omega) h
  have hhw : ∀ v ∈ hs, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st1.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hf2.word fun i hi hx => by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) hx
  have hold : ∀ u ∈ hs, VecAt st2.data.dmem u 16 ∧ blkR st2.data.dmem u 16 = blkR st1.data.dmem u 16 :=
    fun u hu => by
    have hu1 := hH1.vec u hu
    refine vec_keep hu1 (hhw u hu) (fun hc0 => hlvP _ ?_) hsv2.2.1
    have := (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega)
    rwa [BitVec.add_zero] at this
  have hH2 : Heap K m st2.data.dmem (hs ++ [fa m o]) [] :=
    heap_snocX hpre hH1 hko1 hold (fun r hr => by simp at hr) hvo hfro
  refine ⟨hB2, hH2, hlenA, ?_, fun v hv => vecV_keep hf2 (hhd v hv) (hel v hv),
    fun q a b c => hf2 q (hwY q (by omega) b c), hsv2.1, hsv2.2.2⟩
  refine vecV_zero hlenA fun t ht => ?_
  obtain ⟨z0, z1⟩ := hz t ht
  unfold word128
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, z0, z1]
  rfl

end

end

end X86.Pilot.ADRows
