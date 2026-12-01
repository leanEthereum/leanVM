module

public import X86.Pilot.ADLow7
public import X86.Pilot.ADWalks
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: `free` of an extra block (`free_pre`, `free_gen`)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`free` of the head extra block**, called from region 0's base. -/
theorem free_pre (hpre : Pre K Kc m) {d : MachineData} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    {x : BitVec 64 × Nat} (hH : Heap K m d.dmem hs (x :: ex)) (hwin : Mapped d.dmem (W K m) (stack + K + 8))
    (hdf : d.df = false) (hsp : rspOf d = R0 m) (hdi : reg d .rdi = x.1) (hx0 : x.2 ≠ 0) (hxn : NoWrap x.1 x.2)
    (hxm : Mapped d.dmem x.1 x.2) : FreePre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (win d).toNat = (R0 m).toNat - stack := by unfold win; rw [hsp, toNat_below (by omega)]
  have e1 : (W K m).toNat ≤ (win d).toNat := by omega
  have e2 : (win d).toNat + (stack + 8) ≤ (rspOf m).toNat + 8 := by omega
  have g := hpre.stk.wG
  unfold Apart at g
  have aW := ex_fix hH (List.mem_cons_self ..) (r := (W K m, stack + K + 8)) (by simp [fixL]) hx0
    (by show stack + K + 8 ≠ 0; omega)
  have aB : size ≠ 0 → Apart x.1 x.2 base size := fun h0 => ex_fix hH (List.mem_cons_self ..) (r := (base, size))
    (by simp [fixL]) hx0 h0
  dsimp only at aW
  unfold Apart at aW
  refine ⟨⟨by rw [hsp]; omega, (win_part hpre hwin e1 e2).1, (win_part hpre hwin e1 e2).2,
    by unfold Apart; omega_only [g, e1, e2, hw, h1], hdf⟩,
    .inr ⟨x.2, ?_, by rw [hdi]; exact hxm, by rw [hdi]; exact hxn, ?_, ?_⟩⟩
  · rw [hdi]; exact hH.exLive x (List.mem_cons_self ..) hx0
  · rw [hdi]; exact aB (by have := hpre.szPos; omega)
  · rw [hdi]; unfold Apart; omega

/-- **After `free` of the head extra block** (from a cut through a walk writing region 0 below 40): the block leaves
the extra blocks; the vectors, the other extra blocks' bytes and the frame's bytes kept. -/
theorem free_gen (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st) {hs : List (BitVec 64)}
    {ex : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (hH : Heap K m st.data.dmem hs (x :: ex))
    (hsm : SumsAt m st.data.dmem) (hsv : sv m ∈ hs)
    (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000)
    (hexm : ∀ r ∈ ex, r.2 ≠ 0 → NoWrap r.1 r.2) (hx0 : x.2 ≠ 0) (hxn : NoWrap x.1 x.2)
    {lim : List (Nat × Nat × Nat)} (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hl : ∀ q, InLim m lim q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = x.1) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : FreePost st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem hs ex ∧ SumsAt m st2.data.dmem ∧
      (∀ v ∈ hs, vecV st2.data.dmem v = vecV st.data.dmem v) ∧
      (∀ r ∈ ex, ∀ i < r.2,
        st2.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (r.1 + BitVec.ofNat 64 i)) ∧
      (∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → st2.data.dmem.get? q = st1.data.dmem.get? q) ∧
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = st1.data.df := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hW : (win st1.data).toNat = (R0 m).toNat - stack := by unfold win; rw [hsp1, toNat_below (by omega)]
  have hxl : live st.data.dmem x.1 = some x.2 := hH.exLive x (List.mem_cons_self ..) hx0
  -- What `free` does, uniformly in the null case.
  obtain ⟨hfr, hko, hlv2, hsv2, hdf2⟩ : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange x.1 x.2 q ∨
      InRange base size q ∨ InRange (win st1.data) stack q) ∧ KeptOut st1.data.dmem st2.data.dmem (InRange x.1 x.2) ∧
      (∀ q, q ≠ x.1 → live st2.data.dmem q = live st1.data.dmem q) ∧
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = st1.data.df := by
    by_cases hz : reg st1.data .rdi = 0
    · obtain ⟨hS, hA, hSv⟩ := hq.1 hz
      exact ⟨hA.mono fun q h => h.elim (fun h => h.elim) .inr, fun q _ => hSv.2.1 q (fun h => h),
        fun q _ => hS q, hSv.1, hSv.2.2⟩
    · have hl1 : live st1.data.dmem (reg st1.data .rdi) = some x.2 := by
        rw [hdi1, live_eq hf1 (fun i hi hx => win_reg hpre (by have := hl _ hx; omega)
          (by have := hl _ hx; omega) i hi rfl)]
        exact hxl
      obtain ⟨-, -, hlv, hA, hSv⟩ := hq.2 x.2 hl1 hz
      rw [hdi1] at hlv hA hSv
      exact ⟨hA, hSv.2.1, hlv, hSv.1, hSv.2.2⟩
  have hko1 := hB.ko.trans hk1
  have hxe : ∀ i < x.2, m.dmem.get? (x.1 + BitVec.ofNat 64 i) = none := fun i hi =>
    ex_none hpre hH hsv hsm (List.mem_cons_self ..) hxn hi
  have hoff : ∀ q, InRange x.1 x.2 q → q = x.1 + BitVec.ofNat 64 (q - x.1).toNat := fun q _ => by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm x.1, BitVec.sub_add_cancel]
  have hxnone : ∀ q, InRange x.1 x.2 q → m.dmem.get? q = none := fun q h => by rw [hoff q h]; exact hxe _ h
  have hxout : ∀ q, InRange x.1 x.2 q → q.toNat < (W K m).toNat ∨ (rspOf m).toNat + 24 ≤ q.toNat := fun q h => by
    have := (ex_ok hpre hH (List.mem_cons_self ..) hxn h).2
    rwa [← hoff q h] at this
  have hxb : ∀ q, InRange x.1 x.2 q → ¬InRange base size q := fun q h => by
    have := (ex_ok hpre hH (List.mem_cons_self ..) hxn h).1
    rwa [← hoff q h] at this
  have hY : ∀ q, (InLim m lim q ∨ (InRange x.1 x.2 q ∨ InRange base size q ∨ InRange (win st1.data) stack q)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h | h | h
    · have := hl q h; exact .inl (lo_nat hpre (by omega) (by omega))
    · exact .inr (.inr (.inr (hxnone q h)))
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega), hW] at h; exact .inl ⟨by omega, by omega⟩
  -- A byte data memory at the entry and at the cut, neither below the saves nor the registry's, is not written.
  have hnw : ∀ q, (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome → ¬Lo K m q → ¬InRange base size q →
      ¬(InLim m lim q ∨ (InRange x.1 x.2 q ∨ InRange base size q ∨ InRange (win st1.data) stack q)) :=
    fun q a b c e h => by
    rcases hY q h with h | h | h | h
    · exact c h
    · exact e h
    · rw [h] at b; exact absurd b (by decide)
    · rw [h] at a; exact absurd a (by decide)
  -- A byte of the window above region 0's base plus 40 is not written.
  have hfw : ∀ q, (R0 m).toNat + 40 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬(InLim m lim q ∨ (InRange x.1 x.2 q ∨ InRange base size q ∨ InRange (win st1.data) stack q)) :=
    fun q a b h => by
    rcases h with h | h | h | h
    · have := hl q h; omega
    · have := hxout q h; omega
    · exact win_not_base hpre (by omega) b h
    · rw [inRange_iff (by omega), hW] at h; omega
  have hhd : ∀ v ∈ hs, ∀ j < 24, ¬(InLim m lim (v + BitVec.ofNat 64 j) ∨ (InRange x.1 x.2 (v + BitVec.ofNat 64 j) ∨
      InRange base size (v + BitVec.ofNat 64 j) ∨ InRange (win st1.data) stack (v + BitVec.ofNat 64 j))) :=
    fun v hv j hj => by
    rcases hhs v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 j) := by
        rw [inRange_iff hvn, toNat_add_ofNat _ _ (by omega)]; omega
      obtain ⟨hm0, hnl, hnb⟩ := sums_byte hpre (.inl hin)
      exact hnw _ hm0 (by rw [hsm _ (.inl hin)]; exact hm0) hnl hnb
    · exact hfw _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
  have hlim : ∀ q, InLim m lim q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hl q h; omega
  have hH1 : Heap K m st1.data.dmem hs (x :: ex) :=
    heap_lo hpre hH hf1 hlim (fun v hv j hj hx => hhd v hv j hj (.inl hx)) hk1
  have hH2 : Heap K m st2.data.dmem hs ex := heap_free hH1 hx0 hxn (fun v hv o ho => hfr.word fun j hj hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) (.inr hx)) hko hlv2
  have hf12 := hf1.trans hfr
  have hx1 : ∀ q, (m.dmem.get? q).isSome → q ≠ x.1 := fun q hq he => by
    have := hxe 0 (by omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hB2 : Body K m st2 := body_gen (pc := st2.pc) hpre hB hf12 hY (KeptOut.trans' hk1 hko) hxnone
    (hdf2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8]) fun q hq _ => (hlv2 q (hx1 q hq)).trans
      (live_eq hf1 (fun i hi hx => win_reg hpre (hlim _ hx).1 (hlim _ hx).2 i hi rfl) q)
  -- The vectors' elements and the other extra blocks' bytes.
  have hsepx : ∀ r ∈ ex, x.2 ≠ 0 → r.2 ≠ 0 → Apart x.1 x.2 r.1 r.2 := fun r hr =>
    (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp hH.sep).1).2.1).1 r hr
  have hvk : ∀ v ∈ hs, vecV st2.data.dmem v = vecV st.data.dmem v := fun v hv => by
    refine vecV_keep hf12 (hhd v hv) fun i hi h => ?_
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH hv hi
    have hV := hH.vec v hv
    have hle := hV.le
    have hc : capAt st.data.dmem v ≠ 0 := by omega
    obtain ⟨-, -, -, hN, -, -⟩ := hV.own hc
    have eb : blkR st.data.dmem v 16 = (ptrAt st.data.dmem v, capAt st.data.dmem v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right hc]
    have ha := hs_ex hH hv (List.mem_cons_self ..)
    rw [eb] at ha
    have ha' := ha (by dsimp only; omega) hx0
    dsimp only at ha'
    unfold Apart at ha'
    unfold NoWrap at hN
    have e : (ptrAt st.data.dmem v + BitVec.ofNat 64 i).toNat = (ptrAt st.data.dmem v).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h | h
    · have := hl _ h; omega
    · unfold NoWrap at hxn; rw [inRange_iff hxn, e] at h; omega
    · exact nb h
    · rw [inRange_iff (by omega), hW] at h; omega
  refine ⟨hB2, hH2, sums_alloc hpre hsm hf12 hY, hvk, fun r hr i hi => hf12 _ fun h => ?_,
    fun q a b => hfr q fun h => ?_, hsv2, hdf2⟩
  · obtain ⟨nb, hout⟩ := ex_ok hpre hH (List.mem_cons_of_mem _ hr) (hexm r hr (by omega)) hi
    have hrn := hexm r hr (by omega)
    unfold NoWrap at hrn
    have e : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    have ha := hsepx r hr hx0 (by omega)
    unfold Apart at ha
    rcases h with h | h | h | h
    · have := hl _ h; omega
    · unfold NoWrap at hxn; rw [inRange_iff hxn, e] at h; omega
    · exact nb h
    · rw [inRange_iff (by omega), hW] at h; omega
  · rcases h with h | h | h
    · have := hxout q h; omega
    · exact win_not_base hpre (by omega) b h
    · rw [inRange_iff (by omega), hW] at h; omega

end

end

end X86.Pilot.ADLow
