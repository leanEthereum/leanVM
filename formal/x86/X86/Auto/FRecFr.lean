module

public import X86.Auto.FRecInv

/-!
# `fors_recover`: a leaf's frame writes on the views

`viewsFr`: a leaf writing only the frame below the return slot, on the hints' views, the move since the entry and
the kept cells (the loop's steps). `rootsSame`: a leaf whose writes all end below the roots array keeps it.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

theorem frame_wi' (hp : PreV hs m) : Wi (rspOf m - BitVec.ofNat 64 560, 560) (W FRF m, stack + FRF + 8) := by
  have h := frame_wi hp
  exact ⟨h.1, by have := h.2; dsimp only at this ⊢; omega⟩

theorem fw_sub (hp : PreV hs m) : ∀ a, (∃ c ∈ [(rspOf m - BitVec.ofNat 64 560, 560)], In c a) →
    ∃ c ∈ Fw m, In c a := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  intro a ⟨c, hc, h⟩
  rw [List.mem_singleton] at hc
  subst hc
  refine ⟨_, List.mem_cons_self .., in_wi ?_ ?_ h⟩
  · have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
    have e2 : (rspOf m - BitVec.ofNat 64 560).toNat = (rspOf m).toNat - 560 := toNat_below (by omega_only [h'])
    show (W FRF m).toNat ≤ (rspOf m - BitVec.ofNat 64 560).toNat ∧
      (rspOf m - BitVec.ofNat 64 560).toNat + 560 ≤ (W FRF m).toNat + (stack + 1872)
    omega_only [h', e1, e2]
  · unfold NoWrap at hn ⊢
    dsimp only at hn ⊢
    omega_only [hn]

/-- **A leaf writing the frame below the return slot** on the views, the move and the cells it leaves. -/
theorem viewsFr (hp : PreV hs m) {d d' : DataMem} {hsC : List Strm}
    (hV : HintsV d (own m) (ro m) (hF m) hsC) (hM : HintsMov m.dmem d (hF m) hs (base, 0) (Fw m) hsC)
    (hso : SameOutside d d' fun a => ∃ c ∈ [(rspOf m - BitVec.ofNat 64 560, 560)], In c a) (hk : Kept d d') :
    HintsV d' (own m) (ro m) (hF m) hsC ∧ HintsMov m.dmem d' (hF m) hs (base, 0) (Fw m) hsC ∧
      (∀ i c, (own m)[i]? = some c → 1 ≤ i → SameOn d d' c) ∧ ∀ c ∈ ro m, SameOn d d' c := by
  have hFw : All2 (WIn (own m)) [0] [(rspOf m - BitVec.ofNat 64 560, 560)] := .cons ⟨_, rfl, frame_wi' hp⟩ .nil
  obtain ⟨hV', hM', ho, hr,
    -⟩ := PfF.HintsV.leafM hV hM hFw hso hk (iH := 1) rfl (by decide) (fun a h => .inl (fw_sub hp a h))
  exact ⟨hV', hM', fun i c hc hi => ho i c hc fun h => by rw [List.mem_singleton] at h; omega, hr⟩

omit [AllocModel] in
/-- A leaf whose writes lie in region 0 below offset 128 keeps the roots array (frame offsets 128 to 512). -/
theorem rootsSame {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2H k m0 560 O A P g st) (hr0 : A.rs[0]? = some (17, 568))
    (hm : Match (A.envAt k g st.data) S st'.data) (hL : ∀ q ∈ limOf S, q.1 = 0 ∧ q.2.2 ≤ 128) :
    SameOn st.data.dmem st'.data.dmem (g 17 + BitVec.ofNat 64 128, 384) := by
  intro a ha
  have hso := hm.sameOutside_within hA.wf (writesWithin_limOf S)
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, 568) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr0]
    rfl
  have hn := hA.wf.noWrap 0 (g 17) 568 hb
  refine (hso a fun ⟨p, hp, b, sz, hb', h1, h2⟩ => ?_)
  obtain ⟨h0, h128⟩ := hL p hp
  rw [h0, hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  have hin : InRange (g 17 + BitVec.ofNat 64 128) 384 a := ha
  have hn' : (g 17 + BitVec.ofNat 64 128).toNat + 384 ≤ 2 ^ 64 := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [inRange_iff hn', toNat_add_ofNat _ _ (by omega)] at hin
  omega

omit [XHostV] [AllocModel] in
theorem rootA_eq {m0 : MachineData} {g : Nat → BitVec 64} (hb : g 17 + BitVec.ofNat 64 560 = rspOf m0)
    (h : rspOf m0 = rspOf m) : g 17 + BitVec.ofNat 64 128 = rootA m := by
  unfold rootA
  rw [← h, ← hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] [AllocModel] in
/-- The roots array's digests kept through a change that keeps the array. -/
theorem roots_keep {d d' : DataMem} {c : Nat} (hc : c ≤ 24)
    (h : ∀ j < c, dgAt d (rootA m + BitVec.ofNat 64 (16 * j)) = rootF m j)
    (hs : SameOn d d' (rootA m, 384)) (hn : NoWrap (rootA m) 384) :
    ∀ j < c, dgAt d' (rootA m + BitVec.ofNat 64 (16 * j)) = rootF m j := by
  intro j hj
  rw [← h j hj]
  refine dgAt_keep ?_ ?_
  · intro a ha
    exact hs a (in_wi (wi_off hn (by omega) (by omega)) hn ha)
  · exact (nowrap_within (wi_off hn (by omega) (by omega)) hn)

/-- The kept cells through a leaf leaving every owned cell but the stack and the header. -/
theorem Kp.step {d d' : DataMem} (hK : Kp m d) (ho : ∀ i c, (own m)[i]? = some c → 2 ≤ i → SameOn d d' c)
    (hr : ∀ c ∈ ro m, SameOn d d' c) : Kp m d' :=
  ⟨fun i c hc hi => PfF.SameOn.trans' (hK.1 i c hc hi) (ho i c hc hi),
    fun c hc => PfF.SameOn.trans' (hK.2 c hc) (hr c hc)⟩

theorem roots_nw (hp : PreV hs m) : NoWrap (rootA m) 384 := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  unfold NoWrap at hn ⊢
  dsimp only at hn
  have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
  have e2 : (rootA m).toNat = (rspOf m).toNat - 432 := toNat_below (by omega_only [h'])
  omega_only [hn, e1, e2, h']

/-- **A leaf writing only the frame** (not the roots array, not R14) keeps the head's invariant. -/
theorem InvH.step (hp : PreV hs m) {g : Nat → BitVec 64} {d d' : MachineData} (hI : InvH hs m g d)
    (hso : SameOutside d.dmem d'.dmem fun a => ∃ c ∈ [(rspOf m - BitVec.ofNat 64 560, 560)], In c a)
    (hk : Kept d.dmem d'.dmem) (hroots : SameOn d.dmem d'.dmem (rootA m, 384))
    (h14 : d'.regs.get64 .r14 = d.regs.get64 .r14) : InvH hs m g d' := by
  obtain ⟨hz, hV, hM, hr, h14', hK⟩ := hI
  obtain ⟨hV', hM', ho, hro⟩ := viewsFr hp hV hM hso hk
  exact ⟨hz, hV', hM', roots_keep (by omega) hr hroots (roots_nw hp), by rw [h14, h14'],
    Kp.step hK (fun i c hc hi => ho i c hc (by omega)) hro⟩

end

end

end X86.Auto.FRec
