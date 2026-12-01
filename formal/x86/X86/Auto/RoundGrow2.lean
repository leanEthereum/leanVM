module

public import X86.Auto.RoundGrow1
public meta import X86.Auto.RoundCuts
public meta import X86.Sym

/-!
# `Sumcheck::round`: the call to `grow_one` by `At2H.callG` (the two-group case)

`grow_one` moves `point`'s block (`Grown.mov`); the stream's block, `ps` and the frame are owned cells it misses
(`Sep.mov` over the point-only move gives them unchanged); the function's move since the entry, over both blocks, is
`Mov.trans` of the stream's (`VecMov.mov`, framed by `point`'s) and the callee's (framed by the stream's).
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- After `grow_one` (cut 8): the challenge, `len` (ghost 34), `point`'s new capacity and pointer words, `Fin`. -/
def I8 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ g 24 = ch0 m ∧ g 25 = ch1 m ∧ g 34 = word m.dmem
      (selfOf m + BitVec.ofNat 64 16) ∧
    g 41 = word d.dmem (selfOf m) ∧ g 42 = word d.dmem (selfOf m + BitVec.ofNat 64 8) ∧ Fin m d.dmem

def AtC8 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c8 (I8 m) g st

/-- **`grow_one`'s precondition at the call**: `point` full, its header and block apart from the stack range. -/
theorem growSite (hv : PreV m) {d : MachineData} (hPs : Ps m (t2 m) (sent m) d.dmem)
    (hs24 : SameOn m.dmem d.dmem (selfOf m, 24)) (hfull : lenAt m.dmem (selfOf m) = capAt m.dmem (selfOf m))
    (hdi : reg d .rdi = selfOf m) (hr : rspOf d = rspOf m - BitVec.ofNat 64 112) (hdf : d.df = false) :
    RustStd.GrowSite 8 16 (selfOf m) (W 760 m) (stack + 656) d := by
  have g := geo hv
  have h0 := g.h0
  have hW := g.hW
  have hS := sepR hPs hs24
  have hpt := ptV hv hPs hs24
  have hm : ∀ c ∈ ownR m, Mapped d.dmem c.1 c.2 ∧ NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := fun c hc =>
    ⟨hS.map c (by simp [hc]), hS.nw c (by simp [hc]), hS.reg c (by simp [hc])⟩
  have hW0 := hm _ (List.mem_cons_self ..)
  have hQ := hm (selfOf m, 40) (by simp [ownR])
  have wq : Wi (selfOf m, 24) (selfOf m, 40) := ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
  have hpw := hS.pw
  rw [List.append_assoc] at hpw
  have er : (rspOf d).toNat = (rspOf m).toNat - 112 := by rw [hr]; exact toNat_below (by omega_only [h0])
  have hap : Ap (selfOf m, 40) (W 760 m, stack + 656) :=
    hS.ap_own (i := 3) (j := 0) (by simp [ownR]) (by simp [ownR]) (by decide)
  refine ⟨hdi, hpt.1, by rw [hpt.2.2.2.1, hpt.2.1]; exact hfull, by rw [hpt.2.1]; exact hv.fitP hfull,
    ⟨hW0.1, hW0.2.1, hW0.2.2⟩, by omega_only [er, hW, h0], by omega_only [er, hW, h0],
    by have := hv.al; omega_only [er, this, h0], mapped_sub hQ.1 hQ.2.1 wq.1 wq.2, nowrap_within wq hQ.2.1,
    apart_wi wq hQ.2.2, apart_wi wq (hap.apart (by show 0 < 40; omega_only [])
      (by show 0 < stack + 656; omega_only [])), fun h0' => ?_, hdf⟩
  have hb : (ptrAt d.dmem (selfOf m), capAt d.dmem (selfOf m) * 16) ∈ blk2 m d.dmem := by
    unfold blk2 blkCells
    simp [h0']
  have h' := (List.pairwise_append.mp hpw).2.2 _ (List.mem_cons_self ..) _ (List.mem_append_right _ hb)
  exact (ap_symm h').apart (by omega_only [h0']) (by omega_only [])

/-- **Across `grow_one`**: its move of the two blocks (`point`'s moved, the stream's kept), and `Fin` at its return. -/
theorem growPost (hv : PreV m) {d d' : MachineData} (hPs : Ps m (t2 m) (sent m) d.dmem)
    (hs24 : SameOn m.dmem d.dmem (selfOf m, 24)) (hfull : lenAt m.dmem (selfOf m) = capAt m.dmem (selfOf m))
    (hv24 : word d.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64)
    (hv32 : word d.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64)
    (hr : rspOf d = rspOf m - BitVec.ofNat 64 112) (hq : RustStd.Grown 8 16 2 (selfOf m) d d') :
    Mov d.dmem d'.dmem (blk2 m d.dmem) (blk2 m d'.dmem) [(selfOf m, 16), (GrowOne.W d, stack + 216)] ∧
      Fin m d'.dmem := by
  have g := geo hv
  have h0' := g.h0
  have hW := g.hW
  have hw0 := g.w0
  have hpt := ptV hv hPs hs24
  have hS := sepR hPs hs24
  unfold blk2 at hS
  rw [← List.append_assoc] at hS
  have hMp := Grown.mov hq (by decide)
  have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
  have hnW : NoWrap (W 760 m) (stack + 656) := by unfold NoWrap; omega_only [hW, h0', hw0]
  have er : (rspOf d).toNat = (rspOf m).toNat - 112 := by rw [hr]; exact toNat_below (by omega_only [h0'])
  have eG : (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 328) := by
    unfold GrowOne.W
    rw [toNat_below (by omega_only [er, h0'])]
    omega_only [er]
  have hwG : Wi (GrowOne.W d, stack + 216) (W 760 m, stack + 656) := by
    show Within _ _ _ _
    unfold Within
    omega_only [eG, hW, h0']
  have hFI : All2 (WIn (ownR m ++ [(psOf m, 256)] ++ blkCells d.dmem (vS (psOf m)) 16)) [3, 0]
      [(selfOf m, 16), (GrowOne.W d, stack + 216)] :=
    .cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega_only []⟩⟩ (.cons ⟨_, rfl, hwG⟩ .nil)
  -- `point`'s new block, well formed
  have hcap : capAt d'.dmem (selfOf m) ≠ 0 := by
    rw [hq.2.1]
    unfold ncap
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _)))
  obtain ⟨-, -, n3, n4, n5, -⟩ := hq.1.own hcap
  have hC : CellsOk d'.dmem (blkCells d'.dmem (selfOf m) 16) := by
    unfold blkCells
    split
    · exact absurd ‹_› hcap
    exact ⟨fun c hc => by rw [List.mem_singleton.mp hc]; exact n3,
        fun c hc => by rw [List.mem_singleton.mp hc]; exact n4,
      fun c hc => by rw [List.mem_singleton.mp hc]; exact n5, List.pairwise_singleton _ _⟩
  obtain ⟨hS2, hown, hro⟩ := hS.mov hMp hC hFI
  -- the stream and `ps` unchanged
  have hps : SameOn d.dmem d'.dmem (psOf m, 256) := hown 4 _ rfl (by decide)
  have hsb : ∀ c ∈ blkCells d.dmem (vS (psOf m)) 16, SameOn d.dmem d'.dmem c := fun c hc => by
    have h5 : (ownR m ++ [(psOf m, 256)] ++ blkCells d.dmem (vS (psOf m)) 16)[5]? = some c := by
      unfold blkCells at hc ⊢
      split at hc
      · cases hc
      · rename_i h0
        simp only [h0, ↓reduceIte]
        rw [List.mem_singleton.mp hc]
        rfl
    exact hown 5 c h5 (by decide)
  have hnP : NoWrap (psOf m) 256 := hv.toClassic.pN
  have hvS : SameOn d.dmem d'.dmem (vS (psOf m), 24) :=
    fun a ha => hps a (in_wi (wi_off hnP (by decide) (by decide)) hnP ha)
  have hbS : blkCells d'.dmem (vS (psOf m)) 16 = blkCells d.dmem (vS (psOf m)) 16 := blkCells_same hvS
  -- `value` unchanged
  have hval : SameOn d.dmem d'.dmem (selfOf m + BitVec.ofNat 64 24, 16) := by
    have wv : Wi (selfOf m + BitVec.ofNat 64 24, 16) (selfOf m, 40) := wi_off hnwQ (by decide) (by decide)
    have hQ : (selfOf m, 40) ∈ ownR m ++ [(psOf m, 256)] ++ blkCells d.dmem (vS (psOf m)) 16 := by simp [ownR]
    refine hMp.keepOn (mapped_sub (hS.map _ (List.mem_append_left _ (List.mem_append_left _ hQ))) hnwQ wv.1 wv.2)
        (nowrap_within wv hnwQ) (apart_wi wv (hS.reg _ (List.mem_append_left _ (List.mem_append_left _ hQ))))
            (fun a ha =>
        hS.notC (List.mem_append_left _ hQ) (in_wi wv hnwQ ha)) fun a ha ⟨c, hc, h⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hq0 := g.q0
    rcases hc with rfl | rfl
    · simp only [In] at h ha
      rw [inRange_iff (by omega_only [hq0])] at h
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hq0])]; omega_only [hq0]),
        toNat_add_ofNat _ _ (by omega_only [hq0])] at ha
      omega_only [h, ha]
    · have hap : Ap (selfOf m, 40) (W 760 m, stack + 656) :=
        hS.ap_own (i := 3) (j := 0) (by simp [ownR]) (by simp [ownR]) (by decide)
      exact not_in_ap hap hnwQ hnW (in_wi wv hnwQ ha) (in_wi hwG hnW h)
  have hnv : NoWrap (selfOf m + BitVec.ofNat 64 24) 16 := nowrap_within (wi_off hnwQ (by decide) (by decide)) hnwQ
  have w24 : word d'.dmem (selfOf m + BitVec.ofNat 64 24) = word d.dmem (selfOf m + BitVec.ofNat 64 24) := by
    have := hval.word hnv (o := 0) (by show 0 + 8 ≤ 16; omega_only [])
    dsimp only at this
    rwa [BitVec.add_zero] at this
  have w32 : word d'.dmem (selfOf m + BitVec.ofNat 64 32) = word d.dmem (selfOf m + BitVec.ofNat 64 32) := by
    have := hval.word hnv (o := 8) (by show 8 + 8 ≤ 16; omega_only [])
    dsimp only at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact this
  -- the two blocks' move
  have hM : Mov d.dmem d'.dmem (blk2 m d.dmem) (blk2 m d'.dmem) [(selfOf m, 16), (GrowOne.W d, stack + 216)] := by
    unfold blk2
    rw [hbS]
    exact (hMp.frame (blkCells d.dmem (vS (psOf m)) 16)).weaken
        (fun a h => by rcases inC_append.mp h with h | h <;> simp [inC_append, h])
      fun a h => by rcases inC_append.mp h with h | h <;> simp [inC_append, h]
  -- `Fin` at the return
  have hlen : lenAt d'.dmem (selfOf m) = lenAt m.dmem (selfOf m) := hq.2.2.1.trans hpt.2.2.2.1
  refine ⟨hM, hq.1, hlen, ?_, ?_, ⟨Sep.perm (permR m _ _).symm (by rw [← hbS] at hS2; simpa only [List.append_assoc]
    using hS2), PSAt.keepAt hPs.1.ps hps hsb fun hc0 => hMp.live _ ?_ ?_⟩, ?_, by rw [w24]; exact hv24,
    by rw [w32]; exact hv32⟩
  · rw [hlen, hq.2.1, hpt.2.1, ← hfull]
    unfold ncap
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  · unfold RustStd.items
    rw [RustStd.itemsAt_words, hq.2.2.1, hq.2.2.2.1, ← RustStd.itemsAt_words]
    exact hpt.2.2.2.2
  · have := (hPs.1.ps.vec.own hc0).2.2.1 0 (by omega_only [hc0])
    rwa [BitVec.add_zero] at this
  · have hb : (ptrAt d.dmem (vS (psOf m)), capAt d.dmem (vS (psOf m)) * 16) ∈
        ownR m ++ [(psOf m, 256)] ++ blkCells d.dmem (vS (psOf m)) 16 := by
      unfold blkCells
      simp [hc0]
    have := in_off (ptrAt d.dmem (vS (psOf m))) (n := capAt d.dmem (vS (psOf m)) * 16) (j := 0) (by omega_only [hc0])
    rw [BitVec.add_zero] at this
    exact hS.notC (List.mem_append_left _ hb) this
  · have hE : Mov m.dmem d.dmem (blk2 m m.dmem) (blk2 m d.dmem) (FS0 m) := by
      unfold blk2
      rw [← blkCells_same (e := 16) hs24]
      exact (VecMov.mov hPs.2).frame _
    refine (hE.trans hM).mono fun a h => ?_
    rcases inC_append.mp h with h | ⟨c, hc, h⟩
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      have hnF : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hW, h0', hw0]
      rcases hc with rfl | rfl
      · exact ⟨(selfOf m, 40), by simp [FS0], in_wi (c' := (selfOf m, 16)) (c := (selfOf m, 40))
          ⟨Nat.le_refl _, by dsimp only; omega_only []⟩ hnwQ h⟩
      · have hw : Wi (GrowOne.W d, stack + 216) (W 760 m, stack + 760) := by
          show Within _ _ _ _
          unfold Within
          omega_only [eG, hW, h0']
        exact ⟨(W 760 m, stack + 760), by simp [FS0], in_wi hw hnF h⟩

/-- **The call to `grow_one`** by `At2H.callG`: back at cut 8 with `Fin`. -/
theorem stepGrow (hv : PreV m)
    (hgrow : Spec (Labels.label X86.Code.F.Grow_one_24935e26.sym)
      (RustStd.GrowSite 8 16 (selfOf m) (W 760 m) (stack + 656)) (RustStd.Grown 8 16 2 (selfOf m)))
    {st1 : MachineState} (h : GrowAt k m st1) : Eventually stepX (AtC8 k m) st1 := by
  obtain ⟨J, hJ, g, st, hA, hl⟩ := h
  have hfull := growFull hv hA hl.2.1
  have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
  have hr1 : c6.rs[1]? = some (5, 40) := by decide
  have hb1 : (c6.envAt k g st.data).regions[1]? = some (g 5, 40) := by
    show (c6.regions g)[1]? = _
    rw [Cut.regions_get, hr1]
    rfl
  obtain ⟨h18, h24, h25, -, -, hps, hself⟩ := hA.p
  have l16 : Sym.eval (c6.envAt k g st.data) (.load 1 16 8) = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    have hmS : Mapped st.data.dmem (selfOf m) 40 := hps.1.sepO.map (selfOf m, 40) (by simp [ownI])
    have hr1' : (c6.regions g)[1]? = some (g 5, 40) := by
      rw [Cut.regions_get, hr1]
      rfl
    have l := ev_load (k := k) (c := c6.toCut) (g := g) (d := st.data) (o := 16) hr1' (by rw [e5]; exact hmS)
      (by decide)
    rw [e5] at l
    exact l.trans (hself.word hv.toClassic.qN (o := 16) (by show 16 + 8 ≤ 40; omega))
  refine (At2H.callG hA e0R hJ (allocWin hv) hgrow (σ0 := [(34, .load 1 16 8)]) (res := [])
    (resM := [(1, 0, 41), (1, 8, 42)]) (clim := [(0, 0, 8), (1, 0, 24)]) (K := stack + 216) ok68 rfl
    (by omega) (footR hv hA) (ro := ro m) (Cf := blk2 m) (fun st1' hm => ?_)
    (fun st1' hm _ _ hdf hr _ _ _ _ => ?_) (fun st1' st2 hm hq => ?_) st1 hl).mono
    fun st2 ⟨J', hJ', h'⟩ => ⟨J', hJ', _, h'⟩
  · obtain ⟨hPs, hs24, -, -⟩ := growLeafV hv hA hm
    refine ⟨sepR hPs hs24, fun a ha => ?_⟩
    unfold blk2 at ha ⊢
    rw [blkCells_same (e := 16) hs24] at ha
    rcases inC_append.mp ha with h | h
    · exact (hPs.2.new a h).imp_left fun h => inC_append.mpr (.inl h)
    · exact .inl (inC_append.mpr (.inr h))
  · obtain ⟨hPs, hs24, -, -⟩ := growLeafV hv hA hm
    have hd := At2H.argP hm (r := 1) (j := 5) (sz := 40) rfl .rdi 0 (by decide +kernel)
    rw [BitVec.add_zero, e5] at hd
    exact growSite hv hPs hs24 hfull hd hr (hdf.trans hv.df)
  · obtain ⟨hPs, hs24, hv24, hv32⟩ := growLeafV hv hA hm
    have hr0 := At2H.rsp_call hA hm (by decide +kernel : frameCall c6.toCut w6.S1 112 = true)
    have hr : rspOf st1'.data = rspOf m - BitVec.ofNat 64 112 := hr0
    obtain ⟨hM, hfin⟩ := growPost hv hPs hs24 hfull hv24 hv32 hr hq
    refine ⟨_, _, hM, fun a ⟨c, hc, h⟩ => ?_, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have hq0 := (geo hv).q0
        have hnw : NoWrap (selfOf m) 16 := by unfold NoWrap; omega_only [hq0]
        have h' : InRange (selfOf m) 16 a := h
        rw [inRange_iff hnw] at h'
        exact .inl ⟨(1, 0, 24), by simp, g 5, 40, hb1, by rw [e5]; omega_only [h'], by rw [e5]; omega_only [h']⟩
      · exact .inr (.inl h)
    · refine ⟨by auto_ghosts; exact h18, by auto_ghosts; exact h24, by auto_ghosts; exact h25,
        by auto_ghosts; exact l16,
        ?_, ?_, hfin⟩
      · show word st2.data.dmem ((c6.envAt k g st.data).base 1 + BitVec.ofNat 64 0) = _
        rw [Env.base_eq hb1, BitVec.add_zero, e5]
      · show word st2.data.dmem ((c6.envAt k g st.data).base 1 + BitVec.ofNat 64 8) = _
        rw [Env.base_eq hb1, e5]

end

end

end X86.Auto.Rnd
