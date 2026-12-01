module

public import X86.Auto.RoundEnd
public import X86.Auto.StdPush

/-!
# `Sumcheck::round`: the final stores' effect on the views
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- **The final stores** (the frame, the length word, the slot of `point`'s block): the state, the move of the two
vectors, `point`'s header words and `value` unchanged. -/
theorem finStore (hv : PreV m) {d d' : DataMem} (hfin : Fin m d)
    (hs3 : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 112), (selfOf m + BitVec.ofNat 64 16, 8),
      (ptrAt d (selfOf m) + BitVec.ofNat 64 (16 * lenAt d (selfOf m)), 16)], In c a) (hk : Kept d d') :
    PSAt d' (psOf m) (t2 m) (ys0 m ++ sent m) ∧ Mov m.dmem d' (blk2 m m.dmem) (blk2 m d') (FS0 m) ∧
      SameOn d d' (selfOf m, 16) ∧ SameOn d d' (selfOf m + BitVec.ofNat 64 24, 16) := by
  obtain ⟨hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩ := hfin
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have hcap0 : capAt d (selfOf m) ≠ 0 := by omega_only [hlt]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvec.own hcap0
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
  have hnwW : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hw0, hW, h0]
  have hsl : (ptrAt d (selfOf m) + BitVec.ofNat 64 (16 * lenAt d (selfOf m))).toNat =
      (ptrAt d (selfOf m)).toNat + 16 * lenAt d (selfOf m) := by
    have := o4
    unfold NoWrap at this
    exact toNat_add_ofNat _ _ (by omega_only [this, hlt])
  have wq : Wi (selfOf m + BitVec.ofNat 64 16, 8) (selfOf m, 40) := wi_off hnwQ (by decide) (by decide)
  have wslot : Wi (ptrAt d (selfOf m) + BitVec.ofNat 64 (16 * lenAt d (selfOf m)), 16)
      (ptrAt d (selfOf m), capAt d (selfOf m) * 16) := by
    show Within _ _ _ _
    unfold Within
    have := o4
    unfold NoWrap at this
    omega_only [hsl, this, hlt]
  have ⟨w1, w2⟩ := fWi hv
  have w1' : Wi (R 112 m, 112) (W 760 m, stack + 760) := by
    show Within _ _ _ _
    unfold Within
    omega_only [e1, hW, h0]
  have hs4 : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 8), (R 104 m, 104), (selfOf m + BitVec.ofNat 64 16, 8),
      (ptrAt d (selfOf m) + BitVec.ofNat 64 (16 * lenAt d (selfOf m)), 16)], In c a := by
    refine hs3.mono fun a ⟨c, hc, h'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · have n1 : (R 112 m).toNat + 112 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
      have n2 : (R 112 m).toNat + 8 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
      have n3 : (R 104 m).toNat + 104 ≤ 2 ^ 64 := by omega_only [e2, hw0, h0]
      simp only [In] at h'
      rw [inRange_iff n1] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, In]
      rw [inRange_iff n2, inRange_iff n3]
      omega_only [h', e1, e2, h0]
    · exact ⟨_, by simp, h'⟩
    · exact ⟨_, by simp, h'⟩
  have hF : All2 (WIn (ownF m d)) [0, 1, 4, 5] [(R 112 m, 8), (R 104 m, 104), (selfOf m + BitVec.ofNat 64 16, 8),
      (ptrAt d (selfOf m) + BitVec.ofNat 64 (16 * lenAt d (selfOf m)), 16)] :=
    .cons ⟨_, rfl, by
      show Within _ _ _ _
      unfold Within
      omega_only [e1, hW, h0]⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wq⟩ (.cons
        ⟨_, by unfold ownF blkCells; simp [hcap0], wslot⟩ .nil)))
  obtain ⟨hV', hm', hown, hro⟩ := hps.leaf hs4 hk hF (iS := 3) rfl (by decide)
  have hS := hps.sep
  have pre : ∀ j y, (ownF m d)[j]? = some y → (ownF m d ++ blkCells d (vS (psOf m)) 16)[j]? = some y := fun j y hj => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  have selfSame : ∀ c0 : Rng, Wi c0 (selfOf m, 40) → (∀ a, In c0 a → ¬In (selfOf m + BitVec.ofNat 64 16, 8) a) →
      SameOn d d' c0 := by
    intro c0 hc0 hdis a ha
    refine hs4 a fun ⟨c, hc, h'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have haq := in_wi hc0 hnwQ ha
    rcases hc with rfl | rfl | rfl | rfl
    · have wA : Wi (R 112 m, 8) (W 760 m, stack + 656) := by
        show Within _ _ _ _
        unfold Within
        omega_only [e1, hW, h0]
      have hnwA : NoWrap (W 760 m) (stack + 656) := hnwW.mono (by omega_only [])
      exact not_in_ap (hS.ap_own (i := 0) (j := 4) (pre 0 _ rfl) (pre 4 _ rfl) (by decide)) hnwA hnwQ
        (in_wi wA hnwA h') haq
    · have hnwB : NoWrap (R 104 m) 104 := by unfold NoWrap; omega_only [e2, hw0, h0]
      exact not_in_ap (hS.ap_own (i := 1) (j := 4) (pre 1 _ rfl) (pre 4 _ rfl) (by decide)) hnwB hnwQ h' haq
    · exact hdis a ha h'
    · have hblk : (ownF m d ++ blkCells d (vS (psOf m)) 16)[5]? =
          some (ptrAt d (selfOf m), capAt d (selfOf m) * 16) := by
        rw [List.getElem?_append_left (by unfold ownF blkCells; simp [hcap0])]
        unfold ownF blkCells
        simp [hcap0]
      exact not_in_ap (hS.ap_own (i := 5) (j := 4) hblk (pre 4 _ rfl) (by decide)) o4 hnwQ (in_wi wslot o4 h') haq
  have hq0 := g.q0
  have dis : ∀ (o : Nat), o + 16 ≤ 40 → 16 + 8 ≤ o ∨ o + 16 ≤ 16 → ∀ a, In (selfOf m + BitVec.ofNat 64 o, 16) a →
      ¬In (selfOf m + BitVec.ofNat 64 16, 8) a := fun o ho hd a ha h => by
    simp only [In] at ha h
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hq0, ho])]; omega_only [hq0, ho])] at ha
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hq0])]; omega_only [hq0])] at h
    rw [toNat_add_ofNat _ _ (by omega_only [hq0, ho])] at ha
    rw [toNat_add_ofNat _ _ (by omega_only [hq0])] at h
    omega_only [ha, h, hd]
  have s16 : SameOn d d' (selfOf m, 16) := by
    intro a ha
    refine selfSame (selfOf m + BitVec.ofNat 64 0, 16) ?_ (dis 0 (by omega_only []) (by omega_only [])) a ?_
    · rw [BitVec.add_zero]
      exact ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
    · rw [BitVec.add_zero]
      exact ha
  have s24 : SameOn d d' (selfOf m + BitVec.ofNat 64 24, 16) :=
    selfSame _ (wi_off hnwQ (by decide) (by decide)) (dis 24 (by omega_only []) (by omega_only []))
  have hnwP : NoWrap (psOf m) 256 := hv.toClassic.pN
  have sps : SameOn d d' (psOf m, 256) := hown 3 _ rfl (by decide)
  have hbv : blkCells d' (vS (psOf m)) 16 = blkCells d (vS (psOf m)) 16 :=
    blkCells_same (fun a ha => sps a (in_wi (wi_off hnwP (by decide) (by decide)) hnwP ha))
  have hbw : blkCells d' (selfOf m) 16 = blkCells d (selfOf m) 16 := by
    have c0 := s16.word (by exact hnwQ.mono (by omega_only [])) (o := 0) (by show 0 + 8 ≤ 16; omega)
    have p0 := s16.word (by exact hnwQ.mono (by omega_only [])) (o := 8) (by show 8 + 8 ≤ 16; omega)
    rw [BitVec.add_zero] at c0
    unfold blkCells capAt ptrAt
    rw [c0, p0]
  have hfoot := hps.sep.foot (All2.wInApp hF)
  have hl := MallocKit.live_eq hs4 fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  refine ⟨hV'.ps, (hmov.store (C'' := blk2 m d') ?_ (fun a h => by unfold blk2 at h ⊢; rwa [hbv, hbw] at h)
    (fun a ha => hk a ha) hl).mono fun a h => (inC_append.mp h).elim id id, s16, s24⟩
  refine hs3.mono fun a ⟨c, hc, h'⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact .inr ⟨(W 760 m, stack + 760), by simp [FS0], in_wi w1' hnwW h'⟩
  · exact .inr ⟨(selfOf m, 40), by simp [FS0], in_wi wq hnwQ h'⟩
  · exact .inl (inC_append.mpr (.inr ⟨(ptrAt d (selfOf m), capAt d (selfOf m) * 16), by unfold blkCells; simp [hcap0],
      in_wi wslot o4 h'⟩))

/-- The return address survives the erasure. -/
theorem retE0 (hv : PreV m) : X86.retOf (E0 m) = X86.retOf m := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  unfold X86.retOf
  congr 1
  refine word_congr fun i hi => ?_
  have e0 : rspOf (E0 m) = rspOf m := rfl
  rw [e0]
  refine eraseM_out ?_
  refine xbOut hv (.inl ⟨0, rfl, by decide, by decide⟩) (c := (W 760 m, stack + 792)) ?_
  show InRange _ _ _
  rw [inRange_iff (by omega_only [hw0, hW, h0]), toNat_add_ofNat _ _ (by omega_only [hw0, hi])]
  omega_only [hW, h0, hi]

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- **The store and the return**: `PostV` from the final state's views. -/
theorem step10 (hp : Placed code k) (hv : PreV m) {st : MachineState} (hA : AtC11 k m st) :
    Eventually stepX (fun st' => Ret m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨⟨h18, h24, h25, h33, h36, h37, hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩, h38⟩ := hA.p
  have hfin : Fin m st.data.dmem := ⟨hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩
  refine hA.walk hp w11 (by walk_ret) ?_
  auto_leaves
    ret (
      auto_retW hA [1]
      have hfr := At2H.leafCells hA rfl hm (R := [(1, 16, 24), (4, 0, 16)]) (by decide +kernel)
      have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
      have hr1 : c11.rs[1]? = some (5, 40) := by decide
      have hr4 : c11.rs[4]? = some (38, 16) := by decide
      have wl := At2H.leafWord hA hm (r := 1) hr1 (o := 16) (by decide) (t := .bin .add .W64 (.var 33) (.lit 1))
        (by decide +kernel)
      have wa := At2H.leafWord hA hm (r := 4) hr4 (o := 0) (by decide) (t := .var 24) (by decide +kernel)
      have wb := At2H.leafWord hA hm (r := 4) hr4 (o := 8) (by decide) (t := .var 25) (by decide +kernel)
      reg_of hm .rax as hrax
      reg_of hm .rdx as hrdx
      have hs3 : SameOutside st.data.dmem st'.data.dmem fun a => ∃ c ∈ [(R 112 m, 112),
          (selfOf m + BitVec.ofNat 64 16, 8), (ptrAt st.data.dmem (selfOf m) +
          BitVec.ofNat 64 (16 * lenAt st.data.dmem (selfOf m)), 16)], In c a := by
        refine hfr.mono fun a ⟨c, hc', h'⟩ => ?_
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨(R 112 m, 112), by simp, h'⟩
        · have hc2 : c = (g 5 + BitVec.ofNat 64 16, 8) ∨ c = (g 38 + BitVec.ofNat 64 0, 16) := by
            simpa [cellsOf, hr1, hr4] using hc'
          rcases hc2 with rfl | rfl
          · rw [e5] at h'
            exact ⟨(selfOf m + BitVec.ofNat 64 16, 8), by simp, h'⟩
          · rw [h38, BitVec.add_zero] at h'
            exact ⟨(ptrAt st.data.dmem (selfOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (selfOf m)), 16),
              by simp, h'⟩
      obtain ⟨hpsat, hmov', s16, s24⟩ := finStore hv hfin hs3 (hm.kept hA.wf)
      have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
      have hr1' : (c11.envAt k g st.data).regions[1]? = some (selfOf m, 40) := by
        show (c11.regions g)[1]? = _
        rw [Cut.regions_get, hr1]
        simp only [Option.map_some, e5]
      have hr4' : (c11.envAt k g st.data).regions[4]? =
          some (ptrAt st.data.dmem (selfOf m) + BitVec.ofNat 64 ((RustStd.Dec.words 2).e * lenAt st.data.dmem
              (selfOf m)),
            16) := by
        show (c11.regions g)[4]? = _
        rw [Cut.regions_get, hr4]
        simp only [Option.map_some, h38]
        rfl
      have hlen' : lenAt st'.data.dmem (selfOf m) = lenAt st.data.dmem (selfOf m) + 1 := by
        have wl' := wl
        simp only [Sym.eval, vars_envAt, BinOp.apply, low_W64, ext_W64] at wl'
        rw [e5, h33] at wl'
        have hcapOk := hvec.capOk
        have hlt' := hlt
        have hlm : lenAt m.dmem (selfOf m) < 2 ^ 62 := by omega_only [hlen, hlt', hcapOk]
        unfold lenAt at hlen hlm ⊢
        rw [wl', BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [← hlen]
        omega_only [hlm, hlen]
      obtain ⟨hvec', -, -, -, hit'⟩ := X86.Auto.At2H.pushVec (D := RustStd.Dec.words 2) hA hm (re := 4) (rv := 1)
        (by decide +kernel) hr4' hr1' (by decide) (by show 24 ≤ 40; omega) hvec (by decide) hlt
        (hv.toClassic.qG.mono (by decide) (Nat.le_refl _)) hlen'
      refine ⟨h1.trans (retE0 hv), h2, ?_⟩
      have hn24 : NoWrap (selfOf m + BitVec.ofNat 64 24) 16 := nowrap_within (wi_off hnwQ (by decide) (by decide)) hnwQ
      refine ⟨?_, ?_, hpsat, ?_, ?_, hvec', ?_, hmov', fun r hr => h3.1 r hr, h3.2.2⟩
      · show st'.data.regs.get64 .rax = _
        rw [hrax]
        exact h24
      · show st'.data.regs.get64 .rdx = _
        rw [hrdx]
        exact h25
      · have := s24.word hn24 (o := 0) (by show 0 + 8 ≤ 16; omega)
        rw [BitVec.add_zero] at this
        rw [this]
        exact hv24
      · have := s24.word hn24 (o := 8) (by show 8 + 8 ≤ 16; omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl] at this
        rw [this]
        exact hv32
      · rw [hit', hitems]
        have wa' := wa
        have wb' := wb
        simp only [Sym.eval, vars_envAt] at wa' wb'
        rw [h38, BitVec.add_zero, h24] at wa'
        rw [h38, h25] at wb'
        have hget : (RustStd.Dec.words 2).get st'.data.dmem (ptrAt st.data.dmem (selfOf m) +
            BitVec.ofNat 64 ((RustStd.Dec.words 2).e * lenAt st.data.dmem (selfOf m))) = [ch0 m, ch1 m] := by
          show (List.range 2).map (fun i => word st'.data.dmem (ptrAt st.data.dmem (selfOf m) +
            BitVec.ofNat 64 (16 * lenAt st.data.dmem (selfOf m)) + BitVec.ofNat 64 (8 * i))) = _
          rw [show List.range 2 = [0, 1] from rfl]
          simp only [List.map_cons, List.map_nil]
          rw [show 8 * 0 = 0 from rfl, BitVec.add_zero, wa', show 8 * 1 = 8 from rfl, wb']
        rw [hget])

end

end

end X86.Auto.Rnd
