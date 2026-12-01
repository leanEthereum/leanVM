module

public import X86.Auto.RoundGrow2
public import X86.Auto.RoundRet
public meta import X86.Auto.RoundCuts
public meta import X86.Sym

/-!
# `Sumcheck::round`: after `grow_one`, and the whole function

`finFr`: `Fin` through the frame's writes (the views by `PSV.leaf`, the move by `Mov.ofEff` and `Mov.trans`);
`stepG8`: cut 8 to the store (cut 9); `spec`: the steps composed, both arms of the capacity test.
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- **`Fin` through a write of the frame below the return address**, `self` unchanged. -/
theorem finFr (hv : PreV m) {d d' : DataMem} (hfin : Fin m d)
    (hs : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 112)], In c a) (hk : Kept d d') :
    Fin m d' ∧ SameOn d d' (selfOf m, 40) := by
  obtain ⟨hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩ := hfin
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have hs' : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 8), (R 104 m, 104)], In c a := hs.mono fun a ⟨c, hc, h'⟩ => by
    rw [List.mem_singleton] at hc
    subst hc
    have n1 : (R 112 m).toNat + 112 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
    have n2 : (R 112 m).toNat + 8 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
    have n3 : (R 104 m).toNat + 104 ≤ 2 ^ 64 := by omega_only [e2, hw0, h0]
    simp only [In] at h'
    rw [inRange_iff n1] at h'
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, In]
    rw [inRange_iff n2, inRange_iff n3]
    omega_only [h', e1, e2, h0]
  have hF : All2 (WIn (ownF m d)) [0, 1] [(R 112 m, 8), (R 104 m, 104)] :=
    .cons ⟨_, rfl, by
      show Within _ _ _ _
      unfold Within
      omega_only [e1, hW, h0]⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)
  obtain ⟨hV', hm, hown, -⟩ := hps.leaf hs' hk hF (iS := 3) rfl (by decide)
  have hq : SameOn d d' (selfOf m, 40) := hown 4 _ rfl (by decide)
  have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
  have hq24 : SameOn d d' (selfOf m, 24) := fun a ha => hq a (in_wi (c' := (selfOf m, 24)) (c := (selfOf m, 40))
    ⟨Nat.le_refl _, by dsimp only; omega_only []⟩ hnwQ ha)
  have hbw : blkCells d' (selfOf m) 16 = blkCells d (selfOf m) 16 := blkCells_same hq24
  obtain ⟨hc, hp, hl⟩ := hdr_same hq24
  have hfoot := hps.sep.foot (All2.wInApp hF)
  have hlv := MallocKit.live_eq hs' fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  have hblk : ∀ c ∈ blkCells d (selfOf m) 16, SameOn d d' c := fun c hc' => by
    unfold blkCells at hc'
    split at hc'
    · cases hc'
    · rename_i h0'
      rw [List.mem_singleton.mp hc']
      exact hown 5 _ (by unfold ownF blkCells; simp only [h0', ↓reduceIte]; rfl) (by decide)
  have hw : ∀ o, o + 8 ≤ 40 → word d' (selfOf m + BitVec.ofNat 64 o) = word d (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => hq.word hnwQ ho
  have hw0' := hw 0 (by decide)
  rw [BitVec.add_zero] at hw0'
  refine ⟨⟨hvec.keep hw0' hp hl hlv hk, by rw [hl]; exact hlen, by rw [hl, hc]; exact hlt, ?_,
    ⟨by unfold ownF; rw [hbw]; exact hV'.1, hV'.2⟩, ?_, by rw [hw 24 (by decide)]; exact hv24,
    by rw [hw 32 (by decide)]; exact hv32⟩, hq⟩
  · rw [← hitems]
    unfold RustStd.items
    rw [hp, hl]
    refine RustStd.itemsAt_keep (X := fun a => d'.get? a ≠ d.get? a) (fun a ha => Classical.byContradiction ha)
      fun i hi hne => hne ?_
    have hl0 := hvec.le
    have hi' : i < 16 * lenAt d (selfOf m) := hi
    have hc0 : capAt d (selfOf m) ≠ 0 := by omega_only [hlt]
    exact hblk (ptrAt d (selfOf m), capAt d (selfOf m) * 16) (by unfold blkCells; simp [hc0]) _
      (in_off _ (by omega_only [hl0, hi']))
  · have hnwW : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hw0, hW, h0]
    have h2 : Mov d d' (blk2 m d) (blk2 m d') [(R 112 m, 8), (R 104 m, 104)] := by
      unfold blk2
      rw [hbw, blkCells_same (e := 16) (fun a ha => hown 3 _ rfl (by decide) a
        (in_wi (wi_off hv.toClassic.pN (by decide) (by decide)) hv.toClassic.pN ha))]
      exact Mov.ofEff ⟨hs'.mono fun _ h => .inl h, hk⟩ hlv _
    refine (hmov.trans h2).mono fun a h => ?_
    rcases inC_append.mp h with h | ⟨c, hc, h⟩
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      refine ⟨(W 760 m, stack + 760), by simp [FS0], in_wi ?_ hnwW h⟩
      rcases hc with rfl | rfl <;> (show Within _ _ _ _; unfold Within; omega_only [e1, e2, hW, h0])

/-- **After `grow_one`**: the walk to the store, `Fin` through the frame's writes. -/
theorem stepG8 (hp : Placed code k) (hv : PreV m) {st : MachineState} (hA : AtC8 k m st) :
    Eventually stepX (fun st' => AtC9 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, h24, h25, h34, h41, h42, hfin⟩ := hA.p
  refine hA.walk hp w8 (by walk_ret) ?_
  auto_leaves
    cut (
      auto_toL hA c9 (I9 m) [I9, h24, h25, h34] with [(33, .var 34), (36, .var 42), (37, .var 41)] pre (
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        obtain ⟨hF', hq⟩ := finFr hv hfin hfr (hm.kept hA.wf)
        have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
        have w8' : word st'.data.dmem (selfOf m + BitVec.ofNat 64 8) =
            word st.data.dmem (selfOf m + BitVec.ofNat 64 8) := hq.word hnwQ (o := 8)
                (by show 8 + 8 ≤ 40; omega_only [])
        have w0' : word st'.data.dmem (selfOf m) = word st.data.dmem (selfOf m) := by
          have := hq.word hnwQ (o := 0) (by show 0 + 8 ≤ 40; omega_only [])
          rwa [BitVec.add_zero] at this
        have g36 : g 42 = word st'.data.dmem (selfOf m + BitVec.ofNat 64 8) := h42.trans w8'.symm
        have g37 : g 41 = word st'.data.dmem (selfOf m) := h41.trans w0'.symm
        skip)
      all_goals first | exact g36 | exact g37 | exact hF' | exact ⟨J, hJ, _, hB⟩ | skip)

/-- **`Sumcheck::round`'s contract as views**, its callees' at their labels. -/
theorem spec (hp : Placed code k)
    (hinv : Spec (Labels.label X86.Code.F.Inv_26c87f07.sym) X86.Auto.FInv.Pre X86.Pilot.F128Inv.Post)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    (harp : Spec (Labels.label X86.Code.F.Add_round_poly_7884dce4.sym) Auto.ARP.PreV Auto.ARP.PostV)
    (hsm : ∀ t xs, Spec (Labels.label X86.Code.F.Sample_373eccbb.sym) (SampleV.PreV t xs) (SampleV.PostV t xs))
    (hpe : Spec (Labels.label X86.Code.F.Multilinear_poly_eval_b6010970.sym) X86.Auto.PE.Pre X86.Auto.PE.Post)
    (hgrow : ∀ v W N, Spec (Labels.label X86.Code.F.Grow_one_24935e26.sym) (RustStd.GrowSite 8 16 v W N)
      (RustStd.Grown 8 16 2 v)) :
    Spec (Host.addrOf k) PreV PostV := by
  intro m hv
  have tail : ∀ st, AtC9 k m st → Eventually stepX (Ret m) st := fun st h =>
    step10 hp hv (step9 (step8 hv h))
  have h3 : ∀ st, AtC3 k m st → Eventually stepX (Ret m) st := fun st h3 =>
    (step3 hp harp hv h3).bind fun _ h4 => (step4 hp hsm hv h4).bind fun _ h5 =>
      (step5 hp hpe hv h5).bind fun _ ⟨J, hJ, g, hA⟩ => (step6 hp hv hA hJ).bind fun _ h7 => by
        rcases h7 with h7 | h7
        · exact (step7 hp hv h7).bind tail
        · exact (stepGrow hv (hgrow _ _ _) h7).bind fun _ h8 => (stepG8 hp hv h8).bind tail
  refine (entryE hp hinv hv).bind fun st0 h0 => ?_
  rcases h0 with h1 | h3'
  · exact (step1 hp hmul hv h1).bind fun _ h2 => (step2 hp hv h2).bind h3
  · exact h3 st0 h3'

end

end

end X86.Auto.Rnd
