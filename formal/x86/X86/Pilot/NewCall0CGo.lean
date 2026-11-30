module

public import X86.Pilot.NewCall0CSteps24
public import X86.Pilot.PushSiteKit
public import X86.Pilot.GrowOne
public import X86.Code.F.Grow_one_12

/-!
# `New_call`: the challenges' vector grown

`go_call`: from a walk's call of `grow_one` (the walk writing the return address) on the full vector at frame 592:
back at the return with `CB`, the callee-saved registers, what changed (`GW`: the stack below the frame's 16, the
header's capacity and pointer, the old and new blocks, the registry), every block fresh since the head and apart
from the old one kept and apart from the new one, the vector's elements in a larger block fresh since the head.
-/

namespace X86.Pilot.NewCall0CGo

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1
  X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CKit X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CModel X86.Pilot.PushKit
  X86.Pilot.GrowKit X86.Pilot.NewCall0CSteps21 X86.Pilot.NewCall0CSteps23 X86.Pilot.PushSiteKit

@[expose] public section

theorem ncap_le (c : Nat) : ncap 16 c ≤ 2 * c + 4 := by
  unfold ncap GrowAmortized.minNZ
  simp only [show (16 = 1) = False from by decide, show (16 < 1025) = True from by decide, ↓reduceIte]
  omega

theorem ncap_gt (c : Nat) : c < ncap 16 c := by
  unfold ncap
  omega

theorem len_w {m : MachineData} {o : Nat} {d : DataMem} :
    lenAt d (vA m o) = (word d (R m + BitVec.ofNat 64 (o + 16))).toNat := by
  unfold lenAt vA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [AllocModel]

/-- What `grow_one` changes, from the walk's start: the stack below the frame's 16, the header's capacity and
pointer, the old block `(o, n0)`, the new block `(p, n)`, the registry. -/
def GW (m : MachineData) (o : BitVec 64) (n0 : Nat) (p : BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
    ((R m).toNat + 592 ≤ q.toNat ∧ q.toNat < (R m).toNat + 608) ∨ InRange o n0 q ∨ InRange p n q ∨
    InRange base size q

end

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `grow_one` call** on the full vector at frame 592 from a walk's leaf writing the return address. -/
theorem go_call {k ret : Nat} {env : Env}
    (hg : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) {xs : List E} (hV : VF m d0 592 xs st)
    (hfull : xs.length = capAt st.data.dmem (vA m 592)) (hc : capAt st.data.dmem (vA m 592) ≤ 1024)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 16)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = vA m 592)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Grow_one_12.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (GW m (ptrAt st.data.dmem (vA m 592))
        (blkAt st.data.dmem (vA m 592) 16) (ptrAt st2.data.dmem (vA m 592)) (capAt st2.data.dmem (vA m 592) * 16)) →
      (∀ p N, FB d0 st.data.dmem p N → (capAt st.data.dmem (vA m 592) ≠ 0 →
        Apart p N (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16)) →
        FB d0 st2.data.dmem p N ∧ (∀ q, GW m (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16)
          (ptrAt st2.data.dmem (vA m 592)) (capAt st2.data.dmem (vA m 592) * 16) q → ¬InRange p N q) ∧
          Apart p N (ptrAt st2.data.dmem (vA m 592)) (capAt st2.data.dmem (vA m 592) * 16)) →
      FB d0 st2.data.dmem (ptrAt st2.data.dmem (vA m 592)) (capAt st2.data.dmem (vA m 592) * 16) →
      ptrAt st2.data.dmem (vA m 592) ≠ 0 → xs.length < capAt st2.data.dmem (vA m 592) →
      capAt st2.data.dmem (vA m 592) ≤ 2 * capAt st.data.dmem (vA m 592) + 4 →
      lenAt st2.data.dmem (vA m 592) = xs.length →
      elems st2.data.dmem (ptrAt st2.data.dmem (vA m 592)) 2 xs.length = ews xs →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hvN' : (vA m 592).toNat = (R m).toNat + 592 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hz0 : Mapped d0 (Z m) (stack + KS + 8) := hpre.kMap.of_kept hB.k0
  have hlv1 : live st1.data.dmem = live st.data.dmem := fw_lv hpre (lim := [(0, 8, 16)]) (by decide) hf1
  have hY1 : ∀ q, InLim m [(0, 8, 16)] q → (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 :=
    fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
  have kh : ∀ o, 592 ≤ o → o + 8 ≤ 616 →
      word st1.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    keepW hf1 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY1 q hq
      rw [r_off hpre (by omega)]
      omega
  have ec1 : capAt st1.data.dmem (vA m 592) = capAt st.data.dmem (vA m 592) := by
    unfold capAt vA
    rw [kh 592 (by decide) (by decide)]
  have ep1 : ptrAt st1.data.dmem (vA m 592) = ptrAt st.data.dmem (vA m 592) := by
    rw [ptr_w, ptr_w]
    exact kh 600 (by decide) (by decide)
  have el1 : lenAt st1.data.dmem (vA m 592) = lenAt st.data.dmem (vA m 592) := by
    rw [len_w, len_w, kh (592 + 16) (by decide) (by decide)]
  have eb1 : blkAt st1.data.dmem (vA m 592) 16 = blkAt st.data.dmem (vA m 592) 16 := by
    unfold blkAt
    rw [ec1]
  have hvd0 : Mapped d0 (vA m 592) 24 := (mapR hpre hB.k0).1.shift (by decide)
  have hVA : VecAt st1.data.dmem (vA m 592) 16 := by
    refine ⟨by rw [el1, ec1, hV.len]; exact hV.le, by rw [ec1]; exact hV.cap, fun h0 => ?_⟩
    rw [ec1] at h0 ⊢
    rw [ep1]
    have fb := hV.blk h0
    exact ⟨hV.nz h0, by rw [hlv1]; exact fb.lv, fb.map.of_kept hk1, fb.nw, fb.rg,
      apart_fresh fb.pos (by decide) fb.nw fb.fresh hvd0⟩
  have hfull1 : lenAt st1.data.dmem (vA m 592) = capAt st1.data.dmem (vA m 592) := by
    rw [el1, ec1, hV.len, hfull]
  have hW1 : (GrowOne.W st1.data).toNat = (R m).toNat + 8 - (stack + 216) := by
    unfold GrowOne.W
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hWd0 := part_ok hz0 hpre.kNw (Kept.refl _) (b := GrowOne.W st1.data) (n := stack + 224)
    (by omega_only [hW1, g0, g2, g3, hK]) (by omega_only [hW1, g0, g2, g3, hK])
  have hwN : NoWrap (GrowOne.W st1.data) (stack + 224) := hWd0.2
  have hvM := part_ok hpre.kMap hpre.kNw hkm1 (b := vA m 592) (n := 24) (by rw [hvN']; omega_only [g0, g2, g3, hK])
    (by rw [hvN']; omega_only [g0, g2, g3, hK])
  have hvG : Apart (vA m 592) 24 base size := by unfold Apart; rw [hvN']; omega_only [kG, g0, g2, g3, hK]
  have hvW : Apart (vA m 592) 24 (GrowOne.W st1.data) (stack + 224) := by
    unfold Apart; rw [hvN', hW1]; omega_only [g0, g3, hK]
  have hfit : ncap 16 (capAt st1.data.dmem (vA m 592)) * 16 ≤ 2 ^ 63 - 8 := by
    have := ncap_le (capAt st1.data.dmem (vA m 592))
    rw [ec1] at this ⊢
    omega
  have hpre1 : GrowOne.PreNN 8 16 st1.data :=
    growPre hrdi hVA hfit (by rw [hsp1, hR8]; omega_only [g0, g3, hK]) (by rw [hsp1, hR8]; omega_only [g5])
      (hWd0.1.of_kept hk01) hwN (by unfold Apart; rw [hW1]; omega_only [kG, g0, g2, g3, hK]) hvM.1 hvM.2 hvG hvW
      (fun h0 => by
        rw [ec1] at h0 ⊢
        rw [ep1]
        exact apart_fresh (hV.blk h0).pos (by omega_only []) (hV.blk h0).nw (hV.blk h0).fresh hWd0.1)
      (hdf1.trans (hB.cf.df.trans hpre.df))
  refine call_leaf hpc hg hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨-, hcap2, hlen2, hel2, hM, hF, hSv⟩ := growPost (w := 2) hrdi hVA hfull1 hfit (by decide) rfl (by decide)
    hvM.1 hvM.2 hvG hvW hwN hQ
  rw [ep1, eb1] at hSv
  rw [ep1, eb1, ec1] at hM hF
  rw [ec1] at hcap2
  rw [ep1, el1, hV.len] at hel2
  obtain ⟨N2, hN⟩ : ∃ N2, capAt st2.data.dmem (vA m 592) * 16 = N2 := ⟨_, rfl⟩
  have hN2 : N2 = ncap 16 (capAt st.data.dmem (vA m 592)) * 16 := by rw [← hN, hcap2]
  rw [← hN2] at hM hF
  have in_self : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun h => by
    unfold InRange; rw [BitVec.sub_self]; exact h
  have hold : ∀ q, InRange (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16) q →
      d0.get? q = none := fun q hq => by
    unfold blkAt at hq
    split at hq
    · exact absurd hq PushLoopKit.not_in0
    · next h0 => exact fresh_at (hV.blk h0).fresh hq
  have hnpos : 0 < N2 := by rw [hN2]; exact Nat.mul_pos (by unfold ncap; omega_only []) (by decide)
  have hnew : ∀ q, InRange (ptrAt st2.data.dmem (vA m 592)) N2 q → d0.get? q = none := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hq
    by_cases hin : InRange (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16)
        (ptrAt st2.data.dmem (vA m 592) + BitVec.ofNat 64 j)
    · exact hold _ hin
    · exact STPush.none_of_kept hk01 (hM.2.2.2.2.2.2.1 j hj hin)
  have hnfresh : ∀ j < N2, d0.get? (ptrAt st2.data.dmem (vA m 592) + BitVec.ofNat 64 j) = none :=
    fun j hj => hnew _ (inRange_add hM.2.1 hj)
  have hd0none : ∀ q, (d0.get? q).isSome → d0.get? q = none → False := fun q h1 h2 => by
    rw [h2] at h1; exact absurd h1 (by decide)
  have hvNW : NoWrap (vA m 592) 16 := hvM.2.mono (by decide)
  have hWNW : NoWrap (GrowOne.W st1.data) (stack + 216) := hwN.mono (by omega)
  have hfo : ∀ q, d0.get? q = none → q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    refine Classical.byContradiction fun hc => ?_
    have := frame_d0 hpre hB (q := q) (by omega) (by omega)
    rw [hq] at this
    exact absurd this (by decide)
  have hG : ∀ q, (InLim m [(0, 8, 16)] q ∨ InRange (vA m 592) 16 q ∨
      InRange (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16) q ∨
      InRange (ptrAt st2.data.dmem (vA m 592)) N2 q ∨ InRange base size q ∨
      InRange (GrowOne.W st1.data) (stack + 216) q) →
      GW m (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16) (ptrAt st2.data.dmem (vA m 592))
        N2 q := fun q hq => by
    rcases hq with hq | hq | hq | hq | hq | hq
    · have := hY1 q hq
      exact .inl ⟨by omega_only [this, g0, g2, g3, hK], this.2⟩
    · rw [inRange_iff hvNW, hvN'] at hq
      exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · rw [inRange_iff hWNW, hW1] at hq
      exact .inl ⟨by omega_only [hq, g0, g2, g3, hK], by omega_only [hq, g0, g3, hK]⟩
  have hF2 : SameOutside st.data.dmem st2.data.dmem (GW m (ptrAt st.data.dmem (vA m 592))
      (blkAt st.data.dmem (vA m 592) 16) (ptrAt st2.data.dmem (vA m 592)) N2) :=
    (hf1.trans hF).mono hG
  have hB2 : CB m i d0 st2 := by
    refine cb_move hpre hB hF2 (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (hSv.2.2.trans hdf1)
      (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q hq => ?_)
    · rcases hq with hq | hq | hq | hq | hq
      · exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
      · exact .inl (r_in_Z hpre (by omega_only [hq]) (by omega_only [hq]))
      · exact .inr (.inr (hold q hq))
      · exact .inr (.inr (hnew q hq))
      · exact .inr (.inl hq)
    · intro o' ho'
      have h832 : (o' = 832 ∨ 1072 ≤ o') ∧ o' + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with hq | hq | hq | hq | hq
      · omega_only [hq, h832]
      · omega_only [hq, h832]
      · have := hfo q (hold q hq)
        omega_only [this, h832]
      · have := hfo q (hnew q hq)
        omega_only [this, h832]
      · rw [inRange_iff hbnw] at hq
        omega_only [hq, kG, g0, g2, g3, hK, h832]
    · exact hSv.2.1 q (fun hin => hd0none q hq (hold q hin)) (hk01 q hq)
    · rw [hM.2.2.2.2.2.2.2.2.2.2 q (fun hn0 heq => ?_) (fun heq => ?_), hlv1]
      · exact hd0none q hq (hold q (by rw [heq]; exact in_self (Nat.pos_of_ne_zero hn0)))
      · exact hd0none q hq (hnew q (by rw [heq]; exact in_self hnpos))
  subst hN
  refine cont st2 hpc2 hB2 hSv.1 hF2 (fun p N fb hap => ?_)
    ⟨hnpos, hM.2.1, hM.2.2.1, hM.2.2.2.1, hnfresh, hM.2.2.2.2.2.2.2.2.1⟩ hM.1 (by rw [hcap2, hfull]; exact ncap_gt _)
    (by rw [hcap2]; exact ncap_le _) (by rw [hlen2, el1, hV.len]) ?_
  · have fb1 := fb.keep hk1 (congrFun hlv1 p)
    have hout : ∀ j < N, ¬InRange (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16)
        (p + BitVec.ofNat 64 j) := fun j hj hin => by
      unfold blkAt at hin
      split at hin
      · exact PushLoopKit.not_in0 hin
      · next h0 => exact not_inRange_of_apart (hap h0) fb.nw (hV.blk h0).nw hj hin
    refine ⟨⟨fb.pos, fb.nw, fun j hj => hSv.2.1 _ (hout j hj) (fb1.map j hj), fb.rg, fb.fresh, ?_⟩,
      fun q hq hi => ?_, (apart_of_out hM.2.1 hnpos fb.pos fun j hj hin =>
        hM.not_new (fb1.map j hj) (hout j hj) hin).symm⟩
    · rw [hM.2.2.2.2.2.2.2.2.2.2 _ (fun hn0 heq => ?_) (fun heq => ?_), hlv1]
      · exact fb.lv
      · have := hout 0 fb.pos
        rw [BitVec.add_zero, heq] at this
        exact this (in_self (Nat.pos_of_ne_zero hn0))
      · have := hM.not_new (fb1.map 0 fb.pos) (hout 0 fb.pos)
        rw [BitVec.add_zero, heq] at this
        exact this (in_self hnpos)
    · obtain ⟨j, hj, rfl⟩ := of_inRange hi
      rcases hq with hq | hq | hq | hq | hq
      · exact fresh_Z hpre hB fb.fresh hi ⟨hq.1, by omega_only [hq]⟩
      · exact fresh_Z hpre hB fb.fresh hi ⟨by omega_only [hq, g0, g2, g3, hK], by omega_only [hq]⟩
      · exact hout j hj hq
      · exact hM.not_new (fb1.map j hj) (hout j hj) hq
      · exact not_inRange_of_apart fb.rg fb.nw base_nw hj hq
  · rw [hel2]
    refine (elems_keep (w := 2) (n := xs.length) hf1 fun j hj hq => ?_).trans hV.el
    have hlen := hV.len
    have h0 : capAt st.data.dmem (vA m 592) ≠ 0 := by
      intro e
      have := hV.le
      rw [e] at this
      omega
    have fb := hV.blk h0
    have := fresh_out hpre hB fb.fresh (inRange_add (i := j) fb.nw (by have := hV.le; omega))
    have := hY1 _ hq
    omega

end

end X86.Pilot.NewCall0CGo
