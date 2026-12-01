module

public import X86.Auto.RoundPE

/-!
# `Sumcheck::round`: `value` stored, the capacity test
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- At the join after the test (cut 7), no growth: `value` stored, `len < cap`. -/
def I7 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ g 24 = ch0 m ∧ g 25 = ch1 m ∧
    word d.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64 ∧
    word d.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64 ∧
    g 33 = word m.dmem (selfOf m + BitVec.ofNat 64 16) ∧ lenAt m.dmem (selfOf m) < capAt m.dmem (selfOf m) ∧
    Ps m (t2 m) (sent m) d.dmem ∧ SameOn m.dmem d.dmem (selfOf m, 24)

def AtC7 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c7 (I7 m) g st

/-- **A write of `value`** (the `Sumcheck`'s bytes 24 to 40) and the frame: the state kept, the move extended, the
header unchanged. -/
theorem psSelf (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d d' : DataMem} (h : Ps m t ds d)
    (hs : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 112), (selfOf m + BitVec.ofNat 64 24, 16)], In c a)
    (hk : Kept d d') : Ps m t ds d' ∧ SameOn d d' (selfOf m, 24) := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have ⟨w1, w2⟩ := fWi hv
  have hnwW : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hw0, hW, h0]
  have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
  have wq : Wi (selfOf m + BitVec.ofNat 64 24, 16) (selfOf m, 40) := wi_off hnwQ (by decide) (by decide)
  have hs' : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 8), (R 104 m, 104), (selfOf m + BitVec.ofNat 64 24, 16)],
      In c a := by
    refine hs.mono fun a ⟨c, hc, h'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have n1 : (R 112 m).toNat + 112 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
      have n2 : (R 112 m).toNat + 8 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
      have n3 : (R 104 m).toNat + 104 ≤ 2 ^ 64 := by omega_only [e2, hw0, h0]
      simp only [In] at h'
      rw [inRange_iff n1] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, In]
      rw [inRange_iff n2, inRange_iff n3]
      omega_only [h', e1, e2, h0]
    · exact ⟨_, by simp, h'⟩
  have hF : All2 (WIn (ownI m)) [0, 1, 4] [(R 112 m, 8), (R 104 m, 104), (selfOf m + BitVec.ofNat 64 24, 16)] :=
    .cons ⟨_, rfl, by
      show Within _ _ _ _
      unfold Within
      omega_only [e1, hW, h0]⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wq⟩ .nil))
  obtain ⟨hV', hm, -, -⟩ := h.1.leaf hs' hk hF (iS := 3) rfl (by decide)
  refine ⟨⟨hV', (h.2.trans hm).mono fun a ⟨x, hx, h'⟩ => ?_⟩, fun a ha => hs' a fun ⟨c, hc, h'⟩ => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨x, hx, h'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(W 760 m, stack + 760), by simp [FS0], in_wi w1 hnwW h'⟩
      · exact ⟨(W 760 m, stack + 760), by simp [FS0], in_wi w2 hnwW h'⟩
      · exact ⟨(selfOf m, 40), by simp [FS0], in_wi wq hnwQ h'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hS := h.1.sepO
    have hnwA : NoWrap (W 760 m) (stack + 656) := hnwW.mono (by omega_only [])
    have hnwB : NoWrap (R 104 m) 104 := by unfold NoWrap; omega_only [e2, hw0, h0]
    have wh : Wi (selfOf m, 24) (selfOf m, 40) := ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
    have haq := in_wi wh hnwQ ha
    rcases hc with rfl | rfl | rfl
    · have wA : Wi (R 112 m, 8) (W 760 m, stack + 656) := by
        show Within _ _ _ _
        unfold Within
        omega_only [e1, hW, h0]
      exact not_in_ap (hS.ap_own (i := 0) (j := 4) rfl rfl (by decide)) hnwA hnwQ (in_wi wA hnwA h') haq
    · exact not_in_ap (hS.ap_own (i := 1) (j := 4) rfl rfl (by decide)) hnwB hnwQ h' haq
    · have hq0 := g.q0
      simp only [In] at h' ha
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hq0])]; omega_only [hq0])] at h'
      rw [inRange_iff (by omega_only [hq0])] at ha
      rw [toNat_add_ofNat _ _ (by omega_only [hq0])] at h'
      omega_only [h', ha]

end

end

end X86.Auto.Rnd
