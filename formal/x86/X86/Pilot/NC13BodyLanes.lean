module

public import X86.Pilot.NC13BodyKit

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): a call to `SplitEq::lanes`

From a call leaf at `lanes` (output at frame offset 1056, `eq`, index `kk`, RSP at frame offset 24) to its return:
`SplitEqLanes.Pre` from `PreX` and `EqPre`, and its output as `eqL m kk` (`lanes_step`). Both the fold's call (245) and
the `None` arm's (285) use it.
-/

namespace X86.Pilot.NC13BodyLanes

open X86.Pilot.LayerMulAdd (mulE)
open X86.Sym X86.Cfg X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Task X86.Pilot.NC13Steps2
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13Steps3b

@[expose] public section

/-! ## Tables at modular offsets -/

theorem inR_of {P a : BitVec 64} {n o : Nat} (ha : a = P + BitVec.ofNat 64 o) (ho : o < n) : InRange P n a := by
  unfold InRange
  rw [ha, BitVec.add_comm P, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ho

theorem inR_shift {P p : BitVec 64} {o n N : Nat} (h : InRange (P + BitVec.ofNat 64 o) n p) (hN : o + n ≤ N) :
    InRange P N p := by
  unfold InRange at h ⊢
  have e : p - P = (p - (P + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le o (2 ^ 64)
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- A word of a table no write reaches keeps its value. -/
theorem tabW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {P : BitVec 64} {n : Nat}
    (hap : ∀ p, X p → ¬ InRange P n p) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (P + BitVec.ofNat 64 o) = word d (P + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => hap _ h (inR_of (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]) (by omega))

/-- Two ranges apart when no byte of the second lies in the first. -/
theorem apart_of {a b : BitVec 64} {n n' : Nat} (hna : NoWrap a n) (hnb : NoWrap b n') (h0 : 0 < n) (h0' : 0 < n')
    (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold NoWrap at hna hnb
  unfold Apart
  by_cases hab : a.toNat ≤ b.toNat
  · have := h 0 h0'
    rw [BitVec.add_zero, inRange_iff (by omega)] at this
    omega
  · by_cases hi : a.toNat - b.toNat < n'
    · have := h _ hi
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · omega

/-- `eq.lanes(k)` in the high table, its words as `lanes` reads them. -/
theorem eqL_in {m : MachineData} {kk : BitVec 64} {e c : Nat} (hb : eqBlk m kk < (eqW m 40).toNat) :
    eqL m kk e c = mulE
      (if eqAt m kk + e < (eqW m 16).toNat then at8 m (eqW m 8) (16 * (eqAt m kk + e)) else 0)
      (if eqAt m kk + e < (eqW m 16).toNat then at8 m (eqW m 8) (16 * (eqAt m kk + e) + 8) else 0)
      (at8 m (eqW m 32) (16 * eqBlk m kk)) (at8 m (eqW m 32) (16 * eqBlk m kk + 8)) c := by
  unfold eqL
  exact ite_eq_left_of_eq_true _ _ (eq_true hb)

section
variable [Host]

/-- A byte of the stack is not in `eq`'s 56 bytes. -/
theorem z_eq {m : MachineData} (hpre : PreX m) (heq : eqS m ≠ 0) {p : BitVec 64} (hp : InRange (Z m) 8200 p) :
    ¬ InRange (eqS m) 56 p :=
  (hpre.zRd p hp).2.2 heq

/-- `SplitEqLanes.Rd` at the call, in the high table. -/
theorem rd_ok {m : MachineData} (hpre : PreX m) (heqp : EqPre m) {b task t j : Nat} (hg : Grp m b task t j)
    (heq : eqS m ≠ 0) {kk : BitVec 64} (hkk : kk ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1])
    {d : MachineData} (hk : Kept m.dmem d.dmem) (hTn : NoWrap (SplitEqLanes.T d) 776)
    (hzW : ∀ i < 776, Wr m (SplitEqLanes.T d + BitVec.ofNat 64 i))
    (hhiE : SplitEqLanes.hiE d = eqW m 32 + BitVec.ofNat 64 (16 * eqBlk m kk))
    (hloE : SplitEqLanes.loE d = eqW m 8 + BitVec.ofNat 64 (16 * eqAt m kk))
    (hnLo : SplitEqLanes.nLo d = min 8 ((eqW m 16).toNat - eqAt m kk))
    (hloN : SplitEqLanes.loN d = (eqW m 16).toNat) (hsel : SplitEqLanes.selfOf d = eqS m)
    (hb : eqBlk m kk < (eqW m 40).toNat) (hal : eqAt m kk < (eqW m 16).toNat) : SplitEqLanes.Rd d := by
  obtain ⟨h1, hm1, hn1, hm2, hn2⟩ := (hpre.eqOk heq b task t j hg kk hkk).2 hb
  have h16 : 16 * eqBlk m kk + 16 ≤ 16 * (eqW m 40).toNat := by omega
  have hpos : 0 < 16 * min 8 ((eqW m 16).toNat - eqAt m kk) := by omega
  have hle : 16 * eqAt m kk + 16 * min 8 ((eqW m 16).toNat - eqAt m kk) ≤ 16 * (eqW m 16).toNat := by omega
  exact
    { lN := by rw [hloN]; exact h1
      hMap := by rw [hhiE]; exact hm1.of_kept hk
      hNw := by rw [hhiE]; exact hn1
      hK := by
        rw [hhiE]
        exact apart_of hn1 hTn (by decide) (by decide) fun i hi hin =>
          (hpre.eqT heq _ (hzW i hi)).2 (inR_shift hin h16)
      hS := by rw [hhiE, hsel]; exact heqp.hS heq b task t j hg kk hkk hb
      lMap := by rw [hloE, hnLo]; exact hm2.of_kept hk
      lNw := by rw [hloE, hnLo]; exact hn2
      lK := by
        rw [hloE, hnLo]
        exact apart_of hn2 hTn hpos (by decide) fun i hi hin => (hpre.eqT heq _ (hzW i hi)).1 (inR_shift hin hle) }

/-- **A call to `SplitEq::lanes`** from the frame (output at 1056, RSP at 24) on `eq` at `kk`, its writes as numbers. -/
theorem lanes_step {k i : Nat} {m : MachineData} (hpre : PreX m) (heqp : EqPre m) {b task t j : Nat}
    (hg : Grp m b task t j) (heq : eqS m ≠ 0) {kk : BitVec 64}
    (hkk : kk ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1]) {env : Env} {st : MachineState}
    (hcf : CallFrame m (SA m) (svWs m) st.data) (hpc : Stop.Ok env k st (.call lanesL i))
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 24) (hdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1056)
    (hsi : st.data.regs.get64 .rsi = eqS m) (hdx : st.data.regs.get64 .rdx = kk) {X : BitVec 64 → Prop}
    (hfr : SameOutside m.dmem st.data.dmem X) (hX : ∀ p, X p → Wr m p)
    (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 32 →
      SameOutside st.data.dmem st'.data.dmem (fun p => (G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
        (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184) →
      CallFrame m (SA m) (svWs m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ e < 8, ∀ c < 2, fwd m st'.data.dmem (1056 + 16 * e + 8 * c) = eqL m kk e c) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := hcf.kept
  have k0 := hP.kNw
  unfold NoWrap at k0
  have hT : (SplitEqLanes.T st.data).toNat = (G m).toNat - 744 := by
    unfold SplitEqLanes.T
    rw [hsp, BitVec.toNat_sub, g_add hP (by decide), BitVec.toNat_ofNat]
    omega
  have hO : (G m + BitVec.ofNat 64 1056).toNat = (G m).toNat + 1056 := g_add hP (by decide)
  have eMp := heqp.eMap heq
  have eNw := heqp.eNw heq
  unfold NoWrap at eNw
  -- `eq`'s words and the bytes the walks wrote.
  have hapE : ∀ p, X p → ¬ InRange (eqS m) 56 p := fun p hp => (wr_rd hpre (hX p hp)).2.2 heq
  have hwS : ∀ o, o + 8 ≤ 56 → SplitEqLanes.wS st.data o = eqW m o := fun o ho => by
    unfold SplitEqLanes.wS SplitEqLanes.selfOf
    rw [hsi]
    exact rdW hfr hapE eNw ho
  have hlb : SplitEqLanes.lbOf st.data = eqLb m := by
    unfold SplitEqLanes.lbOf SplitEqLanes.selfOf eqLb
    rw [hsi, hfr _ fun h => hapE _ h (inR_of rfl (by decide))]
  have hkb : SplitEqLanes.kbOf st.data = kk <<< 3 := by
    unfold SplitEqLanes.kbOf
    rw [hdx]
  have hblk : SplitEqLanes.blkOf st.data = eqBlk m kk := by
    unfold SplitEqLanes.blkOf eqBlk
    rw [hkb, hlb]
  have hhiN : SplitEqLanes.hiN st.data = (eqW m 40).toNat := by
    unfold SplitEqLanes.hiN
    rw [hwS 40 (by decide)]
  have hloN : SplitEqLanes.loN st.data = (eqW m 16).toNat := by
    unfold SplitEqLanes.loN
    rw [hwS 16 (by decide)]
  have hat : SplitEqLanes.atOf st.data = eqAt m kk := by
    unfold SplitEqLanes.atOf eqAt
    rw [hwS 16 (by decide), hkb]
  have hok := hpre.eqOk heq b task t j hg kk hkk
  have tN := hP.tNw
  unfold NoWrap at tN
  have hT16 : ∀ p, X p → ¬ InRange AccReduce.T 16 p := fun p hp => (wr_rd hpre (hX p hp)).2.1
  have hZb : ∀ i < 776, InRange (Z m) 8200 (SplitEqLanes.T st.data + BitVec.ofNat 64 i) := fun i hi => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hZo : ∀ i < 128, InRange (Z m) 8200 (G m + BitVec.ofNat 64 1056 + BitVec.ofNat 64 i) := fun i hi => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hTn : NoWrap (SplitEqLanes.T st.data) 776 := by unfold NoWrap; omega
  have hOn : NoWrap (G m + BitVec.ofNat 64 1056) 128 := by unfold NoWrap; omega
  have hEn : NoWrap (eqS m) 56 := heqp.eNw heq
  have hhiE : SplitEqLanes.hiE st.data = eqW m 32 + BitVec.ofNat 64 (16 * eqBlk m kk) := by
    unfold SplitEqLanes.hiE
    rw [hwS 32 (by decide), hblk]
  have hloE : SplitEqLanes.loE st.data = eqW m 8 + BitVec.ofNat 64 (16 * eqAt m kk) := by
    unfold SplitEqLanes.loE
    rw [hwS 8 (by decide), hat]
  have hnLo : SplitEqLanes.nLo st.data = min 8 ((eqW m 16).toNat - eqAt m kk) := by
    unfold SplitEqLanes.nLo
    rw [hloN, hat]
  have hatlt : 1 ≤ (eqW m 16).toNat → eqAt m kk < (eqW m 16).toNat := fun h1 => by
    unfold eqAt
    rw [BitVec.toNat_and]
    have := Nat.and_le_left (n := (eqW m 16 + BitVec.ofNat 64 (2 ^ 64 - 1)).toNat) (m := (kk <<< 3).toNat)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
    have := (eqW m 16).isLt
    omega
  have hzW : ∀ i < 776, Wr m (SplitEqLanes.T st.data + BitVec.ofNat 64 i) := fun i hi => .inr (.inr (hZb i hi))
  have hPre : SplitEqLanes.Pre st.data :=
    { kLo := by rw [hsp, g_add hP (by decide)]; omega
      kMap := (part_ok hP.kMap hP.kNw hk (by rw [hT]; omega) (by rw [hT]; omega)).1
      kNw := hTn
      sMap := by unfold SplitEqLanes.selfOf; rw [hsi]; exact eMp.of_kept hk
      sNw := by unfold SplitEqLanes.selfOf; rw [hsi]; exact hEn
      oMap := by unfold SplitEqLanes.outOf; rw [hdi]; exact (mapG hP hk (o := 1056) (n := 128) (by decide)).1
      oNw := by unfold SplitEqLanes.outOf; rw [hdi]; exact hOn
      oAl := by unfold SplitEqLanes.outOf; rw [hdi, hO]; omega
      lb := by rw [hlb]; exact hok.1
      gMap := hP.tMap.of_kept hk
      gNw := hP.tNw
      g0 := by
        have h0 := rdW hfr hT16 hP.tNw (o := 0) (by decide)
        rw [BitVec.add_zero] at h0
        rw [h0]
        exact hP.t0
      g1 := (rdW hfr hT16 hP.tNw (o := 8) (by decide)).trans hP.t1
      sK := by
        unfold SplitEqLanes.selfOf
        rw [hsi]
        exact apart_of hEn hTn (by decide) (by decide) fun i hi => z_eq hpre heq (hZb i hi)
      oK := by unfold SplitEqLanes.outOf Apart; rw [hdi, hO, hT]; omega
      sO := by
        unfold SplitEqLanes.selfOf SplitEqLanes.outOf
        rw [hsi, hdi]
        exact apart_of hEn hOn (by decide) (by decide) fun i hi => z_eq hpre heq (hZo i hi)
      gK := apart_of hP.tNw hTn (by decide) (by decide) fun i hi => (hpre.zRd _ (hZb i hi)).2.1
      gO := by
        unfold SplitEqLanes.outOf
        rw [hdi]
        exact apart_of hP.tNw hOn (by decide) (by decide) fun i hi => (hpre.zRd _ (hZo i hi)).2.1
      rd := fun hb => by
        rw [hblk, hhiN] at hb
        have hsel : SplitEqLanes.selfOf st.data = eqS m := hsi
        exact rd_ok hpre heqp hg heq hkk hk hTn hzW hhiE hloE hnLo hloN hsel hb (hatlt (hok.2 hb).1) }
  have hlv : ∀ e h o, h < 2 → o = 16 * (eqAt m kk + e) + 8 * h → SplitEqLanes.lv st.data e h =
      if eqAt m kk + e < (eqW m 16).toNat then at8 m (eqW m 8) o else 0 := by
    intro e h o hh ho
    unfold SplitEqLanes.lv
    rw [hat, hloN]
    by_cases hc : eqAt m kk + e < (eqW m 16).toNat
    · simp only [hc, ↓reduceIte]
      rw [hloE, offG, show 16 * eqAt m kk + (16 * e + 8 * h) = o by omega]
      exact tabW hfr (fun p hp => (hpre.eqT heq p (hX p hp)).1) (by omega)
    · simp only [hc, ↓reduceIte]
  have hhv : eqBlk m kk < (eqW m 40).toNat → ∀ h o, h < 2 → o = 16 * eqBlk m kk + 8 * h →
      SplitEqLanes.hv st.data h = at8 m (eqW m 32) o := fun hb h o hh ho => by
    unfold SplitEqLanes.hv
    rw [hhiE, offG, show 16 * eqBlk m kk + 8 * h = o by omega]
    exact tabW hfr (fun p hp => (hpre.eqT heq p (hX p hp)).2) (by omega)
  have hsv : ∀ p ∈ svWs m, ∀ j < 8, ¬(InRange (SplitEqLanes.outOf st.data) 128
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange (SplitEqLanes.T st.data) 768 (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
    intro p hp j hj h
    have := svWs_in hP p hp j hj
    unfold SplitEqLanes.outOf at h
    rw [hdi, inRange_iff (by omega), inRange_iff (by omega), hO, hT] at h
    omega
  refine CallFrame.step hcf hpc hln hPre (X := fun p => InRange (SplitEqLanes.outOf st.data) 128 p ∨
    InRange (SplitEqLanes.T st.data) 768 p) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hsv
    fun st' hpc' hsp' hq hcf' hcs' => cont st' hpc' (rsp_back hsp hsp') (hq.2.2.1.mono fun p hp => ?_) hcf' hcs' ?_
  · unfold SplitEqLanes.outOf at hp
    rw [hdi, inRange_iff (by omega), inRange_iff (by omega), hO, hT] at hp
    omega
  · intro e he c hc
    unfold fwd
    rw [show G m + BitVec.ofNat 64 (1056 + 16 * e + 8 * c) =
      SplitEqLanes.outOf st.data + BitVec.ofNat 64 (16 * e + 8 * c) by
        unfold SplitEqLanes.outOf
        rw [hdi, offG, show 1056 + (16 * e + 8 * c) = 1056 + 16 * e + 8 * c by omega]]
    by_cases hb : eqBlk m kk < (eqW m 40).toNat
    · rw [hq.1 (by rw [hblk, hhiN]; exact hb) e he c hc, hlv e 0 (16 * (eqAt m kk + e)) (by decide) (by omega),
        hlv e 1 (16 * (eqAt m kk + e) + 8) (by decide) (by omega), hhv hb 0 (16 * eqBlk m kk) (by decide) (by omega),
        hhv hb 1 (16 * eqBlk m kk + 8) (by decide) (by omega)]
      rw [eqL_in hb]
    · unfold eqL
      simp only [hb, ↓reduceIte]
      rw [show 16 * e + 8 * c = 8 * (2 * e + c) by omega]
      exact hq.2.1 (by rw [hblk, hhiN]; omega) (2 * e + c) (by omega)

end

end

end X86.Pilot.NC13BodyLanes
