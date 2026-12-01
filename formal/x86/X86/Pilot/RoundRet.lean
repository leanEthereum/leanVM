module

public import X86.Pilot.RoundStore
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: the store's return

`point` after the store (`stHdr`, `stElems`), the stream, the transcript and the frame kept (`stKeep`), the pops and
the return (`store`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (elem2 shl4 keepM)

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back to the caller with the postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- `point`'s header after the store: the block kept, the length incremented, still a vector; the registry kept. -/
theorem stHdr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) (hm' : Match (Es st m) wG.S0 st'.data) :
    ptrAt st'.data.dmem (selfOf m) = ptrAt st.data.dmem (selfOf m) ∧
      capAt st'.data.dmem (selfOf m) = capAt st.data.dmem (selfOf m) ∧ lenAt st'.data.dmem (selfOf m) = lenP m + 1 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧ VecAt st'.data.dmem (selfOf m) 16 := by
  obtain ⟨n1, n2, n3, -, n5, -⟩ := stNums hpre hS hlt
  have q0 := hpre.qN
  unfold NoWrap at q0
  have hwf := stWf hpre hS hlt
  have hfw := stFrame hpre hS hlt hm'
  ok_split wG_ok with hax hdx hsp hpop hw16 hw0 hw8 hww hr
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hvo : ∀ o i : Nat, o + i < 16 →
      ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        InRange (sl st.data.dmem m) 16 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := fun o i hi => by
    have e : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [q0, hi])]
    rintro (h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
        toNat_add_ofNat _ _ (by omega_only [q0])] at h
      omega_only [h, hi]
    · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
      omega_only [h, n1, n2, n3, n5, hi]
  have hv0 : word st'.data.dmem (selfOf m) = word st.data.dmem (selfOf m) := hfw.word fun i hi => by
    have := hvo 0 i (by omega); rw [BitVec.add_zero] at this; exact this
  have hv8 : ptrAt st'.data.dmem (selfOf m) = ptrAt st.data.dmem (selfOf m) := hfw.word fun i hi => hvo 8 i (by omega)
  have hcap : capAt st'.data.dmem (selfOf m) = capAt st.data.dmem (selfOf m) := by unfold capAt; rw [hv0]
  have hcp := hS.vecP.capOk
  have hl : lenAt st'.data.dmem (selfOf m) = lenP m + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 1) (sz := 40) (by rw [hr]; rfl) rfl (by decide), hw16]
    show (BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.r12]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have hlive : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    GrowKit.live_of_same hfw (base_notSt hpre hS hlt)
  refine ⟨hv8, hcap, hl, hlive, by rw [hl, hcap]; omega, by rw [hcap]; exact hcp, fun h0' => ?_⟩
  rw [hcap] at h0' ⊢
  rw [hv8]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hS.vecP.own h0'
  exact ⟨p1, by rw [hlive]; exact p2, p3.of_kept hk', p4, p5, p6⟩

/-- `point`'s elements after the store: the challenge pushed. -/
theorem stElems {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) (hm' : Match (Es st m) wG.S0 st'.data) :
    elems st'.data.dmem (ptrAt st'.data.dmem (selfOf m)) 2 (lenP m + 1) = ysP m ++ [[ch0 m, ch1 m]] := by
  obtain ⟨n1, n2, n3, -, n5, -⟩ := stNums hpre hS hlt
  have hwf := stWf hpre hS hlt
  have hfw := stFrame hpre hS hlt hm'
  obtain ⟨hv8, -, -, -, -⟩ := stHdr hpre hS hlt hm'
  ok_split wG_ok with hax hdx hsp hpop hw16 hw0 hw8 hww hr
  have hW2 : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wG.S0.mem 2 o 8).eval (Es st m) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl ho
  have hel : elem st'.data.dmem (ptrAt st.data.dmem (selfOf m)) 2 (lenP m) = [ch0 m, ch1 m] := by
    rw [elem2]
    have e0 := hW2 0 (by decide)
    rw [BitVec.add_zero, hw0] at e0
    have e8 := hW2 8 (by decide)
    rw [hw8] at e8
    show [word st'.data.dmem (sl st.data.dmem m), word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 8)] = _
    rw [e0, e8]
    show [reg st.data .r14, reg st.data .r15] = _
    rw [hS.r14, hS.r15]
  have hX : ∀ i < 8 * (2 * lenP m), ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8 (ptrAt st.data.dmem (selfOf m) +
      BitVec.ofNat 64 i) ∨ InRange (sl st.data.dmem m) 16 (ptrAt st.data.dmem (selfOf m) + BitVec.ofNat 64 i)) := by
    intro i hi
    rintro (h | h)
    · exact blk_notSelf hpre hS hlt (by omega_only [n2, hi]) h
    · rw [inRange_iff (by omega_only [n1, n2, n3]), toNat_add_ofNat _ _ (by omega_only [n1, n2, hi]), n3] at h
      omega_only [h, hi]
  rw [hv8, elems_push' hfw hX, hS.xs, hel]

/-- The stream, the transcript, `value` and the frame through the store. -/
theorem stKeep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) (hm' : Match (Es st m) wG.S0 st'.data) :
    TAt st'.data.dmem (psOf m) (t2 m) ∧ word st'.data.dmem (psOf m) = 0 ∧ VecAt st'.data.dmem (vS m) 16 ∧
      lenAt st'.data.dmem (vS m) = lenS m + 2 ∧
      elems st'.data.dmem (ptrAt st'.data.dmem (vS m)) 2 (lenS m + 2) = ysS m ++ sent m ∧
      word st'.data.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64 ∧
      word st'.data.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64 ∧
      OldV m st'.data.dmem (vS m) ∧ WordsAt st'.data.dmem (B m) (wsC m) := by
  obtain ⟨n1, n2, n3, n4, -, -⟩ := stNums hpre hS hlt
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, q0, qW, -, -, -⟩ := geo hpre
  have hwf := stWf hpre hS hlt
  have hfw := stFrame hpre hS hlt hm'
  obtain ⟨-, -, -, hlive, -⟩ := stHdr hpre hS hlt hm'
  have hps' : ∀ o, o + 8 ≤ 256 → ∀ i < 8, ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8
      (psOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (sl st.data.dmem m) 16 (psOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ps_notSt hpre hS hlt (by omega_only [ho, hi])
  have htg := tr_keep hS.tr hS.gr hfw fun i hi => ps_notSt hpre hS hlt (by omega_only [hi])
  have hvS : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (vS m + BitVec.ofNat 64 o) =
      word st.data.dmem (vS m + BitVec.ofNat 64 o) := fun o ho => by
    rw [vS_add]; exact hfw.word (hps' (232 + o) (by omega_only [ho]))
  have hs0 : word st'.data.dmem (vS m) = word st.data.dmem (vS m) := by
    have := hvS 0 (by decide); rwa [BitVec.add_zero] at this
  have hs8 : ptrAt st'.data.dmem (vS m) = ptrAt st.data.dmem (vS m) := hvS 8 (by decide)
  have hs16 : lenAt st'.data.dmem (vS m) = lenAt st.data.dmem (vS m) := by unfold lenAt; rw [hvS 16 (by decide)]
  have hsc : capAt st'.data.dmem (vS m) = capAt st.data.dmem (vS m) := by unfold capAt; rw [hs0]
  have hsX : ∀ q, InRange (ptrAt st.data.dmem (vS m)) (capAt st.data.dmem (vS m) * 16) q →
      ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl st.data.dmem m) 16 q) := fun q h => by
    rintro (h1 | h1)
    · exact stream_notSelf hpre hS h (AddScalar.in_below (o := 16)
        (toNat_add_ofNat _ _ (by omega_only [q0])) (by decide) h1)
    · refine hS.sp q h ?_
      have := AddScalar.in_below (o := 16 * lenP m) (b := sl st.data.dmem m) (n := 16) n3 (by omega_only [n2]) h1
      exact this
  refine ⟨htg.1, htg.2, hS.vec.keep hs0 hs8 hs16 hlive (hm'.kept hwf), hs16.trans hS.len, ?_,
    (hfw.word fun i hi => self_notSt hpre hS hlt (by decide) (by omega_only [hi])).trans hS.v24,
    (hfw.word fun i hi => self_notSt hpre hS hlt (by decide) (by omega_only [hi])).trans hS.v32,
    fun i hi => ?_, hS.words.keep hfw fun p hp j hj => ?_⟩
  · rw [hs8, ← hS.el]
    refine elems_keep hfw fun i hi => hsX _ ?_
    have hle := hS.vec.le
    have hcp := hS.vec.capOk
    rw [hS.len] at hle
    exact inRange_self (by omega_only [hi, hle]) (by omega_only [hcp])
  · rw [hsc] at hi
    rw [hs8]
    exact hS.oldS.toV i hi
  · have ho := offs hp (lo := 16) (hi := 112) (by rw [wsC_fst]; decide)
    have e := B_byte hpre (o := p.1) (j := j) (by omega_only [ho, hj])
    rintro (h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
        toNat_add_ofNat _ _ (by omega_only [q0])] at h
      omega_only [h, hB, hW, h0, qW, ho, hj]
    · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
      omega_only [h, n1, n2, n3, n4, ho, hj]

end

end X86.Pilot.Round
