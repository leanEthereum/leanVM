module

public import X86.Pilot.RoundArp

/-!
# `Sumcheck::round`: back from `add_round_poly`

`add_round_poly`'s frame misses the frame's words and the prover state's first 24 bytes (`notFr`); its
postcondition as `Mid m (t1 m)` (`arpMid`); the call (`arpStep`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model.Keccak

@[expose] public section

variable [AllocModel] [XHostV]

/-- The stream's header and block at the call, as at the entry. -/
structure ArpHdr (m : MachineData) (st : MachineState) : Prop where
  s : RoundPoly.selfOf st.data = psOf m
  v : RoundPoly.vOf st.data = vS m
  cap : RoundPoly.capM st.data = capS m
  ptr : RoundPoly.ptrM st.data = ptrS m
  len : RoundPoly.lenM st.data = lenS m
  blk : RoundPoly.blkM st.data = blkS m
  n3 : RoundPoly.nOf st.data = 3

theorem arpHdr {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : Arp m st) : ArpHdr m st := by
  have hs : RoundPoly.selfOf st.data = psOf m := hA.rdi
  have hvv : RoundPoly.vOf st.data = vS m := by unfold RoundPoly.vOf vS; rw [hs]
  obtain ⟨h0', h8', h16'⟩ := hdrW hpre hA.fr
  have hc : capAt st.data.dmem (vS m) = capS m := by unfold capS capAt; rw [h0']
  exact ⟨hs, hvv, by unfold RoundPoly.capM; rw [hvv, hc], by unfold RoundPoly.ptrM; rw [hvv, h8'],
    by unfold RoundPoly.lenM; rw [hvv, h16'], by unfold RoundPoly.blkM blkS blkAt; rw [hvv, hc]; rfl,
    by unfold RoundPoly.nOf; rw [hA.rdx]; rfl⟩

/-- A byte outside the state's last 232 bytes, the stream's block, the registry and the stack below `B`, data memory
at the call, misses `add_round_poly`'s frame. -/
theorem notFr {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : Arp m st) {q : BitVec 64}
    (h1 : ¬InRange (psOf m + BitVec.ofNat 64 24) 232 q) (h2 : capS m ≠ 0 → ¬InRange (ptrS m) (capS m * 16) q)
    (h3 : ¬InRange base size q) (h4 : ¬InRange (W 760 m) (stack + 648) q) (h5 : (st.data.dmem.get? q).isSome) :
    ¬RoundPoly.Fr st.data q := by
  have hH := arpHdr hpre hA
  rintro (h | h | h | h | h)
  · rw [hH.s] at h; exact h1 h
  · rw [hH.ptr, hH.blk] at h
    unfold blkS blkAt at h
    split at h
    · unfold InRange at h; omega
    · next hc => exact h2 hc h
  · exact h3 h
  · rw [w648 hpre hA.rsp] at h; exact h4 h
  · rw [h] at h5; cases h5

/-- A frame byte past the return slot misses `add_round_poly`'s frame. -/
theorem frame_notFr {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : Arp m st) {o j : Nat} (ho : 8 ≤ o)
    (h : o + j < 144) : ¬RoundPoly.Fr st.data (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, -, -, -, -, -⟩ := geo hpre
  have e := B_byte hpre h
  obtain ⟨hBm, -⟩ := frame_ok hpre
  refine notFr hpre hA ?_ (fun hc hin => ?_) ?_ ?_ ?_
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [p0])]; omega_only [p0]),
      toNat_add_ofNat _ _ (by omega_only [p0]), e]
    omega_only [hB, hW, h0, pW, h]
  · obtain ⟨-, -, -, o4, -, -⟩ := hpre.vecS.own hc
    have a := hpre.sW hc
    unfold Apart at a
    have o4' : (ptrS m).toNat + capS m * 16 ≤ 2 ^ 64 := o4
    rw [inRange_iff o4', e] at hin
    omega_only [hin, a, hB, hW, h0, h]
  · rw [inRange_iff b0, e]; omega_only [hB, hW, h0, wG, h]
  · rw [inRange_iff (by omega_only [hW, h0, w0]), e]; omega_only [hB, hW, h0, ho]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hBm.of_kept hA.cf.kept _ h

/-- A byte of the prover state's first 24 misses `add_round_poly`'s frame. -/
theorem ps_notFr {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : Arp m st) {i : Nat} (hi : i < 24) :
    ¬RoundPoly.Fr st.data (psOf m + BitVec.ofNat 64 i) := by
  obtain ⟨-, hW, h0, w0, wG, b0, p0, pW, pG, -, -, -, -, -⟩ := geo hpre
  have e : (psOf m + BitVec.ofNat 64 i).toNat = (psOf m).toNat + i := toNat_add_ofNat _ _ (by omega_only [p0, hi])
  refine notFr hpre hA ?_ (fun hc hin => ?_) ?_ ?_ (hpre.pM.of_kept hA.cf.kept i (by omega_only [hi]))
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [p0])]; omega_only [p0]),
      toNat_add_ofNat _ _ (by omega_only [p0]), e]
    omega_only [hi]
  · obtain ⟨-, -, -, o4, -, -⟩ := hpre.vecS.own hc
    exact not_inRange_of_apart (hpre.sP hc).symm hpre.pN o4 (by omega_only [hi]) hin
  · rw [inRange_iff b0, e]; omega_only [pG, hi]
  · rw [inRange_iff (by omega_only [hW, h0, w0]), e]; omega_only [hW, h0, pW, hi]

/-- **Back from `add_round_poly`**: `Mid m (t1 m)`, `ps` still in R14. -/
theorem arpMid {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hA : Arp m st)
    (hsp : rspOf st'.data = rspOf st.data + 8#64) (hq : RoundPoly.Post st.data st'.data) :
    reg st'.data .r14 = psOf m ∧ Mid m (t1 m) st' := by
  have hH := arpHdr hpre hA
  obtain ⟨htr, hV, hlen2, hel2, hold, hlk, hfr2, hcs, hko, hdf⟩ := hq
  have hf := hA.fr
  have hk := hA.cf.kept
  have hlive : ∀ q, live st.data.dmem q = live m.dmem q :=
    GrowKit.live_of_same hf fun i hi => out_W hpre.fG.symm base_nw hpre.fN i hi
  have hnb : ∀ q, st.data.dmem.get? q = none → m.dmem.get? q = none := fun q h =>
    none_back1 (fun q h => w_some hpre h) hf hk h
  have hd := doneL_eq hA
  have hsl : (sent m).length = 2 := rfl
  have ht : TEq (RoundPoly.t0 st.data) (t0 m) := by
    unfold RoundPoly.t0
    rw [hH.s]
    exact teq_tOf fun o ho => psW hpre hf (by omega_only [ho])
  rw [hH.s, hH.n3, hd] at htr
  rw [hH.v] at hV hlen2 hel2
  rw [hH.n3, hd, hH.len, hsl] at hlen2 hel2
  have hys : RoundPoly.ysOf st.data = ysS m := by
    unfold RoundPoly.ysOf ysS
    rw [hH.ptr, hH.len]
    refine elems_keep hf fun i hi hin => ?_
    have hle := hpre.vecS.le
    by_cases hc : capS m = 0
    · unfold lenS capS at *; omega
    · have hcap := hpre.vecS.capOk
      refine blkS_out hpre ?_ hc hin
      unfold lenS capS at *
      unfold InRange
      rw [BitVec.add_comm (ptrS m), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega_only [hi, hle, hcap])]
      omega_only [hi, hle]
  refine ⟨(hcs _ rfl).trans hA.r14, (hcs _ rfl).trans hA.rbx, (hcs _ rfl).trans hA.r12, by rw [hsp, hA.rsp],
    hA.cf.words.keep hfr2 fun p hp j hj => frame_notFr hpre hA ?_ ?_, hdf.trans hA.cf.df,
    (ht.observeAll (sent m)).tAt htr, ?_, hV, hlen2, by rw [hel2, hys], fun i hi => ?_, fun q hq hb => ?_, ?_,
    fun q hq h => hko q (by rw [hH.ptr, hH.blk]; exact hq) (hk q h)⟩
  · exact (offs hp (lo := 8) (hi := 112) (by rw [wsC_fst]; decide)).1
  · have := (offs hp (lo := 8) (hi := 112) (by rw [wsC_fst]; decide)).2; omega_only [this, hj]
  · rw [hfr2.word (a := psOf m) fun i hi => ps_notFr hpre hA (by omega_only [hi]), ← BitVec.add_zero (psOf m),
      psW hpre hf (by decide), BitVec.add_zero]
    exact hpre.ground
  · unfold RoundPoly.Old at hold
    rw [hH.v, hH.ptr, hH.blk] at hold
    rcases hold i hi with h | h
    · exact .inl h
    · exact .inr (hnb _ h)
  · unfold RoundPoly.LiveKeep at hlk
    rw [hH.ptr, hH.blk] at hlk
    exact (hlk q (hk q hq) hb).trans (hlive q)
  · refine (hf.trans hfr2).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inl h)))
    · rw [hH.s] at h
      exact .inl (AddScalar.in_below (o := 24) (toNat_add_ofNat _ _ (by
        have := hpre.pN; unfold NoWrap at this; omega_only [this])) (by decide) h)
    · rw [hH.ptr, hH.blk] at h; exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rw [w648 hpre hA.rsp] at h; exact .inr (.inr (.inr (.inl (AddScalar.inRange_le h (by omega_only [])))))
    · exact .inr (.inr (.inr (.inr (hnb _ h))))

end

end X86.Pilot.Round
