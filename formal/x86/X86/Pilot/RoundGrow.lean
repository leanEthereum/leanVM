module

public import X86.Pilot.RoundEval
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: the store's point

`St`: at the store, relative to the entry. `Mid.mem3`: `Mid` through writes that may also touch the `Sumcheck`, as
the contract's frame `Fr`.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (keep_of)

@[expose] public section

variable [AllocModel] [XHostV]

/-- After `value` is written: `point` and the stream, relative to the entry. -/
structure St (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (lenP m)
  r14 : reg st.data .r14 = ch0 m
  r15 : reg st.data .r15 = ch1 m
  words : WordsAt st.data.dmem (B m) (wsC m)
  df : st.data.df = m.df
  v24 : word st.data.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64
  v32 : word st.data.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64
  vecP : VecAt st.data.dmem (selfOf m) 16
  lenQ : lenAt st.data.dmem (selfOf m) = lenP m
  xs : elems st.data.dmem (ptrAt st.data.dmem (selfOf m)) 2 (lenP m) = ysP m
  oldP : OldV m st.data.dmem (selfOf m)
  sp : ∀ q, InRange (ptrAt st.data.dmem (vS m)) (capAt st.data.dmem (vS m) * 16) q →
    ¬InRange (ptrAt st.data.dmem (selfOf m)) (capAt st.data.dmem (selfOf m) * 16) q
  tr : TAt st.data.dmem (psOf m) (t2 m)
  gr : word st.data.dmem (psOf m) = 0
  vec : VecAt st.data.dmem (vS m) 16
  len : lenAt st.data.dmem (vS m) = lenS m + 2
  el : elems st.data.dmem (ptrAt st.data.dmem (vS m)) 2 (lenS m + 2) = ysS m ++ sent m
  oldS : OldS m st.data.dmem
  live : LiveK m st.data.dmem
  fr : SameOutside m.dmem st.data.dmem (Fr m)
  ko : KeptOut m.dmem st.data.dmem (Blk0 m)

/-- The `Sumcheck`'s bytes are in neither of the entry's blocks. -/
theorem q_notBlk {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 40) :
    ¬Blk0 m (selfOf m + BitVec.ofNat 64 i) := by
  rintro (h | h)
  · exact sOut hpre hpre.qN (fun hc => (hpre.qS hc).symm) i hi h
  · exact pOut hpre hpre.qN hpre.cQ i hi h

/-- The `Sumcheck`'s bytes miss `Mid`'s frame. -/
theorem q_notFrA {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 40) :
    ¬FrA m (selfOf m + BitVec.ofNat 64 i) := by
  rintro (h | h | h | h | h)
  · exact not_inRange_of_apart hpre.qP hpre.qN hpre.pN hi h
  · exact sOut hpre hpre.qN (fun hc => (hpre.qS hc).symm) i hi h
  · exact not_inRange_of_apart hpre.qG hpre.qN base_nw hi h
  · exact out_W hpre.qW hpre.qN hpre.fN i hi h
  · have := hpre.qM i hi; rw [h] at this; cases this

omit [XHostV] in
theorem VecAt.keep' {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v) (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) =
      live d (ptrAt d v)) (hM : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hM h0, o4, o5, o6⟩

/-- **`Mid` through writes** to the prover state's first 232 bytes, the stack below the frame's words and the
`Sumcheck`, as the contract's frame. -/
theorem Mid.mem3 {m : MachineData} (hpre : Pre m) {t : T} {st : MachineState} (hM : Mid m t st) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → InRange (psOf m) 232 q ∨ InRange (W 760 m) (stack + 656) q ∨ InRange (selfOf m) 40 q)
    (hk : Kept st.data.dmem d') :
    WordsAt d' (B m) (wsC m) ∧ VecAt d' (vS m) 16 ∧ lenAt d' (vS m) = lenS m + 2 ∧
      elems d' (ptrAt d' (vS m)) 2 (lenS m + 2) = ysS m ++ sent m ∧ OldS m d' ∧ LiveS m d' ∧
      SameOutside m.dmem d' (Fr m) ∧ KeptOut m.dmem d' (InRange (ptrS m) (blkS m)) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, q0, qW, qG, qP, hv⟩ := geo hpre
  have hXp : ∀ o, o + 8 ≤ 24 → ∀ i < 8, ¬X (vS m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o ho i hi hx
    have e : (vS m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (psOf m).toNat + (232 + o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hv, p0, ho, hi]), hv]
      omega_only []
    rcases hX _ hx with h | h | h
    · rw [inRange_iff (by omega_only [p0]), e] at h; omega_only [h, ho, hi]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h; omega_only [h, hW, h0, pW, ho, hi]
    · rw [inRange_iff q0, e] at h; omega_only [h, qP, ho, hi]
  have hv0 : word d' (vS m) = word st.data.dmem (vS m) := hf.word fun i hi => by
    have := hXp 0 (by decide) i hi; rwa [BitVec.add_zero] at this
  have hv8 : ptrAt d' (vS m) = ptrAt st.data.dmem (vS m) := hf.word (hXp 8 (by decide))
  have hv16 : lenAt d' (vS m) = lenAt st.data.dmem (vS m) := by
    unfold lenAt; rw [hf.word (hXp 16 (by decide))]
  have hcap : capAt d' (vS m) = capAt st.data.dmem (vS m) := by unfold capAt; rw [hv0]
  have hlv : ∀ q, AllocModel.live d' q = AllocModel.live st.data.dmem q := GrowKit.live_of_same hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
    rcases hX _ hx with h | h | h
    · rw [inRange_iff (by omega_only [p0]), e] at h; omega_only [h, pG, hi]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h; omega_only [h, hW, h0, wG, hi]
    · rw [inRange_iff q0, e] at h; omega_only [h, qG, hi]
  have hXd : ∀ q, X q → (m.dmem.get? q).isSome ∧ ¬Blk0 m q := by
    intro q hx
    rcases hX q hx with h | h | h
    · obtain ⟨i, hi, rfl⟩ := in_off h
      exact ⟨hpre.pM i (by omega_only [hi]), ps_notBlk hpre (by omega_only [hi])⟩
    · obtain ⟨i, hi, rfl⟩ := in_off h
      exact ⟨hpre.fM i (by omega_only [hi]), w_notBlk hpre (by omega_only [hi])⟩
    · obtain ⟨i, hi, rfl⟩ := in_off h
      exact ⟨hpre.qM i hi, q_notBlk hpre hi⟩
  refine ⟨hM.words.keep hf fun p hp j hj hx => ?_, hM.vec.keep hv0 hv8 hv16 hlv hk, by rw [hv16]; exact hM.len, ?_,
    fun i hi => ?_, fun q hq hb => (hlv q).trans (hM.live q hq hb), ?_, hM.ko.trans hk⟩
  · have ho := offs hp (lo := 16) (hi := 112) (by rw [wsC_fst]; decide)
    have e := B_byte hpre (o := p.1) (j := j) (by omega_only [ho, hj])
    rcases hX _ hx with h | h | h
    · rw [inRange_iff (by omega_only [p0]), e] at h; omega_only [h, hB, hW, h0, pW, ho, hj]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h; omega_only [h, hB, hW, h0, ho, hj]
    · rw [inRange_iff q0, e] at h; omega_only [h, hB, hW, h0, qW, ho, hj]
  · rw [hv8, ← hM.el]
    refine elems_keep hf fun i hi hx => ?_
    obtain ⟨hs, hb⟩ := hXd _ hx
    refine curOutV hM.old.toV hs hb ?_
    have hle := hM.vec.le
    have hcp := hM.vec.capOk
    rw [hM.len] at hle
    unfold InRange
    rw [BitVec.add_comm (ptrAt st.data.dmem (vS m)), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_only [hi, hle, hcp])]
    omega_only [hi, hle]
  · rw [hcap] at hi
    rw [hv8]
    exact hM.old i hi
  · refine (hM.fr.trans hf).mono fun q h => ?_
    rcases h with (h | h | h | h | h) | hx
    · exact .inl h
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · rcases hX q hx with h | h | h
      · exact .inl (AddScalar.inRange_le h (by decide))
      · exact .inr (.inr (.inr (.inr (.inl (AddScalar.inRange_le h (by omega_only []))))))
      · exact .inr (.inl h)

end

end X86.Pilot.Round
