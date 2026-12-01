module

public import X86.Pilot.RoundAfterF
public import X86.Pilot.AddScalarCall

/-!
# `Sumcheck::round`: `grow_one`'s precondition

`point` full at the store: `grow_one`'s window (`gwR`, `gW_in`), its precondition (`callPre`), and the ranges its
frame misses (`notG`, `ps_notG`, `self_notG`, `frame_notG`, `stream_notG`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr

@[expose] public section

/-- A byte of a range misses a range apart from it. -/
theorem outA {a b q : BitVec 64} {n k : Nat} (hq : InRange a n q) (hA : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) : ¬InRange b k q := by
  obtain ⟨i, hi, rfl⟩ := in_off hq
  exact not_inRange_of_apart hA ha hb hi

/-- A byte of `blkAt`'s range is in the capacity's. -/
theorem blk_in {d : DataMem} {v p q : BitVec 64} {e : Nat} (h : InRange p (blkAt d v e) q) :
    InRange p (capAt d v * e) q := by
  unfold blkAt at h
  split at h
  · unfold InRange at h; omega
  · exact h

/-- A byte of `blkAt`'s range: the capacity nonzero. -/
theorem blk_ne {d : DataMem} {v p q : BitVec 64} {e : Nat} (h : InRange p (blkAt d v e) q) : capAt d v ≠ 0 := by
  unfold blkAt at h
  split at h
  · unfold InRange at h; omega
  · assumption

variable [AllocModel] [XHostV]

/-- `grow_one`'s window as a number. -/
theorem gwR {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) :
    (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 328) := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
  omega_only [h0]

/-- `grow_one`'s window lies in the stack window below the return address. -/
theorem gW_in {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {q : BitVec 64}
    (h : InRange (GrowOne.W d) (stack + 216) q) : InRange (W 760 m) (stack + 760) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  have hg := gwR hpre hsp
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hg, hW, h0, w0, h, this]

/-- A part of the stack window: data memory while the entry's blocks' complement is kept, not wrapping. -/
theorem winB {m : MachineData} (hpre : Pre m) {d : DataMem} (hko : KeptOut m.dmem d (Blk0 m))
    {b : BitVec 64} {n : Nat} (h1 : (W 760 m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (W 760 m).toNat + (stack + 792)) :
    Mapped d b n ∧ NoWrap b n := by
  have w0 := hpre.fN
  unfold NoWrap at w0
  have hn : NoWrap b n := by unfold NoWrap; omega_only [w0, h2]
  have hm := mapped_sub hpre.fM hpre.fN h1 h2
  refine ⟨fun i hi => hko _ ?_ (hm i hi), hn⟩
  rintro (h | h)
  · refine sOut hpre hn (fun hc => ?_) i hi h
    have := hpre.sW hc
    unfold Apart at this ⊢
    omega_only [this, h1, h2]
  · refine pOut hpre hn (fun hc => ?_) i hi h
    have := hpre.cW hc
    unfold Apart at this ⊢
    omega_only [this, h1, h2]

/-- **`grow_one`'s precondition** at the call, `point` full and as at the entry. -/
theorem callPre {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hcap : capAt st.data.dmem (selfOf m) = capP m) (hptr : ptrAt st.data.dmem (selfOf m) = ptrP m)
    (hfull : lenP m = capP m) (hrdi : reg st.data .rdi = selfOf m) (hsp : rspOf st.data = B m) :
    GrowOne.PreNN 8 16 st.data := by
  obtain ⟨hB, hW, h0, w0, wG, -, -, -, -, -, qW, -, -, -⟩ := geo hpre
  have hg := gwR hpre hsp
  have al := hpre.al
  have hqM : Mapped st.data.dmem (selfOf m) 24 := fun i hi =>
    hS.ko _ (q_notBlk hpre (by omega_only [hi])) (hpre.qM i (by omega_only [hi]))
  obtain ⟨hwM, hwN⟩ := winB hpre hS.ko (b := GrowOne.W st.data) (n := stack + 224) (by omega_only [hg, hW, h0])
    (by omega_only [hg, hW, h0])
  refine growPre hrdi hS.vecP (by rw [hcap]; exact hpre.fitP hfull) (by rw [hsp, hB]; omega_only [h0])
    (by rw [hsp, hB]; omega_only [h0, al]) hwM hwN ?_ hqM (hpre.qN.mono (by decide))
    (hpre.qG.mono (by decide) (Nat.le_refl _)) ?_ (fun hc => ?_) (hS.df.trans hpre.df)
  · unfold Apart; omega_only [hg, hW, h0, w0, wG]
  · unfold Apart; omega_only [hg, hW, h0, w0, qW]
  · rw [hcap] at hc
    rw [hcap, hptr]
    have := hpre.cW hc
    unfold Apart at this ⊢
    omega_only [this, hg, hW, h0]

omit [XHostV] in
/-- A byte of data memory before the call outside the old block, `point`'s header, the registry and `grow_one`'s
window misses its frame. -/
theorem notG {d1 d2 : DataMem} {v p0 p2 Wg : BitVec 64} {n0 n2 nW : Nat} (hM : GrowKit.Moved d1 d2 p0 n0 p2 n2 8)
    {q : BitVec 64} (hq : (d1.get? q).isSome) (h0 : ¬InRange p0 n0 q) (hv : ¬InRange v 16 q)
    (hb : ¬InRange base size q) (hw : ¬InRange Wg nW q) :
    ¬(InRange v 16 q ∨ InRange p0 n0 q ∨ InRange p2 n2 q ∨ InRange base size q ∨ InRange Wg nW q) :=
  AddScalar.out_grow hM hv h0 hq hb hw

/-- The prover state's bytes miss `point`'s header, the registry and `grow_one`'s window. -/
theorem ps_notG {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {i : Nat} (hi : i < 256) :
    ¬InRange (selfOf m) 16 (psOf m + BitVec.ofNat 64 i) ∧ ¬InRange base size (psOf m + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (psOf m + BitVec.ofNat 64 i) :=
  ⟨fun h => not_inRange_of_apart hpre.qP.symm hpre.pN hpre.qN hi (AddScalar.inRange_le h (by decide)),
    not_inRange_of_apart hpre.pG hpre.pN base_nw hi,
    fun h => out_W hpre.pW hpre.pN hpre.fN i hi (gW_in hpre hsp h)⟩

/-- `value`'s bytes miss `point`'s header, the registry and `grow_one`'s window. -/
theorem self_notG {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {i : Nat} (h1 : 16 ≤ i) (hi : i < 40) :
    ¬InRange (selfOf m) 16 (selfOf m + BitVec.ofNat 64 i) ∧ ¬InRange base size (selfOf m + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (selfOf m + BitVec.ofNat 64 i) := by
  have q0 := hpre.qN
  unfold NoWrap at q0
  refine ⟨fun h => ?_, not_inRange_of_apart hpre.qG hpre.qN base_nw hi,
    fun h => out_W hpre.qW hpre.qN hpre.fN i hi (gW_in hpre hsp h)⟩
  rw [inRange_iff (by omega_only [q0]), toNat_add_ofNat _ _ (by omega_only [q0, hi])] at h
  omega_only [h, h1]

/-- `point`'s block at the entry misses the frame. -/
theorem frameP {m : MachineData} (hpre : Pre m) : capP m ≠ 0 → Apart (ptrP m) (capP m * 16) (B m) 144 := fun hc => by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  have := hpre.cW hc
  unfold Apart at this ⊢
  omega_only [this, hB, hW, h0]

/-- A frame word's byte misses `point`'s header, the registry and `grow_one`'s window. -/
theorem frame_notG {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {o i : Nat} (ho : 16 ≤ o)
    (hi : o + i < 144) :
    ¬InRange (selfOf m) 16 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (GrowOne.W d) (stack + 216) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, q0, qW, -, -, -⟩ := geo hpre
  have hg := gwR hpre hsp
  have e := B_byte hpre hi
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by omega_only [q0]), e] at h
    omega_only [h, hB, hW, h0, w0, qW, hi]
  · rw [inRange_iff (by omega_only [b0]), e] at h
    omega_only [h, hB, hW, h0, w0, wG, hi]
  · rw [inRange_iff (by omega_only [hg, hW, h0, w0]), e, hg] at h
    omega_only [h, hB, h0, ho, hi]

/-- A byte of the stream's block at the store misses `point`'s header, the registry and `grow_one`'s window. -/
theorem stream_notG {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {st : MachineState} (hS : St m st)
    {q : BitVec 64} (hq : InRange (ptrAt st.data.dmem (vS m)) (capAt st.data.dmem (vS m) * 16) q) :
    ¬InRange (selfOf m) 16 q ∧ ¬InRange base size q ∧ ¬InRange (GrowOne.W d) (stack + 216) q := by
  have hc : capAt st.data.dmem (vS m) ≠ 0 := by intro h; unfold InRange at hq; rw [h] at hq; omega
  obtain ⟨-, -, -, o4, o5, -⟩ := hS.vec.own hc
  refine ⟨fun h => ?_, outA hq o5 o4 base_nw, fun h => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := in_off hq
    rcases hS.oldS i hi with h1 | h1
    · have hs : capS m ≠ 0 := blk_ne h1
      exact outA (blk_in h1) (hpre.qS hs).symm (hpre.vecS.own hs).2.2.2.1 hpre.qN
        (AddScalar.inRange_le h (by decide))
    · obtain ⟨j, hj, he⟩ := in_off h
      have := hpre.qM j (by omega_only [hj])
      rw [← he, h1] at this
      cases this
  · have hw := gW_in hpre hsp h
    obtain ⟨i, hi, rfl⟩ := in_off hq
    rcases hS.oldS i hi with h1 | h1
    · have hs : capS m ≠ 0 := blk_ne h1
      exact outA (blk_in h1) (hpre.sW hs) (hpre.vecS.own hs).2.2.2.1 hpre.fN
        (AddScalar.inRange_le hw (by omega_only []))
    · have := w_some hpre hw
      rw [h1] at this
      cases this

end

end X86.Pilot.Round
