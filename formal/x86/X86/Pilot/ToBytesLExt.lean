module

public import X86.Pilot.ToBytesLKit

/-!
# `write_phase`'s levels: owned blocks through `spec_extend`

`lbuf_ext`, `ldv_ext`, `lnb_ext`: an owned block, `distinct` and `nodes` through a `spec_extend` call (`PostLv`): their
bytes are none of the call's. (The first two as `ToBytesQKit`'s `qbuf_ext`, `qdv_ext`.)
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel]

/-- A byte of the window was data memory at the entry. -/
theorem lwin_some {m : MachineData} (hwin : Win G m) {a x : BitVec 64} {n : Nat}
    (ha : (Wc G m).toNat ≤ a.toNat) (hn : a.toNat + n ≤ (Wc G m).toNat + (stack + 528)) (hx : InRange a n x) :
    (m.dmem.get? x).isSome := by
  have wN := hwin.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at wN
  unfold NoWrap at wN
  rw [inRange_iff (by omega_only [wN, ha, hn])] at hx
  have := hwin.wMap (x.toNat - (Wc G m).toNat) (by rw [gc]; omega_only [wN, ha, hn, hx])
  rwa [show Wc G m + BitVec.ofNat 64 (x.toNat - (Wc G m).toNat) = x from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega_only [wN, ha, hn, hx])]; omega_only [ha, hx])]
    at this

/-- **An owned block through `spec_extend`**: still owned, its bytes kept. -/
theorem lbuf_ext {m s s' : MachineData} {ws : List (Nat × BitVec 64)} {bs bs' : List UInt8} (hwin : Win G m)
    (hM : Mid G ws m bs s) (hsp : rspOf s = B G m + BitVec.ofNat 64 8) (hdi : reg s .rdi = V G m)
    (hP : SpecExtend.PostLv s s') (hV' : VecOk G m s'.dmem bs') (hl : 0 < bs'.length) {q : BitVec 64} {n : Nat}
    (hb : Buf m s.dmem q n) (hn : 0 < n) :
    Buf m s'.dmem q n ∧ ∀ i < n, s'.dmem.get? (q + BitVec.ofNat 64 i) = s.dmem.get? (q + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hR, -, -, hS, -⟩, hLK⟩ := hP
  have hself : SpecExtend.selfOf s = V G m := hdi
  obtain ⟨hBn, hWn, hE, -, hVn⟩ := gT hwin
  have hrs : (rspOf s).toNat = (B G m).toNat + 8 := by rw [hsp]; exact toNat_add_ofNat _ _ (by omega)
  have hWS : (SpecExtend.WS s).toNat = (Wc G m).toNat := by
    unfold SpecExtend.WS
    rw [toNat_below (by omega)]
    omega
  have hfr : ∀ i < n, m.dmem.get? (q + BitVec.ofNat 64 i) = none := hb.fresh
  have hqm := hb.map
  have hqn := hb.nw
  have hc' : capW s'.dmem (V G m) ≠ 0 := by
    have := hV'.hdr.lenle
    have := hV'.len
    omega
  have hcO := hR.capOk
  rw [hself] at hcO
  have hold : ∀ i < n, ¬SpecExtend.Old s (q + BitVec.ofNat 64 i) := fun i hi h => by
    unfold SpecExtend.Old SpecExtend.ptrOf oszW at h
    rw [hself] at h
    split at h
    · unfold InRange at h
      omega
    · rename_i hc
      obtain ⟨-, -, -, hpn, -⟩ := hM.vec.hdr.own hc
      rw [Nat.mul_one] at hpn h
      exact not_inRange_of_apart (hb.out hc) hqn hpn hi h
  have hnew : ∀ i < n, ¬InRange (ptrW s'.dmem (V G m)) (capW s'.dmem (V G m) * 1) (q + BitVec.ofNat 64 i) :=
    fun i hi h => by
      obtain ⟨j, hj, hx⟩ := of_inRange h
      have hf := hR.fresh j
      rw [hself, ← hx] at hf
      have hnone := hf hj (by
        have := hold i hi
        unfold SpecExtend.Old SpecExtend.ptrOf at this
        rwa [hself] at this)
      have := hqm i hi
      rw [hnone] at this
      exact absurd this (by decide)
  have hnot : ∀ i < n, ¬SpecExtend.Chg s s'.dmem (q + BitVec.ofNat 64 i) := by
    intro i hi h
    have hf := hfr i hi
    unfold SpecExtend.Chg at h
    rw [hself] at h
    rcases h with h | h | h | h | h
    · have := lwin_some hwin (a := V G m) (n := 24) (by omega) (by omega) h
      rw [hf] at this
      exact absurd this (by decide)
    · exact hold i hi h
    · exact hnew i hi h
    · exact not_inRange_of_apart hb.reg hqn base_nw hi h
    · have := lwin_some hwin (a := SpecExtend.WS s) (n := stack + 248) (by omega) (by omega) h
      rw [hf] at this
      exact absurd this (by decide)
  have hget : ∀ i < n, s'.dmem.get? (q + BitVec.ofNat 64 i) = s.dmem.get? (q + BitVec.ofNat 64 i) :=
    fun i hi => hS _ (hnot i hi)
  refine ⟨⟨hb.nz, ?_, fun i hi => by rw [hget i hi]; exact hqm i hi, hqn, hb.reg, hfr, fun _ => ?_⟩, hget⟩
  · rw [hLK q (fun hc0 h0 => ?_) (fun h0 => ?_)]
    · exact hb.lv
    · apply hold 0 hn
      unfold SpecExtend.Old oszW
      unfold SpecExtend.capOf at hc0
      rw [BitVec.add_zero, h0]
      simp only [hc0, ↓reduceIte, InRange, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_one]
      omega
    · apply hnew 0 hn
      rw [hself] at h0
      rw [BitVec.add_zero, ← h0]
      simp only [InRange, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_one]
      omega
  · refine apart_out hqn hn (by omega) fun j hj hin => ?_
    obtain ⟨i, hi, hx⟩ := of_inRange hin
    apply hnew i hi
    rw [← hx]
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`distinct` through `spec_extend`.** -/
theorem ldv_ext {m s s' : MachineData} {ws : List (Nat × BitVec 64)} {bs bs' : List UInt8} (hwin : Win G m)
    (hM : Mid G ws m bs s) (hsp : rspOf s = B G m + BitVec.ofNat 64 8) (hdi : reg s .rdi = V G m)
    (hP : SpecExtend.PostLv s s') (hV' : VecOk G m s'.dmem bs') (hl : 0 < bs'.length) {p : Nat} {c q : BitVec 64}
    {dl : List Nat} (hd : DV m p c q dl s.dmem) : DV m p c q dl s'.dmem := by
  refine ⟨hd.le, hd.cap, fun hc => (lbuf_ext hwin hM hsp hdi hP hV' hl (hd.buf hc) (by omega)).1, fun j hj => ?_⟩
  have hle := hd.le
  have hc : c.toNat ≠ 0 := by omega
  have hg := (lbuf_ext hwin hM hsp hdi hP hV' hl (hd.buf hc) (by omega)).2
  rw [← hd.el j hj]
  exact word_congr fun t ht => by rw [← add_ofNat_add]; exact hg _ (by omega)

/-- **An owned block through writes** of bytes that were data memory at the entry, off the header and the
registry. -/
theorem qbuf_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ x, X x → (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧ ¬InRange base size x)
    (hvn : NoWrap (V G m) 24) {q : BitVec 64} {n : Nat} (hb : Buf m d q n) :
    Buf m d' q n ∧ ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i) := by
  have hget : ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i) := fun i hi =>
    hf _ fun hx => by
      have := (hX _ hx).1
      rw [hb.fresh i hi] at this
      exact absurd this (by decide)
  have hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => (hX _ hx).2.2 (inRange_add base_nw hi)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by
      rw [← add_ofNat_add]
      exact fun hx => (hX _ hx).2.1 (inRange_add hvn (by omega))
  have hc : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW
    rw [this]
  have hp : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  refine ⟨⟨hb.nz, by rw [MallocKit.live_eq hf hg q]; exact hb.lv, fun i hi => by rw [hget i hi]; exact hb.map i hi,
    hb.nw, hb.reg, hb.fresh, fun h => by rw [hc, hp] at *; exact hb.out h⟩, hget⟩

/-- **`distinct` through writes** of bytes that were data memory at the entry, off the header and the registry. -/
theorem qdv_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ x, X x → (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧ ¬InRange base size x)
    (hvn : NoWrap (V G m) 24) {p : Nat} {c q : BitVec 64} {dl : List Nat} (hd : DV m p c q dl d) :
    DV m p c q dl d' := by
  refine ⟨hd.le, hd.cap, fun hc => (qbuf_keep hf hX hvn (hd.buf hc)).1, fun j hj => ?_⟩
  have hle := hd.le
  have hc : c.toNat ≠ 0 := by omega
  have hg := (qbuf_keep hf hX hvn (hd.buf hc)).2
  rw [← hd.el j hj]
  exact word_congr fun t ht => by rw [← add_ofNat_add]; exact hg _ (by omega)

/-- **`distinct` through a walk** writing region 0 only, as `Mid.walk0`. -/
theorem qdv_walk0 [Labels] {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} (h : Win G m)
    (hM : Mid G ws m bs d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B G m, 288))
    (hl : limOk lim = true) {p : Nat} {c q : BitVec 64} {dl : List Nat} (hd : DV m p c q dl d.dmem) :
    DV m p c q dl st.data.dmem := by
  have hf := frR hm hwf hw (r := 0) hr (List.all_eq_true.mpr fun p hp => by
    simp only [beq_iff_eq]
    exact (limOk_mem hl hp).1)
  refine qdv_keep hf (fun x ⟨p, hp, h1, h2⟩ => ?_) hM.vec.hdr.sNw hd
  obtain ⟨-, l1, l2, l3⟩ := limOk_mem hl hp
  exact (inWinT h (by omega) (by omega) (by omega)).2

/-- **`nodes` through `spec_extend`.** -/
theorem lnb_ext {m s s' : MachineData} {ws : List (Nat × BitVec 64)} {bs bs' : List UInt8} (hwin : Win G m)
    (hM : Mid G ws m bs s) (hsp : rspOf s = B G m + BitVec.ofNat 64 8) (hdi : reg s .rdi = V G m)
    (hP : SpecExtend.PostLv s s') (hV' : VecOk G m s'.dmem bs') (hl : 0 < bs'.length) {nb : BitVec 64} {n : Nat}
    {es : List (Nat × List UInt8)} {r : Nat} {rest : List (Nat × List UInt8)} (hn : NB m nb n es r rest s.dmem)
    (hn0 : 0 < n) : NB m nb n es r rest s'.dmem := by
  obtain ⟨hb, hg⟩ := lbuf_ext hwin hM hsp hdi hP hV' hl hn.buf (by omega)
  have hle := hn.le
  have hrn := hn.rn
  have hnode : ∀ t < n, ∀ v, NodeAt s.dmem (nb + BitVec.ofNat 64 (40 * t)) v →
      NodeAt s'.dmem (nb + BitVec.ofNat 64 (40 * t)) v := fun t ht v hv =>
    ⟨by rw [← hv.key]; exact word_congr fun i hi => by rw [← add_ofNat_add]; exact hg _ (by omega),
      by
        rw [← hv.sib]
        unfold bytesOf
        exact List.map_congr_left fun i hi => by
          have := List.mem_range.mp hi
          rw [← add_ofNat_add, ← add_ofNat_add, hg _ (by omega)]⟩
  exact ⟨hb, hle, hrn, fun t ht => hnode t (by omega) _ (hn.el t ht), fun t h1 h2 => hnode t h2 _ (hn.tl t h1 h2)⟩

end

end

end X86.Pilot.ToBytes
