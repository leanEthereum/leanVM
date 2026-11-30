module

public import X86.Pilot.ToBytes2
public import X86.Pilot.SpecExtendLvMc

/-!
# `AggregateClaims::to_bytes` with the registry kept: the kit

`Lv m d`: every entry of the registry at a byte of data memory at the entry `m` is as at the entry. `MidL`: `Mid` with
`Lv`, through a walk in region 0 (`MidL.walk`), a change missing the registry (`MidL.step`), a call to `spec_extend`
(`extCallL`, by `SpecExtend.PostLv`: the old pointer's entry kept when the capacity is zero, the old buffer's and the
new buffer's bytes not data memory at the entry) and a call to `grow_one` (`growCallL`, by `Moved`).
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- Every entry of the registry at a byte of data memory at the entry as it was. -/
def Lv (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- `Post`, and every entry of the registry at a byte of data memory at the entry kept. -/
def PostLv (m m' : MachineData) : Prop :=
  Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

/-- `Mid`, and `Lv`. -/
structure MidL (m : MachineData) (bs : List UInt8) (d : MachineData) : Prop extends Mid m bs d where
  lv : Lv m d.dmem

/-- **`MidL` through a walk** writing only region 0 below the return address, off the header and the caller's
words. -/
theorem MidL.walk [Labels] {m d : MachineData} {bs : List UInt8} (h : Pre m) (hM : MidL m bs d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B m, 192))
    (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 184)) = true)
    (hav : wordsAvoid (ws m ++ hdrW) 0 192 lim = true) : MidL m bs st.data := by
  refine ⟨hM.toMid.walk h hm hwf hw hr hl hav, fun q hq => ?_⟩
  have hl0 : lim.all (fun p => p.1 == 0) = true := List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hf := frR hm hwf hw hr hl0
  obtain ⟨hW, hB, hE, -⟩ := geo h
  obtain ⟨-, fN, fG⟩ := frame_ok h (Kept.refl m.dmem)
  have h0 := h.sp
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at fN b0
  unfold Apart at fG
  refine (live_eq hf (fun j hj hx => ?_) q).trans (hM.lv q hq)
  obtain ⟨p, hp, h1, h2⟩ := hx
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- **`MidL` through a change inside `Xc`** keeping the registry. -/
theorem MidL.step {m d d' : MachineData} {bs bs' : List UInt8} (h : Pre m) (hM : MidL m bs d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Xc m q) (hk : Kept m.dmem d'.dmem)
    (hdf : d'.df = m.df) (hv : VecOk m d'.dmem bs') (hl : ∀ q, live d'.dmem q = live d.dmem q) : MidL m bs' d' :=
  ⟨hM.toMid.step h hf hX hk hdf hv, fun q hq => (hl q).trans (hM.lv q hq)⟩

end

section
variable [AllocModel] [XHost]

/-- **A call to `spec_extend`** at the frame's base, `self` the frame's vector, the slice data memory at the entry and
apart from the callee's window, the header and the registry: the vector holds the slice's bytes appended. -/
theorem extCallL {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {bs : List UInt8} (hpre : Pre m) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    (hpc : Stop.Ok env k st (.call seL i)) (hM : MidL m bs st.data) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st.data .rdi = V m) {src : BitVec 64} {n : Nat} (hsi : reg st.data .rsi = src)
    (hdx : reg st.data .rdx = src + BitVec.ofNat 64 n) (hn : 0 < n) (hsM : Mapped m.dmem src n)
    (hsN : NoWrap src n) (hsW : Apart src n (Wc m) (stack + 256)) (hsV : Apart src n (V m) 24)
    (hsG : Apart src n base size) (hlen : bs.length + n ≤ 2 ^ 60)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      MidL m (bs ++ bytesOf st.data.dmem src n) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  have hM0 := hM.toMid
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hM0.cf.kept
  have hV := hM0.vec
  have hd := hV.hdr
  have hL := hV.len
  have hrsp : (rspOf st.data).toNat = (B m).toNat + 8 := by rw [hsp]; exact bN hpre (by decide)
  have hWS : SpecExtend.WS st.data = Wc m := by
    unfold SpecExtend.WS
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : SpecExtend.selfOf st.data = V m := hdi
  have hsrc : SpecExtend.srcOf st.data = src := hsi
  have hnB : SpecExtend.nOf st.data = n := by
    unfold SpecExtend.nOf SpecExtend.nB
    rw [hdx, hsi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hlenO : SpecExtend.lenOf st.data = bs.length := by unfold SpecExtend.lenOf; rw [hself, hL]
  have hcapO : SpecExtend.capOf st.data = capW st.data.dmem (V m) := by unfold SpecExtend.capOf; rw [hself]
  have hP : SpecExtend.Pre st.data := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, by rw [hWS]; exact (hpre.wMap.mono (by omega)).of_kept hk,
      by rw [hWS]; exact hpre.wNw.mono (by omega), by rw [hWS]; exact hpre.wG.mono (by omega) (Nat.le_refl _),
      by rw [hWS, hself]; exact hd, by rw [hsrc, hnB]; exact hsM.of_kept hk, by rw [hsrc, hnB]; exact hsN,
      by rw [hsrc, hnB, hWS]; exact hsW, by rw [hsrc, hnB, hself]; exact hsV, by rw [hsrc, hnB]; exact hsG,
      fun hc => ?_, fun hlt => ?_, hM0.cf.df.trans hpre.df⟩
    · rw [hcapO] at hc
      obtain ⟨-, -, -, hnw, -, -, -⟩ := hd.own hc
      rw [hsrc, hnB, hcapO]
      unfold SpecExtend.ptrOf
      rw [hself]
      exact (fresh_apart hV.fresh (by rwa [Nat.mul_one] at hnw) hsM (Nat.pos_of_ne_zero hc) hn).symm.mono
        (Nat.le_refl _) (by omega)
    · rw [hcapO, hlenO, hnB] at hlt ⊢
      exact ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩
  refine call_leaf hpc hse hP fun st' hpc' hsp' hQ => ?_
  obtain ⟨⟨hR, hlw, hby, hfr, hsv⟩, hLK⟩ := hQ
  unfold SpecExtend.Chg SpecExtend.Old SpecExtend.ptrOf at hfr
  rw [hself, hnB] at hR
  rw [hself, hlenO, hnB] at hlw
  rw [hself, hlenO, hnB, hsrc] at hby
  rw [hself, hWS] at hfr
  unfold SpecExtend.Old SpecExtend.ptrOf at hsv
  rw [hself] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hfr' : ∀ i < capW st'.data.dmem (V m),
      m.dmem.get? (ptrW st'.data.dmem (V m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hR.fresh i (by omega) hn'
  have hlen' : lenW st'.data.dmem (V m) = bs.length + n := by
    unfold lenW
    rw [hlw, BitVec.toNat_ofNat]
    omega
  have hroom := hR.room
  rw [hL] at hroom
  have hv' : VecOk m st'.data.dmem (bs ++ bytesOf st.data.dmem src n) := by
    refine vecOk_of hpre hV hk' hlen' (by omega) (by have := hR.capOk; omega) (fun hc => ?_) hfr'
      (by rw [List.length_append, bytesOf_length]) ?_
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hR.buf hc
      simp only [Nat.mul_one] at a2 a3 a4 a5
      exact ⟨a1, a5, a3, a2, a4⟩
    · have hkeep : bytesOf st'.data.dmem (ptrW st'.data.dmem (V m)) bs.length =
          bytesOf st.data.dmem (ptrW st.data.dmem (V m)) bs.length := by
        unfold bytesOf
        exact List.map_congr_left fun j hj => by
          rw [hR.keep j (by rw [hL, Nat.mul_one]; exact List.mem_range.mp hj)]
      rw [bytesOf_append, hby, hkeep, hV.bytes]
  have hlv : Lv m st'.data.dmem := fun q hq => by
    refine (hLK q (fun hc e => ?_) (fun e => ?_)).trans (hM.lv q hq)
    · rw [hcapO] at hc
      unfold SpecExtend.ptrOf at e
      rw [hself] at e
      have h0 := hV.fresh 0 (Nat.pos_of_ne_zero hc)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
    · rw [hself] at e
      have h0 := hfr' 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
  refine cont st' hpc' ?_ ⟨?_, hlv⟩ hsv.1
  · rw [hsp', hsp, BitVec.add_assoc]
    rfl
  · refine hM0.step hpre hfr (fun q hq => ?_) hk' (hsv.2.2.trans (hM0.cf.df)) hv'
    rcases hq with hq | hq | hq | hq | hq
    · exact hdr_xc hpre hq
    · exact .inr (.inr (old_none hV hq))
    · exact .inr (.inr (none_of_in hfr' (by rwa [Nat.mul_one] at hq)))
    · exact .inr (.inl hq)
    · exact .inl (hq.mono (by omega))


/-- **A call to `grow_one`** at the frame's base on the frame's full vector: room for one more byte. -/
theorem growCallL {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {bs : List UInt8} (hpre : Pre m)
    (hgo : Spec (Labels.label goL) (GrowNNInline.Pre 1 1 GrowNNOne4.nc) (GrowNNInline.Post 1 1 GrowNNOne4.nc))
    (hpc : Stop.Ok env k st (.call goL i)) (hM : MidL m bs st.data) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st.data .rdi = V m) (hfull : capW st.data.dmem (V m) = bs.length) (hlen : bs.length + 1 ≤ 2 ^ 60)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      MidL m bs st'.data → bs.length < capW st'.data.dmem (V m) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      SameOutside st.data.dmem st'.data.dmem (Xc m) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  have hM0 := hM.toMid
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hM0.cf.kept
  have hV := hM0.vec
  have hd := hV.hdr
  have hL := hV.len
  have wN := hpre.wNw
  have wG := hpre.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at wN b0
  unfold Apart at wG
  simp only [Nat.reducePow, ← Nat.add_assoc] at wN wG b0
  have hrsp : (rspOf st.data).toNat = (B m).toNat + 8 := by rw [hsp]; exact bN hpre (by decide)
  have hGW : (GrowNNInline.W st.data).toNat = (Wc m).toNat + 168 := by
    unfold GrowNNInline.W
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : GrowNNInline.selfOf st.data = V m := hdi
  have hcap : GrowNNInline.capOf st.data = capW st.data.dmem (V m) := by unfold GrowNNInline.capOf; rw [hself]; rfl
  have hptr : GrowNNInline.ptrOf st.data = ptrW st.data.dmem (V m) := by unfold GrowNNInline.ptrOf; rw [hself]; rfl
  have hosz : GrowNNInline.osz 1 st.data = oszW 1 st.data.dmem (V m) := by
    unfold GrowNNInline.osz oszW
    rw [hcap]
  have hnc : GrowNNOne4.nc st.data = max 8 (2 * bs.length) := by unfold GrowNNOne4.nc; rw [hcap, hfull]
  have e := vN hpre
  have apW : ∀ {x : BitVec 64} {n : Nat}, Apart x n (Wc m) (stack + 256) →
      Apart x n (GrowNNInline.W st.data) (stack + 88) := fun ha => by
    unfold Apart at ha ⊢
    rw [hGW]
    omega
  have hP : GrowNNInline.Pre 1 1 GrowNNOne4.nc st.data := by
    obtain ⟨wm, wn⟩ := part_ok hpre.wMap hpre.wNw hk (b := GrowNNInline.W st.data) (n := stack + 88) (by omega)
      (by omega)
    refine ⟨by rw [hcap]; exact hd.capOk, by rw [hnc, Nat.mul_one]; exact Nat.max_le.mpr ⟨by omega, by omega⟩,
      by rw [hrsp]; omega, wm, wn, by unfold Apart; rw [hGW]; omega,
      by rw [hself]; exact ((hdr_mapped hpre).of_kept hk).mono (by decide),
      by rw [hself]; exact hd.sNw.mono (by decide),
      by rw [hself]; exact hd.sG.mono (by decide) (Nat.le_refl _), by rw [hself]; exact apW (hd.sW.mono (by decide)
      (Nat.le_refl _)), fun hc => ?_, hM0.cf.df.trans hpre.df⟩
    rw [hcap] at hc
    rw [hcap, hptr, hself]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own hc
    exact ⟨o1, o2, o3, o4, o5, apW o6, o7.mono (Nat.le_refl _) (by decide)⟩
  refine call_leaf hpc hgo hP fun st' hpc' hsp' hQ => ?_
  obtain ⟨hcw, hmv, hfr, hsv⟩ := hQ
  rw [hself, hnc] at hcw
  rw [hptr, hosz, hnc, hself] at hmv
  rw [hself, hptr, hosz, hnc] at hfr
  rw [hptr, hosz] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hcap' : capW st'.data.dmem (V m) = max 8 (2 * bs.length) := by
    unfold capW
    rw [hcw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨by omega, by omega⟩)
  have hfr' : ∀ i < capW st'.data.dmem (V m),
      m.dmem.get? (ptrW st'.data.dmem (V m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hmv.2.2.2.2.2.2.1 i (by rw [hcap'] at hi; omega) hn'
  have hsM := hdr_mapped hpre
  have hlen' : lenW st'.data.dmem (V m) = bs.length := by
    rw [← hL]
    unfold lenW
    rw [hfr.word fun j hj hx => ?_]
    have hq : (m.dmem.get? (V m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)).isSome := by
      rw [← add_ofNat_add]
      exact hsM _ (by omega)
    have ha : (V m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat = (V m).toNat + 16 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ha] at hx
      omega
    · rw [old_none hV hx] at hq
      exact absurd hq (by decide)
    · rw [Nat.mul_one, ← hcap'] at hx
      rw [none_of_in hfr' hx] at hq
      exact absurd hq (by decide)
    · rw [inRange_iff b0, ha] at hx
      have := hd.sG
      unfold Apart at this
      omega
    · rw [inRange_iff (by rw [hGW]; omega), ha, hGW] at hx
      omega
  have hv' : VecOk m st'.data.dmem bs := by
    refine vecOk_of hpre hV hk' hlen' (by rw [hcap']; omega)
      (by rw [hcap']; exact Nat.max_lt.mpr ⟨by omega, by omega⟩) (fun _ => ?_) hfr' rfl ?_
    · rw [hcap']
      rw [Nat.mul_one] at hmv
      exact ⟨hmv.1, hmv.2.2.2.2.2.2.2.2.1, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1⟩
    · refine Eq.trans ?_ hV.bytes
      unfold bytesOf
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have hcp := hmv.2.2.2.2.2.1 j (by
        rw [Nat.lt_min]
        unfold oszW
        rw [hfull]
        split <;> omega)
      rw [show ptrW st'.data.dmem (V m) = word st'.data.dmem (V m + BitVec.ofNat 64 8) from rfl, hcp]
  have hfrX : SameOutside st.data.dmem st'.data.dmem (Xc m) := hfr.mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq
    · exact hdr_xc hpre (hq.mono (by decide))
    · exact .inr (.inr (old_none hV hq))
    · rw [Nat.mul_one, ← hcap'] at hq
      exact .inr (.inr (none_of_in hfr' hq))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hGW]; omega), hGW] at hq
      exact .inl ((inRange_iff (hpre.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)
  have hlv : Lv m st'.data.dmem := fun q hq => by
    refine (hmv.2.2.2.2.2.2.2.2.2.2 q (fun hc e => ?_) (fun e => ?_)).trans (hM.lv q hq)
    · have hc' : capW st.data.dmem (V m) ≠ 0 := fun h0 => hc (by unfold oszW; simp only [h0, ite_true])
      have h0 := hV.fresh 0 (Nat.pos_of_ne_zero hc')
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
    · have h0 := hfr' 0 (by rw [hcap']; omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        show ptrW st'.data.dmem (V m) = q from e.symm] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
  refine cont st' hpc' ?_ ⟨hM0.step hpre hfrX (fun q hq => hq) hk' (hsv.2.2.trans (hM0.cf.df)) hv', hlv⟩
    (by rw [hcap']; omega) hsv.1 hfrX
  rw [hsp', hsp, BitVec.add_assoc]
  rfl


end

end

end X86.Pilot.ToBytes2
