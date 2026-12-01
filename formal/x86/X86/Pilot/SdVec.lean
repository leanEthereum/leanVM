module

public import X86.Pilot.SdA3
public import X86.Pilot.SpecExtendLv

/-!
# `statement_digest`: the bytes' vector

The vector at `Z + 72` as `ByteVecKit`'s frame vector (`Gv`: the calls' RSP 264 below the entry's, the header 56
above `Z + 16`), the head's memory as the entry's (`mH`). `vecOk_keep`, `Mid.walkX`: through writes of bytes that were
data memory at the head, off the header and the registry. `extCallLv`: `ByteVecKit.extCall` through `PostLv`, which
it passes on.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

/-- The frame's geometry. -/
def Gv : ByteVecKit.Geo := ⟨264, 56⟩

/-- The entry's registers with the memory `d`. -/
def mH (m : MachineData) (d : DataMem) : MachineData := { m with dmem := d }

section
variable [AllocModel]

/-- **The vector through writes** of bytes that were data memory at the entry, off the header and the registry. -/
theorem vecOk_keep {G : ByteVecKit.Geo} {m : MachineData} {d d' : DataMem} {bs : List UInt8} (hv : VecOk G m d bs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hX : ∀ q, X q → (m.dmem.get? q).isSome ∧ ¬InRange (V G m) 24 q ∧ ¬InRange base size q) :
    VecOk G m d' bs := by
  have hd := hv.hdr
  have hs : ∀ i < 24, ¬X (V G m + BitVec.ofNat 64 i) := fun i hi hx => (hX _ hx).2.1 (by
    have := hd.sNw; unfold NoWrap at this
    rw [inRange_iff this, toNat_add_ofNat _ _ (by omega)]; omega)
  have hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => (hX _ hx).2.2 (by
    have := base_nw (self := ‹AllocModel›); unfold NoWrap at this
    rw [inRange_iff this, toNat_add_ofNat _ _ (by omega)]; omega)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [← add_ofNat_add]; exact hs _ (by omega)
  have hc : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [show V G m + BitVec.ofNat 64 0 = V G m from BitVec.add_zero _] at this
    unfold capW; rw [this]
  have hp : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  have hl : lenW d' (V G m) = lenW d (V G m) := by unfold lenW; rw [hw 16 (by decide)]
  have hlv := MallocKit.live_eq hf hg
  have hbuf : ∀ i < capW d (V G m), ¬X (ptrW d (V G m) + BitVec.ofNat 64 i) := fun i hi hx => by
    have := (hX _ hx).1
    rw [hv.fresh i hi] at this
    exact absurd this (by decide)
  refine ⟨⟨hd.sMap.of_kept hk, hd.sNw, hd.sG, hd.sW, by rw [hc, hl]; exact hd.lenle, by rw [hc]; exact hd.capOk,
    fun h0 => ?_⟩, by rw [hl]; exact hv.len, ?_, by rw [hc, hp]; exact hv.fresh⟩
  · rw [hc] at h0 ⊢
    rw [hp, hlv]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own h0
    exact ⟨o1, o2, o3.of_kept hk, o4, o5, o6, o7⟩
  · rw [hp, bytesOf_congr hf fun i hi => hbuf i (by have := hd.lenle; have := hv.len; omega)]
    exact hv.bytes

/-- **`Mid` through writes** of bytes in the stack that were data memory at the entry, off the header, the registry
and the caller's words. -/
theorem Mid.walkX {G : ByteVecKit.Geo} {ws : List (Nat × BitVec 64)} {m d d' : MachineData} {bs : List UInt8}
    (hM : Mid G ws m bs d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df)
    (hX : ∀ q, X q → InRange (Wc G m) (stack + G.c + 256) q ∧ (m.dmem.get? q).isSome ∧ ¬InRange (V G m) 24 q ∧
      ¬InRange base size q)
    (hws : ∀ p ∈ ws, ∀ j < 8, ¬X (B G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) : Mid G ws m bs d' :=
  ⟨hM.cf.keep hf hws hdf hk, vecOk_keep hM.vec hf hk fun q hq => (hX q hq).2,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => .inl (hX q hq).1⟩

end

section
variable [AllocModel] [XHostV]

/-- **A call to a `spec_extend` copy** with `PostLv` (`ByteVecKit.extCall`, the bytes below `2 ^ 62`): the vector holds
the slice's bytes appended; the continuation also gets `PostLv`. -/
theorem extCallLv {G : ByteVecKit.Geo} {ws : List (Nat × BitVec 64)} {L : Label} {k i : Nat} {env : Env}
    {st : MachineState} {R : MachineState → Prop} {m : MachineData} {bs : List UInt8} (hwin : Win G m) (hws : WsOk G ws)
    (hse : Spec (Labels.label L) SpecExtend.Pre SpecExtend.PostLv) (hpc : Stop.Ok env k st (.call L i))
    (hM : Mid G ws m bs st.data) (hsp : rspOf st.data = B G m + BitVec.ofNat 64 8) (hdi : reg st.data .rdi = V G m)
    {src : BitVec 64} {n : Nat} (hsi : reg st.data .rsi = src) (hdx : reg st.data .rdx = src + BitVec.ofNat 64 n)
    (hn : 0 < n) (hsM : Mapped m.dmem src n) (hsN : NoWrap src n) (hsW : Apart src n (Wc G m) (stack + 256))
    (hsV : Apart src n (V G m) 24) (hsG : Apart src n base size) (hlen : bs.length + n < 2 ^ 62)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B G m + BitVec.ofNat 64 16 →
      Mid G ws m (bs ++ bytesOf st.data.dmem src n) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → SpecExtend.PostLv st.data st'.data →
      Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨hW, hB, hE, hal⟩ := ByteVecKit.geo hwin
  have h0 := hwin.sp
  have hk := hM.cf.kept
  have hV := hM.vec
  have hd := hV.hdr
  have hL := hV.len
  have hrsp : (rspOf st.data).toNat = (B G m).toNat + 8 := by rw [hsp]; exact bN hwin (by omega)
  have hWS : SpecExtend.WS st.data = Wc G m := by
    unfold SpecExtend.WS
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : SpecExtend.selfOf st.data = V G m := hdi
  have hsrc : SpecExtend.srcOf st.data = src := hsi
  have hnB : SpecExtend.nOf st.data = n := by
    unfold SpecExtend.nOf SpecExtend.nB
    rw [hdx, hsi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hlenO : SpecExtend.lenOf st.data = bs.length := by unfold SpecExtend.lenOf; rw [hself, hL]
  have hcapO : SpecExtend.capOf st.data = capW st.data.dmem (V G m) := by unfold SpecExtend.capOf; rw [hself]
  have hP : SpecExtend.Pre st.data := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, by rw [hWS]; exact (hwin.wMap.mono (by omega)).of_kept hk,
      by rw [hWS]; exact hwin.wNw.mono (by omega), by rw [hWS]; exact hwin.wG.mono (by omega) (Nat.le_refl _),
      by rw [hWS, hself]; exact hd, by rw [hsrc, hnB]; exact hsM.of_kept hk, by rw [hsrc, hnB]; exact hsN,
      by rw [hsrc, hnB, hWS]; exact hsW, by rw [hsrc, hnB, hself]; exact hsV, by rw [hsrc, hnB]; exact hsG,
      fun hc => ?_, fun hlt => ?_, hM.cf.df.trans hwin.df⟩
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
  have hQ0 := hQ
  obtain ⟨⟨hR, hlw, hby, hfr, hsv⟩, -⟩ := hQ
  unfold SpecExtend.Chg SpecExtend.Old SpecExtend.ptrOf at hfr
  rw [hself, hnB] at hR
  rw [hself, hlenO, hnB] at hlw
  rw [hself, hlenO, hnB, hsrc] at hby
  rw [hself, hWS] at hfr
  unfold SpecExtend.Old SpecExtend.ptrOf at hsv
  rw [hself] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hfr' : ∀ i < capW st'.data.dmem (V G m),
      m.dmem.get? (ptrW st'.data.dmem (V G m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hR.fresh i (by omega) hn'
  have hlen' : lenW st'.data.dmem (V G m) = bs.length + n := by
    unfold lenW
    rw [hlw, BitVec.toNat_ofNat]
    omega
  have hroom := hR.room
  rw [hL] at hroom
  have hv' : VecOk G m st'.data.dmem (bs ++ bytesOf st.data.dmem src n) := by
    refine vecOk_of hwin hV hk' hlen' (by omega) (by have := hR.capOk; omega) (fun hc => ?_) hfr'
      (by rw [List.length_append, bytesOf_length]) ?_
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hR.buf hc
      simp only [Nat.mul_one] at a2 a3 a4 a5
      exact ⟨a1, a5, a3, a2, a4⟩
    · have hkeep : bytesOf st'.data.dmem (ptrW st'.data.dmem (V G m)) bs.length =
          bytesOf st.data.dmem (ptrW st.data.dmem (V G m)) bs.length := by
        unfold bytesOf
        exact List.map_congr_left fun j hj => by
          rw [hR.keep j (by rw [hL, Nat.mul_one]; exact List.mem_range.mp hj)]
      rw [bytesOf_append, hby, hkeep, hV.bytes]
  refine cont st' hpc' ?_ ?_ hsv.1 hQ0
  · rw [hsp', hsp, BitVec.add_assoc]
    rfl
  · refine hM.step hwin hws hfr (fun q hq => ?_) hk' (hsv.2.2.trans (hM.cf.df)) hv'
    rcases hq with hq | hq | hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (old_none hV hq)))
    · exact .inr (.inr (.inr (none_of_in hfr' (by rwa [Nat.mul_one] at hq))))
    · exact .inr (.inr (.inl hq))
    · exact .inl (hq.mono (by omega))


end

end

end X86.Pilot.Sd
