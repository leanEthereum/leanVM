module

public import X86.Pilot.SpecExtendMid
public import X86.Pilot.GrowNNAmortized
public meta import X86.Sym

/-!
# `Vec<u8>::spec_extend` from a slice: the growth

`AtG`: the machine at `grow_amortized(self, len, n, 1, 1)`, `n > cap - len`. `growPre`: its precondition.
`fromG`: its contract (`PostNN`, from allocators that succeed), the walk back (`wG`, its `ud2` refuted by `Ok`), then
`fromAt17`.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

/-- `grow_amortized`'s `lean_xmss` copy. -/
def gaL : Label := "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCs5ElOBzjxxFd_9lean_xmss"

section
variable [AllocModel] [XHostV]

/-- At `grow_amortized`'s call. -/
structure AtG (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label gaL
  ret : retOf st.data = Host.addrOf (k + 39)
  grows : capOf m - lenOf m < nOf m
  rsp : rspOf st.data = F m
  rdi : reg st.data .rdi = selfOf m
  rsi : reg st.data .rsi = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  rdx : reg st.data .rdx = nB m
  rcx : reg st.data .rcx = 1#64
  r8 : reg st.data .r8 = 1#64
  rbx : reg st.data .rbx = selfOf m
  r14 : reg st.data .r14 = nB m
  r15 : reg st.data .r15 = srcOf m
  rbp : reg st.data .rbp = reg m .rbp
  r13 : reg st.data .r13 = reg m .r13
  f : SameOutside m.dmem st.data.dmem (InRange (F m) 48)
  k1 : Kept m.dmem st.data.dmem
  words : WordsAt st.data.dmem (F m) (ws m)
  df : st.data.df = false

/-- The header's words at the call, as at the entry. -/
theorem atG_hdr {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtG k m st) {o : Nat}
    (ho : o + 8 ≤ 24) :
    word st.data.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  unfold NoWrap at sN
  unfold Apart at sW
  refine hA.f.word fun j hj hx => ?_
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at hx
  omega

theorem growPre {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtG k m st) :
    GrowAmortized.PreNN st.data := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hs1 : GrowAmortized.selfOf st.data = selfOf m := hA.rdi
  have hc0 := atG_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have hcap1 : GrowAmortized.capOf st.data = capOf m := by unfold GrowAmortized.capOf; rw [hs1, hc0]; rfl
  have hptr1 : GrowAmortized.ptrOf st.data = ptrOf m := by
    unfold GrowAmortized.ptrOf; rw [hs1, atG_hdr h hA (by decide)]; rfl
  have hW1 : GrowAmortized.W st.data = WS m := by
    unfold GrowAmortized.W
    rw [hA.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hF, hW]
    omega
  have he1 : GrowAmortized.elemOf st.data = 1 := by unfold GrowAmortized.elemOf; rw [hA.r8]; rfl
  have ha1 : GrowAmortized.alignOf st.data = 1 := by unfold GrowAmortized.alignOf; rw [hA.rcx]; rfl
  have hl1 : GrowAmortized.lenOf st.data = lenOf m := by unfold GrowAmortized.lenOf; rw [hA.rsi]; rfl
  have hd1 : GrowAmortized.addOf st.data = nOf m := by unfold GrowAmortized.addOf; rw [hA.rdx]; rfl
  have hle : stack + 208 ≤ stack + 256 := Nat.add_le_add_left (by decide) _
  obtain ⟨hreq, hfit⟩ := h.fit hA.grows
  refine ⟨⟨by rw [ha1]; decide, by rw [he1]; decide, by rw [hcap1, he1]; exact h.hdr.capOk,
    by rw [hA.rsp, hF]; omega, by rw [hA.rsp, hF]; have := h.al; omega,
    by rw [hW1]; exact (h.wMap.mono hle).of_kept hA.k1, by rw [hW1]; exact h.wNw.mono hle,
    by rw [hW1]; exact h.wG.mono hle (Nat.le_refl _), by rw [hs1]; exact (h.hdr.sMap.mono (by decide)).of_kept hA.k1,
    by rw [hs1]; exact h.hdr.sNw.mono (by decide), by rw [hs1]; exact h.hdr.sG.mono (by decide) (Nat.le_refl _),
    by rw [hs1, hW1]; exact h.hdr.sW.mono (by decide) hle, fun hc => ?_, hA.df⟩,
    by rw [hl1, hd1]; exact hreq, ?_⟩
  · rw [hcap1] at hc
    rw [hcap1, hptr1, he1, hW1, hs1]
    obtain ⟨h0, hlv, hm, hnw, hg, hw, hss⟩ := h.hdr.own hc
    have wG := h.wG
    have b0 := base_nw (self := ‹AllocModel›)
    have wN := h.wNw
    unfold Apart at wG
    unfold NoWrap at b0 wN
    refine ⟨h0, ((live_eq hA.f fun i hi hx => ?_) _).trans hlv, hm.of_kept hA.k1, hnw, hg,
      hw.mono (Nat.le_refl _) hle, hss.mono (Nat.le_refl _) (by decide)⟩
    rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · unfold GrowAmortized.newCap
    rw [he1, ha1, hl1, hd1, hcap1, Nat.mul_one]
    exact hfit

end

end

end X86.Pilot.SpecExtend
