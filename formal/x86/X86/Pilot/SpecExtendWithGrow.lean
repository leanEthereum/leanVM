module

public import X86.Pilot.SpecExtendWithTurn
public import X86.Pilot.GrowNNAmortized
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend_with`: the growth

`AtG`: the machine at `grow_amortized(self, len, n, 8, 16)`, `n > cap - len`. `growPre`: its precondition.
`afterG`: its contract (`PostNN`, from allocators that succeed) over the entry's names, the room made
(`room_of_grow`, carried to the entry by `Room.pre`).
-/

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

/-- `grow_amortized`'s `verifier` copy. -/
def gaL : Label := "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCsfS5akGJsFWA_8verifier"

theorem minNZ16 : GrowAmortized.minNZ 16 = 4 := by decide

section
variable [AllocModel] [XHostV]

/-- At `grow_amortized`'s call. -/
structure AtG (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label gaL
  ret : retOf st.data = Host.addrOf (k + 40)
  grows : capOf m - lenOf m < nOf m
  rsp : rspOf st.data = F m
  rdi : reg st.data .rdi = selfOf m
  rsi : reg st.data .rsi = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  rdx : reg st.data .rdx = nB m
  rcx : reg st.data .rcx = 8#64
  r8 : reg st.data .r8 = 16#64
  rbx : reg st.data .rbx = selfOf m
  r14 : reg st.data .r14 = nB m
  r15 : reg st.data .r15 = valOf m
  kept : ∀ q ∈ kept3, reg st.data q = reg m q
  f : SameOutside m.dmem st.data.dmem (InRange (F m) 32)
  k1 : Kept m.dmem st.data.dmem
  words : WordsAt st.data.dmem (F m) (ws m)
  df : st.data.df = false

/-- The header's words at the call, as at the entry. -/
theorem atG_hdr {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtG k m st) {o : Nat}
    (ho : o + 8 ≤ 24) :
    word st.data.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  unfold NoWrap at sN
  unfold Apart at sW
  refine hA.f.word fun j hj hx => ?_
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at hx
  omega

theorem atG_W {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtG k m st) :
    GrowAmortized.W st.data = WS m := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  unfold GrowAmortized.W
  rw [hA.rsp]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by omega), hF, hW]
  omega

theorem growPre {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtG k m st) :
    GrowAmortized.PreNN st.data := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have hs1 : GrowAmortized.selfOf st.data = selfOf m := hA.rdi
  have hc0 := atG_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have hcap1 : GrowAmortized.capOf st.data = capOf m := by unfold GrowAmortized.capOf; rw [hs1, hc0]; rfl
  have hptr1 : GrowAmortized.ptrOf st.data = ptrOf m := by
    unfold GrowAmortized.ptrOf; rw [hs1, atG_hdr h hA (by decide)]; rfl
  have hW1 := atG_W h hA
  have he1 : GrowAmortized.elemOf st.data = 16 := by unfold GrowAmortized.elemOf; rw [hA.r8]; rfl
  have ha1 : GrowAmortized.alignOf st.data = 8 := by unfold GrowAmortized.alignOf; rw [hA.rcx]; rfl
  have hl1 : GrowAmortized.lenOf st.data = lenOf m := by unfold GrowAmortized.lenOf; rw [hA.rsi]; rfl
  have hd1 : GrowAmortized.addOf st.data = nOf m := by unfold GrowAmortized.addOf; rw [hA.rdx]; rfl
  have hle : stack + 208 ≤ stack + 240 := Nat.add_le_add_left (by decide) _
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
    rw [he1, ha1, hl1, hd1, hcap1, minNZ16]
    exact hfit

/-- What `grow_amortized` leaves, over the entry's names. -/
structure AfterG (m : MachineData) (st1 st2 : MachineState) : Prop where
  room : Room 16 (nOf m) m.dmem st2.data.dmem (selfOf m)
  f : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (selfOf m) 16 q ∨ Old m q ∨
    InRange (ptrW st2.data.dmem (selfOf m)) (capW st2.data.dmem (selfOf m) * 16) q ∨ InRange base size q ∨
    InRange (WS m) (stack + 200) q)
  regs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r
  data : ∀ q, ¬Old m q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome
  df : st2.data.df = st1.data.df
  rax : reg st2.data .rax = BitVec.allOnes 64

theorem afterG {k : Nat} {m : MachineData} (h : Pre m) {st1 st2 : MachineState} (hA : AtG k m st1)
    (hq : GrowAmortized.PostNN st1.data st2.data) : AfterG m st1 st2 := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have hpre := growPre h hA
  have hs1 : GrowAmortized.selfOf st1.data = selfOf m := hA.rdi
  have hc0 := atG_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have hcap1 : GrowAmortized.capOf st1.data = capOf m := by unfold GrowAmortized.capOf; rw [hs1, hc0]; rfl
  have hptr1 : GrowAmortized.ptrOf st1.data = ptrOf m := by
    unfold GrowAmortized.ptrOf; rw [hs1, atG_hdr h hA (by decide)]; rfl
  have hW1 := atG_W h hA
  have he1 : GrowAmortized.elemOf st1.data = 16 := by unfold GrowAmortized.elemOf; rw [hA.r8]; rfl
  have hd1 : GrowAmortized.addOf st1.data = nOf m := by unfold GrowAmortized.addOf; rw [hA.rdx]; rfl
  have hl16 := atG_hdr h hA (o := 16) (by decide)
  have hlen : GrowAmortized.lenOf st1.data = lenW st1.data.dmem (GrowAmortized.selfOf st1.data) := by
    unfold GrowAmortized.lenOf lenW; rw [hs1, hl16, hA.rsi]
  have hle : lenW st1.data.dmem (GrowAmortized.selfOf st1.data) ≤
      capW st1.data.dmem (GrowAmortized.selfOf st1.data) := by
    unfold lenW capW; rw [hs1, hl16, hc0]; exact h.hdr.lenle
  have hosz : GrowAmortized.osz st1.data = oszW 16 m.dmem (selfOf m) := by
    unfold GrowAmortized.osz oszW; rw [hcap1, he1]; rfl
  have hR := room_of_grow hpre.pre hlen hle hpre.fit hq
  rw [he1, hd1, hs1] at hR
  obtain ⟨⟨hok, -, hsv⟩, hrax⟩ := hq
  obtain ⟨-, hcw, -, hf⟩ := hok hrax
  rw [hs1, hptr1, hosz, hW1] at hf
  rw [hptr1, hosz] at hsv
  have hcap2 : capW st2.data.dmem (selfOf m) * 16 =
      GrowAmortized.newCap st1.data * GrowAmortized.elemOf st1.data := by
    have := hR.capOk
    rw [he1]
    unfold capW
    rw [← hs1, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h2 := hpre.fit
    rw [he1] at h2
    omega
  rw [← hcap2] at hf
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have wG := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW wG
  refine ⟨hR.pre hA.f hA.k1 (fun i hi hx => ?_) (fun i hi hx => ?_) (fun i hi hx => ?_), hf, hsv.1, hsv.2.1,
    hsv.2.2, hrax⟩
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  · have hc : capOf m ≠ 0 := by
      have := h.hdr.lenle
      intro h0
      unfold capOf at h0
      rw [h0] at this
      have : lenW m.dmem (selfOf m) = 0 := by omega
      rw [this] at hi
      omega
    obtain ⟨-, -, -, hnw, -, hw, -⟩ := h.hdr.own hc
    have hl := h.hdr.lenle
    unfold NoWrap at hnw
    unfold Apart at hw
    unfold capOf at hc
    rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega

end

end

end X86.Pilot.SpecExtendWith
