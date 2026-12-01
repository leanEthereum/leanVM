module

public import X86.Pilot.SpecExtend2Tail
public import X86.Code.F.Reserve_7affa5a9
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend` from a slice: `reserve`

`AtR`: the machine at `reserve(self, n)`. `resPre`: its precondition (`Reserve.PreNN 8 16`). `afterR`: what its
`Post` leaves over the entry's names (`AfterR`), the room carried to the entry by `Room.pre`.
-/

namespace X86.Pilot.SpecExtend2

open X86.Sym X86.Code.F.Spec_extend_a429291e X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
open X86.Pilot.SpecExtend (apart_left apart_in nw_in)

@[expose] public section

/-- `Vec<F128>::reserve`'s `stable_pcs` copy. -/
def rsL : Label := X86.Code.F.Reserve_7affa5a9.sym

theorem nS_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    nS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (nOf m) := by
  show BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (reg m .rdx) (reg m .rsi)) (BitVec.ofNat 64 4) = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show (reg m .rdx - reg m .rsi).ushiftRight 4 = (reg m .rdx - reg m .rsi) >>> 4 from rfl,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  unfold nOf bOf nB
  have := (reg m .rdx - reg m .rsi).isLt
  omega

section
variable [AllocModel] [XHostV]

/-- At `reserve`'s call. -/
structure AtR (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label rsL
  ret : retOf st.data = Host.addrOf (k + 14)
  rsp : rspOf st.data = F m
  rdi : reg st.data .rdi = selfOf m
  rsi : reg st.data .rsi = BitVec.ofNat 64 (nOf m)
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = srcOf m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nOf m)
  r15 : reg st.data .r15 = reg m .rdx
  rbp : reg st.data .rbp = reg m .rbp
  f : SameOutside m.dmem st.data.dmem (InRange (F m) 48)
  k1 : Kept m.dmem st.data.dmem
  words : WordsAt st.data.dmem (F m) (ws m)
  df : st.data.df = false

theorem atR_hdr {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtR k m st) {o : Nat}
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

/-- The callee's names over the entry's. -/
structure RNames (m : MachineData) (d : MachineData) : Prop where
  self : Reserve.selfOf d = selfOf m
  cap : Reserve.capOf d = capOf m
  ptr : Reserve.ptrOf d = ptrOf m
  len : Reserve.lenOf d = lenOf m
  add : Reserve.addOf d = nOf m
  win : Reserve.W d = WS m
  osz : Reserve.osz 16 d = oszW 16 m.dmem (selfOf m)
  grows : Reserve.grows d ↔ capOf m - lenOf m < nOf m

theorem rNames {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtR k m st) : RNames m st.data := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hs1 : Reserve.selfOf st.data = selfOf m := hA.rdi
  have hc0 := atR_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have h16 := atR_hdr h hA (o := 16) (by decide)
  have hcap : Reserve.capOf st.data = capOf m := by unfold Reserve.capOf; rw [hs1, hc0]; rfl
  have hn : nOf m < 2 ^ 64 := by unfold nOf bOf; have := (nB m).isLt; omega
  refine ⟨hs1, hcap, by unfold Reserve.ptrOf; rw [hs1, atR_hdr h hA (by decide)]; rfl,
    by unfold Reserve.lenOf; rw [hs1, h16]; rfl,
    by unfold Reserve.addOf; rw [hA.rsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn, ?_,
    by unfold Reserve.osz oszW; rw [hcap]; rfl, ?_⟩
  · unfold Reserve.W
    rw [hA.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hF, hW]
    omega
  · unfold Reserve.grows Reserve.addOf
    rw [hs1, hc0, h16, hA.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    have hle := h.hdr.lenle
    unfold lenW capW at hle
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rfl

theorem resPre {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtR k m st) :
    Reserve.PreNN 8 16 st.data := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have N := rNames h hA
  have hle : stack + 224 ≤ stack + 272 := Nat.add_le_add_left (by decide) _
  refine ⟨⟨by rw [N.cap]; exact h.hdr.capOk, by rw [hA.rsp, hF]; omega, by rw [hA.rsp, hF]; have := h.al; omega,
    by rw [N.win]; exact (h.wMap.mono hle).of_kept hA.k1, by rw [N.win]; exact h.wNw.mono hle,
    by rw [N.win]; exact h.wG.mono hle (Nat.le_refl _), by rw [N.self]; exact h.hdr.sMap.of_kept hA.k1,
    by rw [N.self]; exact h.hdr.sNw, by rw [N.self]; exact h.hdr.sG,
    by rw [N.self, N.win]; exact h.hdr.sW.mono (Nat.le_refl _) hle, fun hc => ?_, hA.df⟩, fun hg => ?_⟩
  · rw [N.cap] at hc
    rw [N.cap, N.ptr, N.win, N.self]
    obtain ⟨h0, hlv, hm, hnw, hg, hw, hss⟩ := h.hdr.own hc
    have wG := h.wG
    have b0 := base_nw (self := ‹AllocModel›)
    have wN := h.wNw
    unfold Apart at wG
    unfold NoWrap at b0 wN
    refine ⟨h0, ((live_eq hA.f fun i hi hx => ?_) _).trans hlv, hm.of_kept hA.k1, hnw, hg,
      hw.mono (Nat.le_refl _) hle, hss⟩
    rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · obtain ⟨hreq, hfit⟩ := h.fit (N.grows.mp hg)
    unfold Reserve.newCap
    rw [N.cap, N.len, N.add]
    exact ⟨hreq, hfit⟩

end

end

end X86.Pilot.SpecExtend2
