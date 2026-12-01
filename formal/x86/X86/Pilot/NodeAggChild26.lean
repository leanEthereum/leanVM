module

public import X86.Pilot.NodeAggChild25

/-!
# `Node::__aggregate_with`: the children's loop, `reserve` of the sums (the call)

At the call (`At653C`: RDI the sums' vector at 280, RSI the carried claim's 1024 sums, RSP 8 below `G`, 647's memory
`d0` with the return address written): `resPre` (`Reserve.PreNN 8 16`: the window, the header, the growth's fit from
the length's bound); `r653_of`: `Reserve.Post` as `R653`, with growth (`Moved`) or without.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **At the call of `reserve`**: its arguments, the stack, 647's memory `d0` and the return address's write. -/
structure At653C (F : Fns) (m : MachineData) (i : Nat) (d0 : DataMem) (ms : MachineData) : Prop where
  hi : i < nCh m
  rdi : reg ms .rdi = fa m 280
  rsi : reg ms .rsi = BitVec.ofNat 64 1024
  sp : rspOf ms = R0 m + BitVec.ofNat 64 24
  df : ms.df = false
  hk : Kept m.dmem d0
  k01 : Kept d0 ms.dmem
  hf : SameOutside d0 ms.dmem (InLim m [(0, 24, 32)])
  lv : ∀ q, live ms.dmem q = live d0 q
  mem : MKw F m d0
  vp : VP F m d0 (i + 1)
  s280 : NewVec m d0 (fa m 280) 16
  s336 : NewVec m d0 (fa m 336) 16
  sep : VSw m d0 (i + 1) [blkR d0 (fa m 336) 16]
  l280 : 1024 ≤ lenAt d0 (fa m 280)
  bnd : lenAt d0 (fa m 280) < 2 ^ 40

namespace At653C
variable {i : Nat} {d0 : DataMem} {ms : MachineData}

/-- A frame word at the call is 647's. -/
theorem fw (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) {o : Nat} (ho : o + 8 ≤ 1376) :
    word ms.dmem (fa m o) = word d0 (fa m o) :=
  wkeepLim hpre h.hf (lo := 24) (hi := 32) (by decide) ho (.inr (by omega))

omit [XHostV] in
theorem self (h : At653C F m i d0 ms) : Reserve.selfOf ms = fa m 280 := h.rdi

theorem cap (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) : Reserve.capOf ms = capAt d0 (fa m 280) := by
  unfold Reserve.capOf; rw [h.self]; exact congrArg BitVec.toNat (h.fw hpre (o := 280) (by omega))

theorem ptr (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) : Reserve.ptrOf ms = ptrAt d0 (fa m 280) := by
  unfold Reserve.ptrOf PushKit.ptrAt; rw [h.self, fa_add]; exact h.fw hpre (o := 280 + 8) (by omega)

theorem len (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) : Reserve.lenOf ms = lenAt d0 (fa m 280) := by
  unfold Reserve.lenOf lenAt; rw [h.self, fa_add]; exact congrArg BitVec.toNat (h.fw hpre (o := 280 + 16) (by omega))

omit [XHostV] in
theorem add (h : At653C F m i d0 ms) : Reserve.addOf ms = 1024 := by
  unfold Reserve.addOf; rw [h.rsi]; rfl

/-- The old block's bytes at the call are 647's. -/
theorem ob (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) {q : BitVec 64}
    (hq : InRange (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16) q) : ms.dmem.get? q = d0.get? q :=
  h.hf q fun hx => by
    have := lim_some hpre (by decide) hx
    rw [in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.s280.2) hq] at this
    exact absurd this (by decide)

/-- `reserve` grows exactly when the room is short. -/
theorem grows_iff (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) :
    Reserve.grows ms ↔ capAt d0 (fa m 280) < lenAt d0 (fa m 280) + 1024 := by
  have hle := h.s280.1.le
  unfold Reserve.grows
  have e16 : (word d0 (fa m 296)).toNat = lenAt d0 (fa m 280) := by unfold lenAt; rw [fa_add]
  have e0 : (word d0 (fa m 280)).toNat = capAt d0 (fa m 280) := rfl
  rw [h.self, fa_add, h.fw hpre (o := 280) (by omega), h.fw hpre (o := 296) (by omega), At653C.add h,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [e16, e0]; exact hle)), e16, e0]
  omega

/-- **`reserve`'s precondition.** -/
theorem resPre (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At653C F m i d0 ms) : Reserve.PreNN 8 16 ms := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hal := hpre.al
  have e : (rspOf ms).toNat = (R0 m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  have eW : (Reserve.W ms).toNat = (R0 m).toNat + 24 - (stack + 216) := by
    unfold Reserve.W; rw [toNat_below (by rw [e]; omega), e]
  have hk1 := h.hk.trans h.k01
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk1 (b := Reserve.W ms) (n := stack + 224) (by omega) (by omega)
  obtain ⟨wM0, -, -⟩ := win_kept hpre (Kept.refl _) (b := Reserve.W ms) (n := stack + 224) (by omega) (by omega)
  have h280 := fa_nat hpre (o := 280) (by omega)
  obtain ⟨sM, sN, sG⟩ := win_kept hpre hk1 (b := fa m 280) (n := 24) (by omega) (by omega)
  have V := h.s280.1
  have hcap := h.cap hpre
  have hself := h.self
  refine ⟨⟨by rw [hcap]; exact V.capOk, by rw [e]; omega, by rw [e]; omega, wM, wN, wG, by rw [hself]; exact sM,
    by rw [hself]; exact sN, by rw [hself]; exact sG, by rw [hself]; unfold Apart; omega, fun hc => ?_,
    h.df⟩, fun hgr => ?_⟩
  · rw [hcap] at hc
    rw [hcap, h.ptr hpre, hself]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := V.own hc
    have hfr := newBlk_fr h.s280.2
    simp only [blkR, blkAt, ite_eq_right hc] at hfr
    refine ⟨o1, (h.lv _).trans o2, o3.of_kept h.k01, o4, o5,
      apart_fresh hfr wM0 o4 (Nat.pos_of_ne_zero (Nat.mul_ne_zero hc (by omega))) (by omega), o6⟩
  · have hg' := (h.grows_iff hpre).mp hgr
    have hb := h.bnd
    unfold Reserve.newCap
    rw [hcap, h.len hpre, At653C.add h, show GrowAmortized.minNZ 16 = 4 from rfl]
    have hmx : max 4 (max (2 * capAt d0 (fa m 280)) (lenAt d0 (fa m 280) + 1024)) ≤ 2 ^ 42 :=
      Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    exact ⟨by omega, by omega⟩

end At653C

end

end X86.Pilot.NodeAggChild
