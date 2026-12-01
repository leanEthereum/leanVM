module

public import X86.Pilot.NodeAggChild22

/-!
# `Node::__aggregate_with`: the children's loop, `spec_extend_with`'s precondition and result

At the call (`At647C`: RDI the sums' vector at 280, RSI the carried claim's sums' length, RDX 0, RSP 8 below `G`,
631's memory `M631`): `sewPre` (the window, the header, the growth's fit from the lengths' bound `sumsOf_len`);
`s647_of`: `SewPost` as `S647`.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- The sums of children `< i` of 1024 elements each: at most `2048 i` elements. -/
theorem sumsOf_len {ss : List (List (BitVec 128))} {i : Nat} (h : ∀ j < i, (ss.getD j []).length = 1024) :
    (sumsOf (ss.take i)).length ≤ 2048 * i := by
  induction i with
  | zero => simp [sumsOf]
  | succ i ih =>
    rw [List.take_add_one]
    unfold sumsOf at ih ⊢
    rw [List.flatMap_append, List.length_append]
    have := ih fun j hj => h j (by omega)
    cases e : ss[i]? with
    | none =>
      simp only [Option.toList_none, List.flatMap_nil, List.length_nil]
      omega
    | some s =>
      have hs : s.length = 1024 := by
        have := h i (by omega); rwa [List.getD_eq_getElem?_getD, e, Option.getD_some] at this
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_replicate, hs]
      omega

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **At the call of `spec_extend_with`**: its arguments, the stack, 631's memory. -/
structure At647C (F : Fns) (m : MachineData) (i : Nat) (ms : MachineData) : Prop where
  hi : i < nCh m
  rdi : reg ms .rdi = fa m 280
  rsi : reg ms .rsi = BitVec.ofNat 64 (lenAt ms.dmem (fa m 336))
  rdx : reg ms .rdx = 0
  sp : rspOf ms = R0 m + BitVec.ofNat 64 24
  df : ms.df = false
  hk : Kept m.dmem ms.dmem
  M : M631 F m i ms.dmem
  hn : lenAt ms.dmem (fa m 336) ≠ 0
  bnd : lenAt ms.dmem (fa m 280) + lenAt ms.dmem (fa m 336) < 2 ^ 40

namespace At647C
variable {i : Nat} {ms : MachineData}

theorem geoW (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At647C F m i ms) :
    (SpecExtendWith.WS ms).toNat = (R0 m).toNat + 24 - (stack + 232) ∧
      (W K m).toNat ≤ (SpecExtendWith.WS ms).toNat ∧
      (R0 m).toNat + 24 + 8 = (G m).toNat ∧ stack + 232 ≤ (R0 m).toNat + 24 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have e : (rspOf ms).toNat = (R0 m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  have hW : (SpecExtendWith.WS ms).toNat = (R0 m).toNat + 24 - (stack + 232) := by
    unfold SpecExtendWith.WS; rw [toNat_below (by rw [e]; omega), e]
  exact ⟨hW, by rw [hW]; omega, by omega, by omega⟩

omit [XHostV] in
theorem self (h : At647C F m i ms) : SpecExtendWith.selfOf ms = fa m 280 := h.rdi

omit [XHostV] in
theorem nOf (h : At647C F m i ms) : SpecExtendWith.nOf ms = lenAt ms.dmem (fa m 336) := by
  unfold SpecExtendWith.nOf SpecExtendWith.nB
  rw [h.rsi, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := h.bnd; omega)

/-- **`spec_extend_with`'s precondition.** -/
theorem sewPre (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At647C F m i ms) : SpecExtendWith.Pre ms := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨eW, eW1, eG, eS⟩ := h.geoW hpre hkc
  have hal := hpre.al
  have e : (rspOf ms).toNat = (R0 m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  obtain ⟨wM, wN, wG⟩ := win_kept hpre h.hk (b := SpecExtendWith.WS ms) (n := stack + 240) eW1 (by omega)
  obtain ⟨wM0, -, -⟩ := win_kept hpre (Kept.refl _) (b := SpecExtendWith.WS ms) (n := stack + 240) eW1 (by omega)
  have h280 := fa_nat hpre (o := 280) (by omega)
  obtain ⟨sM, sN, sG⟩ := win_kept hpre h.hk (b := fa m 280) (n := 24) (by omega) (by omega)
  have V := h.M.sv
  have hle := V.le
  have hself := h.self
  refine ⟨by rw [e]; omega, by rw [e]; omega, wM, wN, wG, ?_, ?_, h.df⟩
  · rw [hself]
    refine ⟨sM, sN, sG, by unfold Apart; omega, hle, V.capOk, fun hc => ?_⟩
    have hc' : capAt ms.dmem (fa m 280) ≠ 0 := hc
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := V.own hc
    have hfr := newBlk_fr h.M.sfr
    simp only [blkR, blkAt, ite_eq_right hc'] at hfr
    exact ⟨o1, o2, o3, o4, o5, apart_fresh hfr wM0 o4 (Nat.pos_of_ne_zero (Nat.mul_ne_zero hc (by omega)))
      (by omega), o6⟩
  · intro hg'
    have hn := h.nOf
    have hb := h.bnd
    unfold SpecExtendWith.capOf SpecExtendWith.lenOf at hg' ⊢
    rw [hself, hn] at hg' ⊢
    have hcap : ExtKit.capW ms.dmem (fa m 280) < 2 ^ 40 := by
      have : ExtKit.lenW ms.dmem (fa m 280) ≤ ExtKit.capW ms.dmem (fa m 280) := hle
      show capAt ms.dmem (fa m 280) < 2 ^ 40
      change lenAt ms.dmem (fa m 280) ≤ capAt ms.dmem (fa m 280) at this
      change capAt ms.dmem (fa m 280) - lenAt ms.dmem (fa m 280) < lenAt ms.dmem (fa m 336) at hg'
      omega
    have hmx : max 4 (max (2 * ExtKit.capW ms.dmem (fa m 280)) (ExtKit.lenW ms.dmem (fa m 280) +
        lenAt ms.dmem (fa m 336))) ≤ 2 ^ 42 :=
      Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by change lenAt ms.dmem (fa m 280) + _ ≤ _; omega⟩⟩
    refine ⟨by change lenAt ms.dmem (fa m 280) + _ < _; omega, by omega⟩

/-- The call's change is `SewX`. -/
theorem sewX_of_chg (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At647C F m i ms) {d2 : DataMem} {q : BitVec 64}
    (hq : SpecExtendWith.Chg ms d2 q) : SewX K m ms.dmem d2 q := by
  obtain ⟨eW, eW1, eG, eS⟩ := h.geoW hpre hkc
  have hself := h.self
  unfold SpecExtendWith.Chg SpecExtendWith.Old SpecExtendWith.ptrOf at hq
  rw [hself] at hq
  rcases hq with hq | hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl hq)))
  · refine .inr (.inr (.inr (.inr ?_)))
    have hnw : NoWrap (SpecExtendWith.WS ms) (stack + 232) := by unfold NoWrap; omega
    rw [inRange_iff hnw] at hq
    omega

/-- **`spec_extend_with`'s result as `S647`.** -/
theorem s647_of (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At647C F m i ms) {ms' : MachineData}
    (hq : SewPost ms ms') : S647 F K m i ms.dmem ms'.dmem := by
  have hself := h.self
  have hn := h.nOf
  obtain ⟨⟨hroom, hlen, hel, hf, hsv⟩, hlk⟩ := hq
  unfold SpecExtendWith.lenOf at hlen hel
  unfold SpecExtendWith.valOf at hel
  unfold SpecExtendWith.capOf SpecExtendWith.ptrOf at hlk
  unfold SpecExtendWith.Old SpecExtendWith.ptrOf at hsv
  rw [hself, hn] at hroom hlen hel
  rw [hself] at hlk hsv
  rw [h.rdx] at hel
  exact ⟨h.hi, h.hk, h.M, h.hn, h.bnd, hroom, hlen, hel, hf.mono fun q hq => h.sewX_of_chg hpre hkc hq, hlk,
    hsv.2.1⟩

end At647C

end

end X86.Pilot.NodeAggChild
