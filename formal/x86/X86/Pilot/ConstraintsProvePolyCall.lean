module

public import X86.Pilot.ConstraintsProveTrKit
public import X86.Pilot.ConstraintsProvePolyKit

/-!
# `constraints::prove`: `F128::inv` and `poly_eval` called from the frame

As `mul_call` for `field::mul`: the callee's precondition at the call (RSP 8 below the frame, after writes below the
saves), and what its postcondition gives (`inv_call`, `pe_call`). Both call `lanes::x86::mul`, whose table
`FieldMul.tableAddr` is `G_SPILL` in the image (`ImageFacts.fieldMul_table`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A part of the stack, mapped at a cut. -/
theorem stk_map (hpre : Pre K Kc D m) {d : DataMem} (hko : KeptOut m.dmem d (PsBlocks m)) {b : BitVec 64} {n : Nat}
    (h1 : (W K m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (W K m).toNat + (stack + K + 8)) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨g1, g2, g3, gw, -⟩ := geo hpre
  have h := part_ok (b := b) (n := n) hpre.stk.wMap hpre.stk.wNw (Kept.refl m.dmem) h1 h2
  refine ⟨mapped_ko hko h.1 fun i hi hq => ((hpre.psBlk _ hq).1 (Stack K m) (by simp [wrL])) ?_, h.2⟩
  show InRange (W K m) (stack + K + 8) _
  have h4 := hpre.stk.wNw
  unfold NoWrap at h4
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by have := h.2; unfold NoWrap at this; omega)]
  omega

/-- A read-only range apart from the stack, the range inside the stack. -/
theorem ro_stk (hpre : Pre K Kc D m) {r : BitVec 64 × Nat} (hr : r ∈ roL m) (h0 : r.2 ≠ 0) {b : BitVec 64} {n : Nat}
    (h1 : (W K m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (W K m).toNat + (stack + K + 8)) : Apart r.1 r.2 b n := by
  obtain ⟨g1, -⟩ := geo hpre
  have hA := hpre.roSep r hr (Stack K m) (by simp [wrL]) h0 (by show stack + K + 8 ≠ 0; omega)
  unfold Apart at hA ⊢
  simp only [Stack] at hA
  omega

omit [XHostV] [AllocModel] in
theorem invE_pair (a b : BitVec 64) :
    invE (pair a b) = pair (F128Inv.invF128 b a).2 (F128Inv.invF128 b a).1 := by
  simp only [invE, FieldPowers.lo, FieldPowers.hi, BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi]

/-- **`F128::inv` called from the frame** after writes below the saves: its precondition; after it the inverse of
RSI:RDI in RDX:RAX, writes below the frame only, the callee-saved registers, data memory and DF kept. -/
theorem inv_call (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) :
    X86.Auto.FInv.Pre d1 ∧ ∀ d2, F128Inv.Post d1 d2 → SameOutside d1.dmem d2.dmem (Bel K m) ∧
      pair (reg d2 .rdx) (reg d2 .rax) = invE (pair (reg d1 .rsi) (reg d1 .rdi)) ∧ Saved d1 d2 := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hdl := hpre.dLo
  have e24 : (rspOf d1).toNat = (R0 m).toNat + 24 := by rw [hsp1]; exact toNat_add_ofNat _ _ (by omega)
  have eW : (F128Inv.W d1).toNat = (R0 m).toNat + 24 - 184 := by
    unfold F128Inv.W; rw [toNat_below (by omega), e24]
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  obtain ⟨wM, wN⟩ := stk_map hpre hko1 (b := F128Inv.W d1) (n := 192) (by rw [eW]; omega) (by rw [eW]; omega)
  have hfr := fr_lo hpre hB hf1 hX
  have hG : ((Labels.label F128Inv.tL).toBitVec, 16) ∈ roL m := by simp [roL]
  have hT : (F64Inv.T, 128) ∈ roL m := by simp [roL]
  have gN := (hpre.roMap _ hG).2
  have tN := (hpre.roMap _ hT).2
  have hby : ∀ {r : BitVec 64 × Nat} {bs : List UInt8}, r ∈ roL m → bs.length ≤ r.2 → BytesAt m.dmem r.1 bs →
      BytesAt d1.dmem r.1 bs := fun hr hl hb i hi => by
    have hn := (hpre.roMap _ hr).2
    unfold NoWrap at hn
    rw [ro_keep hpre hfr hr (q := _ + BitVec.ofNat 64 i) (by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega)]
    exact hb i hi
  have hF : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have fW : Apart FieldMul.tableAddr 16 (F128Inv.W d1) 192 :=
    ro_stk hpre hF (by show (16 : Nat) ≠ 0; decide) (by rw [eW]; omega) (by rw [eW]; omega)
  have fV : word128 d1.dmem FieldMul.tableAddr = EqTableSerial.gSpill := by
    have k : ∀ o, o + 8 ≤ 16 → word d1.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
        word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho => ro_word hpre hfr hF (o := o) ho
    unfold word128
    rw [k 8 (by decide), ← BitVec.add_zero FieldMul.tableAddr, k 0 (by decide), BitVec.add_zero]
    exact (ImageFacts.fieldMul_table hpre.img).2
  obtain ⟨fM, fN⟩ := ro_map hpre hko1 hF (o := 0) (n := 16) (by decide) (by simp)
  rw [add_ofNat_zero] at fM fN
  refine ⟨⟨⟨by omega, by rw [e24]; omega, wM, wN,
    hby hG (by show F128Inv.gBytes.length ≤ 16; decide)
      (X86.Loaded.bytesAt hpre.img (by decide +kernel) : BytesAt m.dmem F128Inv.G F128Inv.gBytes), gN, hpre.ivAl,
    ro_stk hpre hG (by show (16 : Nat) ≠ 0; decide) (by rw [eW]; omega) (by rw [eW]; omega),
    hby hT (by show F64Inv.stepBytes.length ≤ 128; decide +kernel) (X86.Loaded.bytesAt hpre.img (by decide +kernel) :
      BytesAt m.dmem F64Inv.T F64Inv.stepBytes), tN,
    ro_stk hpre hT (by show (128 : Nat) ≠ 0; decide) (by rw [eW]; omega) (by rw [eW]; omega)⟩, fM, fV, fN,
    hpre.tAl, fW⟩, fun d2 hq => ?_⟩
  obtain ⟨hax, hdx, hfr2, hsv⟩ := hq
  refine ⟨hfr2.mono fun q hq => ?_, ?_, hsv⟩
  · rw [inRange_iff (by rw [eW]; omega), eW] at hq
    exact ⟨by omega, by omega⟩
  · rw [invE_pair]
    show pair (d2.regs.get64 .rdx) (d2.regs.get64 .rax) = _
    rw [hax, hdx]
    rfl

/-- **`poly_eval` of four coefficients in the frame at `fa m 520`**: its precondition, and after it `poly_eval`'s
result by `G_SPILL` in RDX:RAX, writes below the frame only, the callee-saved registers and DF kept. -/
theorem pe_call (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24)
    (hdi : reg d1 .rdi = fa m 520) (hsi : reg d1 .rsi = BitVec.ofNat 64 4) :
    X86.Auto.PE.Pre d1 ∧ ∀ d2, X86.Auto.PE.Post d1 d2 → SameOutside d1.dmem d2.dmem (Bel K m) ∧ Saved d1 d2 ∧
      pair (reg d2 .rdx) (reg d2 .rax) = PolyEval.polyEval StackOpenModel.gS ((List.range 4).map fun i =>
        word128 d1.dmem (fa m 520 + BitVec.ofNat 64 (16 * i))) (pair (reg d1 .rcx) (reg d1 .rdx)) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have e24 : (rspOf d1).toNat = (R0 m).toNat + 24 := by rw [hsp1]; exact toNat_add_ofNat _ _ (by omega)
  have eW : (X86.Auto.PE.W d1).toNat = (R0 m).toNat + 24 - 64 := by
    unfold X86.Auto.PE.W; rw [toNat_below (by omega), e24]
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have e520 : (fa m 520).toNat = (R0 m).toNat + 552 := by rw [fa_nat hpre (by decide)]; omega
  obtain ⟨cM, cN⟩ := stk_map hpre hko1 (b := fa m 520) (n := 64) (by rw [e520]; omega) (by rw [e520]; omega)
  obtain ⟨wM, wN⟩ := stk_map hpre hko1 (b := X86.Auto.PE.W d1) (n := 72) (by rw [eW]; omega) (by rw [eW]; omega)
  have hA : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  obtain ⟨tM, tN⟩ := ro_map hpre hko1 hA (o := 0) (n := 16) (by decide) (by simp)
  rw [add_ofNat_zero] at tM tN
  have hfr := fr_lo hpre hB hf1 hX
  have htb : word128 d1.dmem FieldMul.tableAddr = StackOpenModel.gS := by
    have k : ∀ o, o + 8 ≤ 16 → word d1.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
        word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho => ro_word hpre hfr hA (o := o) ho
    unfold word128
    rw [k 8 (by decide), ← BitVec.add_zero FieldMul.tableAddr, k 0 (by decide), BitVec.add_zero]
    exact (ImageFacts.fieldMul_table hpre.img).2
  have h4 : (reg d1 .rsi).toNat = 4 := by rw [hsi]; rfl
  have h4' : X86.Auto.PE.nOf d1 = 4 := h4
  have hb : X86.Auto.PE.baseOf d1 = fa m 520 := hdi
  have tC : Apart FieldMul.tableAddr 16 (fa m 520) 64 :=
    ro_stk hpre hA (by show (16 : Nat) ≠ 0; decide) (by rw [e520]; omega) (by rw [e520]; omega)
  refine ⟨⟨by rw [h4']; decide, by rw [h4']; decide, by rw [h4', hb]; exact cM, by rw [h4', hb]; exact cN, wM, wN,
    by rw [h4', hb]; unfold Apart; rw [e520, eW]; omega, tM, tN, hpre.tAl,
    ro_stk hpre hA (by show (16 : Nat) ≠ 0; decide) (by rw [eW]; omega) (by rw [eW]; omega),
    by rw [h4', hb]; exact tC⟩,
    fun d2 hq => ?_⟩
  obtain ⟨hax, hdx, hfr2, hsv⟩ := hq
  refine ⟨hfr2.mono fun q hq => ?_, hsv, ?_⟩
  · rw [inRange_iff (by rw [eW]; omega), eW] at hq
    exact ⟨by omega, by omega⟩
  rw [hax, hdx]
  refine (FieldPowers.pair_split (X86.Auto.PE.acc d1 0)).trans ?_
  unfold X86.Auto.PE.acc PolyEval.coeffs PolyEval.point
  rw [htb, h4, hdi, List.drop_zero]

end

end

end X86.Pilot.ConstraintsProveKit
