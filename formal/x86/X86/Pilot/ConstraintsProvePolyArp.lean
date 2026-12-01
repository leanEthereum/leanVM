module

public import X86.Pilot.ConstraintsProvePolyDefs
public import X86.Pilot.ConstraintsProveSetupPre

/-!
# `constraints::prove`: `add_round_poly` called from the frame

Its precondition at the call, four coefficients at frame 520, `eq` false (`arp_pre`): the stack window inside the
stack, the prover state's facts from `Body`, the stream's block apart from every range data memory at the entry and
off the prover state's old blocks (`sbk_apart`), the stream short enough (given).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- **The stream's block apart from a range** data memory at the entry and off the prover state's old blocks. -/
theorem sbk_apart {st : MachineState} (hB : Body K m st) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n)
    (hp : ∀ q, InRange a n q → ¬PsBlocks m q) (hc : capAt st.data.dmem (at' (psP m) 232) ≠ 0) (hn : n ≠ 0) :
    Apart (ptrAt st.data.dmem (at' (psP m) 232)) (capAt st.data.dmem (at' (psP m) 232) * 16) a n := by
  obtain ⟨-, -, -, hN, -, -⟩ := hB.psOk.stream.own hc
  refine apart_old (r := (ptrAt st.data.dmem (at' (psP m) 232), capAt st.data.dmem (at' (psP m) 232) * 16))
    (fun i hi => hB.pcO _ (.inl (StackOpenPs.inR (by rw [Nat.mul_comm]; exact hi)))) hN hm hp
    (Nat.mul_ne_zero hc (by decide)) hn

/-- **`add_round_poly`'s precondition** for four coefficients at frame 520, `eq` false, after writes below the saves
(RSP 8 below the frame), the stream short enough. -/
theorem arp_pre (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hdf1 : d1.df = st.data.df)
    (hdi : reg d1 .rdi = psP m) (hsi : reg d1 .rsi = fa m 520) (hdx : reg d1 .rdx = BitVec.ofNat 64 4)
    (hcx : reg d1 .rcx = 0) (hfit : lenAt st.data.dmem (at' (psP m) 232) + 4 < 2 ^ 58) : RoundPoly.Pre d1 := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hdl := hpre.dLo
  have e24 : (rspOf d1).toNat = (R0 m).toNat + 24 := by rw [hsp1]; exact toNat_add_ofNat _ _ (by omega)
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have eW : (W 648 d1).toNat = (R0 m).toNat + 24 - (stack + 648) := by
    unfold W; rw [toNat_below (by omega), e24]
  have wlo : (W K m).toNat ≤ (W 648 d1).toNat := by rw [eW]; omega_only [g1, g2, g3, gw, gs, gg, gr, hdl]
  have whi : ∀ n ≤ stack + 656, (W 648 d1).toNat + n ≤ (G m).toNat + 800 := fun n hn => by
    rw [eW]; omega_only [g1, g2, g3, gw, gs, gg, gr, hdl, hn]
  have w656 : stack + 648 + 8 ≤ stack + 656 := by omega_only [hdl]
  obtain ⟨wM, wN, wG, -⟩ := ConstraintsProveSetupPre.win hpre hko1 (b := W 648 d1) (n := stack + 648 + 8)
    wlo (whi _ w656)
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → d1.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf1 q fun hx => hB.psSt q hq (hX q hx)
  have h280 : ∀ q, InRange (psP m) 280 q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq => hps q (.inl hq)
  have hs : RoundPoly.selfOf d1 = psP m := hdi
  have hvv : RoundPoly.vOf d1 = at' (psP m) 232 := by unfold RoundPoly.vOf; rw [hs]
  obtain ⟨sp, sl⟩ := StackOpenPs.hdr_in (o := 232) (by decide) h280
  have sc : capAt d1.dmem (at' (psP m) 232) = capAt st.data.dmem (at' (psP m) 232) := by
    unfold capAt; rw [StackOpenPs.word_in (o := 232) (by decide) h280]
  have hcap : RoundPoly.capM d1 = capAt st.data.dmem (at' (psP m) 232) := by
    unfold RoundPoly.capM; rw [hvv, sc]
  have hptr : RoundPoly.ptrM d1 = ptrAt st.data.dmem (at' (psP m) 232) := by unfold RoundPoly.ptrM; rw [hvv, sp]
  have hlen : RoundPoly.lenM d1 = lenAt st.data.dmem (at' (psP m) 232) := by unfold RoundPoly.lenM; rw [hvv, sl]
  have hn4 : RoundPoly.nOf d1 = 4 := by unfold RoundPoly.nOf; rw [hdx]; rfl
  have hx : RoundPoly.xsP d1 = fa m 520 := hsi
  have e520 : (fa m 520).toNat = (G m).toNat + 520 := fa_nat hpre (by decide)
  have pM : Mapped m.dmem (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).1
  have pN : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
  obtain ⟨pA, -⟩ := ps_stack hpre
  have pN' := pN
  unfold NoWrap at pN'
  have hlv : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => lo_reg hpre (hX _ hx) i hi rfl
  -- The frame's coefficients and the window: stack bytes.
  have stkM : ∀ {b : BitVec 64} {n : Nat}, (W K m).toNat ≤ b.toNat → b.toNat + n ≤ (G m).toNat + 800 →
      Mapped m.dmem b n ∧ ∀ q, InRange b n q → ¬PsBlocks m q := fun {b n} h1 h2 => by
    obtain ⟨bM, bN, -⟩ := ConstraintsProveSetupPre.win hpre (KeptOut.of_kept (Kept.refl m.dmem) _) h1 h2
    refine ⟨bM, fun q hq hp => ?_⟩
    have := (hpre.psBlk q hp).1 (Stack K m) (by simp [wrL])
    unfold NoWrap at bN
    have h4 := hpre.stk.wNw
    unfold NoWrap at h4
    rw [inRange_iff bN] at hq
    exact this (by show InRange (W K m) (stack + K + 8) q; rw [inRange_iff (by omega)]; omega)
  obtain ⟨xM, xP⟩ := stkM (b := fa m 520) (n := 64) (by rw [e520]; omega) (by rw [e520]; omega)
  obtain ⟨wM0, wP⟩ := stkM (b := W 648 d1) (n := stack + 656) wlo (whi _ (Nat.le_refl _))
  have rcR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have rM : Mapped m.dmem (KeccakF.tbl KeccakF.rcL) 192 := (hpre.roMap _ rcR).1
  have rN : NoWrap (KeccakF.tbl KeccakF.rcL) 192 := (hpre.roMap _ rcR).2
  have rP : ∀ q, InRange (KeccakF.tbl KeccakF.rcL) 192 q → ¬PsBlocks m q := fun q hq hp =>
    (hpre.psBlk q hp).2 _ rcR hq
  have rS : Apart (KeccakF.tbl KeccakF.rcL) 192 (psP m) 280 :=
    hpre.roSep _ rcR (psP m, 280) (by simp [wrL]) (by show (192 : Nat) ≠ 0; decide)
      (by show (280 : Nat) ≠ 0; decide)
  have hfr := fr_lo hpre hB hf1 hX
  refine ⟨⟨by rw [e24]; omega, wM, wN, wG, hdf1.trans (hB.df.trans hpre.df)⟩, by rw [e24]; omega, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, fun hc => ?_, fun hc => ?_, ?_, rN, ?_, ?_, hpre.rcG, fun hc => ?_, ?_, ?_, ?_, ?_, ?_,
    fun hc => ?_, ?_, ?_, ?_⟩
  · rw [hs, ← BitVec.add_zero (psP m),
      word_congr fun i hi => h280 _ (by rw [BitVec.add_zero]; exact StackOpenPs.inR (by omega)), BitVec.add_zero]
    exact hB.gw
  · show (word d1.dmem (RoundPoly.selfOf d1 + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [hs, StackOpenPs.word_in (o := 224) (by decide) h280]
    exact hB.n4
  · rw [hs]; exact mapped_ko hko1 (pM.mono (by decide)) fun i hi hp => (hpre.psBlk _ hp).1 (psP m, 280)
      (by simp [wrL]) (StackOpenPs.inR (by omega))
  · rw [hs]; unfold NoWrap; omega
  · rw [hs]; exact hpre.pG.mono (by decide) (Nat.le_refl _)
  · rw [hs]; unfold Apart at pA ⊢; rw [eW]; omega
  · rw [hvv]
    exact hB.psOk.stream.keep (StackOpenPs.word_in (o := 232) (by decide) h280) sp sl hlv hk1
  · rw [hcap] at hc; rw [hptr, hcap]
    exact sbk_apart hB wM0 wP hc (by omega)
  · rw [hcap] at hc; rw [hptr, hcap, hs]
    exact (sbk_apart hB pM (fun q hq hp => (hpre.psBlk q hp).1 (psP m, 280) (by simp [wrL]) hq) hc
      (by decide)).mono (Nat.le_refl _) (by decide)
  · intro i hi
    rw [← (ImageFacts.keccakF_tables hpre.img).1 i hi]
    exact ro_keep hpre hfr rcR (by
      have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
      rw [inRange_iff rN, toNat_add_ofNat _ _ (by unfold NoWrap at rN; omega)]; omega)
  · rw [hs]; exact rS.mono (Nat.le_refl _) (by decide)
  · exact ConstraintsProveSetupPre.win hpre hko1 (b := W 648 d1) (n := stack + 648 + 8) wlo (whi _ w656)
      |>.2.2.2 _ rcR (by show (192 : Nat) ≠ 0; decide) (by omega) |>.mono (Nat.le_refl _) (by omega)
  · rw [hcap] at hc; rw [hptr, hcap]
    exact (sbk_apart hB rM rP hc (by decide)).symm
  · rw [hx, hn4]
    exact mapped_ko hko1 xM fun i hi hp => xP _ (StackOpenPs.inR hi) hp
  · rw [hx, hn4]; unfold NoWrap; rw [e520]; omega
  · rw [hx, hn4, hs]; unfold Apart at pA ⊢; rw [e520]; omega
  · rw [hx, hn4]; unfold Apart; rw [e520, eW]; omega
  · rw [hx, hn4]
    exact (ConstraintsProveSetupPre.win hpre hko1 (b := fa m 520) (n := 64) (by rw [e520]; omega)
      (by rw [e520]; omega)).2.2.1
  · rw [hcap] at hc; rw [hptr, hcap, hx, hn4]
    exact (sbk_apart hB xM xP hc (by decide)).symm
  · rw [hlen, hn4]; exact hfit
  · unfold RoundPoly.eqOf; rw [hcx]; decide
  · rw [hn4]; decide

end

end

end X86.Pilot.ConstraintsProveKit
