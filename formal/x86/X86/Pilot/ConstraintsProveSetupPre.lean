module

public import X86.Pilot.ConstraintsProveCall
public import X86.Pilot.ConstraintsProveInit
public import X86.Pilot.ConstraintsProveMax

/-!
# `constraints::prove`: `eq_table`'s precondition at its call

The call (directive 82) from the frame: RSP 8 below it, the output at frame 472, `zeta` in RSI, `n - 1` in RDX.
`eq_table`'s window (`EqTab.Z D (n - 1)` bytes below its return address) lies in the stack below the frame; the
output in the frame; `zeta` and the reduction tables read-only, apart from both.
-/

namespace X86.Pilot.ConstraintsProveSetupPre

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveInit (Apart.sub)
open X86.Pilot.ConstraintsProveMax (maxTau_le)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `n ≤ 40`. -/
theorem n40 (hpre : Pre K Kc D m) : nOf m ≤ 40 := maxTau_le fun a ha => (hpre.airs a ha).tau

/-- **A range of the stack up to the frame's top**: mapped, not wrapping, apart from the registry and the read-only
ranges. -/
theorem win (hpre : Pre K Kc D m) {d : DataMem} (hko : KeptOut m.dmem d (PsBlocks m)) {b : BitVec 64} {n : Nat}
    (h1 : (W K m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (G m).toNat + 800) :
    Mapped d b n ∧ NoWrap b n ∧ Apart b n base size ∧
      ∀ r ∈ roL m, r.2 ≠ 0 → n ≠ 0 → Apart r.1 r.2 b n := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hS := hpre.wMap (Stack K m) (by simp)
  have hn := hS.2
  simp only [Stack] at hS hn
  unfold NoWrap at hn
  have hp := part_ok (b := b) (n := n) hS.1 hS.2 (Kept.refl m.dmem) h1 (by omega)
  refine ⟨mapped_ko hko hp.1 fun i hi hq => (hpre.psBlk _ hq).1 (Stack K m) (by simp [wrL]) ?_, hp.2,
    Apart.sub hpre.stk.wG h1 (by omega) (Nat.le_refl _) (Nat.le_refl _), fun r hr h0 hn0 => ?_⟩
  · show InRange (W K m) (stack + K + 8) _
    rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
    omega
  · exact Apart.sub (hpre.roSep r hr (Stack K m) (by simp [wrL]) h0 (by show stack + K + 8 ≠ 0; omega))
      (Nat.le_refl _) (Nat.le_refl _) h1 (by simp only [Stack]; omega)

/-- **`eq_table`'s precondition** at its call from the frame (`d`: RSP 8 below the frame, the output at frame 472,
`zeta` in RSI, `n - 1` in RDX), the entry's bytes kept outside `Wr`. -/
theorem eqtPre (hpre : Pre K Kc D m) {d : MachineData} (hfr : SameOutside m.dmem d.dmem (Wr K m))
    (hko : KeptOut m.dmem d.dmem (PsBlocks m)) (hsp : (rspOf d).toNat = (G m).toNat - 8)
    (hdi : reg d .rdi = fa m 472) (hsi : reg d .rsi = zP m) (hdx : (reg d .rdx).toNat = nOf m - 1)
    (hdf : d.df = false) : EqTab.Pre D d := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hk := hpre.dLo
  have h40 := n40 hpre
  have hzl := hpre.zl
  have hnd : EqTableSerial.nOf d = nOf m - 1 := hdx
  have hZ : EqTab.Z D (EqTableSerial.nOf d) ≤ stack + D + 512 := by
    unfold EqTab.Z; rw [hnd]; omega
  have hZ0 : stack + D + 176 ≤ EqTab.Z D (EqTableSerial.nOf d) := by unfold EqTab.Z; omega
  have hKn : (EqTab.K D d).toNat = (G m).toNat - 8 - EqTab.Z D (EqTableSerial.nOf d) := by
    unfold EqTab.K; rw [toNat_below (by omega), hsp]
  obtain ⟨wM, wN, wG, -⟩ := win hpre hko (b := EqTab.K D d) (n := EqTab.Z D (EqTableSerial.nOf d) + 8)
    (by omega) (by omega)
  have hf := fa_nat hpre (o := 472) (by decide)
  obtain ⟨oM, oN, oG, oR⟩ := win hpre hko (b := fa m 472) (n := 24) (by omega) (by omega)
  have hout : EqTableSerial.outOf d = fa m 472 := hdi
  have hrp : EqTableSerial.rP d = zP m := hsi
  have hzm := hpre.roMap (zP m, 16 * zN m) (by simp [roL])
  have hzn := hzm.2
  simp only at hzn
  unfold NoWrap at hzn
  have hzS := hpre.zS
  have tbl : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3], EqTab.Tbl D d t := by
    intro t ht
    have hr : (t, 16) ∈ roL m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [roL]
    obtain ⟨tal, tw0, tw1, tG⟩ := hpre.tb t ht
    have tm := ro_map hpre hko hr (o := 0) (n := 16) (by decide) (Nat.le_refl _)
    rw [add_ofNat_zero] at tm
    have tn := tm.2
    unfold NoWrap at tn
    have tS := hpre.roSep _ hr (Stack K m) (by simp [wrL]) (by simp) (by show stack + K + 8 ≠ 0; omega)
    refine ⟨tm.1, tm.2, tal, ?_, ?_, ?_, tG, ?_⟩
    · have := ro_word hpre hfr hr (o := 0) (by simp)
      rw [add_ofNat_zero] at this
      rw [this, tw0]
    · have := ro_word hpre hfr hr (o := 8) (by simp)
      rw [this, tw1]
    · exact Apart.sub tS (Nat.le_refl _) (Nat.le_refl _) (by simp only [Stack]; omega) (by simp only [Stack]; omega)
    · rw [hout]; exact oR _ hr (by simp) (by decide)
  have hKn' := hKn
  rw [hnd] at hKn'
  refine ⟨by omega, by rw [hsp]; omega, wM, wN, wG, by rw [hnd]; omega, by rw [hout]; exact oM,
    by rw [hout]; exact oN, ?_, by rw [hout]; exact oG, ?_, ?_, ?_, ?_, ?_, tbl _ (by simp), tbl _ (by simp),
    tbl _ (by simp), hdf, hpre.z32⟩
  · rw [hout]; unfold Apart; omega
  · rw [hrp, hnd]
    exact mapped_ko hko (fun i hi => hzm.1 i (by simp only; omega)) fun i hi hq =>
      (hpre.psBlk _ hq).2 _ (by simp [roL] : (zP m, 16 * zN m) ∈ roL m)
        (show InRange (zP m) (16 * zN m) _ by rw [inRange_iff hzn, toNat_add_ofNat _ _ (by omega)]; omega)
  · rw [hrp, hnd]; unfold NoWrap; omega
  · rw [hrp, hnd]
    have : EqTab.Z D (nOf m - 1) ≤ stack + D + 512 := by unfold EqTab.Z; omega
    exact Apart.sub hzS.1 (Nat.le_refl _) (by omega) (by omega) (by omega)
  · rw [hrp, hnd]
    exact Apart.sub hzS.2 (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  · rw [hrp, hnd, hout]
    exact Apart.sub hzS.1 (Nat.le_refl _) (by omega) (by omega) (by omega)

end

end

end X86.Pilot.ConstraintsProveSetupPre
