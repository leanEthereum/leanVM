module

public import X86.Pilot.ADLR3

/-!
# `aggregate_deferred_claims`'s low rounds: `round`'s precondition at the call
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`round`'s precondition at a low round's call.** -/
theorem rd_preL (hpre : Pre K Kc m) (hKc : 784 ≤ Kc) {d : MachineData} (hE : Env0 K m d)
    (hko : KeptOut m.dmem d.dmem (InRange (sBlk m).1 (sBlk m).2))
    (himg : X86.Code.ImageLoaded d) (hH : Heap K m d.dmem (hs3 m) []) (hsp : rspOf d = R0 m)
    (hdi : reg d .rdi = fa m 488) (hsi : reg d .rsi = fa m 232) (hdx : reg d .rdx = fa m 56)
    (hcx : reg d .rcx = sv m) (h8 : reg d .r8 = fa m 104) {f : Fs} (hfs : FsAt m d.dmem f)
    (hg : f.ground = none) (hpd : f.pend.toNat ≤ 4) (hu2 : 2 ≤ lenAt d.dmem (sv m))
    (hlen : 2 * (lenAt d.dmem (sv m) / 2) ≤ lenAt d.dmem (fa m 104))
    (hfit : lenAt d.dmem (fa m 232) + 2 < 2 ^ 56 ∧ lenAt d.dmem (fa m 56) + 1 < 2 ^ 56) : ADRound.Pre Kc d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  have g := hpre.stk.wG
  unfold Apart at g
  have eS : RoundAD.selfOf d = fa m 488 := hdi
  have eH : RoundAD.hdrs d = hdL m := by
    simp only [RoundAD.hdrs, RoundAD.msOf, RoundAD.csOf, RoundAD.uOf, RoundAD.mOf, hsi, hdx, hcx, h8, hdL]
  have eB : RoundAD.blks d = (hdL m).map (blkR d.dmem · 16) := by unfold RoundAD.blks; rw [eH]
  have eU : RoundAD.uOf d = sv m := hcx
  have eM : RoundAD.mOf d = fa m 104 := h8
  have eMs : RoundAD.msOf d = fa m 232 := hsi
  have eCs : RoundAD.csOf d = fa m 56 := hdx
  have e1 : (W K m).toNat ≤ (MallocKit.W Kc d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W Kc d).toNat + (stack + Kc + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre hE.win e1 e2
  obtain ⟨s0, s1, s2⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  -- The three frame headers.
  have hhd : ∀ v ∈ hdL m, v ≠ sv m → (W K m).toNat ≤ v.toNat ∧ v.toNat + 24 ≤ (rspOf m).toNat + 8 :=
    fun v hv hne => by
    simp only [hdL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (fa_win hpre (o := 232) (n := 24) (by decide)).2
    · exact (fa_win hpre (o := 56) (n := 24) (by decide)).2
    · exact absurd rfl hne
    · exact (fa_win hpre (o := 104) (n := 24) (by decide)).2
  have hsvb : size ≠ 0 → Apart (sv m) 24 base size := fun h0 =>
    Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
  have hsvm : Mapped d.dmem (sv m) 24 := by
    refine fix_map hpre hko (sv m, 24) (by simp [fixL]) fun he => ?_
    simp only [Prod.mk.injEq] at he
    have := hsvb (by have := hpre.szPos; omega)
    rw [he.1, ← he.2] at this
    unfold Apart at this
    omega
  refine ⟨⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], hE.df⟩, by rw [hsp]; exact hal, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, hE.rcAt hpre, hE.map hpre mT, hpre.tAl, himg, ?_,
    fun l hl => ⟨(hpre.tbls l (List.mem_cons_of_mem _ hl)).1, (hpre.tbls l (List.mem_cons_of_mem _ hl)).2.1⟩⟩,
    by rw [eS]; exact hfs.2, by rw [eU]; exact hu2, hKc, ro_nw hpre mR,
    (hpre.tbls ".LCPI.Leaves_4f5325c5.5" (by simp)).2.2, ?_, ?_⟩
  · rw [eS, hfs.1]; exact hg
  · rw [eS, hfs.1]; exact hpd
  · rw [eS]; exact (win_part hpre hE.win s1 s2).1
  · rw [eS]; exact (win_part hpre hE.win s1 s2).2
  · rw [eH]; exact fun v hv => hH.vec v (hdL_sub hv)
  · rw [eH]
    intro v hv
    by_cases hne : v = sv m
    · subst hne; exact ⟨hsvm, hpre.sNw⟩
    · obtain ⟨a, b⟩ := hhd v hv hne
      exact win_part hpre hE.win a b
  · rw [eS, eH, eB]; exact sep_lo hpre hH hsp
  · rw [eU, eM]; exact hlen
  · rw [eMs, eCs]; exact hfit
  · rw [eS, eH, eB]
    intro q hq ⟨r, hr, hin⟩
    rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_cons, List.mem_singleton] at hr
    rcases hr with ((rfl | hr) | hr) | rfl | rfl
    · exact img_win hpre s1 s2 hq hin
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      by_cases hne : v = sv m
      · subst hne; exact hpre.imgSep q hq ⟨(sv m, 24), by simp [wrL], hin⟩
      · obtain ⟨a, b⟩ := hhd v hv hne; exact img_win hpre a b hq hin
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      exact img_new hpre (hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (hdL_sub hv)))) hq hin
    · exact img_win hpre e1 e2 hq hin
    · exact hpre.imgSep q hq ⟨(base, size), by simp [wrL], hin⟩
  · rw [eH]
    intro v hv
    by_cases hne : v = sv m
    · subst hne; exact hsvb (by have := hpre.szPos; omega)
    · obtain ⟨a, b⟩ := hhd v hv hne
      unfold Apart
      omega_only [a, b, g, hw, h1]
  · rw [eS]
    unfold Apart
    omega_only [s1, s2, g, hw, h1]

end

end

end X86.Pilot.ADLR
