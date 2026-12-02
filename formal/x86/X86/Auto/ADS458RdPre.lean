module

public import X86.Auto.ADS458Pre
public import X86.Pilot.ADHigh4

/-!
# `aggregate_deferred_claims`, step `c458`: `round`'s precondition at the call

From the cut's footprint as the classic frame (`fr_of_foot`) and the high rounds' state (`Hi`): the loaded image and
the entry's read-only bytes at the call, the ranges `round` separates, `round`'s `Pre` at RSP 800 below the entry's.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split
open X86.Sym
open X86.Pilot.ADKit (wsep wr_nw geo win_map win_part ro_win)
open X86.Pilot.ADCallPre (Env0 ro_nw)
open X86.Pilot.ADHigh (sep_split sep_symm img_win img_new blk_nw)
open X86.Pilot.ADGrind (heap_fix fixL fix_map blk_map)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- The four vectors `round` takes, headers in the frame. -/
def hdS (m : MachineData) : List (BitVec 64) := [fa m 184, fa m 72, fa m 144, fa m 96]

/-- **The entry's read-only bytes, the window mapped, DF clear**, at a point whose frame is the entry's. -/
theorem env0_of (hpre : Pre K Kc m) {d : MachineData}
    (hfr : SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none))
    (hko : KeptOut m.dmem d.dmem (InRange (sBlk m).1 (sBlk m).2)) (hdf : d.df = false) : Env0 K m d :=
  ⟨fun r hr i hi => hfr _ fun h => h.elim (X86.Pilot.ADKit.not_wr hpre (hpre.roMap r hr).2
      (fun w hw h0 => hpre.roSep r hr w hw (by omega) h0) hi) fun hn => by
    have := (hpre.roMap r hr).1 i hi
    rw [hn] at this
    simp at this, win_map hpre hko, hdf⟩

/-- **The loaded image** at a point whose frame is the entry's. -/
theorem img458 (hpre : Pre K Kc m) {d : MachineData}
    (hfr : SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) :
    X86.Code.ImageLoaded d := by
  refine Loaded.of_sameOutside hpre.img hfr
    ((DataTree.All.and hpre.img (PSumImg.imgAll hpre.imgSep)).imp fun _ _ _ ⟨hd, hs⟩ i hi hw => ?_)
  rcases hw with h | h
  · exact hs i hi h
  · have := SOCImg.DirsAt.mapped hd i hi
    rw [h] at this
    exact absurd this (by decide)

/-- RSP at the call, as a number. -/
theorem rsp800 (hpre : Pre K Kc m) : (rspOf m - 800#64).toNat = (rspOf m).toNat - 800 :=
  toNat_below (by obtain ⟨h1, h2, -⟩ := geo hpre; omega_only [h1, h2])

omit [XHostV] [AllocModel] in
theorem hsHi_hdS {v : BitVec 64} (hv : v ∈ hdS m) : v ∈ hsHi m := by
  simp only [hdS, List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [hsHi, hsLo, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with rfl | rfl | rfl | rfl <;> simp

/-- **The ranges `round` separates**: the state, the four headers, the window, then the blocks and the registry. -/
theorem sep458 (hpre : Pre K Kc m) {d : MachineData} (hH : Heap K m d.dmem (hsHi m) [])
    (hsp : rspOf d = rspOf m - 800#64) :
    ADCallees.Sep ((fa m 512, 232) :: (hdS m).map (fun v => (v, 24)) ++ (hdS m).map (fun v => blkR d.dmem v 16) ++
      [(MallocKit.W Kc d, stack + Kc + 8), (base, size)]) := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (rspOf m).toNat - 800 - (stack + Kc) := by
    unfold MallocKit.W
    have e8 := rsp800 hpre
    rw [hsp, toNat_below (by rw [e8]; omega_only [h1, h2, h3]), e8]
  have f512 := (fa_nat hpre (o := 512) (by decide))
  have f184 := (fa_nat hpre (o := 184) (by decide))
  have f72 := (fa_nat hpre (o := 72) (by decide))
  have f144 := (fa_nat hpre (o := 144) (by decide))
  have f96 := (fa_nat hpre (o := 96) (by decide))
  have hperm : List.Perm ((fa m 512, 232) :: (hdS m).map (fun v => (v, 24)) ++
      (hdS m).map (fun v => blkR d.dmem v 16) ++ [(MallocKit.W Kc d, stack + Kc + 8), (base, size)])
      ([(fa m 512, 232), (fa m 184, 24), (fa m 72, 24), (fa m 144, 24), (fa m 96, 24),
        (MallocKit.W Kc d, stack + Kc + 8)] ++
      [blkR d.dmem (fa m 184) 16, blkR d.dmem (fa m 72) 16, blkR d.dmem (fa m 144) 16, blkR d.dmem (fa m 96) 16,
        (base, size)]) := by
    simp only [hdS, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (List.perm_middle (a := (MallocKit.W Kc d, stack + Kc + 8))
      (l₁ := [blkR d.dmem (fa m 184) 16, blkR d.dmem (fa m 72) 16, blkR d.dmem (fa m 144) 16,
        blkR d.dmem (fa m 96) 16]) (l₂ := [(base, size)]))))))
  unfold ADCallees.Sep
  refine (hperm.pairwise_iff fun {_ _} h => sep_symm h).mpr (sep_split (w := W K m) (N := stack + K + 8) ?_ ?_ ?_ ?_)
  · simp only [ADCallees.Sep, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro _ _ <;>
      unfold Apart <;>
      dsimp -failIfUnchanged only <;> omega_only [f512, f184, f72, f144, f96, hW, h1, h2, h3, hw]
  · have hsep := hH.sep
    simp only [hsHi, hsLo, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
      at hsep
    unfold ADCallees.Sep at hsep
    refine List.Pairwise.sublist ?_ hsep
    open List.Sublist in
    exact cons _ (cons_cons _ (cons_cons _ (cons _ (cons_cons _ (cons_cons _ (cons _ (cons _ (cons _ (cons _
      (cons_cons _ .slnil))))))))))
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      omega_only [f512, f184, f72, f144, f96, hW, h1, h2, h3, hw]
  · intro b hb hb0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact heap_fix hH (hsHi_hdS (by simp [hdS])) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact heap_fix hH (hsHi_hdS (by simp [hdS])) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact heap_fix hH (hsHi_hdS (by simp [hdS])) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact heap_fix hH (hsHi_hdS (by simp [hdS])) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact hpre.stk.wG.symm

omit [XHostV] [AllocModel] in
theorem hdS_fa {v : BitVec 64} (hv : v ∈ hdS m) : ∃ o, v = fa m o ∧ 72 ≤ o ∧ o + 24 ≤ 744 := by
  simp only [hdS, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨184, rfl, by decide, by decide⟩
  · exact ⟨72, rfl, by decide, by decide⟩
  · exact ⟨144, rfl, by decide, by decide⟩
  · exact ⟨96, rfl, by decide, by decide⟩

/-- **`round`'s precondition at the high rounds' call.** -/
theorem rd_pre458 (hpre : Pre K Kc m) (hKc : 784 ≤ Kc) {d : MachineData} (hE : Env0 K m d)
    (himg : X86.Code.ImageLoaded d) (hH : Heap K m d.dmem (hsHi m) [])
    (hsp : rspOf d = rspOf m - 800#64) (hK0 : stack + Kc ≤ (rspOf d).toNat)
    (hdi : reg d .rdi = fa m 512) (hsi : reg d .rsi = fa m 184) (hdx : reg d .rdx = fa m 72)
    (hcx : reg d .rcx = fa m 144) (h8 : reg d .r8 = fa m 96)
    (hWm : Mapped d.dmem (rspOf d - BitVec.ofNat 64 (stack + Kc)) (stack + Kc + 8))
    (hWn : NoWrap (rspOf d - BitVec.ofNat 64 (stack + Kc)) (stack + Kc + 8))
    (hWg : Apart (rspOf d - BitVec.ofNat 64 (stack + Kc)) (stack + Kc + 8) base size)
    {f : Fs} (hfs : Tr m d.dmem f) (hg : f.ground = none) (hpd : f.pend.toNat ≤ 4)
    (hu2 : 2 ≤ lenAt d.dmem (fa m 144))
    (hlen : 2 * (lenAt d.dmem (fa m 144) / 2) ≤ lenAt d.dmem (fa m 96))
    (hfit : lenAt d.dmem (fa m 184) + 2 < 2 ^ 56 ∧ lenAt d.dmem (fa m 72) + 1 < 2 ^ 56) :
    X86.Pilot.ADRound.Pre Kc d := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (rspOf m).toNat - 800 - (stack + Kc) := by
    unfold MallocKit.W
    have e8 := rsp800 hpre
    rw [hsp, toNat_below (by rw [e8]; omega_only [h1, h2, h3]), e8]
  have eS : RoundAD.selfOf d = fa m 512 := hdi
  have eH : RoundAD.hdrs d = hdS m := by
    simp only [RoundAD.hdrs, RoundAD.msOf, RoundAD.csOf, RoundAD.uOf, RoundAD.mOf, hsi, hdx, hcx, h8, hdS]
  have eB : RoundAD.blks d = (hdS m).map (blkR d.dmem · 16) := by unfold RoundAD.blks; rw [eH]
  have eU : RoundAD.uOf d = fa m 144 := hcx
  have eM : RoundAD.mOf d = fa m 96 := h8
  have eMs : RoundAD.msOf d = fa m 184 := hsi
  have eCs : RoundAD.csOf d = fa m 72 := hdx
  have e1 : (W K m).toNat ≤ (MallocKit.W Kc d).toNat := by omega_only [hW, hw, h1, h2]
  have e2 : (MallocKit.W Kc d).toNat + (stack + Kc + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, h1, h2, h3]
  have hWp := win_part hpre hE.win e1 e2
  obtain ⟨s1, s2⟩ := fa_win hpre (o := 512) (n := 232) (by decide)
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have hhd : ∀ v ∈ hdS m, (W K m).toNat ≤ v.toNat ∧ v.toNat + 24 ≤ (rspOf m).toNat + 8 := fun v hv => by
    obtain ⟨o, rfl, ho1, ho2⟩ := hdS_fa hv
    exact fa_win hpre (o := o) (n := 24) (by omega)
  have g := hpre.stk.wG
  unfold Apart at g
  have hal : (rspOf d).toNat % 16 = 8 := by
    have := hpre.al
    rw [hsp, rsp800 hpre]
    omega_only [this, h1, h2]
  refine ⟨⟨⟨hK0, hWm, hWn, hWg, hE.df⟩, hal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hE.rcAt hpre, hE.map hpre mT, hpre.tAl, himg, ?_,
    fun l hl => ⟨(hpre.tbls l (List.mem_cons_of_mem _ hl)).1, (hpre.tbls l (List.mem_cons_of_mem _ hl)).2.1⟩⟩,
    by rw [eS]; exact hfs.2, by rw [eU]; exact hu2, hKc, ro_nw hpre mR,
    (hpre.tbls ".LCPI.Leaves_4f5325c5.5" (by simp)).2.2, ?_, ?_⟩
  · rw [eS, hfs.1]; exact hg
  · rw [eS, hfs.1]; exact hpd
  · rw [eS]; exact (win_part hpre hE.win s1 s2).1
  · rw [eS]; exact (win_part hpre hE.win s1 s2).2
  · rw [eH]; exact fun v hv => hH.vec v (hsHi_hdS hv)
  · rw [eH]
    intro v hv
    obtain ⟨a, b⟩ := hhd v hv
    exact win_part hpre hE.win a b
  · rw [eS, eH, eB]; exact sep458 hpre hH hsp
  · rw [eU, eM]; exact hlen
  · rw [eMs, eCs]; exact hfit
  · rw [eS, eH, eB]
    intro q hq ⟨r, hr, hin⟩
    rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_cons, List.mem_singleton] at hr
    rcases hr with ((rfl | hr) | hr) | rfl | rfl
    · exact img_win hpre s1 s2 hq hin
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨a, b⟩ := hhd v hv
      exact img_win hpre a b hq hin
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      exact img_new hpre (hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (hsHi_hdS hv)))) hq hin
    · exact img_win hpre e1 e2 hq hin
    · exact hpre.imgSep q hq ⟨(base, size), by simp [wrL], hin⟩
  · rw [eH]
    intro v hv
    obtain ⟨a, b⟩ := hhd v hv
    unfold Apart
    omega_only [a, b, g, hw, h1]
  · rw [eS]
    unfold Apart
    omega_only [s1, s2, g, hw, h1]

end

end

end X86.Auto.ADS
