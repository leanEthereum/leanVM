module

public import X86.Auto.ADS458Oth
public import X86.Pilot.ADHigh7
public import X86.Pilot.ADGrind14
public import X86.Pilot.ADKit

/-!
# `aggregate_deferred_claims`, step `c458`: the high rounds' state after `round`

`Hi` at round `j + 1` from `Hi` at `j` and `round`'s post (with the held-challenge word zero and the registry
kept, `ADHigh.PostZ`); and the lengths `round`'s precondition asks.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split
open X86.Sym
open X86.Pilot.ADHigh (step1_ms step1_cs step1_fs step1_u step1_m rhi_succ rhi_len rlo_len rhi_fs pow_blk inOf_nW)
open X86.Pilot.ADGrind (vecV_len elem_ok vecV_keep)
open X86.Pilot.ADKit (geo heap_lo)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- **The lengths `round`'s precondition asks** at round `j < vars - 10`. -/
theorem rd_lens458 (hpre : Pre K Kc m) {d : DataMem} {n j : Nat} (hHi : Hi K m n j d) (hlt : 10 + j < vars m) :
    2 ≤ lenAt d (fa m 144) ∧ 2 * (lenAt d (fa m 144) / 2) ≤ lenAt d (fa m 96) ∧
      lenAt d (fa m 184) + 2 < 2 ^ 56 ∧ lenAt d (fa m 72) + 1 < 2 ^ 56 := by
  have v40 := hpre.v40
  obtain ⟨l1, l2, l3, l4⟩ := rhi_len gS (I0 m) n j
  obtain ⟨r1, r2⟩ := rlo_len gS (I0 m) n
  have hn : (I0 m).nW = 2 ^ vars m := by rw [show (I0 m).nW = nW m from inOf_nW m]; exact hpre.pow2
  rw [hn, pow_blk (by omega)] at l3 l4
  have ea : lenAt d (fa m 144) = 2 ^ (vars m - 10 - j) := by
    rw [← vecV_len, hHi.rows]; exact l3
  have eb : lenAt d (fa m 96) = 2 ^ (vars m - 10 - j) := by
    rw [← vecV_len, hHi.wts]; exact l4
  have ec : lenAt d (fa m 184) = 21 + 2 * j := by
    rw [← vecV_len, hHi.ms]; simp [r1, l1]; omega
  have ed : lenAt d (fa m 72) = 10 + j := by
    rw [← vecV_len, hHi.cs]; simp [r2, l2]
  have h2 : 2 ≤ 2 ^ (vars m - 10 - j) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (vars m - 10 - j) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by omega, by rw [ea, eb]; omega, by omega, by omega⟩

/-- **`Hi` after a high round's `round`.** -/
theorem rd_post458 (hpre : Pre K Kc m) {d d' : MachineData} {n j : Nat} (hHi : Hi K m n j d.dmem)
    (hko : KeptOut m.dmem d.dmem (InRange (sBlk m).1 (sBlk m).2)) (hsp : rspOf d = rspOf m - 800#64)
    (eS : RoundAD.selfOf d = fa m 512) (eH : RoundAD.hdrs d = hdS m) (eU : RoundAD.uOf d = fa m 144)
    (eM : RoundAD.mOf d = fa m 96) (eMs : RoundAD.msOf d = fa m 184) (eCs : RoundAD.csOf d = fa m 72)
    (hq : X86.Pilot.ADHigh.PostZ Kc d d') : Hi K m n (j + 1) d'.dmem := by
  obtain ⟨⟨hfs2, hvec2, hms2, hcs2, hu2, hm2, hsep2, hso2, hsv2⟩, hg02, hlv2⟩ := hq
  have eB : RoundAD.blks d = (hdS m).map (blkR d.dmem · 16) := by unfold RoundAD.blks; rw [eH]
  have hmsg : RoundAD.msg d = roundMsg gS (rhi gS (I0 m) n j).2.2.2.1 (rhi gS (I0 m) n j).2.2.2.2 := by
    unfold RoundAD.msg
    rw [eU, eM, hHi.rows, hHi.wts]
  have hsmp : RoundAD.smp d = sampleV (obs (obs (rhi gS (I0 m) n j).2.2.1
      (roundMsg gS (rhi gS (I0 m) n j).2.2.2.1 (rhi gS (I0 m) n j).2.2.2.2).1)
      (roundMsg gS (rhi gS (I0 m) n j).2.2.2.1 (rhi gS (I0 m) n j).2.2.2.2).2) := by
    unfold RoundAD.smp
    rw [eS, hHi.fs.1, hmsg]
  have hso2' : SameOutside d.dmem d'.dmem (X86.Pilot.ADRound.Dty Kc d) := hso2
  obtain ⟨hw2, hv2⟩ := oth_keep458 hpre hHi.hp hko hsp eS eH hso2'
  have hnv : ∀ v ∈ hdS m, VecAt d'.dmem v 16 ∧ ∀ i < (blkR d'.dmem v 16).2,
      InAny ((hdS m).map (blkR d.dmem · 16)) ((blkR d'.dmem v 16).1 + BitVec.ofNat 64 i) ∨
        d.dmem.get? ((blkR d'.dmem v 16).1 + BitVec.ofNat 64 i) = none := fun v hv => by
    obtain ⟨a, b⟩ := hvec2 v (by rw [eH]; exact hv)
    refine ⟨a, fun i hi => ?_⟩
    have := b i hi
    rwa [eB] at this
  have hsN : ADCallees.Sep ((hdS m).map (blkR d'.dmem · 16) ++ [(base, size)]) := by
    rw [eH] at hsep2
    simp only [hdS, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hsep2 ⊢
    unfold ADCallees.Sep at hsep2 ⊢
    refine List.Pairwise.sublist ?_ hsep2
    open List.Sublist in
    exact cons _ (cons _ (cons _ (cons _ (cons _ (cons_cons _ (cons_cons _ (cons_cons _ (cons_cons _
      (cons _ (cons_cons _ .slnil))))))))))
  have hkp : KeptOut d.dmem d'.dmem (InAny ((hdS m).map (blkR d.dmem · 16))) :=
    fun q hn hq => hsv2.2.1 q (by rw [eB]; exact hn) hq
  obtain ⟨hH2, -⟩ := heap_rd458 hpre hHi.hp hko hnv hsN hw2 (fun q hq hn => hlv2 q hq (by rw [eB]; exact hn)) hkp
  have hsv := hv2 (sv m) (by simp [othS])
  have h120 := hv2 (fa m 120) (by simp [othS])
  refine ⟨⟨hHi.lo.nonce, by rw [hsv]; exact hHi.lo.us, by rw [h120]; exact hHi.lo.lw⟩,
    ⟨by rw [← eS, hfs2, hsmp, rhi_succ, X86.Pilot.ADHigh.step1_fs], by rw [← eS]; exact hg02⟩, hH2,
    ?_, ?_, ?_, ?_⟩
  · rw [← eMs, hms2, eMs, hHi.ms, hmsg, rhi_succ, X86.Pilot.ADHigh.step1_ms, List.append_assoc]
  · rw [← eCs, hcs2, eCs, hHi.cs, hsmp, rhi_succ, X86.Pilot.ADHigh.step1_cs, List.append_assoc]
  · rw [← eU, hu2, eU, hHi.rows, hsmp, rhi_succ, X86.Pilot.ADHigh.step1_u]
  · rw [← eM, hm2, eM, hHi.wts, hsmp, rhi_succ, X86.Pilot.ADHigh.step1_m]

/-- **`Hi` through a write of the return slot** (or any bytes in `[RSP - 800, RSP - 792)`). -/
theorem hi_keep458 (hpre : Pre K Kc m) {d d' : DataMem} {n j : Nat} (hHi : Hi K m n j d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (rspOf m).toNat - 800 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 792) (hk : Kept d d') :
    Hi K m n j d' := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := X86.Pilot.ADKit.Sep.ap hpre.wSep (i := 1) (j := 3)
    (by decide) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have hhd : ∀ v ∈ hsHi m, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have hx' := hX _ hx
    simp only [hsHi, hsLo, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    have f : ∀ o, o + 24 ≤ 744 → 72 ≤ o → v = fa m o → False := fun o ho1 ho2 e => by
      have := fa_nat hpre (o := o) (by omega)
      rw [e, toNat_add_ofNat _ _ (by omega_only [this, h1, h3, ho1, hi]), this] at hx'
      omega_only [hx', hi, ho2, h1]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [toNat_add_ofNat _ _ (by omega)] at hx'
      omega_only [hx', hi, aSW, hw, h1, h2]
    · exact f 184 (by decide) (by decide) rfl
    · exact f 72 (by decide) (by decide) rfl
    · exact f 120 (by decide) (by decide) rfl
    · exact f 144 (by decide) (by decide) rfl
    · exact f 96 (by decide) (by decide) rfl
  have hel : ∀ v ∈ hsHi m, ∀ i < 16 * lenAt d v, ¬X (ptrAt d v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    obtain ⟨-, -, hout⟩ := elem_ok hpre hHi.hp hv hi
    have := hX _ hx
    omega_only [this, hout, hw, h1, h2]
  have hv : ∀ v ∈ hsHi m, vecV d' v = vecV d v := fun v hv =>
    vecV_keep hf (fun i hi => hhd v hv i hi) fun i hi => hel v hv i hi
  have hsvm : sv m ∈ hsHi m := by simp [hsHi, hsLo]
  have h120 : fa m 120 ∈ hsHi m := by simp [hsHi, hsLo]
  have h184 : fa m 184 ∈ hsHi m := by simp [hsHi, hsLo]
  have h72 : fa m 72 ∈ hsHi m := by simp [hsHi, hsLo]
  have h144 : fa m 144 ∈ hsHi m := by simp [hsHi, hsLo]
  have h96 : fa m 96 ∈ hsHi m := by simp [hsHi, hsLo]
  have h512 : ∀ i < 232, ¬X (fa m 512 + BitVec.ofNat 64 i) := fun i hi hx => by
    have hx' := hX _ hx
    have := fa_nat hpre (o := 512) (by decide)
    rw [toNat_add_ofNat _ _ (by omega_only [this, h1, h3, hi])] at hx'
    omega_only [hx', this, h1]
  refine ⟨⟨hHi.lo.nonce, by rw [hv _ hsvm]; exact hHi.lo.us, by rw [hv _ h120]; exact hHi.lo.lw⟩,
    ⟨(fsOf_congr fun i hi => hf _ (h512 i hi)).trans hHi.fs.1,
      (hf.word fun i hi => h512 i (by omega)).trans hHi.fs.2⟩,
    heap_lo hpre hHi.hp hf (fun q hq => by have := hX q hq; omega_only [this, hw, h1, h2]) hhd hk, ?_, ?_, ?_, ?_⟩
  · rw [hv _ h184]; exact hHi.ms
  · rw [hv _ h72]; exact hHi.cs
  · rw [hv _ h144]; exact hHi.rows
  · rw [hv _ h96]; exact hHi.wts

end

end

end X86.Auto.ADS
