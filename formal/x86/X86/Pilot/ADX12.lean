module

public import X86.Pilot.ADX11
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the value's block (542 to 544, `malloc(16)`)
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush
open X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The value's block** (542 to 544). -/
theorem step542 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {H : List Strm}
    {B : List (BitVec 64 × Nat)} {c : BitVec 64 × Nat} {st : MachineState} (hA : XP k K m n 542 H [] B c st) :
    Eventually stepX (fun st' => ∃ P, P ≠ 0 ∧ st'.data.regs.get64 .rax = P ∧ XP k K m n 544 H [(P, 16)] B c st')
      st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 544)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S542 st.data := by match_with using [S542] [hrsp] []
  ok_split w542_ok with cs0 k0 di0 sp0 ra0 ww0 rg0
  walk_open hp w542 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have h16 : (reg st1.data .rdi).toNat = 16 := by
    show (st1.data.regs.get64 .rdi).toNat = 16; rw [reg_of hm1 di0]; rfl
  have hlimW : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
    fun q h => by have := lim8 h; omega
  have hW1 : (win st1.data).toNat = (R0 m).toNat - stack := by unfold win; rw [hsp1, toNat_below (by omega)]
  have hwin1 := (win_map hpre hA.bd.ko).of_kept hk1
  have hpre1 : MallocPre st1.data := by
    have g := hpre.stk.wG
    unfold Apart at g
    have hWp := win_part hpre hwin1 (b := win st1.data) (n := stack + 8) (by omega) (by omega)
    exact ⟨by rw [hsp1]; omega, hWp.1, hWp.2, by unfold Apart; omega, hm1.df.trans (hA.bd.df.trans hpre.df)⟩
  refine call_leaf hpc1 hc.mal hpre1 fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨⟨-, hnz, hsv2⟩, hP0⟩ := hq
  obtain ⟨hF, -, hAd, hf2⟩ := hnz hP0
  rw [h16] at hF hAd hf2
  generalize hP : reg st2.data .rax = P at hF hAd hf2 hP0
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => win_reg hpre (hlimW _ hx).1 (hlimW _ hx).2 i hi rfl
  have hne : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ P := fun q hq he => by
    have := hF.2.1 0 (by decide)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq; exact absurd hq (by decide)
  have hlvB : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hAd.keep q (hne q (hk1 q hq))).trans (hlv1 q)
  -- What the walk and `malloc` write.
  have hkeep : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q →
      (q.toNat < (W K m).toNat ∨ (R0 m).toNat + 8 ≤ q.toNat) → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q a b e => by
    rw [hf2 q fun h => ?_]
    · exact hf1 q fun hx => by have := lim8 hx; omega
    rcases h with h | h | h
    · have := hk1 q a
      rw [fresh_in hF.2.1 h] at this
      exact absurd this (by decide)
    · exact b h
    · rw [inRange_iff (by omega), hW1] at h; omega
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.bd.ko.trans hk1
  have hB2 : Body K m st2 := body_alloc (pc := st2.pc) hpre hA.bd (hf1.trans hf2) (fun q h => by
      rcases h with h | h | h | h
      · exact .inl (lim_lo hpre (by decide) q h)
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b => have := hk1 q (by rw [hq]; rfl); rw [fresh_in hF.2.1 h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · rw [inRange_iff (by omega), hW1] at h; exact .inl ⟨by omega, by omega⟩)
    (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df) (by rw [hsp2, hsp1, r0_8]) hlvB
  -- The frame and the extra blocks kept.
  have hfr : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q a b => by
    obtain ⟨nb, hm0⟩ := win_ok hpre hA.bd.ko (q := q) (by omega) b
    exact hkeep q hm0 nb (.inr a)
  have hH : Heap K m st.data.dmem (hsF m) (B ++ [c]) := by simpa only [List.nil_append] using hA.hp
  have hexn : ∀ r ∈ B ++ [c], r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r hr h0 =>
    hA.exn r (by simpa only [List.nil_append] using hr) h0
  have hbk : ∀ r ∈ B ++ [c], BK st.data.dmem st2.data.dmem r := fun r hr h0 => by
    obtain ⟨hM, hN⟩ := hexn r hr h0
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨nb, ho⟩ := ex_ok hpre hH hr hN hi
      exact hkeep _ (hM i hi) nb (by omega)
    · have := hM 0 (by omega)
      rw [BitVec.add_zero] at this
      exact hlvB _ this
  have hkb : ∀ o, o + 24 ≤ 1000 → KB st.data.dmem st2.data.dmem (fa m o) 24 := fun o ho i hi => by
    have e := faI_nat hpre (o := o) (i := i) (by omega)
    exact hfr _ (by omega) (by omega)
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun i hi => by
      have e := faI_nat hpre (o := o) (i := i) (by omega)
      exact hfr _ (by omega) (by omega)
  have hpt : ∀ o, o + 16 ≤ 1000 → ptrAt st2.data.dmem (fa m o) = ptrAt st.data.dmem (fa m o) := fun o ho => by
    unfold ptrAt; rw [fa_off]; exact hwd (o + 8) (by omega)
  -- The vectors.
  have hH1 : Heap K m st1.data.dmem (hsF m) ([] ++ (B ++ [c])) := heap_lo hpre hH hf1 hlimW (fun v hv i hi hx => by
    rcases hsF_hd v hv with rfl | ⟨o, rfl, a1, a2, a3⟩
    · exact sv_win hpre (hlimW _ hx) i hi rfl
    · have := lim8 hx
      have e := faI_nat hpre (o := o) (i := i) (by omega)
      omega) hk1
  have hH2 := (heap_push hpre (A := []) (B := [(P, 16)]) hH1 hko1 (fun v hv o ho => hf2.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hvm := (fix_map hpre hko1)
      rcases hsF_hd v hv with rfl | ⟨o', rfl, a1, a2, a3⟩
      · have hm' := fix_map hpre hko1 (sv m, 24) (by simp [fixL]) (X86.Pilot.ADWt.sv_ne_base hpre) (o + i) (by omega)
        rcases hx with h | h | h
        · rw [fresh_in hF.2.1 h] at hm'; exact absurd hm' (by decide)
        · have h0 : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
          have ab : Apart (sv m) 24 base size :=
            Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
          exact not_inRange_of_apart ab hpre.sNw AllocModel.base_nw (by omega : o + i < 24) h
        · have aW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
            (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
          have hvn := hpre.sNw
          unfold Apart at aW
          unfold NoWrap at hvn
          rw [inRange_iff (by omega), hW1, toNat_add_ofNat _ _ (by omega)] at h
          omega
      · have e := faI_nat hpre (o := o') (i := o + i) (by omega)
        obtain ⟨nb, hm0⟩ := win_ok hpre hko1 (q := fa m o' + BitVec.ofNat 64 (o + i)) (by omega) (by omega)
        rcases hx with h | h | h
        · rw [fresh_in hF.2.1 h] at hm0; exact absurd hm0 (by decide)
        · exact nb h
        · rw [inRange_iff (by omega), hW1] at h; omega)
    (fun q h hq => hsv2.2.1 q hq) (fun q hq _ => hAd.keep q (hne q hq)) (fun r hr => absurd hr List.not_mem_nil)
    (fun r hr h0 => by
      obtain ⟨hM, hN⟩ := hexn r hr h0
      exact ⟨hM.of_kept hk1, hN⟩)
    (fun r hr i hi => by
      rw [List.mem_singleton] at hr; subst hr; exact .inr (hF.2.1 i hi))
    (List.pairwise_singleton _ _) (fun r hr h0 => by
      rw [List.mem_singleton] at hr; subst hr; exact ⟨hF.1, hF.2.2.2, hAd.new⟩)).1
  have hsepB : ADCallees.Sep (hBlksOf st.data.dmem (fa m 184) H) := by rw [hA.hb]; exact ex_sep (L' := [c]) hH
  obtain ⟨hh2, hb2⟩ := hints_keep hA.hh hsepB (hkb 184 (by decide)) fun r hr =>
    hbk r (List.mem_append_left _ (by rw [← hA.hb]; exact hr))
  obtain ⟨hcv2, hcs2, hcb2⟩ := vec_bk hA.cv (hkb 56 (by decide))
    (by rw [hA.hc]; exact hbk c (List.mem_append_right _ (List.mem_singleton_self c)))
  have hcs1 : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr =>
    (hsv2.1 r hr).trans (reg_cs hm1 cs0 hr)
  refine ⟨P, ?_, hP, hpc2, hB2, hA.nonce, (hcs1 .rbp rfl).trans hA.rbp, ?_, ?_, ?_, ?_, fun r hr h0 => ?_, hh2,
    hb2.trans hA.hb, hcv2, hcs2.trans hA.cs, hcb2.trans hA.hc⟩
  · exact hP0
  · rw [hpt 128 (by decide)]; exact (hcs1 .r14 rfl).trans hA.r14
  · have a : st2.data.regs.get64 .r12 = st.data.regs.get64 .r12 := hcs1 .r12 rfl
    have b : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hcs1 .r15 rfl
    rw [a, b]; exact hA.val
  · rw [hpt 104 (by decide), hpt 208 (by decide)]
    intro p hp
    rw [← hA.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hwd 16 (by decide)
    · exact hwd 32 (by decide)
    · exact hwd 152 (by decide)
  · simpa only [List.singleton_append, List.cons_append, List.append_assoc] using hH2
  · simp only [List.cons_append, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨hF.2.2.1, hF.1⟩
    · obtain ⟨hM, hN⟩ := hexn r hr h0
      exact ⟨hM.of_kept (hk1.trans hsv2.2.1), hN⟩

end

end

end X86.Pilot.ADX
