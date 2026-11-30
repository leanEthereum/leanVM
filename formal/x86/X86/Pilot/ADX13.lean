module

public import X86.Pilot.ADX12
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the value pushed (544 to 558)

The value's two words stored in its block, the vector `{1, block, 1}` at 256, `Hints::push(bc_star_hint, value)`.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush
open X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- A two-region walk's frame. -/
theorem fr2 [Labels] {d : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {m' : MachineData}
    {b0 b1 : BitVec 64} {s0 s1 : Nat} (hm : Match (Env.ofMachine d [(b0, s0), (b1, s1)] vars ret) S m')
    (hwf : (Env.ofMachine d [(b0, s0), (b1, s1)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) :
    SameOutside d.dmem m'.dmem fun q => ∃ p ∈ lim, (p.1 = 0 ∧ b0.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b0.toNat + p.2.2) ∨
      (p.1 = 1 ∧ b1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b1.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ⟨p, hp, by
    obtain ⟨r, lo, hi⟩ := p
    simp only [Env.ofMachine_regions] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb; exact .inl ⟨rfl, h1, h2⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb; exact .inr ⟨rfl, h1, h2⟩
    · simp at hb⟩

theorem h1_eq {nm : List UInt8} {e : List V} : hPush [] nm e = [(nm, [e])] := rfl

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The value pushed** (544 to 558). -/
theorem step544 {k : Nat} (hp : Placed code k) (hph : STHLv.PH Kc) (hpre : Pre K Kc m) {n : Nat}
    {B : List (BitVec 64 × Nat)} {c : BitVec 64 × Nat} {P : BitVec 64} {st : MachineState} (hP0 : P ≠ 0)
    (hrax : st.data.regs.get64 .rax = P)
    (hA : XP k K m n 544 (hPush [] (nmB m) (run gS (inOf m) n).msgs) [(P, 16)] B c st) :
    Eventually stepX (fun st' => st'.data.regs.get64 .rbx = fa m 184 ∧ ∃ B' c', XP k K m n 558
      (hOut (nmB m) (nsB m) (run gS (inOf m) n)) [] B' c' st') st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hmP : (P, 16) ∈ [(P, 16)] ++ B ++ [c] := by simp
  obtain ⟨pM, pN⟩ := hA.exn _ hmP (by simp)
  dsimp only at pM pN
  have pX := fun i (hi : i < 16) => ex_ok hpre hA.hp hmP pN hi
  have pNw := pN
  unfold NoWrap at pNw
  have pO : P.toNat + 16 ≤ (W K m).toNat ∨ (rspOf m).toNat + 24 ≤ P.toNat := by
    have a := (pX 0 (by decide)).2
    have b := (pX 15 (by decide)).2
    dsimp only at a b
    rw [BitVec.add_zero] at a
    rw [toNat_add_ofNat _ _ (by omega)] at b
    omega
  have hr0' : P.toNat + 16 ≤ (R0 m).toNat ∨ (R0 m).toNat + 1032 ≤ P.toNat := by omega
  let E := Env.ofMachine st.data [(R0 m, 1032), (P, 16)] (fun _ => 0) (Host.addrOf (k + 558)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨pM, pN⟩] [hr0']
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have halias : (Sym.reg .rax).eval E = E.base 1 + BitVec.ofInt 64 0 := hrax.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E S544 st.data := by
    match_with using [S544] [hrsp] []
    all_goals exact halias
  ok_split w544_ok with cs0 k0 sp0 m0 rg0 k1 bx1 cx1 dx1 si1 di1 sp1 ra1 w280 w272 w264 v8 v0 ww1 rg1
  walk_open hp w544 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, eqN] at h
    apply hP0
    rw [← hrax]
    apply BitVec.eq_of_toNat_eq
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h
    exact h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  -- What the walk writes: the return address, the value's header at 256, the value's block.
  let Xw : BitVec 64 → Prop := fun q => ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8) ∨
    ((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) ∨ InRange P 16 q
  have hf1 : SameOutside st.data.dmem st1.data.dmem Xw := (fr2 hm1 hwf ww1).mono fun q hq => by
    obtain ⟨p, hp, h⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rcases h with ⟨h0, a, b⟩ | ⟨h0, a, b⟩ <;> simp only at h0 a b <;>
      first
      | exact .inl ⟨by omega, by omega⟩
      | exact .inr (.inl ⟨by omega, by omega⟩)
      | exact .inr (.inr (by rw [inRange_iff pN]; omega))
  have hsE := hA.hp.sep
  unfold ADCallees.Sep at hsE
  have hsE' := hsE.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  simp only [List.cons_append] at hsE'
  have hPs := (List.pairwise_cons.mp hsE').1
  -- Bytes kept: the frame outside the writes, the other extra blocks.
  have hfrm : ∀ q, ((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264 ∨
      (R0 m).toNat + 288 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q h => hf1 q fun hx => by
    rcases hx with hx | hx | hx
    · omega
    · omega
    · rw [inRange_iff pN] at hx; omega
  have hexk : ∀ r ∈ B ++ [c], ∀ i < r.2, st1.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi => by
    have hmr : r ∈ [(P, 16)] ++ B ++ [c] := by
      rw [List.singleton_append, List.cons_append]
      exact List.mem_cons_of_mem _ hr
    have h0 : r.2 ≠ 0 := by omega
    have hrn := (hA.exn r hmr h0).2
    have hrn' := hrn
    unfold NoWrap at hrn'
    obtain ⟨-, ho⟩ := ex_ok hpre hA.hp hmr hrn hi
    have ap := hPs r hr (by simp) h0
    refine hf1 _ fun hx => ?_
    rcases hx with hx | hx | hx
    · omega
    · omega
    · exact not_inRange_of_apart ap.symm hrn pN hi hx
  have hbase : ∀ i < size, ¬Xw (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rcases hx with hx | hx | hx
    · exact win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega) (by omega) i hi rfl
    · exact win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega) (by omega) i hi rfl
    · have bn := AllocModel.base_nw
      unfold NoWrap at bn
      have hj := (pX _ hx).1
      dsimp only at hj
      rw [off_eq] at hj
      apply hj
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 hbase
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 184 := (reg_of hm1 di1).trans ((eval_ptr rfl 192).trans (r0_fa m rfl))
  have hbx1 : reg st1.data .rbx = fa m 184 := (reg_of hm1 bx1).trans ((eval_ptr rfl 192).trans (r0_fa m rfl))
  have hcx1 : reg st1.data .rcx = fa m 256 := (reg_of hm1 cx1).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = nsA := (reg_of hm1 si1).trans (trunc_eq (hpre.lab32 nsA (by simp)))
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 12 := reg_of hm1 dx1
  have hw0 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w544.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg1]; rfl) rfl ho
  have hwP : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (P + BitVec.ofNat 64 o) = (loadSym w544.S1.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz' := 16) (by rw [rg1]; rfl) rfl ho
  -- The value's vector at 256.
  have hc256 : capAt st1.data.dmem (fa m 256) = 1 := by unfold capAt; rw [← r0_add, hw0 _ (by decide), w264]; rfl
  have hp256 : ptrAt st1.data.dmem (fa m 256) = P := by
    unfold ptrAt; rw [fa_off, ← r0_add, hw0 _ (by decide), w272]; exact hrax
  have hl256 : lenAt st1.data.dmem (fa m 256) = 1 := by
    unfold lenAt; rw [fa_off, ← r0_add, hw0 _ (by decide), w280]; rfl
  have hblk : blkR st1.data.dmem (fa m 256) 16 = (P, 16) := by
    unfold blkR blkAt; rw [hc256, hp256]; rfl
  have hPl : live st1.data.dmem P = some 16 := by
    rw [hlv1]; exact hA.hp.exLive (P, 16) hmP (by simp)
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  have hev : VecAt st1.data.dmem (fa m 256) 16 := by
    refine ⟨by rw [hl256, hc256]; decide, by rw [hc256]; decide, fun _ => ?_⟩
    rw [hc256, hp256]
    refine ⟨hP0, hPl, pM.of_kept hk1, pN, ?_, ?_⟩
    · exact ex_fix hA.hp hmP (r := (base, size)) (by simp [fixL]) (by simp) (by have := hpre.szPos; omega)
    · unfold Apart; omega
  have hvV : vecV st1.data.dmem (fa m 256) = [(run gS (inOf m) n).value] := by
    unfold vecV elV
    rw [hp256, hl256]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, BitVec.add_zero]
    rw [← hA.val]
    unfold word128
    rw [hwP 8 (by decide), v8, show P = P + BitVec.ofNat 64 0 from (BitVec.add_zero P).symm, hwP 0 (by decide), v0]
    rfl
  -- What every machine keeps at the call.
  have hE := env0_body hpre hA.bd
  have hE1 : Env0 K m st1.data := by
    refine ⟨fun r hr i hi => (hf1 _ fun hx => ?_).trans (hE.ro r hr i hi), hE.win.of_kept hk1,
      hm1.df.trans hE.df⟩
    rcases hx with hx | hx | hx
    · exact ro_lo hpre hr hi (lo_nat hpre (by omega) (by omega))
    · exact ro_lo hpre hr hi (lo_nat hpre (by omega) (by omega))
    · have hro := (hpre.roMap r hr).1 i hi
      have hnw := not_wr hpre (hpre.roMap r hr).2 (fun w hw h0 => hpre.roSep r hr w hw (by omega) h0) hi
      have := hA.hp.new (P, 16) (List.mem_append_right _ hmP) _ hx (by
        rw [off_eq]; exact fun h => hnw ⟨sBlk m, by simp [wrL], h⟩)
      rw [off_eq] at this
      rw [this] at hro; exact absurd hro (by decide)
  have hX : ∀ q, Xw q → Lo K m q ∨ m.dmem.get? q = none ∨ InRange (sBlk m).1 (sBlk m).2 q := fun q hx => by
    rcases hx with hx | hx | hx
    · exact .inl (lo_nat hpre (by omega) (by omega))
    · exact .inl (lo_nat hpre (by omega) (by omega))
    · by_cases hs0 : InRange (sBlk m).1 (sBlk m).2 q
      · exact .inr (.inr hs0)
      · have := hA.hp.new (P, 16) (List.mem_append_right _ hmP) _ hx (by rw [off_eq]; exact hs0)
        rw [off_eq] at this
        exact .inr (.inl this)
  -- The hints, the challenges, the frame's words.
  have hbk : ∀ r ∈ B ++ [c], BK st.data.dmem st1.data.dmem r := fun r hr _ =>
    ⟨fun i hi => hexk r hr i hi, hlv1 _⟩
  have hsepB : ADCallees.Sep (hBlksOf st.data.dmem (fa m 184) (hPush [] (nmB m) (run gS (inOf m) n).msgs)) := by
    rw [hA.hb]
    have h := hsE'
    exact (List.pairwise_cons.mp h).2.sublist (List.sublist_append_left _ _)
  have hkb : ∀ o, o + 24 ≤ 256 → KB st.data.dmem st1.data.dmem (fa m o) 24 := fun o ho i hi => by
    have e := faI_nat hpre (o := o) (i := i) (by omega)
    exact hfrm _ (.inl ⟨by omega, by omega⟩)
  obtain ⟨hh1, hb1⟩ := hints_keep hA.hh hsepB (hkb 184 (by decide)) fun r hr =>
    hbk r (List.mem_append_left _ (by rw [← hA.hb]; exact hr))
  obtain ⟨hcv1, hcs1, hcb1⟩ := vec_bk hA.cv (hkb 56 (by decide))
    (by rw [hA.hc]; exact hbk c (List.mem_append_right _ (List.mem_singleton_self c)))
  have hwd : ∀ o, o + 8 ≤ 256 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun i hi => by
      have e := faI_nat hpre (o := o) (i := i) (by omega)
      exact hfrm _ (.inl ⟨by omega, by omega⟩)
  have hpt : ∀ o, o + 16 ≤ 256 → ptrAt st1.data.dmem (fa m o) = ptrAt st.data.dmem (fa m o) := fun o ho => by
    unfold ptrAt; rw [fa_off]; exact hwd (o + 8) (by omega)
  have hws1 : WordsAt st1.data.dmem (G m)
      [(16, ptrAt st1.data.dmem (fa m 104)), (32, ptrAt st1.data.dmem (fa m 208)), (152, outOf m)] := by
    rw [hpt 104 (by decide), hpt 208 (by decide)]
    intro p hp
    rw [← hA.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hwd 16 (by decide)
    · exact hwd 32 (by decide)
    · exact hwd 152 (by decide)
  -- The vectors at the call.
  have hH1 : Heap K m st1.data.dmem (hsF m) ([(P, 16)] ++ B ++ [c]) := heap_wr hA.hp hf1 hlv1 (fun v hv i hi hx => by
    simp only [hsF, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hsvh : ∀ j < 24, ¬Xw (sv m + BitVec.ofNat 64 j) := fun j hj hx => by
      have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 j).toNat = (sv m).toNat + j := toNat_add_ofNat _ _ (by omega)
      have aW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aW
      rcases hx with hx | hx | hx
      · omega
      · omega
      · have aS := ex_fix hA.hp hmP (r := (sv m, 24)) (by simp [fixL]) (by simp) (by simp)
        exact not_inRange_of_apart aS.symm hpre.sNw pN hj hx
    have hfa : ∀ o, 40 ≤ o → o + 24 ≤ 256 → ∀ j < 24, ¬Xw (fa m o + BitVec.ofNat 64 j) := fun o a1 a2 j hj hx => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      rcases hx with hx | hx | hx
      · omega
      · omega
      · rw [inRange_iff pN] at hx; omega
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hfa 80 (by decide) (by decide) i hi hx
    · exact hfa 208 (by decide) (by decide) i hi hx
    · exact hfa 128 (by decide) (by decide) i hi hx
    · exact hfa 104 (by decide) (by decide) i hi hx
    · exact hsvh i hi hx) hk1
  have hH1' : Heap K m st1.data.dmem (hsF m)
      (blkR st1.data.dmem (fa m 256) 16 :: hBlksOf st1.data.dmem (fa m 184) (hPush [] (nmB m)
        (run gS (inOf m) n).msgs) ++ [c]) := by
    rw [hblk, hb1, hA.hb]; exact hH1
  have hname : HPush.nameOf st1.data = nsB m := by
    unfold HPush.nameOf HPush.nmOf HPush.nlOf nsB bytesAt
    rw [hsi1, hdx1]
    refine List.map_congr_left fun i hi => ?_
    rw [hE1.ro (nsA, 12) (by simp [roL]) i (List.mem_range.mp hi)]
  have hcm : c.2 ≠ 0 → Mapped st1.data.dmem c.1 c.2 ∧ NoWrap c.1 c.2 := fun h0 => by
    obtain ⟨hM, hN⟩ := hA.exn c (by simp) h0
    exact ⟨hM.of_kept hk1, hN⟩
  refine call_leaf hpc1 (hph _) (push_pre hpre hE1 hsp1 (o := 256) (by decide) (by decide) hH1' hh1 hev
    (nm := nsA) (L := 12) (by simp [roL]) hdi1 hsi1 (by rw [hdx1]; rfl) hcx1 (by simp [h1_eq]))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hXP, hcs2⟩ := xp_push hpre (st := st) hA.bd hf1 hX hk1 hm1.df hlv1 hsp1 hA.nonce hH1' hh1 hev hcm hcv1
    (hcs1.trans hA.cs) (hcb1.trans hA.hc) hdi1 hcx1 ((reg_all hm1 k1 (by simp)).trans hA.rbp)
    (by rw [hpt 128 (by decide)]; exact (reg_all hm1 k1 (by simp)).trans hA.r14)
    (by rw [reg_all hm1 k1 (by simp), reg_all hm1 k1 (by simp)]; exact hA.val) hws1 hpc2 hsp2 hq
  rw [hname, hvV] at hXP
  exact ⟨(hcs2 .rbx rfl).trans hbx1, _, _, hXP⟩

end

end

end X86.Pilot.ADX
