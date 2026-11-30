module

public import X86.Pilot.ADGrind8
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the sample and `reserve` (`step210`)
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- A byte of a fresh block is not data memory. -/
theorem fresh_in {d : DataMem} {p q : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (h : InRange p n q) : d.get? q = none := by
  have e : q = p + BitVec.ofNat 64 (q - p).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]
  rw [e]
  exact hf _ h

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A byte of the window, data memory at a cut, is in neither the registry nor a fresh block. -/
theorem win_ok (hpre : Pre K Kc m) {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    {q : BitVec 64} (h1 : (W K m).toNat ≤ q.toNat) (h2 : q.toNat < (rspOf m).toNat + 8) :
    ¬InRange base size q ∧ (d.get? q).isSome := by
  obtain ⟨-, -, h3, hw, -⟩ := geo hpre
  have := hpre.stk.sp
  exact ⟨win_not_base hpre h1 h2, mapped_at (win_map hpre hk) hpre.stk.wNw h1 (by omega)⟩

omit [XHost] [AllocModel] in
/-- The challenge's lanes zeroed by the walk. -/
theorem w210_z {j : Nat} (hj : j < 16) : loadSym w210.S0.mem 0 (488 + (24 + 8 * j) + 8) 8 = .lit 0 := by
  ok_split w210_ok with k210 hbx hsi hdi hsp h12 h13 h14 r0 w256 w248 w240 w496 w512 w504 w720 z544 z536 z528
    z520 z576 z568 z560 z552 z608 z600 z592 z584 z640 z632 z624 z616 hww hrg
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
    j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact z520
  · exact z528
  · exact z536
  · exact z544
  · exact z552
  · exact z560
  · exact z568
  · exact z576
  · exact z584
  · exact z592
  · exact z600
  · exact z608
  · exact z616
  · exact z624
  · exact z632
  · exact z640

/-- **The challenge sampled, the messages' vector reserved** (210 to 230). -/
theorem step210 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : A210 k K m n st) : Eventually stepX (A230 k K m n) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 230)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 496 := hA.r12.trans (r0_fa m rfl).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := hA.r13.trans (r0_fa m rfl).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 520 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S210 st.data := by match_with using [S210] [hrsp, hr12, hr13, hr14] []
  ok_split w210_ok with k210 hbx hsi hdi hsp h12 h13 h14 r0 w256 w248 w240 w496 w512 w504 w720 z544 z536 z528
    z520 z576 z568 z560 z552 z608 z600 z592 z584 z640 z632 z624 z616 hww hrg
  walk_open hp w210 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (InLim m [(0, 0, 8), (0, 240, 264), (0, 496, 648), (0, 720, 728)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 232 := (reg_of hm1 hdi).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = 1 := reg_of hm1 hsi
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have hko1 := hA.bd.ko.trans hk1
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w210.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl ho
  have hr15 : (Sym.reg .r15).eval E = 0 := hA.r15
  have hM : ∀ o, o + 8 ≤ 1000 → Mapped st1.data.dmem (fa m o) 8 := fun o ho => by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := o) (n := 8) ho
    exact (win_part hpre hE1.win a1 a2).1
  -- The transcript after the sample.
  have hg1 : word st1.data.dmem (fa m 488) = 0 := by rw [← r0_add, hw1 _ (by decide), w496]; exact hr15
  have hfs1 : FsAt m st1.data.dmem (gl (inOf m) n).1 := by
    show FsAt m _ ⟨zeroRate (permN (f1 (inOf m)) n), none, 0⟩
    refine ⟨fsOf_mk (fun j hj => ?_) (SpongeModel.byte_even_of_word (hM 488 (by decide)) hg1) ?_, hg1⟩
    · rw [lane_zeroRate _ hj, fa_off, ← r0_add]
      by_cases h16 : j < 16
      · rw [ite_eq_left h16, hw1 _ (by omega), w210_z h16]; rfl
      · rw [ite_eq_right h16, lim_word hf1 (by omega) (by omega) (by
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq]; omega), r0_add, show 488 + (24 + 8 * j) = 512 + 8 * j by omega, ← fa_off]
        exact hA.ln j hj
    · rw [fa_off, ← r0_add, hw1 _ (by decide), w720]; exact hr15
  -- `reserve`.
  have hc0 : word st1.data.dmem (fa m 232) = 0 := by rw [← r0_add, hw1 _ (by decide), w240]; exact hr15
  have hl0 : word st1.data.dmem (fa m 232 + BitVec.ofNat 64 16) = 0 := by
    rw [fa_off, ← r0_add, hw1 _ (by decide), w256]; exact hr15
  have hP := rs_pre hpre hE1 hsp1 (o := 232) (by decide) hdi1 hc0 hl0 hsi1
  have hgr := rs_grows hdi1 hc0 hl0 hsi1
  obtain ⟨hnc, hos⟩ := rs_cap hdi1 hc0 hl0 hsi1
  have hS : Reserve.selfOf st1.data = fa m 232 := hdi1
  refine call_leaf hpc1 hc.rs hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨-, hgq, hsvo⟩ := hq
  obtain ⟨hcap2, hmv, hf2⟩ := hgq hgr
  rw [hnc, hos, hS] at hmv hf2
  rw [hnc, hS] at hcap2
  rw [hos] at hsvo
  have hsv2 : Saved st1.data st2.data := saved_of_out hsvo fun q h => by unfold InRange at h; omega
  obtain ⟨hp0, hpnw, hpmap, hpbase, -, -, hpfr, -, hplive, -, hpliv'⟩ := hmv
  have hfresh : ∀ i < 64, st1.data.dmem.get? (word st2.data.dmem (fa m 232 + BitVec.ofNat 64 8) +
      BitVec.ofNat 64 i) = none := fun i hi => hpfr i hi fun h => by unfold InRange at h; omega
  have hW : (Reserve.W st1.data).toNat = (R0 m).toNat - (stack + 216) := by
    unfold Reserve.W; rw [hsp1, toNat_below (by omega)]
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 232) (n := 24) (by decide)
  have hYc : ∀ q, (InRange (fa m 232) 16 q ∨ InRange (Reserve.ptrOf st1.data) 0 q ∨
      InRange (word st2.data.dmem (fa m 232 + BitVec.ofNat 64 8)) (4 * 16) q ∨ InRange base size q ∨
      InRange (Reserve.W st1.data) (stack + 216) q) →
      ((R0 m).toNat + 240 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 256) ∨
        ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) ∨ InRange base size q ∨
        st1.data.dmem.get? q = none := fun q h => by
    rcases h with h | h | h | h | h
    · rw [inRange_iff (by omega), f0] at h; exact .inl ⟨by omega, by omega⟩
    · unfold InRange at h; omega
    · exact .inr (.inr (.inr (fresh_in hfresh h)))
    · exact .inr (.inr (.inl h))
    · rw [inRange_iff (by omega), hW] at h; exact .inr (.inl ⟨by omega, by omega⟩)
  -- A data byte of the window from RSP on, off the header's first 16 bytes, is not in `reserve`'s frame.
  have hnY : ∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 240 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 256) →
      ¬(InRange (fa m 232) 16 q ∨ InRange (Reserve.ptrOf st1.data) 0 q ∨
        InRange (word st2.data.dmem (fa m 232 + BitVec.ofNat 64 8)) (4 * 16) q ∨ InRange base size q ∨
        InRange (Reserve.W st1.data) (stack + 216) q) := fun q a b c h => by
    obtain ⟨nb, hs1⟩ := win_ok hpre hko1 (q := q) (by omega) b
    rcases hYc q h with h | h | h | h
    · exact c h
    · omega
    · exact nb h
    · rw [h] at hs1; exact absurd hs1 (by decide)
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hf12 := hf1.trans hf2
  have hk12 := hk1.trans hsv2.2.1
  have hlim : ∀ q, InLim m [(0, 0, 8), (0, 240, 264), (0, 496, 648), (0, 720, 728)] q → Lo K m q :=
    lim_lo hpre (by decide)
  -- What every cut keeps.
  have hYb : ∀ q, (InLim m [(0, 0, 8), (0, 240, 264), (0, 496, 648), (0, 720, 728)] q ∨
      (InRange (fa m 232) 16 q ∨ InRange (Reserve.ptrOf st1.data) 0 q ∨
        InRange (word st2.data.dmem (fa m 232 + BitVec.ofNat 64 8)) (4 * 16) q ∨ InRange base size q ∨
        InRange (Reserve.W st1.data) (stack + 216) q)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := by
    intro q h
    · rcases h with h | h
      · exact .inl (hlim q h)
      · rcases hYc q h with h | h | h | h
        · exact .inl (lo_nat hpre (by omega) (by omega))
        · exact .inl ⟨h.1, by omega⟩
        · exact .inr (.inl h)
        · refine .inr (.inr (.inl ?_))
          cases hq : st.data.dmem.get? q with
          | none => rfl
          | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
  have hB2 : Body K m st2 := by
    refine body_alloc (pc := st2.pc) hpre hA.bd hf12 hYb hk12 (hsv2.2.2.trans hm1.df) hsp2' fun q hq => ?_
    · have hq1 := hk1 q hq
      have hne : q ≠ word st2.data.dmem (fa m 232 + BitVec.ofNat 64 8) := fun he => by
        have := hfresh 0 (by decide); rw [BitVec.add_zero, ← he] at this; rw [this] at hq1
        exact absurd hq1 (by decide)
      rw [hpliv' q (fun h => absurd rfl h) hne]
      exact live_eq hf1 (fun i hi hx => win_reg hpre (hlim _ hx).1 (by have := (hlim _ hx).2; omega) i hi rfl) q
  -- `sums`' vector, then the messages'.
  have hX3 : ∀ q, InLim m [(0, 0, 8), (0, 240, 264), (0, 496, 648), (0, 720, 728)] q →
      (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hlim q h; exact ⟨this.1, by have := this.2; omega⟩
  have hH1 : Heap K m st1.data.dmem [sv m] [] := heap_lo hpre hA.hp hf1 hX3 (fun v hv i hi hx => by
    rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk1
  have hsvW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  have hsvM := kept_map hpre hko1 hpre.sMap hpre.sNw fun h0 => (wsep hpre h0).2.2.2
  have hsN := hpre.sNw
  unfold Apart at hsvW
  unfold NoWrap at hsN
  have hold : ∀ u ∈ [sv m], VecAt st2.data.dmem u 16 ∧ blkR st2.data.dmem u 16 = blkR st1.data.dmem u 16 := by
    intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    have hv1 := hH1.vec (sv m) (by simp)
    refine vec_keep hv1 (fun o ho => hf2.word fun i hi hx => ?_) (fun hc0 => ?_) hsv2.2.1
    · have e : (sv m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (sv m).toNat + o + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      have hs1 := mapped_at hsvM hpre.sNw (q := sv m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases hYc _ hx with h | h | h | h
      · omega
      · omega
      · have h0 : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
        have hb : Apart (sv m) 24 base size :=
          Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
        have bn := AllocModel.base_nw
        unfold Apart at hb
        unfold NoWrap at bn
        rw [inRange_iff bn, e] at h
        omega
      · rw [h] at hs1; exact absurd hs1 (by decide)
    · refine hpliv' _ (fun h => absurd rfl h) fun he => ?_
      have := (hv1.own hc0).2.2.1 0 (by have := hv1.capOk; omega)
      have h0 := hfresh 0 (by decide)
      rw [BitVec.add_zero] at h0 this
      rw [he, h0] at this
      exact absurd this (by decide)
  -- The messages' vector.
  have hw2 : ∀ o, o + 8 ≤ 1016 → ¬(232 ≤ o ∧ o < 256) → 8 ≤ o →
      word st2.data.dmem (R0 m + BitVec.ofNat 64 o) = word st1.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho ha hb => hf2.word fun i hi hx => by
      have e : (R0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (R0 m).toNat + o + i := by
        rw [toNat_add_ofNat _ i (by rw [toNat_add_ofNat (R0 m) o (by omega)]; omega),
          toNat_add_ofNat (R0 m) o (by omega)]
      exact hnY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  have hcapA : capAt st2.data.dmem (fa m 232) = 4 := by unfold capAt; rw [hcap2]; rfl
  have hlenA : lenAt st2.data.dmem (fa m 232) = 0 := by
    unfold lenAt
    rw [fa_off, ← r0_add, hw2 _ (by decide) (by decide) (by decide), r0_add, ← fa_off, hl0]
    rfl
  have hMh : Mapped st1.data.dmem (fa m 232) 24 := by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := 232) (n := 24) (by decide)
    exact (win_part hpre hE1.win a1 a2).1
  have hv : VecAt st2.data.dmem (fa m 232) 16 := by
    refine ⟨by rw [hlenA, hcapA]; decide, by rw [hcapA]; decide, fun _ => ?_⟩
    rw [hcapA]
    exact ⟨hp0, hplive, hpmap, hpnw, hpbase, apart_fresh hfresh hpnw hMh (by decide) (by decide)⟩
  have hblk : blkAt st2.data.dmem (fa m 232) 16 = 64 := by unfold blkAt; rw [hcapA]; rfl
  have hH2 := heap_snoc hpre hH1 hko1 hold hv (by
    show ∀ i < blkAt st2.data.dmem (fa m 232) 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (fa m 232) + BitVec.ofNat 64 i) = none
    rw [hblk]
    exact hfresh)
  -- The frame words.
  have hws : WordsAt st2.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m) := by
    refine hA.ws.keep hf12 fun p hp i hi hx => ?_
    have hp1 : 32 ≤ p.1 ∧ p.1 ≤ 168 := by
      simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rcases hx with ⟨q, hq, a, b⟩ | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [e] at a b
      rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only at a b; omega)
    · exact hnY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  refine ⟨hpc2, hB2, hws, hH2, fsAt_keep hfs1 hf2 fun i hi hx => hnY _ (by rw [fs_nat hpre hi]; omega)
    (by rw [fs_nat hpre hi]; omega) (by rw [fs_nat hpre hi]; omega) hx, ?_, ?_, ?_, ?_, ?_, ?_, hcapA, hlenA,
    sums_alloc hpre hA.sm hf12 hYb⟩
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]
    show E.load 0 520 8 = _
    have l0 := hA.ln 0 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at l0
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 512) rfl]
    exact l0
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]
    show E.load 0 528 8 = _
    have l1 := hA.ln 1 (by decide)
    rw [fa_off] at l1
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 520) rfl]
    exact l1
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k210 (by simp)]; exact hA.rbp
  · rw [hsv2.1 .r15 rfl, reg_all hm1 k210 (by simp)]; exact hA.r15
  · rw [hsv2.1 .r12 rfl, reg_of hm1 h12]; rfl
  · rw [hsv2.1 .r14 rfl, reg_of hm1 h14]; exact (eval_ptr rfl 240).trans (r0_fa m rfl)

end

end

end X86.Pilot.ADGrind
