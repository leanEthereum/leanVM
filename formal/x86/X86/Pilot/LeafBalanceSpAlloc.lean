module

public import X86.Pilot.LeafBalanceSpFresh
public import X86.Pilot.LeafBalanceSpFam
public import X86.Pilot.LeafBalanceW5
public import X86.Pilot.LeafBalanceL852

/-!
# `prove_balance`: a spare buffer's fresh block (924 to 934)

`allocTo934`: back from `__rust_alloc(16 need, 8)` (non-null), walk `w924` builds the `filled` closure at frame 672
(the zero at 160, the block) and calls `dispatch`; back from it, the block owned besides the others (`M934`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- The steps' frame writes: the return slot, the value cell, the closure. -/
def limA : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 192, 208), (0, 704, 720)]

/-- A frame range missing the value cell and the closure agrees through `SW`'s writes. -/
theorem sw_ag (hK : 32 ≤ K) (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {d' : DataMem}
    (hf : SameOutside st.data.dmem d' (SW K m limA st.data.dmem)) {o n : Nat}
    (ho : o + n ≤ 2368) (h2 : o + n ≤ 160 ∨ (176 ≤ o ∧ o + n ≤ 672) ∨ 688 ≤ o) :
    Ag st.data.dmem d' (fa m o) n := fun q hq => by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have hS : InRange (Stack K m).1 (Stack K m).2 q := by
    rw [inF_iff hpre (by omega)] at hq
    rw [inStack_iff hpre, g4, g5]
    omega
  refine hf q fun hx => ?_
  rcases hx with ⟨w, hw, a1, a2⟩ | hx | hx | hx
  · rw [inF_iff hpre (by omega)] at hq
    simp only [limA, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only [] at a1 a2 <;> omega
  · rw [inF_iff hpre (by omega)] at hq
    have := hx.2
    omega
  · exact LeafBalanceStepKit.stack_notBase hpre hS hx
  · have := stack_mapped hpre hbd _ hS
    rw [LeafBalanceFree.at_off, hx] at this
    exact absurd this (by decide)

/-- **Back from `__rust_alloc`**: the `filled` dispatch over the fresh block, to 934. -/
theorem allocTo934 (hKe : D + 640 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
    {L : LSt} {chi : List V} {t : Nat} {st st1 st2 : MachineState}
    (h : P911 C I k K m al be point ls lam j r L chi t st)
    (hlt : lenAt st.data.dmem (fa m (544 + 24 * t)) < spLen L t)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32), (0, 192, 208)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24)
    (hrbx1 : reg st1.data .rbx = BitVec.ofNat 64 (spLen L t)) (h121 : reg st1.data .r12 = reg st.data .r12)
    (h131 : reg st1.data .r13 = reg st.data .r13) (h141 : reg st1.data .r14 = reg st.data .r14)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (hsize : RustAlloc.sizeOf st1.data = 16 * spLen L t)
    (hpc2 : st2.pc = Host.addrOf (k + 924)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : NonNull RustAlloc.Post st1.data st2.data) :
    Eventually stepX (M934 C I k K m al be point ls lam j r L chi t (reg st2.data .rax)) st2 := by
  have hrc := h.rc
  have hbd := hrc.bd
  have ht := h.lt
  have hK : 32 ≤ K := by omega
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  have hB32 : (B m).toNat % 32 = 0 := by rw [g1]; omega
  have hspl := spLen_lt hrc ht
  have hpos : 0 < spLen L t := by omega
  have hn0 : 0 < 16 * spLen L t := by omega
  -- the block
  obtain ⟨-, hnn, hsv2⟩ := hq.1
  obtain ⟨hfr, -, hadd, hf2⟩ := hnn hq.2
  rw [hsize] at hfr hadd hf2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2.1
  have hax : st2.data.regs.get64 .rax ≠ 0 := hq.2
  have hnone : ∀ i < 16 * spLen L t, st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none :=
    fun i hi => by
      have h1 := hfr.2.1 i hi
      cases hs : st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
      | none => rfl
      | some v =>
        have := hk1 _ (by rw [hs]; rfl)
        rw [h1] at this
        exact absurd this (by decide)
  have hnoneQ : ∀ q, InRange (reg st2.data .rax) (16 * spLen L t) q → st.data.dmem.get? q = none :=
    fun q hq' => by
      have := hnone _ hq'
      rwa [LeafBalanceFree.at_off] at this
  have hsM := stack_mapped hpre hbd
  have hSnB : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → ¬InRange (reg st2.data .rax) (16 * spLen L t) q :=
    fun q hq' hb => by
      have := hsM _ hq'
      rw [LeafBalanceFree.at_off, hnoneQ q hb] at this
      exact absurd this (by decide)
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  -- the walk to `dispatch`
  let E := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 934)).toBitVec
  have hwf : E.WF := by env_with [⟨fM.of_kept (hk1.trans hk2), fN⟩] []
  have hrsp : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
  have hm : Match E S924 st2.data := by match_with using [S924] [hrsp] [hal]
  ok_split w924_ok with cs0 k0 sp0 mm0 rg0 k1 ax1 dx1 si1 di1 sp1 r151 m24 m712 m704 ww1 rg1
  walk_open hp w924 hwf hpc2 hm [] [] as st3 hm3 hc3 hpc3
  · exact absurd ((zero_of hc3.1).mp rfl) hax
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (FW m [(0, 24, 32), (0, 704, 720)]) :=
    frR hm3 hwf ww1 (r := 0) rfl rfl
  have hsp3 : rspOf st3.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs3 : (rspOf st3.data).toNat = (B m).toNat - 8 := by
    rw [hsp3, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hreg0 : E.regions[0]? = some (b0 m, 2400) := rfl
  have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
      word st3.data.dmem (fa m (o - 32)) = (loadSym w924.S1.mem 0 o 8).eval E := fun o h1 h2 => by
    rw [← b0_off m h1]; exact hm3.word hwf (r := 0) (sz := 2400) (by rw [rg1]; rfl) rfl h2
  have w672 : word st3.data.dmem (fa m 672) = fa m 160 := by
    have := wR 704 (by decide) (by decide)
    rw [m704] at this
    exact this.trans ((eval_ptr hreg0 192).trans (b0_off m (by decide)))
  have w680 : word st3.data.dmem (fa m 672 + BitVec.ofNat 64 8) = reg st2.data .rax := by
    rw [fa_add]
    have := wR 712 (by decide) (by decide)
    rw [m712] at this
    exact this
  have hdx : reg st3.data .rdx = fa m 672 :=
    (reg_of hm3 dx1).trans ((eval_ptr hreg0 704).trans (b0_off m (by decide)))
  have hdi : reg st3.data .rdi = BitVec.ofNat 64 (spLen L t) :=
    (reg_of hm3 di1).trans ((hcs2 .rbx rfl).trans hrbx1)
  have hr15 : reg st3.data .r15 = reg st2.data .rax := reg_of hm3 r151
  have hnO : DispatchKit.nOf st3.data = spLen L t := by
    unfold DispatchKit.nOf; rw [hdi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcall : DispatchKit.callOf st3.data = Labels.label X86.Code.F.New_call_22.sym := by
    unfold DispatchKit.callOf
    rw [show reg st3.data .rsi = _ from reg_of hm3 si1]
    have hz := hpre.lab32 X86.Code.F.New_call_22.sym
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_22.sym)).eval E =
        (Labels.label X86.Code.F.New_call_22.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_22.sym).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  have hk13 : Kept st.data.dmem st3.data.dmem := hk1.trans (hk2.trans hk3)
  obtain ⟨cM, cN⟩ := stack_part hpre hbd (b := fa m 672) (n := 16)
    (by rw [fa_toNat hpre (by decide), g4]; omega) (by rw [fa_toNat hpre (by decide), g4, g5]; omega)
  obtain ⟨vM, vN⟩ := stack_part hpre hbd (b := fa m 160) (n := 16)
    (by rw [fa_toNat hpre (by decide), g4]; omega) (by rw [fa_toNat hpre (by decide), g4, g5]; omega)
  have hS1 : ∀ {a : BitVec 64} {n : Nat}, Mapped st.data.dmem a n → ∀ q, InRange a n q →
      (st1.data.dmem.get? q).isSome := fun hM q hq => by
    have := (hM.of_kept hk1) _ hq
    rwa [LeafBalanceFree.at_off] at this
  have hFA : LeafBalanceSpFam.FA st3.data (fa m 672) (fa m 160) (reg st2.data .rax) := by
    refine ⟨hdx, w672, w680, cM.of_kept hk13, cN, vM.of_kept hk13, vN, ?_, ?_, ?_, ?_⟩
    · rw [hnO]; exact hfr.2.2.1.of_kept hk3
    · rw [hnO]; exact hfr.1
    · rw [hnO]; exact fresh_apart hfr.2.1 cN (by decide) hn0 (hS1 cM)
    · rw [hnO]; exact fresh_apart hfr.2.1 vN (by decide) hn0 (hS1 vM)
  have hWn : (stackWin (D + 0) st3.data).toNat = (B m).toNat - 8 - D := by
    unfold stackWin; rw [toNat_below (by omega), hs3]; omega
  obtain ⟨wM, wN⟩ := stack_part hpre hbd (b := stackWin (D + 0) st3.data) (n := D + 0 + 8)
    (by rw [hWn, g4]; omega) (by rw [hWn, g4, g5]; omega)
  have hWS : ∀ q, InRange (stackWin (D + 0) st3.data) (D + 0 + 8) q →
      InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat := fun q hq => by
    rw [inRange_iff wN, hWn] at hq
    rw [inStack_iff hpre, g4, g5]
    omega
  have hPre : DispatchKit.Pre D LeafBalanceSpFam.famF st3.data := by
    refine LeafBalanceSpFam.preF hFA (by rw [hcall]; exact hc.tFilled)
      ⟨by rw [hs3]; omega, by rw [hs3]; omega, wM.of_kept hk13⟩ (by rw [hs3]; omega)
      (hm3.df.trans (hsv2.2.2.trans (hdf1.trans (hbd.df.trans hpre.stk.df)))) fun q hq => ?_
    obtain ⟨hs, hb⟩ := hWS q hq
    rw [hnO]
    refine ⟨fun hc' => ?_, fun hc' => ?_, hSnB q hs⟩
    · rw [inF_iff hpre (by decide)] at hc'; omega
    · rw [inF_iff hpre (by decide)] at hc'; omega
  refine call_leaf hpc3 (hc.dsp LeafBalanceSpFam.famF) hPre fun st4 hpc4 hsp4 hq4 => ?_
  obtain ⟨-, hf4, hcs4, hk4, hdf4⟩ := hq4
  have hsub1 : ∀ w ∈ [((0 : Nat), (24 : Nat), (32 : Nat)), (0, 192, 208)], w ∈ limA := by decide
  have hsub3 : ∀ w ∈ [((0 : Nat), (24 : Nat), (32 : Nat)), (0, 704, 720)], w ∈ limA := by decide
  have hout4 : ∀ q, LeafBalanceSpFam.famF.out st3.data 0 (DispatchKit.nOf st3.data) q →
      InRange (reg st2.data .rax) (16 * spLen L t) q := fun q hq' => by
    rw [LeafBalanceSpFam.out_eq hFA q, hnO] at hq'
    simpa using hq'
  have hwin4 : ∀ q, DispatchKit.Win D LeafBalanceSpFam.famF st3.data q → BW K m q := fun q hq' => by
    have h' : InRange (stackWin (D + 0) st3.data) (D + 0) q := hq'
    exact hWS q (by unfold InRange at h' ⊢; omega)
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hWn : (RustAlloc.W st1.data).toNat = (B m).toNat - 40 - stack := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
  have hWb : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q → BW K m q := fun q hq' => by
    rw [X86.Sym.inRange_iff (by rw [hWn]; omega), hWn] at hq'
    refine ⟨?_, by omega⟩
    rw [inStack_iff hpre, g4, g5]
    omega
  -- the registry
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fw_stack hpre hK (by decide) hx) (inRange_add base_nw hi)
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fw_stack hpre hK (by decide) hx) (inRange_add base_nw hi)
  have hl4 : ∀ q, live st4.data.dmem q = live st3.data.dmem q := live_eq hf4 fun i hi hx => by
    rcases hx with hx | hx
    · exact LeafBalanceStepKit.apart_notIn hfr.2.2.2 hfr.1 base_nw (hout4 _ hx) (inRange_add base_nw hi)
    · exact LeafBalanceStepKit.stack_notBase hpre (hwin4 _ hx).1 (inRange_add base_nw hi)
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st4.data.dmem q = live st.data.dmem q := fun q hs => by
    have hne : q ≠ reg st2.data .rax := fun he => by
      have := hnone 0 hn0
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hs
      exact absurd hs (by decide)
    rw [hl4, hl3, hadd.2 q hne, hl1]
  -- what the steps wrote
  have hf : SameOutside st.data.dmem st4.data.dmem (SW K m limA st.data.dmem) :=
    (((hf1.trans hf2).trans hf3).trans hf4).mono fun q hq' => by
      rcases hq' with ((⟨w, hw, a1, a2⟩ | h2) | ⟨w, hw, a1, a2⟩) | h4
      · exact .inl ⟨w, hsub1 w hw, a1, a2⟩
      · rcases h2 with h2 | h2 | h2
        · exact .inr (.inr (.inr (hnoneQ q h2)))
        · exact .inr (.inr (.inl h2))
        · exact .inr (.inl (hWb q h2))
      · exact .inl ⟨w, hsub3 w hw, a1, a2⟩
      · rcases h4 with h4 | h4
        · exact .inr (.inr (.inr (hnoneQ q (hout4 q h4))))
        · exact .inr (.inl (hwin4 q h4))
  have hk : Kept st.data.dmem st4.data.dmem := hk1.trans (hk2.trans (hk3.trans hk4))
  have hrsp4 : rspOf st4.data = B m := by
    rw [hsp4, hsp3, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  have hrbp4 : reg st4.data .rbp = reg st.data .rbp :=
    (hcs4 .rbp rfl).trans ((reg_all hm3 k1 (q := .rbp) (by simp)).trans ((hcs2 .rbp rfl).trans hrbp1))
  have hdf4' : st4.data.df = st.data.df := hdf4.trans (hm3.df.trans (hsv2.2.2.trans hdf1))
  have hlive4 : live st4.data.dmem (reg st2.data .rax) = some (16 * spLen L t) := by
    rw [hl4, hl3]; exact hadd.1
  obtain ⟨hrc4, hrcE, hown4, hagL, -⟩ := freshStep hK hpre hrc
    (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))
    (by simpa only [List.append_assoc] using h.own) (by decide) (by decide) hf hk hl hrsp4 hrbp4 hdf4' hn0 hnone
    hlive4 (hfr.2.2.1.of_kept (hk3.trans hk4)) hfr.1 hfr.2.2.2
  -- the frame's words, `eq`, the spare buffers
  have hKF : KeepF m t st.data.dmem st4.data.dmem := fun o n h1 h2 => sw_ag hK hpre hbd hf h1 (by omega)
  have hmemS : ∀ t' < 3, blkR st.data.dmem (fa m (544 + 24 * t')) 16 ∈ rcBlks st.data.dmem m ++
      (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j)) := fun t' ht' =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t', List.mem_range.mpr ht', rfl⟩))
  obtain ⟨hws4, heq4, heqE, hspR⟩ := keepRest ht hKF hagL h.ws h.eq
    (fun x hx => List.mem_append_right _ (List.mem_append_right _ hx)) (fun t' ht' _ => (h.sp t' ht').1)
    (fun t' ht' _ => hmemS t' ht')
  have mT := hmemS t ht
  have vT := vec16_keep (h.sp t ht).1 (sw_ag hK hpre hbd hf (o := 544 + 24 * t) (n := 24) (by omega) (by omega))
    (hagL _ mT).1 (hagL _ mT).2
  have hspE : spBlks st4.data.dmem m = spBlks st.data.dmem m := List.map_congr_left fun t' ht' => by
    have ht' := List.mem_range.mp ht'
    by_cases he : t' = t
    · subst he; exact vT.2.2.1
    · exact (hspR t' ht' he).2.2
  refine .done _ ⟨hpc4, hrc4, ht,
    (hcs4 .r13 rfl).trans ((reg_all hm3 k1 (q := .r13) (by simp)).trans ((hcs2 .r13 rfl).trans (h131.trans h.r13))),
    (hcs4 .r12 rfl).trans ((reg_all hm3 k1 (q := .r12) (by simp)).trans ((hcs2 .r12 rfl).trans (h121.trans h.r12))),
    (hcs4 .r14 rfl).trans ((reg_all hm3 k1 (q := .r14) (by simp)).trans ((hcs2 .r14 rfl).trans (h141.trans h.r14))),
    (hcs4 .rbx rfl).trans ((reg_all hm3 k1 (q := .rbx) (by simp)).trans ((hcs2 .rbx rfl).trans hrbx1)),
    (hcs4 .r15 rfl).trans hr15, hws4, heq4, fun t' ht' => ?_, ?_, hax, hpos, by omega, hfr.2.2.2⟩
  · by_cases he : t' = t
    · subst he; exact ⟨vT.1, fun h' => absurd h' (Nat.lt_irrefl _)⟩
    · refine ⟨(hspR t' ht' he).1, fun hl' => ?_⟩
      rw [(hspR t' ht' he).2.1]
      exact (h.sp t' ht').2 hl'
  · rw [hrcE, hspE, heqE]
    simpa only [List.append_assoc] using hown4

end

end

end X86.Pilot.LeafBalanceRound
