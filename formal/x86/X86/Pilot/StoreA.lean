module

public import X86.Pilot.StoreDefs

/-!
# `Mem::store`: the entry through `at`

`w0` pushes and calls `at(self, cell)`; `A13` is the point after it returns: the pages grown, RAX the cell's address.
-/

namespace X86.Pilot.Store

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Store_57b0a0e0

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `at`. -/
structure A13 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (cOf m)
  r14 : reg st.data .r14 = vhi m
  r15 : reg st.data .r15 = vlo m
  r12 : reg st.data .r12 = reg m .r12
  r13 : reg st.data .r13 = reg m .r13
  rax : reg st.data .rax = cA m st.data.dmem
  gr : Grown m.dmem st.data.dmem (MOf m)
  used : usedAt st.data.dmem (MOf m) = max (usedAt m.dmem (MOf m)) (cOf m + 1)
  uok : UsedOk st.data.dmem (MOf m)
  lt : cOf m / 65536 < lenAt st.data.dmem (MOf m)
  ext : Ext m.dmem st.data.dmem (Fr m)
  cf : CallFrameOut m (F m) (ws m) (InArr m.dmem (MOf m)) st.data

omit [XHostV] in
/-- The pages and the header through the pushes, which miss them. -/
theorem outside_F {m : MachineData} (hpre : Pre m) : Outside m.dmem (MOf m) (InRange (F m) 96) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have mW := hpre.mW
  have mN := hpre.mN
  unfold Apart at mW
  unfold NoWrap at mN
  refine ⟨fun i hi h => ?_, fun i hi h => ?_, fun j hj i hi h => ?_⟩
  · revert h; rw [inRange_iff (show NoWrap (F m) 96 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)]; omega
  · have hc : capAt m.dmem (MOf m) ≠ 0 := by intro hc; unfold blkAt at hi; simp [hc] at hi
    rw [blk_eq hc] at hi
    have aW := hpre.aW hc
    have nw := (hpre.pg.vec.own hc).2.2.2.1
    unfold Apart at aW
    unfold NoWrap at nw
    revert h; rw [inRange_iff (show NoWrap (F m) 96 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)]; omega
  · have pW := hpre.pW j hj
    have nw := (hpre.pg.own j hj).2.2.2.1
    unfold Apart at pW
    unfold NoWrap at nw
    revert h; rw [inRange_iff (show NoWrap (F m) 96 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)]; omega

omit [XHostV] in
theorem w328 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = F m) : W 328 d = W 424 m := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold W
  rw [toNat_below (by rw [hsp, g2]; omega), hsp, g2, toNat_below g3]
  omega

/-- What the pushes keep. -/
structure KeepF (m d : MachineData) : Prop where
  pg : PagesAt d.dmem (MOf m)
  w0 : word d.dmem (MOf m) = word m.dmem (MOf m)
  ptr : ptrAt d.dmem (MOf m) = ptrAt m.dmem (MOf m)
  len : lenAt d.dmem (MOf m) = lenAt m.dmem (MOf m)
  pp : ∀ j < lenAt m.dmem (MOf m), pptr d.dmem (MOf m) j = pptr m.dmem (MOf m) j
  live : ∀ q, live d.dmem q = live m.dmem q
  used : usedAt d.dmem (MOf m) = usedAt m.dmem (MOf m)
  cap : capAt d.dmem (MOf m) = capAt m.dmem (MOf m)
  arr : InArr d.dmem (MOf m) = InArr m.dmem (MOf m)

omit [XHostV] in
theorem keepF {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (F m) 96)) : KeepF m d := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hl : ∀ q, live d.dmem q = live m.dmem q := MallocKit.live_eq hf fun i hi h => by
    have g := hpre.stk.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at g
    unfold NoWrap at b0
    revert h
    rw [inRange_iff (show NoWrap (F m) 96 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpre.pg.keep hf (outside_F hpre) hl hk
  have hu : usedAt d.dmem (MOf m) = usedAt m.dmem (MOf m) := by
    have mW := hpre.mW
    have mN := hpre.mN
    unfold Apart at mW
    unfold NoWrap at mN
    unfold usedAt
    rw [hf.word fun i hi h => by
      revert h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        inRange_iff (show NoWrap (F m) 96 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)]
      omega]
  have hc : capAt d.dmem (MOf m) = capAt m.dmem (MOf m) := by unfold capAt; rw [h2]
  refine ⟨h1, h2, h3, h4, h5, hl, hu, hc, ?_⟩
  unfold InArr blkAt
  rw [hc, h3]

omit [XHostV] in
/-- The pushes and the return address miss what `at` may change. -/
theorem hiF {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = F m) (hdi : reg d .rdi = MOf m) (hK : KeepF m d)
    {o : Nat} (h1 : 64 ≤ o) (h2 : o < 104) : ¬ExecAt.Fr d (F m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFn : NoWrap (F m) 104 := by unfold NoWrap; omega
  have nr : ∀ a n, NoWrap a n → Apart (F m) 104 a n → ¬InRange a n (F m + BitVec.ofNat 64 o) :=
    fun a n ha hA => not_inRange_of_apart hA hFn ha h2
  have mW := hpre.mW
  have mN := hpre.mN
  have hG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at mW hG
  unfold NoWrap at mN b0
  have hM : ExecAt.MOf d = MOf m := hdi
  unfold ExecAt.Fr
  rw [hM, hK.arr, w328 hpre hsp]
  rintro (h | h | h | h | h)
  · exact nr _ _ (by unfold NoWrap; omega) (by unfold Apart; omega) h
  · refine nr _ _ (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega) h
  · unfold InArr blkAt at h
    by_cases hc : capAt m.dmem (MOf m) = 0
    · simp only [hc, ↓reduceIte] at h; unfold InRange at h; omega
    · simp only [hc, ↓reduceIte] at h
      have aW := hpre.aW hc
      have nw := (hpre.pg.vec.own hc).2.2.2.1
      unfold Apart at aW
      exact nr _ _ nw (by unfold Apart; omega) h
  · exact nr _ _ b0 (by unfold Apart; omega) h
  · revert h
    rw [inRange_iff (show NoWrap (W 424 m) (stack + 328) by unfold NoWrap; omega_only [g4]),
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2])]
    omega_only [g1, g2, g3, g4, h1]

theorem stepA {k : Nat} (hp : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (stepX) (A13 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have mF : Mapped m.dmem (F m) 104 ∧ NoWrap (F m) 104 :=
    part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)
  let E := Env.ofMachine m [(F m, 104)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S0 m := by match_with using [S0] [f96] [g2, g3]
  ok_split w0_ok with hk0 hbx hsi hdi hbp hsp h14 h15 hr0 h64 h72 h80 h88 hww hrg h96
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 96) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff (show NoWrap (F m) 96 by unfold NoWrap; omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hdi1 : st1.data.regs.get64 .rdi = m.regs.get64 .rsi := by reg_fast [] []
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (cOf m) := by
    rw [reg_of hm1 hsi]; exact trunc32 _
  have hK := keepF hpre hk1 hf1
  have hW := w328 hpre hsp1
  have hdf1 : st1.data.df = m.df := hm1.df
  have hP : ExecAt.Pre st1.data := by
    have hM : ExecAt.MOf st1.data = MOf m := hdi1
    refine ⟨⟨by rw [hsp1, g2]; omega_only [g3], ?_, ?_, ?_, by rw [hdf1]; exact hpre.stk.df⟩,
      by rw [hsp1, g2]; have := hpre.al; omega_only [this, g3],
      by rw [hM]; exact hpre.mM.of_kept hk1, by rw [hM]; exact hpre.mN, by rw [hM]; exact hpre.mG,
      by rw [hM, hW]; exact hpre.mW.mono (Nat.le_refl _) (by omega_only []), by rw [hM]; exact hK.pg,
      by rw [hM]; unfold UsedOk; rw [hK.used, hK.len]; exact hpre.used, fun hc => ?_, fun j hj => ?_⟩
    · rw [hW]; exact (hpre.stk.wMap.mono (by omega_only [])).of_kept hk1
    · rw [hW]; exact hpre.stk.wNw.mono (by omega_only [])
    · rw [hW]; exact hpre.stk.wG.mono (by omega_only []) (Nat.le_refl _)
    · rw [hM, hK.cap] at hc ⊢
      rw [hK.ptr, hW]
      exact (hpre.aW hc).mono (Nat.le_refl _) (by omega_only [])
    · rw [hM, hK.len] at hj
      rw [hM, hK.pp j hj, hW]
      exact (hpre.pW j hj).mono (Nat.le_refl _) (by omega_only [])
  have hcf1 : CallFrame m (F m) (ws m) st1.data := by
    have hw : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [hrg]; rfl) rfl ho
    refine ⟨fun p hp => ?_, hdf1, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hw 64 (by decide)).trans (by rw [h64]; rfl)
    · exact (hw 72 (by decide)).trans (by rw [h72]; rfl)
    · exact (hw 80 (by decide)).trans (by rw [h80]; rfl)
    · exact (hw 88 (by decide)).trans (by rw [h88]; rfl)
    · refine (hw 96 (by decide)).trans ?_
      rw [h96]
      show E.load 0 96 8 = _
      rw [load_eq (r := 0) rfl mF.1 (by decide), f96]
  refine CallFrame.free hcf1 hpc1 hat hP (X := fun q => ExecAt.Fr st1.data q ∨ st1.data.dmem.get? q = none)
    (fun d' hq => ⟨hq.2.2.2.2.2.1.same, hq.2.2.2.2.2.2⟩) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact hiF hpre hsp1 hdi1 hK (by omega) (by omega) hx
    · have := (mF.1.of_kept hk1) (p.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  obtain ⟨hg, hu, huo, hlt, hax, hext, -⟩ := hq
  have hM : ExecAt.MOf st1.data = MOf m := hdi1
  have hc : ExecAt.cOf st1.data = cOf m := by
    unfold ExecAt.cOf
    rw [show reg st1.data .rsi = _ from hsi1, BitVec.toNat_ofNat]
    unfold cOf
    omega
  rw [hM] at hg huo hcfo
  rw [hM, hc] at hu hlt hax
  rw [hK.arr] at hcfo
  rw [hK.used] at hu
  refine ⟨hpc2, by rw [hsp2, hsp1], by show st2.data.regs.get64 _ = _; reg_fast [outOf] [], ?_,
    by show st2.data.regs.get64 _ = _; reg_fast [vhi] [], by show st2.data.regs.get64 _ = _; reg_fast [vlo] [],
    by show st2.data.regs.get64 _ = _; reg_fast [] [], by show st2.data.regs.get64 _ = _; reg_fast [] [], hax,
    (Grown.of_keep hpre.pg hf1 (outside_F hpre) hK.live hk1).trans hg, hu,
    huo, hlt, ((Ext.of_same hf1).trans hext).mono fun q hq _ => ?_, hcfo⟩
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbp rfl, reg_of hm1 hbp]; exact trunc32 _
  · have hFn : NoWrap (F m) 96 := by unfold NoWrap; omega_only [g2, g3, g4]
    unfold Fr
    rcases hq with hq | hq
    · right; right; right; right
      revert hq
      rw [inRange_iff hFn, inRange_iff (show NoWrap (W 424 m) (stack + 424) by unfold NoWrap; omega_only [g4])]
      omega_only [g1, g2, g3]
    · unfold ExecAt.Fr at hq
      rw [hM, hK.arr, hW] at hq
      rcases hq with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · right; right; right; right
        unfold InRange at h ⊢
        omega

end

end X86.Pilot.Store
