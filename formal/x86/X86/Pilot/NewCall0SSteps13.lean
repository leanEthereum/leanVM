module

public import X86.Pilot.NewCall0SSteps12
import all X86.Pilot.NewCall0SW682
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `tree_fold`'s children and their `malloc`

`s1092`: from `tree_fold`'s head at height `z`, the node below copied to 256 (`w1092c`), the children selected by the
bit `z - 1` of the leaf index (`w1102a` clear, `w1102b` set) and stored at 320, then `malloc(32)` (`fin1092`).
-/

namespace X86.Pilot.NewCall0SSteps13

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SKit6
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps12
  X86.Pilot.NewCall0SW682

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

theorem lf_wz (hpre : Pre m) {l : Nat} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WZ m lim)) (h : LF m i l d)
    (hl : [56, 80, 248, 440].all (fun o => offLim o 8 lim) = true) (hl2 : offLim 784 16 lim = true) : LF m i l d' :=
  ⟨h.lt, h.ok, ws_wz hpre hf h.ws (by simpa using hl), by rw [bytes_wz hpre hf hl2]; exact h.sg⟩

omit [XHost] in
theorem kf_wz (hpre : Pre m) {l : Nat} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WZ m lim)) (h : KF m i l d) (hl : offLim 16 8 lim = true) (hl2 : offLim 72 20 lim = true)
    (hl3 : [128, 448, 456].all (fun o => offLim o 8 lim) = true) : KF m i l d' :=
  ⟨by rw [bytes_wz hpre hf hl]; exact h.tr,
    by rw [bytes_wz hpre hf (offLim_sub hl2 (by decide) (by decide))]; exact h.ly,
    by rw [bytes_wz hpre hf (offLim_sub hl2 (by decide) (by decide))]; exact h.lf,
    ws_wz hpre hf h.ws (by simpa using hl3)⟩

/-- **From the children's `malloc` call to 1109**: the children at 320; RBX 2240, the fold's registers kept. -/
theorem fin1092 {k : Nat} (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (hpre : Pre m) {l z : Nat} {st st1 st2 : MachineState} {env : Env} (hX : X1092 k m i d0 l z st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 272, 288)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (WY m [(0, 8, 16), (0, 336, 368)]))
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hdf2 : st2.data.df = st1.data.df)
    (hsp2 : rspOf st2.data = R m + BitVec.ofNat 64 8) (hrdi : (st2.data.regs.get64 .rdi).toNat = 32)
    (hpc2 : Stop.Ok env k st2 (.call "malloc" 1109))
    (hr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r)
    (rbx : st2.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240)
    (hch : bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (tch m i l z).1 ++ (tch m i l z).2) :
    Eventually (stepX) (X1109 k m i d0 l z) st2 := by
  refine mal_call (n := 32) hpre hX.sh (hf1.trans hf2) (fun q hq => ?_) (hk1.trans hk2) (hdf2.trans hdf1) hsp2
    (by decide) hrdi hmal hpc2 fun st3 hpc3 _ hsh3 hblk hcs hfr3 _ _ hsep _ _ => ?_
  · rcases hq with hq | hq
    · exact stk_wy hpre (by decide) (by decide) hq
    · exact stk_wy hpre (by decide) (by decide) hq
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (WZ m []) := fun q hq =>
    hfr3 q (Nat.le_of_not_lt fun h => hq (.inr (.inl h))) (Nat.lt_of_not_le fun h => hq (.inr (.inr h)))
  have hfA : SameOutside st.data.dmem st3.data.dmem (WZ m [(0, 272, 288), (0, 8, 16), (0, 336, 368)]) :=
    ((hf1.trans hf2).trans hf3).mono fun q hq => by
      rcases hq with (hq | hq) | hq
      · exact wz_of_wy (by simp) hq
      · exact wz_of_wy (by simp) hq
      · rcases hq with ⟨p, hp, -⟩ | hq
        · simp at hp
        · exact .inr hq
  have e : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st3.data.regs.get64 r = st.data.regs.get64 r := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    all_goals exact (hcs _ rfl).trans (hr _ (by simp))
  refine .done _ ⟨hpc3, hsh3, ⟨⟨lf_wz hpre hfA hX.tz.tk.lf (by decide) (by decide),
    kf_wz hpre hfA hX.tz.tk.kf (by decide) (by decide) (by decide), hX.tz.tk.cw,
    ws_wz hpre hfA hX.tz.tk.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (e .r13 (by simp)).trans hX.tz.tk.r13, (e .rbp (by simp)).trans hX.tz.tk.rbp,
    (e .r14 (by simp)).trans hX.tz.tk.r14, (hcs .rbx rfl).trans rbx⟩, hX.tz.lo, hX.tz.hi,
    (e .r12 (by simp)).trans hX.tz.r12, (e .r15 (by simp)).trans hX.tz.r15⟩,
    by rw [bytes_wz hpre hf3 (by decide)]; exact hch, hblk, hsep⟩

/-- **The children, `malloc`** (1092 to 1109). -/
theorem s1092 {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost)) : S1092 k := by
  intro m hpre hP i d0 ⟨l, z⟩ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hl3 : l < 3 := hX.tz.tk.lf.lt
  have hz1 : 1 ≤ z := hX.tz.lo
  have hzl : z ≤ hL l := hX.tz.hi
  have hz10 := hL_le l
  have hsL : sL l = 8 * l := rfl
  have hlf : lfS m i l < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hkm 0
  have hm : Match E S1092c st.data := by
    have h0 : Match E (init [3392] [(.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.tz.tk.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hcz := c1092_eval (E := E) hX.tz.tk.r13 hX.tz.r12 hX.tz.tk.r14 hz1 (by omega) hlf
  ok_split w1092c_ok with kp ax cx bx sp l280 l272 ww rg
  walk_open hp w1092c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 272, 288)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm1 := hkm.trans hk1
  obtain ⟨hmR1, -⟩ := mapR hpre hkm1
  have e1 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    all_goals exact reg_all hm1 kp (by simp)
  have e15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 := e1 .r15 (by simp)
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  have tN' : NoWrap (sT m i) 7804 := by unfold NoWrap; omega
  have ho : 4288 + 16 * (sL l + (z - 1)) + 16 ≤ 7804 := by omega
  have hTn : (pnA (sT m i) (sL l + (z - 1))).toNat = (sT m i).toNat + (4288 + 16 * (sL l + (z - 1))) :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmT1, hnT⟩ := part_ok tM tN' hkm1 (b := pnA (sT m i) (sL l + (z - 1))) (n := 16) (by omega) (by omega)
  have aRT : Apart (R m) 3392 (pnA (sT m i) (sL l + (z - 1))) 16 := by
    unfold Apart at tZ ⊢
    omega
  have hsibB : bytesOf m.dmem (pnA (sT m i) (sL l + (z - 1))) 16 =
      lo8 (word st1.data.dmem (pnA (sT m i) (sL l + (z - 1)))) ++
        lo8 (word st1.data.dmem (pnA (sT m i) (sL l + (z - 1)) + BitVec.ofNat 64 8)) := by
    rw [← bytes16 hmT1, pnA, ← tuple_bytes hpre hP hX.sh.sb ho]
    refine List.map_congr_left fun j hj => ?_
    rw [hf1 _ fun hy => ?_]
    obtain ⟨p, hp, h1, h2⟩ := hy
    have hj' := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
    unfold Apart at tZ
    dsimp only at h1 h2
    omega
  have hcurB : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 144) 16 =
      lo8 (word st.data.dmem (R m + BitVec.ofNat 64 160)) ++ lo8 (word st.data.dmem (R m + BitVec.ofNat 64 168)) := by
    have hm144 : Mapped st.data.dmem (SP m + BitVec.ofNat 64 144) 16 := by
      rw [sp_r]
      exact mapped_shift hmR (by decide)
    rw [bytes16 hm144, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have w272 : word st1.data.dmem (R m + BitVec.ofNat 64 272) = word st.data.dmem (R m + BitVec.ofNat 64 160) := by
    rw [hm1.word hwf (r := 0) (o := 272) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l272]
    exact load_eq (r := 0) rfl hmR (by decide)
  have w280 : word st1.data.dmem (R m + BitVec.ofNat 64 280) = word st.data.dmem (R m + BitVec.ofNat 64 168) := by
    rw [hm1.word hwf (r := 0) (o := 280) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l280]
    exact load_eq (r := 0) rfl hmR (by decide)
  let E2 := Env.ofMachine st1.data [(R m, 3392), (pnA (sT m i) (sL l + (z - 1)), 16)] (fun _ => 0)
    (Host.addrOf (k + 1109)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmR1, hnR⟩, ⟨hmT1, hnT⟩, trivial⟩ (List.pairwise_pair.mpr aRT)
  have hL0 : ∀ o, o + 8 ≤ 3392 → E2.load 0 o 8 = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR1 ho
  have hL1 : ∀ o, o + 8 ≤ 16 →
      E2.load 1 o 8 = word st1.data.dmem (pnA (sT m i) (sL l + (z - 1)) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmT1 ho
  have hal : (Sym.reg .r15).eval E2 = E2.base 1 + BitVec.ofInt 64 0 := by
    rw [Env.base_eq (b := pnA (sT m i) (sL l + (z - 1))) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    exact e15.trans hX.tz.r15
  have hpc1' : st1.pc = Host.addrOf (k + 1102) := hpc1
  have rbx1 : st1.data.regs.get64 .rbx = (Sym.ptr 0 2256).eval E2 :=
    (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (eval_ptr rfl 2256).symm)
  have rsp1 : st1.data.regs.get64 .rsp = (Sym.ptr 0 16).eval E2 :=
    (reg_of hm1 sp).trans ((eval_ptr rfl 16).trans (eval_ptr rfl 16).symm)
  have hal4 : (E2.base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := R m) (n := 3392) rfl]
    omega_only [g5]
  have e336 : SP m + BitVec.ofNat 64 320 = R m + BitVec.ofNat 64 336 := sp_r m 320
  have hm2R : Mapped st1.data.dmem (R m + BitVec.ofNat 64 336) 32 := mapped_shift hmR1 (by decide)
  have hb32 : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 320) 32 =
        (lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 336)) ++ lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 344)))
        ++ (lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 352)) ++
          lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 360))) := fun st2 hk => by
    rw [e336, bytes32 (hm2R.of_kept hk), BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have hr2 : ∀ st2 : MachineState, (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15],
      st2.data.regs.get64 r = st1.data.regs.get64 r) →
      ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r :=
    fun st2 h r hr' => (h r hr').trans (e1 r hr')
  by_cases hb : lfS m i l / 2 ^ (z - 1) % 2 = 0
  · -- The bit clear: the node left, the sibling right.
    have hca : c1092.eval E = true := by rw [hcz]; exact decide_eq_true hb
    have hm2 : Match E2 S1102a st1.data := by
      have h0 : Match E2 (init [3392, 16] [(.rax, .ptr 0 272), (.rcx, .reg .r15), (.rbx, .ptr 0 2256),
          (.rsp, .ptr 0 16)]) st1.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(reg_of hm1 ax).trans ((ite_t hca).trans
            ((eval_ptr rfl 272).trans (eval_ptr rfl 272).symm)), (reg_of hm1 cx).trans ((ite_t hca).trans e15.symm),
          rbx1, rsp1, trivial⟩ trivial trivial trivial
      exact (h0.withAlign (r := 0) (k := 4) hal4).withAlias hal
    ok_split w1102a_ok with kp2 ax2 bx2 cx2 di2 sp2 ra2 l360 l352 l344 l336 ww2 rg2
    walk_open hp w1102a hwf2 hpc1' hm2 [] [] as st2 hm3 hc3 hpc3
    have hk2 := hm3.kept hwf2
    have W : ∀ o, o + 8 ≤ 3392 →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w1102a.S0.mem 0 o 8).eval E2 :=
      fun o ho => hm3.word hwf2 (r := 0) (o := o) (sz := 3392) (by rw [rg2]; rfl) rfl ho
    have w336 := W 336 (by decide)
    have w344 := W 344 (by decide)
    have w352 := W 352 (by decide)
    have w360 := W 360 (by decide)
    rw [l336] at w336
    rw [l344] at w344
    rw [l352] at w352
    rw [l360] at w360
    refine fin1092 hmal hpre hX hf1 hk1 hm1.df (frR hm3 hwf2 ww2 (r := 0) rfl (by decide)) hk2 hm3.df
      ((reg_of hm3 sp2).trans (eval_ptr rfl 8)) (by rw [reg_of hm3 di2]; rfl) hpc3 (hr2 st2 fun r hr' => ?_)
      ((reg_of hm3 bx2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      all_goals exact reg_all hm3 kp2 (by simp)
    · rw [hb32 st2 hk2, w336, w344, w352, w360]
      show (lo8 (E2.load 0 272 8) ++ lo8 (E2.load 0 280 8)) ++ (lo8 (E2.load 1 0 8) ++ lo8 (E2.load 1 8 8)) = _
      rw [hL0 272 (by decide), hL0 280 (by decide), hL1 0 (by decide), hL1 8 (by decide), BitVec.add_zero, w272, w280,
        ← hcurB, ← hsibB, hX.cur]
      simp only [tch, tkids, show lfL m.dmem (sT m i) l / 2 ^ (z - 1) % 2 = 0 from hb, ite_true]
  · -- The bit set: the sibling left, the node right.
    have hca : c1092.eval E = false := by rw [hcz]; exact decide_eq_false hb
    have hm2 : Match E2 S1102b st1.data := by
      have h0 : Match E2 (init [3392, 16] [(.rax, .reg .r15), (.rcx, .ptr 0 272), (.rbx, .ptr 0 2256),
          (.rsp, .ptr 0 16)]) st1.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(reg_of hm1 ax).trans ((ite_f hca).trans e15.symm),
          (reg_of hm1 cx).trans ((ite_f hca).trans ((eval_ptr rfl 272).trans (eval_ptr rfl 272).symm)),
          rbx1, rsp1, trivial⟩ trivial trivial trivial
      exact (h0.withAlign (r := 0) (k := 4) hal4).withAlias hal
    ok_split w1102b_ok with kp2 ax2 bx2 cx2 di2 sp2 ra2 l360 l352 l344 l336 ww2 rg2
    walk_open hp w1102b hwf2 hpc1' hm2 [] [] as st2 hm3 hc3 hpc3
    have hk2 := hm3.kept hwf2
    have W : ∀ o, o + 8 ≤ 3392 →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w1102b.S0.mem 0 o 8).eval E2 :=
      fun o ho => hm3.word hwf2 (r := 0) (o := o) (sz := 3392) (by rw [rg2]; rfl) rfl ho
    have w336 := W 336 (by decide)
    have w344 := W 344 (by decide)
    have w352 := W 352 (by decide)
    have w360 := W 360 (by decide)
    rw [l336] at w336
    rw [l344] at w344
    rw [l352] at w352
    rw [l360] at w360
    refine fin1092 hmal hpre hX hf1 hk1 hm1.df (frR hm3 hwf2 ww2 (r := 0) rfl (by decide)) hk2 hm3.df
      ((reg_of hm3 sp2).trans (eval_ptr rfl 8)) (by rw [reg_of hm3 di2]; rfl) hpc3 (hr2 st2 fun r hr' => ?_)
      ((reg_of hm3 bx2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      all_goals exact reg_all hm3 kp2 (by simp)
    · rw [hb32 st2 hk2, w336, w344, w352, w360]
      show (lo8 (E2.load 1 0 8) ++ lo8 (E2.load 1 8 8)) ++ (lo8 (E2.load 0 272 8) ++ lo8 (E2.load 0 280 8)) = _
      rw [hL0 272 (by decide), hL0 280 (by decide), hL1 0 (by decide), hL1 8 (by decide), BitVec.add_zero, w272, w280,
        ← hcurB, ← hsibB, hX.cur]
      simp only [tch, tkids, show lfL m.dmem (sT m i) l / 2 ^ (z - 1) % 2 = 0 ↔ False from iff_false_intro hb,
        ite_false]

end

end X86.Pilot.NewCall0SSteps13
