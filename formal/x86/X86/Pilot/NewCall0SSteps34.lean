module

public import X86.Pilot.NewCall0SSteps33
public import X86.Pilot.NewCall0SKit14
import all X86.Pilot.NewCall0SW654
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a chain's head

`s895`: chain `c`'s digit read at `320 + c` and its start at index `c` of the layer's signature (the walk `w895b`,
the chain bounded, the signature region 1); a digit below 3 goes to the steps (917), the digit 3 stores the start at
the chain's slot and goes to the next chain (895) or, after the last, the ends' copy to 2240 (`memcpy`, 959).
-/

namespace X86.Pilot.NewCall0SSteps34

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.NewCall0SKit4
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SKit14 X86.Pilot.NewCall0SKit19
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps4 X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps13
  X86.Pilot.NewCall0SSteps14 X86.Pilot.NewCall0SSteps33 X86.Pilot.NewCall0SW654

@[expose] public section

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, Option.getD_some, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    BitVec.toNat_ofInt]
  omega

theorem zext8 : ∀ n < 4, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  decide +kernel

theorem tult : ∀ D < 4, CmpOp.apply .ult .W64 (BitVec.ofNat 64 D) (BitVec.ofNat 64 2) = decide (D < 2) := by
  decide +kernel

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The chains' common facts** through a change missing their bytes. -/
theorem ck_wz (hpre : Pre m) {l : Nat} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WZ m lim)) (h : CK m i l d)
    (hl : [56, 80, 248, 440].all (fun o => offLim o 8 lim) = true) (hl2 : offLim 784 16 lim = true)
    (h16 : offLim 16 8 lim = true) (hl3 : offLim 72 20 lim = true)
    (h128 : [128, 448, 456].all (fun o => offLim o 8 lim) = true) (hl4 : offLim 320 64 lim = true)
    (h64 : offLim 64 8 lim = true) (h424 : offLim 424 8 lim = true) (hl5 : offLim 136 4 lim = true) :
    CK m i l d' :=
  ⟨lf_wz hpre hf h.lf hl hl2, kf_wz hpre hf h.kf h16 hl3 h128, h.cw, dg_wz hpre hf hl4 h.dg,
    ws_wz hpre hf h.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true, h64, h424]),
    by rw [bytes_wz hpre hf hl5]; exact h.cb⟩

/-- **A chain's head** (895 to 917, 895 or 959). -/
theorem s895 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S895 k := by
  intro m hpre hP i d0 ⟨l, c⟩ st hX
  dsimp only at hX ⊢
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc := hX.lt
  have hl3 := hX.ck.lf.lt
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  unfold Apart at tZ
  have hoL : 4720 + 1028 * l + 1024 ≤ 7804 := by omega
  have hLn : (lyA (sT m i) l).toNat = (sT m i).toNat + (4720 + 1028 * l) := by
    unfold lyA
    rw [toNat_add_ofNat _ _ (by omega)]
  have hmL : Mapped st.data.dmem (lyA (sT m i) l) 1024 :=
    (mapped_shift tM (o := 4720 + 1028 * l) (k := 1024) hoL).of_kept hkm
  have hnL : NoWrap (lyA (sT m i) l) 1024 := by
    unfold NoWrap
    omega_only [hLn, tN, hoL]
  have aRL : Apart (R m) 3392 (lyA (sT m i) l) 1024 := by
    unfold Apart
    omega_only [tZ, hLn, hoL, g0, g2, g3, hK]
  let E := Env.ofMachine st.data [(R m, 3392), (lyA (sT m i) l, 1024)] (fun _ => 0)
    (Host.addrOf (k + 959)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hmL, hnL⟩, trivial⟩ (List.pairwise_pair.mpr aRL)
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have h96 : E.load 0 96 8 = lyA (sT m i) l := by
    rw [L 96 (by decide), show R m + BitVec.ofNat 64 96 = SP m + BitVec.ofNat 64 80 from (sp_r m 80).symm]
    exact hX.ck.lf.ws (80, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrcx : E.regs .rcx = BitVec.ofNat 64 c := hX.rcx
  have hm : Match E S895b st.data := by
    have h0 : Match E (init [3392, 1024] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
      |>.withAlias ?_).withBound ?_
    · show E.load 0 96 8 = _
      rw [h96, Env.base_eq (b := lyA (sT m i) l) (n := 1024) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    · show (E.regs .rcx).toNat < 64
      rw [hrcx, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc
  have hD := dgt_lt (enL m i l) c
  generalize hDd : dgt (enL m i l) c = D at hD
  have hcm : c % 18446744073709551616 = c := Nat.mod_eq_of_lt (by omega)
  have hdg0 : UnOp.apply (.zext .W8) .W32 (E.load 0 (336 + c) 1) = BitVec.ofNat 64 D := by
    have hb : (Sym.load 0 (336 + c) 1).eval E =
        BitVec.ofNat 64 ((st.data.dmem.get? (R m + BitVec.ofNat 64 (336 + c))).getD 0).toNat := eval_load1 rfl _
    rw [show E.load 0 (336 + c) 1 = (Sym.load 0 (336 + c) 1).eval E from rfl, hb,
      show R m + BitVec.ofNat 64 (336 + c) = SP m + BitVec.ofNat 64 320 + BitVec.ofNat 64 c by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add], hX.ck.dg c hc, Option.getD_some, hDd,
      toNat_uint8_ofNat _ (by omega)]
    exact zext8 _ hD
  have hdg : dg895.eval E = BitVec.ofNat 64 D := by
    show UnOp.apply (.zext .W8) .W32 (E.load 0 (336 + (E.regs .rcx).toNat) 1) = _
    rw [hrcx, BitVec.toNat_ofNat, hcm]
    exact hdg0
  have hva : lo8 (va895.eval E) ++ lo8 (vb895.eval E) = bytesOf m.dmem (wA (sT m i) l c) 16 := by
    rw [show va895.eval E = (loadSym [] 1 (0 + 16 * c) 8).eval E from
        eval_slotLoad (show (Sym.reg .rcx).eval E = BitVec.ofNat 64 c from hrcx) (by omega) 63 0 (by omega) (by omega),
      show vb895.eval E = (loadSym [] 1 (8 + 16 * c) 8).eval E from
        eval_slotLoad (show (Sym.reg .rcx).eval E = BitVec.ofNat 64 c from hrcx) (by omega) 63 0 (by omega) (by omega)]
    show lo8 (E.load 1 (0 + 16 * c) 8) ++ lo8 (E.load 1 (8 + 16 * c) 8) = _
    rw [load_eq (r := 1) rfl hmL (by omega), load_eq (r := 1) rfl hmL (by omega)]
    have ea : lyA (sT m i) l + BitVec.ofNat 64 (8 + 16 * c) =
        lyA (sT m i) l + BitVec.ofNat 64 (0 + 16 * c) + BitVec.ofNat 64 8 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0 + 16 * c + 8 = 8 + 16 * c by omega]
    have eb : lyA (sT m i) l + BitVec.ofNat 64 (0 + 16 * c) =
        sT m i + BitVec.ofNat 64 (4720 + 1028 * l + 16 * c) := by
      unfold lyA
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4720 + 1028 * l + (0 + 16 * c) = 4720 + 1028 * l + 16 * c by omega]
    rw [ea, ← bytes16 (mapped_shift hmL (o := 0 + 16 * c) (k := 16) (by omega)), eb,
      tuple_bytes hpre hP hX.sh.sb (by omega)]
    rfl
  have hstart : ∀ f, f = D → chP m i l c f = bytesOf m.dmem (wA (sT m i) l c) 16 := fun f hf => by
    subst hf
    simp only [NewCall0SCuts.chP, hDd, Nat.sub_self, List.range'_zero, List.foldl_nil]
  ok_split w895b_ok with k0 cx0 sp0 l192a l200a so0 ww0 rg0 k1 bx1 dx1 si1 di1 sp1 r121 r141 r151 ra1 so1 ww1 rg1
    k2 ax2 bx2 di2 bp2 sp2 r82 r122 r132 r142 r152 l88 l104 l64 l56 l48 l192 l200 ww2 rg2
  walk_open hp w895b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hrcx, NewCall0XSteps5.add_lit, hcm, hdg0,
    tult D hD, eqN, BitVec.toNat_ofNat, Nat.reducePow, Bool.and_eq_true, Bool.and_eq_false_iff,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, decide_eq_false_iff_not, decide_eq_true_eq] at hc1
  all_goals have hmR1 := (mapR hpre (hkm.trans (hm1.kept hwf))).1
  · -- Digit 3, the start stored, the next chain.
    have hD3 : D = 3 := by omega_only [hc1, hD]
    have hc2 : c + 1 < 64 := by omega_only [hc1, hc]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 48, 64), (0, 192, 208), (0, 1232, 2256)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hen : EnAt m i l st1.data.dmem (SP m + BitVec.ofNat 64 1216) (c + 1) := fun c' hc' => by
      have e : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c') = R m + BitVec.ofNat 64 (1232 + 16 * c') := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, slot_bytes hm1 hwf (by rw [rg0]; rfl) hmR hmR1 so0 hrcx hc (by decide) (k := c') (by omega)]
      split
      · rename_i h
        subst h
        rw [hva, hDd, hD3]
        rfl
      · rename_i h
        rw [← e]
        exact hX.en c' (by omega)
    refine .done _ (.inr (.inl ⟨hpc1, sh_stack hpre hX.sh hf1 (fun q hq => stk_wy hpre (by decide) (by decide) hq)
      (hm1.kept hwf) hm1.df hsp, ck_wz (lim := [(0, 48, 64), (0, 192, 208), (0, 1232, 2256)]) hpre (hf1.mono fun q hq =>
        wz_of_wy (lim' := [(0, 48, 64), (0, 192, 208), (0, 1232, 2256)]) (by decide) hq) hX.ck (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc2, hen, ?_⟩))
    rw [reg_of hm1 cx0]
    show BinOp.apply .add .W64 (E.regs .rcx) (BitVec.ofNat 64 1) = _
    rw [hrcx, NewCall0XSteps5.add_lit]
  · -- Digit 3 on the last chain, the ends' copy.
    have hD3 : D = 3 := by omega_only [hc1, hD]
    have hc63 : c = 63 := by omega_only [hc1, hc]
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (WY m [(0, 8, 16), (0, 48, 64), (0, 192, 208), (0, 1232, 2256)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hen1 : ∀ c' < 64, bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c')) 16 =
        chainS m.dmem (sT m i) l c' (dgt (enL m i l) c') := fun c' hc' => by
      have e : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c') = R m + BitVec.ofNat 64 (1232 + 16 * c') := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, slot_bytes hm1 hwf (by rw [rg1]; rfl) hmR hmR1 so1 hrcx hc (by decide) (k := c') hc']
      split
      · rename_i h
        subst h
        rw [hva, hDd, hD3]
        rfl
      · rename_i h
        rw [← e]
        exact hX.en c' (by omega)
    refine cpy_call (od := 2240) (os := 1216) (n := 1024) hpre hX.sh hf1
      (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((reg_of hm1 di1).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
      ((reg_of hm1 si1).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) (by rw [reg_of hm1 dx1]; rfl) hmc hpc1
      fun st2 hpc2 _ hsh hb hcs hfn _ => .done _ (.inr (.inr ⟨hpc2, hsh,
        ⟨ck_wz (lim := [(0, 8, 16), (0, 48, 64), (0, 192, 208), (0, 1232, 2256), (0, 2256, 3280)])
        hpre ((hf1.trans hfn).mono
        fun q hq => by
          rcases hq with hq | hq
          · exact wz_of_wy (lim' := [(0, 8, 16), (0, 48, 64), (0, 192, 208), (0, 1232, 2256), (0, 2256, 3280)])
              (by decide) hq
          · rcases hq with hq | hq
            · exact .inl ⟨(0, 2256, 3280), by simp, by dsimp only; omega, by dsimp only; omega⟩
            · exact .inr (.inl (by omega))) hX.ck (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
        (hcs .r12 rfl).trans ((reg_of hm1 r121).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
        (hcs .r14 rfl).trans ((reg_of hm1 r141).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
        (hcs .r15 rfl).trans ((reg_of hm1 r151).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
        (hcs .rbx rfl).trans ((reg_of hm1 bx1).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩,
        fun c' hc' => (bytes_sub_eq hb (by omega)).trans (hen1 c' (by omega))⟩))
  · -- A digit below 3: its steps.
    have hD3 : D < 3 := by omega_only [hc1, hD]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 48, 68), (0, 192, 208)]) :=
      frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hfz : SameOutside st.data.dmem st1.data.dmem (WZ m [(0, 48, 68), (0, 192, 208)]) :=
      hf1.mono fun q hq => wz_of_wy (by decide) hq
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp2).trans (eval_ptr rfl 16)
    have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
        (List.range w).map (byteOf ((loadSym w895b.S2.mem 0 off w).eval E)) := fun off w hw ho => by
      rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg2]; rfl) rfl ho hw]
    have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w895b.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg2]; rfl) rfl ho
    have N : ∀ o, o + 4 ≤ 3392 → wordN st1.data.dmem (R m + BitVec.ofNat 64 o) 4 =
        (loadSym w895b.S2.mem 0 o 4).eval E :=
      fun o ho => match_wordN hm1 hwf (r := 0) (by rw [rg2]; rfl) rfl ho (by decide)
    have hst : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 176) 16 = bytesOf m.dmem (wA (sT m i) l c) 16 := by
      rw [sp_r, bytes16 (mapped_shift hmR1 (o := 16 + 176) (k := 16) (by decide)),
        show R m + BitVec.ofNat 64 (16 + 176) + BitVec.ofNat 64 8 = R m + BitVec.ofNat 64 200 by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add], W 192 (by decide), W 200 (by decide), l192, l200]
      exact hva
    have hrbx : ∀ o, o + 4 ≤ 3392 → loadSym w895b.S2.mem 0 o 4 = .load 0 o 4 →
        (E.load 0 o 4).toNat % 2 ^ 32 = (wordN st1.data.dmem (R m + BitVec.ofNat 64 o) 4).toNat :=
      fun o ho h => by
      rw [N o ho, h]
      show (E.load 0 o 4).toNat % 2 ^ 32 = (E.load 0 o 4).toNat
      rw [load_eqN (r := 0) rfl hmR ho]
      exact Nat.mod_eq_of_lt (wordN4_lt (mapped_shift hmR ho))
    refine .done _ (.inl ⟨hpc1, sh_stack hpre hX.sh hf1 (fun q hq => stk_wy hpre (by decide) (by decide) hq)
      (hm1.kept hwf) hm1.df hsp, ⟨ck_wz hpre hfz hX.ck (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
      hc, by rw [hDd]; exact Nat.le_refl _, hD3, fun c' hc' => by
        have h := hX.en c' hc'
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h ⊢
        rw [bytes_wz hpre hfz (by
          simp only [offLim, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.or_eq_true]
          omega)]
        exact h, ?_, ?_, ?_, reg_of hm1 di2, ?_, ?_, ?_,
      (reg_of hm1 r122).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_of hm1 r142).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
      (reg_of hm1 r152).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)⟩, ?_, ?_⟩)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only <;> rw [sp_r]
      · rw [W 48 (by decide), l48]
        exact hrcx
      · rw [W 56 (by decide), l56]
        show BinOp.apply .shl .W64 (E.regs .rcx) (BitVec.ofNat 64 4) = _
        rw [hrcx, shl_nat (by omega) (by decide), Nat.mul_comm]
    · rw [sp_r, fld 64 4 (by decide) (by decide), l64]
      show (List.range 4).map (byteOf (BinOp.apply .shl .W32 (E.regs .rcx) (BitVec.ofNat 64 24))) = _
      rw [hrcx]
      exact be32_shl24 (by omega)
    · rw [reg_of hm1 bp2]
      show E.load 0 72 8 = _
      rw [L 72 (by decide), show R m + BitVec.ofNat 64 72 = SP m + BitVec.ofNat 64 56 from (sp_r m 56).symm]
      exact hX.ck.lf.ws (56, _) List.mem_cons_self
    · rw [reg_of hm1 r82, word_wz hpre hfz (o := 16) (by decide), sp_r]
      exact L 32 (by decide)
    · rw [reg_of hm1 bx2, sp_r]
      exact hrbx 88 (by decide) l88
    · rw [reg_of hm1 r132, sp_r]
      exact hrbx 104 (by decide) l104
    · rw [hst]
      exact (hstart D rfl).symm
    · rw [reg_of hm1 ax2, hdg]

end

end X86.Pilot.NewCall0SSteps34
