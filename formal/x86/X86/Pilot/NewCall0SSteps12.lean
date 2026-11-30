module

public import X86.Pilot.NewCall0SKit7
public import X86.Pilot.NewCall0SSteps7
import all X86.Pilot.NewCall0SW682
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): FORS's children and their `malloc`

`s682`: from the path's head at height `z`, the node below copied to 256 (`w682c`), the children loaded by the bit
`z - 1` of the leaf index (`w693a` clear, `w693b` set) into RBP, R15, R13, RBX and stored at 320, then `malloc(32)`
(`fin682`).
-/

namespace X86.Pilot.NewCall0SSteps12

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SKit6
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SW682

@[expose] public section

/-- Four mapped words' bytes. -/
theorem bytes32 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 32) :
    bytesOf d a 32 = (lo8 (word d a) ++ lo8 (word d (a + BitVec.ofNat 64 8))) ++
      (lo8 (word d (a + BitVec.ofNat 64 16)) ++ lo8 (word d (a + BitVec.ofNat 64 24))) := by
  rw [show 32 = 16 + 16 from rfl, bytesOf_add, bytes16 (fun j hj => hm j (by omega)),
    bytes16 (mapped_shift hm (by omega)), BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ite_t [Labels] {E : Env} {c : SBool} {a b : Sym} (h : c.eval E = true) : (Sym.ite c a b).eval E = a.eval E := by
  simp only [Sym.eval, h, ite_true]

theorem ite_f [Labels] {E : Env} {c : SBool} {a b : Sym} (h : c.eval E = false) :
    (Sym.ite c a b).eval E = b.eval E := by
  simp only [Sym.eval, h, Bool.false_eq_true, ite_false]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **From the children's `malloc` call to 704**: the children at 320 and in RBP, R15, R13, RBX; R12 and R14 kept. -/
theorem fin682 {k : Nat} (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (hpre : Pre m) {c z : Nat} {st st1 st2 : MachineState} {env : Env} (hX : X682 k m i d0 c z st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 272, 288)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (WY m [(0, 8, 16), (0, 336, 368)]))
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hdf2 : st2.data.df = st1.data.df)
    (hsp2 : rspOf st2.data = R m + BitVec.ofNat 64 8) (hrdi : (st2.data.regs.get64 .rdi).toNat = 32)
    (hpc2 : Stop.Ok env k st2 (.call "malloc" 704)) (r12 : st2.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (r14 : st2.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hw : [st2.data.regs.get64 .rbp, st2.data.regs.get64 .r15, st2.data.regs.get64 .r13, st2.data.regs.get64 .rbx] =
      (List.range 4).map fun j => word st2.data.dmem (SP m + BitVec.ofNat 64 (320 + 8 * j)))
    (hch : bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (fch m i c z).1 ++ (fch m i c z).2) :
    Eventually (stepX) (X704 k m i d0 c z) st2 := by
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
  refine .done _ ⟨hpc3, hsh3, ⟨ftm_wz hpre hfA (FZ.toM hX.fz).ft (by decide) (by decide) (by decide) (by decide),
    hX.fz.lo, hX.fz.hi, ws_wz hpre hfA hX.fz.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (hcs .r14 rfl).trans (r14.trans hX.fz.r14),
    (hcs .r12 rfl).trans (r12.trans hX.fz.r12)⟩, by rw [bytes_wz hpre hf3 (by decide)]; exact hch, ?_, hblk, hsep⟩
  rw [hcs .rbp rfl, hcs .r15 rfl, hcs .r13 rfl, hcs .rbx rfl, hw]
  refine List.map_congr_left fun j hj => (word_wz hpre hf3 ?_).symm
  have := List.mem_range.mp hj
  simp only [offLim, List.all_nil, Bool.and_true, decide_eq_true_eq]
  omega

/-- **The children, `malloc`** (682 to 704). -/
theorem s682 {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost)) : S682 k := by
  intro m hpre hP i d0 ⟨c, z⟩ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc24 := hX.fz.ft.lt
  have hz1 := hX.fz.lo
  have hz10 := hX.fz.hi
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hkm 0
  have hm : Match E S682c st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rbx, .ptr 0 2256),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.fz.ft.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        (hX.fz.ft.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hx40 : E.load 0 40 8 = BitVec.ofNat 64 (leafS m.dmem (sT m i) c) := by
    rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 40 = SP m + BitVec.ofNat 64 24 from
      (sp_r m 24).symm]
    exact hX.fz.ws (24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)) (by simp)
  have hcz := c682_eval hx40 hX.fz.r14 hz1 hz10
  ok_split w682c_ok with kp ax cx bx sp r13 r15 l280 l272 ww rg
  walk_open hp w682c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 272, 288)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm1 := hkm.trans hk1
  obtain ⟨hmR1, -⟩ := mapR hpre hkm1
  have e12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp (q := .r12) (by simp)
  have e14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp (q := .r14) (by simp)
  -- The sibling in the tuple: region 1 of the second walk.
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  have tN' : NoWrap (sT m i) 7804 := by unfold NoWrap; omega
  have ho : 64 + 176 * c + 16 * (z - 1) + 16 ≤ 7804 := by omega
  have hTn : (fpA (sT m i) c (z - 1)).toNat = (sT m i).toNat + (64 + 176 * c + 16 * (z - 1)) :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmT1, hnT⟩ := part_ok tM tN' hkm1 (b := fpA (sT m i) c (z - 1)) (n := 16) (by omega) (by omega)
  have aRT : Apart (R m) 3392 (fpA (sT m i) c (z - 1)) 16 := by
    unfold Apart at tZ ⊢
    omega
  have hsibB : bytesOf m.dmem (fpA (sT m i) c (z - 1)) 16 =
      lo8 (word st1.data.dmem (fpA (sT m i) c (z - 1))) ++
        lo8 (word st1.data.dmem (fpA (sT m i) c (z - 1) + BitVec.ofNat 64 8)) := by
    rw [← bytes16 hmT1, fpA, ← tuple_bytes hpre hP hX.sh.sb ho]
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
  have hcurB : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 896) 16 =
      lo8 (word st.data.dmem (R m + BitVec.ofNat 64 912)) ++ lo8 (word st.data.dmem (R m + BitVec.ofNat 64 920)) := by
    have hm896 : Mapped st.data.dmem (SP m + BitVec.ofNat 64 896) 16 := by
      rw [sp_r]
      exact mapped_shift hmR (by decide)
    rw [bytes16 hm896, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have w272 : word st1.data.dmem (R m + BitVec.ofNat 64 272) = word st.data.dmem (R m + BitVec.ofNat 64 912) := by
    rw [hm1.word hwf (r := 0) (o := 272) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l272]
    exact load_eq (r := 0) rfl hmR (by decide)
  have w280 : word st1.data.dmem (R m + BitVec.ofNat 64 280) = word st.data.dmem (R m + BitVec.ofNat 64 920) := by
    rw [hm1.word hwf (r := 0) (o := 280) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l280]
    exact load_eq (r := 0) rfl hmR (by decide)
  let E2 := Env.ofMachine st1.data [(R m, 3392), (fpA (sT m i) c (z - 1), 16)] (fun _ => 0)
    (Host.addrOf (k + 704)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmR1, hnR⟩, ⟨hmT1, hnT⟩, trivial⟩ (List.pairwise_pair.mpr aRT)
  have hL0 : ∀ o, o + 8 ≤ 3392 → E2.load 0 o 8 = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR1 ho
  have hL1 : ∀ o, o + 8 ≤ 16 → E2.load 1 o 8 = word st1.data.dmem (fpA (sT m i) c (z - 1) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmT1 ho
  have hal : (Sym.reg .r12).eval E2 = E2.base 1 + BitVec.ofInt 64 0 := by
    rw [Env.base_eq (b := fpA (sT m i) c (z - 1)) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    exact e12.trans hX.fz.r12
  have hpc1' : st1.pc = Host.addrOf (k + 693) := hpc1
  have r131 : st1.data.regs.get64 .r13 = (Sym.ptr 0 912).eval E2 :=
    (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (eval_ptr rfl 912).symm)
  have r151 : st1.data.regs.get64 .r15 = (Sym.ptr 0 272).eval E2 :=
    (reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (eval_ptr rfl 272).symm)
  have rbx1 : st1.data.regs.get64 .rbx = (Sym.ptr 0 2256).eval E2 :=
    (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (eval_ptr rfl 2256).symm)
  have rsp1 : st1.data.regs.get64 .rsp = (Sym.ptr 0 16).eval E2 :=
    (reg_of hm1 sp).trans ((eval_ptr rfl 16).trans (eval_ptr rfl 16).symm)
  have hal4 : (E2.base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := R m) (n := 3392) rfl]
    omega_only [g5]
  have e336 : SP m + BitVec.ofNat 64 320 = R m + BitVec.ofNat 64 336 := sp_r m 320
  have hm2R : Mapped st1.data.dmem (R m + BitVec.ofNat 64 336) 32 := mapped_shift hmR1 (by decide)
  have hws : ∀ st2 : MachineState,
      ((List.range 4).map fun j => word st2.data.dmem (SP m + BitVec.ofNat 64 (320 + 8 * j))) =
        [word st2.data.dmem (R m + BitVec.ofNat 64 336), word st2.data.dmem (R m + BitVec.ofNat 64 344),
          word st2.data.dmem (R m + BitVec.ofNat 64 352), word st2.data.dmem (R m + BitVec.ofNat 64 360)] :=
    fun st2 => by
      simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, sp_r]
  have hb32 : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 320) 32 =
        (lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 336)) ++ lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 344)))
        ++ (lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 352)) ++
          lo8 (word st2.data.dmem (R m + BitVec.ofNat 64 360))) := fun st2 hk => by
    rw [e336, bytes32 (hm2R.of_kept hk), BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hb : leafS m.dmem (sT m i) c / 2 ^ (z - 1) % 2 = 0
  · -- The bit clear: the node left, the sibling right.
    have hca : c682.eval E = true := by rw [hcz]; exact decide_eq_true hb
    have hm2 : Match E2 S693a st1.data := by
      have h0 : Match E2 (init [3392, 16] [(.rax, .ptr 0 272), (.rcx, .reg .r12), (.r13, .ptr 0 912),
          (.r15, .ptr 0 272), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st1.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(reg_of hm1 ax).trans ((ite_t hca).trans
            ((eval_ptr rfl 272).trans (eval_ptr rfl 272).symm)), (reg_of hm1 cx).trans ((ite_t hca).trans e12.symm),
          r131, r151, rbx1, rsp1, trivial⟩ trivial trivial trivial
      exact (h0.withAlign (r := 0) (k := 4) hal4).withAlias hal
    ok_split w693a_ok with kp2 ax2 bx2 cx2 di2 bp2 sp2 r132 r152 ra2 l360 l352 l344 l336 ww2 rg2
    walk_open hp w693a hwf2 hpc1' hm2 [] [] as st2 hm3 hc3 hpc3
    have hk2 := hm3.kept hwf2
    have W : ∀ o, o + 8 ≤ 3392 → word st2.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w693a.S0.mem 0 o 8).eval E2 :=
      fun o ho => hm3.word hwf2 (r := 0) (o := o) (sz := 3392) (by rw [rg2]; rfl) rfl ho
    have w336 := W 336 (by decide)
    have w344 := W 344 (by decide)
    have w352 := W 352 (by decide)
    have w360 := W 360 (by decide)
    rw [l336] at w336
    rw [l344] at w344
    rw [l352] at w352
    rw [l360] at w360
    refine fin682 hmal hpre hX hf1 hk1 hm1.df (frR hm3 hwf2 ww2 (r := 0) rfl (by decide)) hk2 hm3.df
      ((reg_of hm3 sp2).trans (eval_ptr rfl 8)) (by rw [reg_of hm3 di2]; rfl) hpc3
      ((reg_all hm3 kp2 (q := .r12) (by simp)).trans e12) ((reg_all hm3 kp2 (q := .r14) (by simp)).trans e14)
      ?_ ?_
    · rw [hws st2, w336, w344, w352, w360, reg_of hm3 bp2, reg_of hm3 r152, reg_of hm3 r132, reg_of hm3 bx2]
    · rw [hb32 st2 hk2, w336, w344, w352, w360]
      show (lo8 (E2.load 0 272 8) ++ lo8 (E2.load 0 280 8)) ++ (lo8 (E2.load 1 0 8) ++ lo8 (E2.load 1 8 8)) = _
      rw [hL0 272 (by decide), hL0 280 (by decide), hL1 0 (by decide), hL1 8 (by decide), BitVec.add_zero, w272, w280,
        ← hcurB, ← hsibB, hX.cur]
      simp only [fch, fkids, hb, ite_true]
  · -- The bit set: the sibling left, the node right.
    have hca : c682.eval E = false := by rw [hcz]; exact decide_eq_false hb
    have hm2 : Match E2 S693b st1.data := by
      have h0 : Match E2 (init [3392, 16] [(.rax, .reg .r12), (.rcx, .ptr 0 272), (.r13, .ptr 0 912),
          (.r15, .ptr 0 272), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st1.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(reg_of hm1 ax).trans ((ite_f hca).trans e12.symm),
          (reg_of hm1 cx).trans ((ite_f hca).trans ((eval_ptr rfl 272).trans (eval_ptr rfl 272).symm)),
          r131, r151, rbx1, rsp1, trivial⟩ trivial trivial trivial
      exact (h0.withAlign (r := 0) (k := 4) hal4).withAlias hal
    ok_split w693b_ok with kp2 ax2 bx2 cx2 di2 bp2 sp2 r132 r152 ra2 l360 l352 l344 l336 ww2 rg2
    walk_open hp w693b hwf2 hpc1' hm2 [] [] as st2 hm3 hc3 hpc3
    have hk2 := hm3.kept hwf2
    have W : ∀ o, o + 8 ≤ 3392 → word st2.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w693b.S0.mem 0 o 8).eval E2 :=
      fun o ho => hm3.word hwf2 (r := 0) (o := o) (sz := 3392) (by rw [rg2]; rfl) rfl ho
    have w336 := W 336 (by decide)
    have w344 := W 344 (by decide)
    have w352 := W 352 (by decide)
    have w360 := W 360 (by decide)
    rw [l336] at w336
    rw [l344] at w344
    rw [l352] at w352
    rw [l360] at w360
    refine fin682 hmal hpre hX hf1 hk1 hm1.df (frR hm3 hwf2 ww2 (r := 0) rfl (by decide)) hk2 hm3.df
      ((reg_of hm3 sp2).trans (eval_ptr rfl 8)) (by rw [reg_of hm3 di2]; rfl) hpc3
      ((reg_all hm3 kp2 (q := .r12) (by simp)).trans e12) ((reg_all hm3 kp2 (q := .r14) (by simp)).trans e14)
      ?_ ?_
    · rw [hws st2, w336, w344, w352, w360, reg_of hm3 bp2, reg_of hm3 r152, reg_of hm3 r132, reg_of hm3 bx2]
    · rw [hb32 st2 hk2, w336, w344, w352, w360]
      show (lo8 (E2.load 1 0 8) ++ lo8 (E2.load 1 8 8)) ++ (lo8 (E2.load 0 272 8) ++ lo8 (E2.load 0 280 8)) = _
      rw [hL0 272 (by decide), hL0 280 (by decide), hL1 0 (by decide), hL1 8 (by decide), BitVec.add_zero, w272, w280,
        ← hcurB, ← hsibB, hX.cur]
      simp only [fch, fkids, hb, ite_false]

end

end X86.Pilot.NewCall0SSteps12
