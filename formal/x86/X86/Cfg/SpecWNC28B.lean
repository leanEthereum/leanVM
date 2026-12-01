module

public import X86.Pilot.NC28Steps7
public import X86.Cfg.SpecWNC28A
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWXmulXAtF128

/-!
# `Dense::table`'s pool task, every step's writes confined: `memset`, the chunk's head, `x_at`
-/

namespace X86.Pilot.NC28Steps5

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **The weights' rows and the accumulators zeroed.** -/
theorem mstepW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hR : R74 k m b t st) :
    Eventually (X86.wstep (Wt m)) (M99 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hR.iv
  have hT := hV.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmM := hpre.mMap.of_kept hk
  have hmV := hpre.vMap.of_kept hk
  have hmL := hpre.sMap.of_kept hk
  have nM := hpre.mNw
  have nV := hpre.vNw
  have nL := hpre.sNw
  have aM := hpre.mK
  have aV := hpre.vK
  have aL := hpre.sK
  have aMV := hpre.mv
  have aML := hpre.ms
  have aVL := hpre.vs
  unfold NoWrap at hnG hnS nM nV nL
  unfold Apart at aM aV aL aMV aML aVL
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (mP m, 40), (wvP m, 24), (lsP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 99)).toBitVec
  have hwf : E.WF := by env_auto
  have hmw : ∀ o, o + 8 ≤ 40 →
      word st.data.dmem (mP m + BitVec.ofNat 64 o) = word m.dmem (mP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO ho
  have hvw : ∀ o, o + 8 ≤ 24 → (Sym.load 3 o 8).eval E = word m.dmem (wvP m + BitVec.ofNat 64 o) := fun o ho => by
    rw [show (Sym.load 3 o 8).eval E = E.load 3 o 8 from rfl, load_eq rfl hmV ho]
    exact rdW hpre hb hB.dn.frame hpre.vNw hpre.vK hpre.vO ho
  have hls : (Sym.load 4 0 8).eval E = BitVec.ofNat 64 (ls m) := by
    rw [show (Sym.load 4 0 8).eval E = E.load 4 0 8 from rfl, load_eq rfl hmL (by decide)]
    have h0 := rdW hpre hb hB.dn.frame hpre.sNw hpre.sK hpre.sO (o := 0) (by decide)
    rw [add0] at h0 ⊢
    exact h0.trans (toN _)
  have hm : Match E SR2 st.data := by
    have h0 : Match E (init [3712, 56, 40, 24, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hR.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := mP m) (n := 40) rfl]
      show st.data.regs.get64 .r12 = _
      rw [hR.r12]
      simp
    · exact alias_ld (r0 := 2) (r := 3) rfl hmM (by decide) rfl (hmw 16 (by decide))
    · exact alias_ld (r0 := 2) (r := 4) rfl hmM (by decide) rfl (hmw 24 (by decide))
  have hwn : (Sym.load 3 16 8).eval E = BitVec.ofNat 64 (wN m) := (hvw 16 (by decide)).trans (toN _)
  have h15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (2 * mm m t) := hR.r15
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (2 * mm m t + 1) := hR.r13
  have hsl : ls m < 2 ^ 64 := (word m.dmem (lsP m)).isLt
  have hwl : wN m < 2 ^ 64 := (word m.dmem (wvP m + BitVec.ofNat 64 16)).isLt
  have hrw : (2 * mm m t + 2) * ls m ≤ wN m := hpre.rowW t htN
  have k15 := wchk hsl hwl (c := 2 * mm m t) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hrw)
  have k13 := wchk hsl hwl (c := 2 * mm m t + 1) hrw
  have hcw1 : ∀ r : Reg64, (Sym.reg r).eval E = BitVec.ofNat 64 (2 * mm m t) ∨
      (Sym.reg r).eval E = BitVec.ofNat 64 (2 * mm m t + 1) → (cw1 r).eval E = false ∧ (cw2 r).eval E = false := by
    intro r hr
    show CmpOp.apply .ult .W64 ((Sym.load 3 16 8).eval E) (BinOp.apply .mul .W64 ((Sym.reg r).eval E)
      ((Sym.load 4 0 8).eval E)) = false ∧ (!CmpOp.apply .ult .W64 ((Sym.load 4 0 8).eval E)
      (BinOp.apply .sub .W64 ((Sym.load 3 16 8).eval E) (BinOp.apply .mul .W64 ((Sym.reg r).eval E)
      ((Sym.load 4 0 8).eval E))) && !CmpOp.apply .eq .W64 ((Sym.load 4 0 8).eval E)
      (BinOp.apply .sub .W64 ((Sym.load 3 16 8).eval E) (BinOp.apply .mul .W64 ((Sym.reg r).eval E)
      ((Sym.load 4 0 8).eval E)))) = false
    rw [hwn, hls]
    rcases hr with hr | hr
    · rw [hr]; exact k15
    · rw [hr]; exact k13
  have c15 := hcw1 .r15 (.inl h15)
  have c13 := hcw1 .r13 (.inr h13)
  have hw := wR2_ok
  split at hw
  rotate_left
  · exact absurd hw Bool.false_ne_true
  rename_i l0 l1 l2 l3 l4 heq
  ok_split hw with s0 s1 s2 s3 q0 q1 q2 q3 s4 hc hdi hsi hdx h12 h15' h13' hkp s264 s280 s256 hww hrg
  refine walk_thenW hp heq hwf ⟨by show Stop.RetOk E k l0.stop; rw [s0]; trivial,
    by show Stop.RetOk E k l1.stop; rw [s1]; trivial, by show Stop.RetOk E k l2.stop; rw [s2]; trivial,
    by show Stop.RetOk E k l3.stop; rw [s3]; trivial, by show Stop.RetOk E k l4.stop; rw [s4]; rfl, trivial⟩

    (allWithin_box (r := 0) (lo := 0) (hi := 3712) heq wR2_w rfl (by decide) (covG hpre)) hR.pc hm
    ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_,
      fun _ ⟨_, hc0, _⟩ => ?_,
      fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · rw [q0] at hc0; exact absurd hc0.1 (by show ¬(cw1 .r15).eval E = true; rw [c15.1]; decide)
  · rw [q1] at hc0; exact absurd hc0.1 (by show ¬(cw2 .r15).eval E = true; rw [c15.2]; decide)
  · rw [q2] at hc0; exact absurd hc0.1 (by show ¬(cw1 .r13).eval E = true; rw [c13.1]; decide)
  · rw [q3] at hc0; exact absurd hc0.1 (by show ¬(cw2 .r13).eval E = true; rw [c13.2]; decide)
  rw [s4] at hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hV (by decide) (by decide)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l4.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have h272 : loadSym l4.S.mem 0 272 8 = .load 0 272 8 := by
    have := wR2_w272
    rw [heq] at this
    exact beq_iff_eq.mp this
  have hR1 : Rw m b t st1 := ⟨hV1,
    by rw [hw1 272 (by decide), h272]; exact (load_eq rfl hmG (by decide)).trans hR.w272,
    by rw [hw1 264 (by decide), s264]; exact hR.rax,
    by rw [hw1 280 (by decide), s280]; exact hR.rdx, by rw [hw1 256 (by decide), s256]; exact hls⟩
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.it.bk.fx.cf.kept
  have hdi1 : Memset.dst st1.data = G m + BitVec.ofNat 64 2656 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2656)
  have hz1 : Memset.zone st1.data = G m + BitVec.ofNat 64 80 := by
    unfold Memset.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, g_add hpre (by decide), g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hlen : Memset.len st1.data = 1024 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  obtain ⟨hmG1, hnG1⟩ := mapG hpre hk1
  have hd := frame_part hmG1 hnG1 (Kept.refl _) (o := 2656) (n := 1024) (by decide) (by decide)
  have hzz := frame_part hmG1 hnG1 (Kept.refl _) (o := 80) (n := 48) (by decide) (by decide)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdi1]; exact hd.1
    · rw [hlen, hdi1]; exact hd.2
    · rw [hz1]; exact hzz.1
    · rw [hz1]; exact hzz.2
    · rw [hlen, hdi1, hz1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1, g_add hpre (by decide)]; omega
    · exact hm1.df.trans (hB.fx.cf.df.trans hpre.df)
  have hX : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      limF m [(0, 2656, 3680), (0, 80, 120)] p := by
    intro p h
    rw [hlen, hdi1, hz1] at h
    exact inR2 hpre (by decide) (by decide) h
  refine CallFrame.stepW hR1.iv.it.bk.fx.cf hpc1 hms hP (fun p h => limW hpre (by decide) (hX p h))
    (X := limF m [(0, 2656, 3680), (0, 80, 120)])
    (fun d' hq => ⟨hq.2.2.1.mono hX, hq.2.2.2⟩) (ws_notF hpre (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, ?_, ?_, ?_, ?_,
    rw_keep hpre hf2 (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 hR1 (by decide) (by decide) (by decide), ?_⟩
  · rw [hcs2 .rbx rfl, kp_reg hm1 hkp (by simp)]; exact hR.rbx
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ h12]
    show BinOp.apply .mul .W64 ((Sym.reg .r15).eval E) ((Sym.load 4 0 8).eval E) = _
    rw [h15, hls, mulB]
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13']; exact hvw 8 (by decide)
  · rw [hcs2 .r14 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r14
  · rw [hcs2 .r15 rfl, hm1.regs .r15 _ h15']
    show BinOp.apply .mul .W64 ((Sym.reg .r13).eval E) ((Sym.load 4 0 8).eval E) = _
    rw [h13, hls, mulB]
  · intro i hi e he cc hcc h hh
    simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [hlen, hdi1, hbyte] at hbytes
    have ho : 256 * i + accOff e cc h + 8 ≤ 1024 := by unfold accOff; omega
    unfold fw
    rw [show G m + BitVec.ofNat 64 (2656 + 256 * i + accOff e cc h) =
      G m + BitVec.ofNat 64 2656 + BitVec.ofNat 64 (256 * i + accOff e cc h) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact (word_zero_of hbytes (hd.1.of_kept hsv2.2.1) ho).trans rfl

end

end

end X86.Pilot.NC28Steps5

namespace X86.Pilot.NC28Steps6

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5

@[expose] public section

section
variable [XHostV]

/-- **The item's chunks**: the first chunk's head, or the item's sums when it has none. -/
theorem cstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState)
    (hM : M99 k m b t st) : Eventually (X86.wstep (Wt m)) (fun st' => C119 k m b t 0 st' ∨ F279 k m b t st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hM.rw
  have hV := hR.iv
  have hT := hV.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨hkn, hk4⟩ := kB hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmM := hpre.mMap.of_kept hk
  have hmW := hpre.lwMap.of_kept hk
  have nM := hpre.mNw
  have nW := hpre.lwNw
  have aM := hpre.mK
  have aW := hpre.lwK
  have aMW := hpre.mlw
  unfold NoWrap at hnG hnS nM nW
  unfold Apart at aM aW aMW
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (mP m, 40), (lowP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hmw : ∀ o, o + 8 ≤ 40 →
      word st.data.dmem (mP m + BitVec.ofNat 64 o) = word m.dmem (mP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO ho
  have hm : Match E SM st.data := by
    have h0 : Match E (init [3712, 56, 40, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hT.w160
    · exact alias_ld (r0 := 2) (r := 3) rfl hmM (by decide) rfl (hmw 32 (by decide))
  have hlow : (Sym.load 3 0 8).eval E = BitVec.ofNat 64 (low m) := by
    rw [show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmW (by decide)]
    have h0 := rdW hpre hb hB.dn.frame hpre.lwNw hpre.lwK hpre.lwO (o := 0) (by decide)
    rw [add0] at h0 ⊢
    exact h0.trans (toN _)
  have hll : low m < 2 ^ 64 := (word m.dmem (lowP m)).isLt
  have hk12 : k12.eval E = BitVec.ofNat 64 (4096 * kk m t) := by
    show BinOp.apply .shl .W64 ((Sym.reg .r14).eval E) (BitVec.ofNat 64 12) = _
    rw [show (Sym.reg .r14).eval E = _ from hM.r14, shlN _ 12 rfl]
  have hk12e : k12e.eval E = BitVec.ofNat 64 (4096 * kk m t + 4096) := by
    show BinOp.apply .add .W64 (k12.eval E) (BitVec.ofNat 64 4096) = _
    rw [hk12]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have hhi : hiS.eval E = BitVec.ofNat 64 (hiC m t) := by
    show (if CmpOp.apply .ult .W64 (k12e.eval E) ((Sym.load 3 0 8).eval E) then k12e.eval E
      else (Sym.load 3 0 8).eval E) = _
    rw [hk12e, hlow]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) hll]
    unfold hiC
    by_cases hc : 4096 * kk m t + 4096 < low m
    · simp only [decide_eq_true hc, eq_self, ↓reduceIte]
      rw [Nat.min_eq_left (by omega)]
      rw [show 4096 * (kk m t + 1) = 4096 * kk m t + 4096 by omega]
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.min_eq_right (by omega)]
  have hcM : ∀ v : Bool, cM.eval E = v → (v = true ↔ hiC m t ≤ 4096 * kk m t) := by
    intro v hv
    have hhl : hiC m t < 2 ^ 64 := by unfold hiC; omega
    have hv' : (CmpOp.apply .ult .W64 (hiS.eval E) (k12.eval E) || CmpOp.apply .eq .W64 (hiS.eval E) (k12.eval E)) =
      v := hv
    rw [hhi, hk12] at hv'
    simp only [CmpOp.apply, low_W64] at hv'
    rw [ult_ofNat hhl (by omega), eqN hhl (by omega)] at hv'
    rw [← hv']
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  ok_split wM_ok with r0 r1 f0 mem0 f1 h14 hsi hkp s248 s240 ww1
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wM wM_w rfl (by decide) (covG hpre)) hM.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have hle := (hcM _ hc1.1).mp rfl
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hw0 : writesWithin wM.S0 [] = true := by unfold writesWithin; rw [mem0]; rfl
    have hf1 := frW hm1 hwf (lim := []) hw0 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hc0 : cnt m t = 0 := by unfold cnt; omega
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      iv_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hV (by decide) (by decide), ?_⟩
    rw [hc0]
    exact ac_keep hpre hM.ac hf1 (by decide)
  · have hlt : 4096 * kk m t < hiC m t := by
      have := hcM _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    unfold frOk at f1
    ok_split f1 with hsp hbp
    have hf1 := frW hm1 hwf ww1 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wM.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r1]; rfl) rfl ho
    have hhl : hiC m t < 2 ^ 64 := by unfold hiC; omega
    have hcnt : cntS.eval E = BitVec.ofNat 64 (cnt m t) := by
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (hiS.eval E)
        (k12.eval E)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (hiS.eval E) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 1)
          then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      rw [hhi, hk12, cnt_eval hhl (by omega) hlt]
      rfl
    have hR1 := rw_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hR (by decide) (by decide) (by decide)
    refine ⟨hpc1, by unfold cnt; omega, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      (kp_reg hm1 hkp (by simp)).trans hM.rbx, (hm1.regs .r14 _ h14).trans hk12, (hm1.regs .rsi _ hsi).trans hcnt,
      ⟨hR1, ?_, ?_⟩, ac_keep hpre hM.ac hf1 (by decide)⟩
    · rw [hw 248 (by decide), s248]
      show BinOp.apply .add .W64 ((Sym.reg .r13).eval E) (BinOp.apply .shl .W64 ((Sym.reg .r12).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [show (Sym.reg .r13).eval E = _ from hM.r13, show (Sym.reg .r12).eval E = _ from hM.r12, shlN _ 4 rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [hw 240 (by decide), s240]
      show BinOp.apply .add .W64 ((Sym.reg .r13).eval E) (BinOp.apply .shl .W64 ((Sym.reg .r15).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [show (Sym.reg .r13).eval E = _ from hM.r13, show (Sym.reg .r15).eval E = _ from hM.r15, shlN _ 4 rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl

end

end

end X86.Pilot.NC28Steps6

namespace X86.Pilot.NC28Steps7

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6
open X86.Pilot.XmulXAtF128 (xAt2 hAt2)
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **One `x_at` call** of chunk `q`'s turn `j`: its result from the entry's memory, what the step keeps. -/
theorem xcallW {k : Nat} (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
  {m : MachineData}
    (hpre : Pre m) {b t q j : Nat} {E : Env} {st1 : MachineState} (hpc : Stop.Ok E k st1 (.call xatL 194))
    (hW : Ww m b t st1) (hq : q < cnt m t) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = lfA m t) (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (strd m))
    (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cAt m t q + j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 194) → rspOf st2.data = G m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = xW m t q j 0 → st2.data.regs.get64 .rdx = xW m t q j 1 → Ww m b t st2 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (limF m [(0, 0, 120)]) → Eventually (X86.wstep (Wt m)) R st2) :
    Eventually (X86.wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hW.rw.iv.it.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have htN := tN hpre hB.lt hW.rw.iv.it.lt
  have hk := hB.fx.cf.kept
  obtain ⟨l1, -, -, -, l5, -⟩ := lanes hpre htN
  obtain ⟨c1, -⟩ := chunkB hpre hq
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have nF := hpre.fcNw
  have nT := hpre.tNw
  have aF := hpre.fcK
  have aT := hpre.tK
  have aFT := hpre.ft
  unfold NoWrap at nF nT hnG
  unfold Apart at aF aT aFT
  have e1 := Nat.add_mul (2 * mm m t) 2 (strd m)
  have hsl : strd m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
  have hlen : XmulXAtF128.lenOf st1.data = strd m := by
    unfold XmulXAtF128.lenOf; rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl]
  have hB1 : XmulXAtF128.B st1.data = G m := by
    unfold XmulXAtF128.B; rw [hsp]; exact BitVec.add_sub_cancel _ _
  have hsl1 : XmulXAtF128.slOf st1.data = lfA m t := hdi
  have hP : XmulXAtF128.Pre st1.data := by
    refine ⟨?_, ?_, hpre.tMap.of_kept hk, hpre.tNw, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
    · rw [hsl1, hlen]; exact (part_ok hpre.fcMap hpre.fcNw hk (by omega) (by omega)).1
    · rw [hsl1, hlen]; unfold NoWrap; omega
    · rw [hsp, g_add hpre (by decide)]; omega
    · rw [hsp, g_add hpre (by decide)]; omega
    · rw [hB1]; exact mapped_sub hmG hnG (Nat.le_refl _) (by omega)
    · rw [hB1]; unfold NoWrap; omega
    · rw [hsl1, hlen]; unfold Apart; omega
    · rw [hsl1, hlen, hB1]; unfold Apart; omega
    · rw [hB1]; unfold Apart; omega
  have hX : ∀ p, InRange (XmulXAtF128.B st1.data) 120 p → limF m [(0, 0, 120)] p := fun p h => by
    rw [hB1, ← add0 (G m)] at h
    exact inR_limF hpre (by decide) h
  refine CallFrame.stepW hB.fx.cf hpc hxat hP (fun p h => limW hpre (by decide) (hX p h)) (X := limF m [(0, 0, 120)])
    (fun d' hq' => ⟨hq'.2.2.1.mono hX, hq'.2.2.2⟩) (ws_notF hpre (by decide))
    fun st2 hpc2 hsp2 hq' hcf2 hcs2 => ?_
  obtain ⟨hax, hdx2, hf2', hsv2⟩ := hq'
  have hf2 := hf2'.mono hX
  have hxe : xAt2 st1.data.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + j)) =
      xAt2 m.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + j)) := by
    refine xAt2_congr (fun o ho => ?_) (fun i hi => ?_)
    · unfold lfA
      exact rdO hpre hb hB.dn.frame hpre.fcNw hpre.fcK hpre.fcO (by omega)
    · exact rdW hpre hb hB.dn.frame hpre.tNw hpre.tK hpre.tO (by omega)
  have hxv : xAt2 st1.data.dmem (XmulXAtF128.slOf st1.data) (XmulXAtF128.lenOf st1.data) XmulXAt.T
      (XmulXAtF128.cOf st1.data) = xAt2 m.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + j)) := by
    unfold XmulXAtF128.slOf XmulXAtF128.cOf
    rw [hlen, hdi, hdx, hxe]
  refine cont st2 hpc2 (by rw [rsp_back hsp hsp2]) (by rw [hax, hxv]; rfl) (by rw [hdx2, hxv]; rfl)
    (ww_keep hpre hf2 (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 hW (by decide) (by decide)) hcs2 hf2

end

end

end X86.Pilot.NC28Steps7
