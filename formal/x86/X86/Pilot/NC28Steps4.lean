module

public import X86.Pilot.NC28Steps3
public import X86.Pilot.WhirRow
public import X86.Cfg.Tac

/-!
# `Dense::table`'s pool task (`New_call_28`): the lanes

From past the division through `f.lane(2 m)` (`rstep1`) and `f.lane(2 m + 1)` (`rstep2`), each a `row` call whose
range check `rowF` passes.
-/

namespace X86.Pilot.NC28Steps4

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

theorem mulN {c s n : Nat} (hs : s < 2 ^ 64) (hn : n < 2 ^ 64) (h : (c + 1) * s ≤ n) :
    ((BitVec.ofNat 64 c + 1) * BitVec.ofNat 64 s).toNat = (c + 1) * s ∧
      (BitVec.ofNat 64 c * BitVec.ofNat 64 s).toNat = c * s := by
  rcases Nat.eq_zero_or_pos s with rfl | hp
  · simp
  · have hc : c + 1 ≤ n := by have := Nat.mul_le_mul_left (c + 1) (show 1 ≤ s from hp); omega
    have h2 : c * s ≤ (c + 1) * s := Nat.mul_le_mul_right _ (Nat.le_succ c)
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt (show (c + 1) * s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c * s < 2 ^ 64 by omega)]
    exact ⟨rfl, rfl⟩

/-- `row`'s range check passes. -/
theorem row_bad {c s n : Nat} (hs : s < 2 ^ 64) (hn : n < 2 ^ 64) (h : (c + 1) * s ≤ n) :
    (((BitVec.ofNat 64 c + 1) * BitVec.ofNat 64 s).ult (BitVec.ofNat 64 c * BitVec.ofNat 64 s) ||
      (BitVec.ofNat 64 n).ult ((BitVec.ofNat 64 c + 1) * BitVec.ofNat 64 s)) = false := by
  obtain ⟨h1, h2⟩ := mulN hs hn h
  simp only [BitVec.ult, h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_lt]
  exact ⟨Nat.mul_le_mul_right _ (Nat.le_succ c), h⟩

theorem shl4 (c s : Nat) : (BitVec.ofNat 64 c * BitVec.ofNat 64 s) <<< 4 = BitVec.ofNat 64 (16 * (c * s)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, ← Nat.mul_mod, Nat.mod_mul_mod, show c * s * 2 ^ 4 = 16 * (c * s) by omega]

theorem addN (a : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 a) = BitVec.ofNat 64 (2 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.two_mul]

theorem m21N (a : Nat) : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2))
    (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 * a + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_comm a 2]

section
variable [Host]

/-- An item's index below the item count. -/
theorem tN {m : MachineData} (hpre : Pre m) {b t : Nat} (hb : b < eOf m) (ht : t < hiB m b) : t < nT m := by
  have h1 : (b + 1) * nT m ≤ nB m * nT m := Nat.mul_le_mul_right _ (Nat.le_trans hb hpre.eB)
  have h2 : hiB m b ≤ nT m := Nat.div_le_of_le_mul h1
  omega

/-- A callee that writes nothing keeps `Iv`. -/
theorem iv_eqd {m : MachineData} (hpre : Pre m) {b t : Nat} {st st' : MachineState} (h : Iv m b t st)
    (hd : st'.data.dmem = st.data.dmem) (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hdf : st'.data.df = st.data.df) : Iv m b t st' :=
  iv_keep hpre (lim := []) (fun p _ => by rw [hd]) (by decide) hrbp hdf (by rw [hd]; exact fun _ h => h) h
    (by decide) (by decide)

/-- **The first lane**: `f.lane(2 m)`. -/
theorem rstep1 {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hD : D52 k m b t st) :
    Eventually (step1 Host.exe) (R66 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hD.iv
  have hT := hV.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmM := hpre.mMap.of_kept hk
  have hmL := hpre.lMap.of_kept hk
  have nM := hpre.mNw
  have nL := hpre.lNw
  have aM := hpre.mK
  have aL := hpre.lK
  have aML := hpre.ml
  unfold NoWrap at hnG hnS nM nL
  unfold Apart at aM aL aML
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (mP m, 40), (lnP m, 40)] (fun _ => 0)
    (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_auto
  have hmw : ∀ o, o + 8 ≤ 40 →
      word st.data.dmem (mP m + BitVec.ofNat 64 o) = word m.dmem (mP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO ho
  have hlw : ∀ o, o + 8 ≤ 40 →
      (Sym.load 3 o 8).eval E = word m.dmem (lnP m + BitVec.ofNat 64 o) := fun o ho => by
    rw [show (Sym.load 3 o 8).eval E = E.load 3 o 8 from rfl, load_eq rfl hmL ho]
    exact rdW hpre hb hB.dn.frame hpre.lNw hpre.lK hpre.lO ho
  have hm : Match E SD st.data := by
    have h0 : Match E (init [3712, 56, 40, 40] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hD.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hT.w160
    · exact alias_ld (r0 := 2) (r := 3) rfl hmM (by decide) rfl (hmw 8 (by decide))
  ok_split wD_ok with hc hdi hsi hdx hcx h15 h12 h13 h14 s152 s144 s288 hww hrg
  refine walk_then hp wD hwf (by walk_ret) hD.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hk1 := hm1.kept hwf
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df hk1 hV (by decide) (by decide)
  have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wD.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hrax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (mm m t) := hD.rax
  have hm2 : (m2S).eval E = BitVec.ofNat 64 (2 * mm m t) := by
    show BinOp.apply .add .W64 ((Sym.reg .rax).eval E) ((Sym.reg .rax).eval E) = _
    rw [hrax, addN]
  have hrdi : st1.data.regs.get64 .rdi = coefP m := (hm1.regs .rdi _ hdi).trans (hlw 8 (by decide))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (coefN m) :=
    ((hm1.regs .rsi _ hsi).trans (hlw 16 (by decide))).trans (toN _)
  have hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (strd m) :=
    ((hm1.regs .rdx _ hdx).trans (hlw 32 (by decide))).trans (toN _)
  have hrcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mm m t) := (hm1.regs .rcx _ hcx).trans hm2
  have hbad : WhirRow.bad st1.data = false := by
    unfold WhirRow.bad
    rw [hrcx, hrdx, hrsi]
    have hrf : (2 * mm m t + 2) * strd m ≤ coefN m := hpre.rowF t htN
    exact row_bad (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
      (word m.dmem (lnP m + BitVec.ofNat 64 16)).isLt
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hrf)
  have hP : WhirRow.Pre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept hk1
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.step hV1.it.bk.fx.cf hpc1 hrow hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  rw [hbad] at hax hdx2
  simp only [Bool.false_eq_true, ↓reduceIte] at hax hdx2
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, by rw [hdx2, hrdx], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    iv_eqd hpre hV1 hd2 (hcs2 .rbp rfl) hsv2.2.2⟩
  · rw [hax, hrdi, hrcx, hrdx, shl4]; rfl
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ h12, show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl,
      load_eq rfl hmG (by decide)]
    exact hT.w160
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13]; exact hrax
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ h14]; exact hD.rdx
  · rw [hcs2 .r15 rfl, hm1.regs .r15 _ h15]; exact hm2
  · rw [hd2, hw 152 (by decide), s152]; exact hlw 8 (by decide)
  · rw [hd2, hw 144 (by decide), s144, hlw 16 (by decide)]; exact toN _
  · rw [hd2, hw 288 (by decide), s288, hlw 32 (by decide)]; exact toN _

/-- **The second lane**: `f.lane(2 m + 1)`. -/
theorem rstep2 {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hR : R66 k m b t st) :
    Eventually (step1 Host.exe) (R74 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hR.iv
  have hT := hV.it
  have hB := hT.bk
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SR1 st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hR.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wR1_ok with hc hdi hsi hdx hcx h13 hbx hkp s272 hww hrg
  refine walk_then hp wR1 hwf (by walk_ret) hR.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hk1 := hm1.kept hwf
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df hk1 hV (by decide) (by decide)
  have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wR1.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hm21 : m21S.eval E = BitVec.ofNat 64 (2 * mm m t + 1) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .r13).eval E) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 1) = _
    rw [show (Sym.reg .r13).eval E = _ from hR.r13, m21N]
  have hrdi : st1.data.regs.get64 .rdi = coefP m := (hm1.regs .rdi _ hdi).trans ((hld 152 (by decide)).trans hR.w152)
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (coefN m) :=
    (hm1.regs .rsi _ hsi).trans ((hld 144 (by decide)).trans hR.w144)
  have hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (strd m) :=
    (hm1.regs .rdx _ hdx).trans ((hld 288 (by decide)).trans hR.w288)
  have hrcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mm m t + 1) := (hm1.regs .rcx _ hcx).trans hm21
  have hsl : strd m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
  have hcl : coefN m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 16)).isLt
  have hbad : WhirRow.bad st1.data = false := by
    unfold WhirRow.bad
    rw [hrcx, hrdx, hrsi]
    exact row_bad hsl hcl (hpre.rowF t htN)
  have hP : WhirRow.Pre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept hk1
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.step hV1.it.bk.fx.cf hpc1 hrow hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  rw [hbad] at hax hdx2
  simp only [Bool.false_eq_true, ↓reduceIte] at hax hdx2
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, by rw [hdx2, hrdx], ?_, ?_, ?_, ?_, ?_, ?_,
    iv_eqd hpre hV1 hd2 (hcs2 .rbp rfl) hsv2.2.2⟩
  · rw [hax, hrdi, hrcx, hrdx, shl4]; rfl
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]; exact hR.rdx
  · rw [hcs2 .r12 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r12
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13]; exact hm21
  · rw [hcs2 .r14 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r14
  · rw [hcs2 .r15 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r15
  · rw [hd2, hw 272 (by decide), s272]; exact hR.rax

end

end

end X86.Pilot.NC28Steps4
