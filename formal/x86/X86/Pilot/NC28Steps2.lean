module

public import X86.Pilot.NC28Kit
public import X86.Pilot.Block

/-!
# `Dense::table`'s pool task (`New_call_28`): a block's head

Shared helpers, then from a block's head through `block` (`hstep`) to its first item's head or its output
(`bstep`).
-/

namespace X86.Pilot.NC28Steps2

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

/-- An alias of a loaded pointer: the word at offset `o` of region `r0` is region `r`'s base. -/
theorem alias_ld [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r0 r : Nat} {B b : BitVec 64} {N n o : Nat} (h0 : R[r0]? = some (B, N)) (hmap : Mapped d.dmem B N)
    (ho : o + 8 ≤ N) (hr : R[r]? = some (b, n)) (hw : word d.dmem (B + BitVec.ofNat 64 o) = b) :
    (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) =
    (Env.ofMachine d R vars ret).load r0 o 8 from rfl, load_eq h0 hmap ho, hw]
  simp

/-- A walk's ranges, in the frame and apart from the constants `[168, 208)`. -/
theorem limX {m : MachineData} {lim : List (Nat × Nat × Nat)} (hin : limIn lim 0 3712 = true)
    (hav : limAv lim 168 208 = true) :
    ∀ p, limF m lim p → inF m 0 3712 p ∧ (p.toNat < (G m).toNat + 168 ∨ (G m).toNat + 208 ≤ p.toNat) := by
  rintro p ⟨q, hq, h1, h2⟩
  have a := List.all_eq_true.mp hin q hq
  have c := List.all_eq_true.mp hav q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at a c
  unfold inF
  omega

theorem limI {m : MachineData} {lim : List (Nat × Nat × Nat)} (hin : limIn lim 0 3712 = true) :
    ∀ p, limF m lim p → inF m 0 3712 p := by
  rintro p ⟨q, hq, h1, h2⟩
  have a := List.all_eq_true.mp hin q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at a
  unfold inF
  omega

/-- `Fx` through a callee that writes nothing. -/
theorem fx_eqd {m : MachineData} {st st' : MachineState} (hF : Fx m st) (hd : st'.data.dmem = st.data.dmem)
    (hb : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hcf : CallFrame m (SA m) (ws m) st'.data) :
    Fx m st' :=
  ⟨hb.trans hF.rbp, hcf, by rw [hd]; exact hF.c168, by rw [hd]; exact hF.c176, by rw [hd]; exact hF.c184,
    by rw [hd]; exact hF.c192, by rw [hd]; exact hF.c200⟩

theorem blk_lo (x z : BitVec 64) {b : Nat} (hb : b < 2 ^ 64) (h : b * x.toNat < 2 ^ 64) :
    x * BitVec.ofNat 64 b / z = BitVec.ofNat 64 (b * x.toNat / z.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mul_comm,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem ofNat_succ {b : Nat} (hb : b + 1 < 2 ^ 64) : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    show (1 : BitVec 64).toNat = 1 from rfl]

theorem blk_hi (x z : BitVec 64) {b : Nat} (hb : b + 1 < 2 ^ 64) (h : (b + 1) * x.toNat < 2 ^ 64) :
    x * (BitVec.ofNat 64 b + 1) / z = BitVec.ofNat 64 ((b + 1) * x.toNat / z.toNat) := by
  rw [ofNat_succ hb]
  exact blk_lo x z hb h

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

section
variable [Host]

theorem pw_keep {m : MachineData} (hpre : Pre m) {b j : Nat} {d d' : DataMem} (h : Pw m b j d)
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (limF m lim)) (hav : limAv lim 320 384 = true) :
    Pw m b j d' := fun i hi cc hc => by
  rw [fwL hpre hf hav (by omega) (by omega) (by omega)]
  exact h i hi cc hc

/-- The block's bounds as numbers. -/
theorem bnd {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b < eOf m) :
    loB m b ≤ b * nT m ∧ hiB m b ≤ (b + 1) * nT m ∧ b * nT m < 2 ^ 64 ∧ (b + 1) * nT m < 2 ^ 64 :=
  ⟨Nat.div_le_self _ _, Nat.div_le_self _ _,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hb)) hpre.eN,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) hpre.eN⟩

/-- **A block's head**: the partial zeroed, `block(b, n, blocks)`. -/
theorem hstep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) {m : MachineData}
    (hpre : Pre m) {b : Nat} (st : MachineState) (hH : H22 k m b st) : Eventually (step1 Host.exe) (A34 k m b) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hH.lt
  have hlt := hH.lt
  have hk := hH.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmN := hpre.nMap.of_kept hk
  have hmB := hpre.bMap.of_kept hk
  have nN := hpre.nNw
  have nB' := hpre.bNw
  have aN := hpre.nK
  have aB := hpre.bK
  have aNB := hpre.nb
  unfold NoWrap at hnG hnS nN nB'
  unfold Apart at aN aB aNB
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := by
    show (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
      (Host.addrOf (k + 34)).toBitVec).WF
    env_wf
  have hm : Match E SO st.data := by
    have h0 : Match E (init [3712, 56, 8, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hH.fx.c192
    · exact alias_ld (r0 := 0) (r := 3) rfl hmG (by decide) rfl hH.fx.c184
  ok_split wO_ok with hc hdi hsi hdx h208 hz hww hrg
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hH.fx.rbp.symm
  have hk1 := hm1.kept hwf
  have hF1 := fx_keep hpre hH.fx hf1 (limX (by decide) (by decide)) hrbp1 hm1.df hk1
  have hD1 := dn_keep hpre hb hH.dn hf1 (limI (by decide))
  have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wO.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hnw : word st.data.dmem (nP m) = word m.dmem (nP m) := by
    have h0 := rdW hpre hb hH.dn.frame hpre.nNw hpre.nK hpre.nO (o := 0) (by decide)
    rwa [add0] at h0
  have hbw : word st.data.dmem (bP m) = word m.dmem (bP m) := by
    have h0 := rdW hpre hb hH.dn.frame hpre.bNw hpre.bK hpre.bO (o := 0) (by decide)
    rwa [add0] at h0
  have hrsi : st1.data.regs.get64 .rsi = word m.dmem (nP m) := by
    rw [hm1.regs .rsi _ hsi, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, hnw]
  have hrdx : st1.data.regs.get64 .rdx = word m.dmem (bP m) := by
    rw [hm1.regs .rdx _ hdx, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmB (by decide),
      BitVec.add_zero, hbw]
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ hdi).trans hH.rcx
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; intro h; exact hpre.bPos (by unfold nB; rw [h]; rfl), ?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept hk1
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.step hF1.cf hpc1 hbl hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  obtain ⟨-, -, hlo, hhi⟩ := bnd hpre hH.lt
  have heb : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, ?_,
    ⟨hH.ge, hH.lt, fx_eqd hF1 hd2 (hcs2 .rbp rfl) hcf2, ?_, by rw [hd2]; exact hD1⟩, ?_⟩
  · rw [hax, hrsi, hrdi, hrdx]; exact blk_lo _ _ (by omega) hlo
  · rw [hdx2, hrsi, hrdi, hrdx]; exact blk_hi _ _ (by omega) hhi
  · rw [hd2, hw 208 (by decide), h208]; exact hH.rcx
  · intro i hi cc hcc
    rw [hd2, hw (320 + 16 * i + 8 * cc) (by omega)]
    have := List.all_eq_true.mp hz (2 * i + cc) (List.mem_range.mpr (by omega))
    rw [show 320 + 8 * (2 * i + cc) = 320 + 16 * i + 8 * cc by omega] at this
    rw [beq_iff_eq.mp this]
    rfl

/-- **Back from `block`**: the first item's head, or the output of an empty block. -/
theorem bstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hA : A34 k m b st) : Eventually (step1 Host.exe) (fun st' => I43 k m b (loB m b) st' ∨ S370 k m b st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmF := hpre.fMap.of_kept hk
  have hmM : Mapped st.data.dmem (mP m) 8 := (mapped_sub hpre.mMap hpre.mNw (Nat.le_refl _) (by omega)).of_kept hk
  have nF := hpre.fNw
  have nM := hpre.mNw
  have aF := hpre.fK
  have aM := hpre.mK
  have aFM := hpre.fm
  unfold NoWrap at hnG hnS nF nM
  unfold Apart at aF aM aFM
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (fcP m, 16), (mP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    show (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (fcP m, 16), (mP m, 8)] (fun _ => 0) 0).WF
    env_wf
  have hfw : ∀ o, o + 8 ≤ 16 →
      word st.data.dmem (fcP m + BitVec.ofNat 64 o) = word m.dmem (fcP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.fNw hpre.fK hpre.fO ho
  have hm : Match E SB st.data := by
    have h0 : Match E (init [3712, 56, 16, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hB.fx.c168
    · exact alias_ld (r0 := 2) (r := 3) rfl hmF (by decide) rfl (hfw 8 (by decide))
  obtain ⟨hl1, hh1, hlo, hhi⟩ := bnd hpre hB.lt
  have hcB : ∀ v : Bool, cB.eval E = v → (v = true ↔ hiB m b ≤ loB m b) := by
    intro v hv
    simp only [cB, SBool.eval, CmpOp.apply, low_W64] at hv
    rw [← hv, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx,
      ult_ofNat (by omega) (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  ok_split wB_ok with r0 r1 f0 s224 ww0 f1 h14 s216 s160 s224' ww1
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have hle := (hcB _ hc1.1).mp rfl
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hf1 := frW hm1 hwf ww0 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      ⟨hB.ge, hB.lt, fx_keep hpre hB.fx hf1 (limX (by decide) (by decide)) hrbp1 hm1.df (hm1.kept hwf),
        (fwL hpre hf1 (lo := 208) (hi := 216) (by decide) (by omega) (by omega) (by omega)).trans hB.w208,
        dn_keep hpre hb hB.dn hf1 (limI (by decide))⟩, ?_⟩
    rw [show hiB m b - loB m b = 0 by omega]
    exact pw_keep hpre hA.pw hf1 (by decide)
  · have hlt : loB m b < hiB m b := by
      have := hcB _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    unfold frOk at f1
    ok_split f1 with hsp hbp
    have hf1 := frW hm1 hwf ww1 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r1]; rfl) rfl ho
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), (hm1.regs .r14 _ h14).trans hA.rax,
      ⟨⟨hB.ge, hB.lt, fx_keep hpre hB.fx hf1 (limX (by decide) (by decide)) hrbp1 hm1.df (hm1.kept hwf),
        (fwL hpre hf1 (lo := 208) (hi := 216) (by decide) (by omega) (by omega) (by omega)).trans hB.w208,
        dn_keep hpre hb hB.dn hf1 (limI (by decide))⟩, Nat.le_refl _, hlt, ?_, ?_, ?_, ?_⟩⟩
    · rw [hw 224 (by decide), s224']; exact hA.rdx
    · rw [hw 216 (by decide), s216, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl,
        load_eq rfl hmM (by decide)]
      exact rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO (by decide)
    · rw [hw 160 (by decide), s160, show (Sym.load 2 8 8).eval E = E.load 2 8 8 from rfl,
        load_eq rfl hmF (by decide)]
      exact hfw 8 (by decide)
    · rw [Nat.sub_self]
      exact pw_keep hpre hA.pw hf1 (by decide)

end

end

end X86.Pilot.NC28Steps2
