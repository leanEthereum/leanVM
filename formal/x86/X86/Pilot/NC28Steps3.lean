module

public import X86.Pilot.NC28Steps2

/-!
# `Dense::table`'s pool task (`New_call_28`): the invariants kept, an item's division

What a walk or a callee writing inside the frame keeps of `Bk`, `It`, `Iv`, `Rw`, `Ww` (`*_keep`), then an item's
head through `t / n_chunks` (`istep`).
-/

namespace X86.Pilot.NC28Steps3

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

theorem limAv_mono {lim : List (Nat × Nat × Nat)} {lo hi lo' hi' : Nat} (h : limAv lim lo hi = true) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : limAv lim lo' hi' = true := by
  unfold limAv at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have := h p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this ⊢
  omega

theorem kp_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : kp S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem udivN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a / x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem umodN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .umod .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a % x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem eqz {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 0) =
      decide (c = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc]

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host]

/-- A callee's frame window, as a walk's range. -/
theorem inR_limF {m : MachineData} (hpre : Pre m) {a n : Nat} (h : a + n ≤ 3712) {p : BitVec 64}
    (hp : InRange (G m + BitVec.ofNat 64 a) n p) : limF m [(0, a, a + n)] p := by
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  have hg := g_add hpre (o := a) (by omega)
  rw [inRange_iff (by rw [hg]; omega), hg] at hp
  exact ⟨_, List.mem_singleton_self _,
    show (G m).toNat + a ≤ p.toNat ∧ p.toNat < (G m).toNat + (a + n) by omega⟩

section
variable {m : MachineData} (hpre : Pre m) {b t : Nat} {st st' : MachineState} {lim : List (Nat × Nat × Nat)}
  (hf : SameOutside st.data.dmem st'.data.dmem (limF m lim)) (hin : limIn lim 0 3712 = true)
  (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
  (hk : Kept st.data.dmem st'.data.dmem)
include hpre hf hin hrbp hdf hk

theorem bk_keep (hB : Bk m b st) (hav : limAv lim 168 216 = true) : Bk m b st' :=
  ⟨hB.ge, hB.lt, fx_keep hpre hB.fx hf (limX hin (limAv_mono hav (Nat.le_refl _) (by decide))) hrbp hdf hk,
    (fwL hpre hf hav (o := 208) (by decide) (by decide) (by decide)).trans hB.w208,
    dn_keep hpre (Nat.le_of_lt hB.lt) hB.dn hf (limI hin)⟩

theorem it_keep (hI : It m b t st) (hav : limAv lim 160 232 = true) (hpw : limAv lim 320 384 = true) : It m b t st' :=
  ⟨bk_keep hpre hf hin hrbp hdf hk hI.bk (limAv_mono hav (by decide) (by decide)), hI.ge, hI.lt,
    (fwL hpre hf hav (o := 224) (by decide) (by decide) (by decide)).trans hI.w224,
    (fwL hpre hf hav (o := 216) (by decide) (by decide) (by decide)).trans hI.w216,
    (fwL hpre hf hav (o := 160) (by decide) (by decide) (by decide)).trans hI.w160, pw_keep hpre hI.pw hf hpw⟩

theorem iv_keep (hV : Iv m b t st) (hav : limAv lim 160 240 = true) (hpw : limAv lim 320 384 = true) : Iv m b t st' :=
  ⟨it_keep hpre hf hin hrbp hdf hk hV.it (limAv_mono hav (by decide) (by decide)) hpw,
    (fwL hpre hf hav (o := 232) (by decide) (by decide) (by decide)).trans hV.w232⟩

theorem rw_keep (hR : Rw m b t st) (hav : limAv lim 160 240 = true) (hav2 : limAv lim 256 288 = true)
    (hpw : limAv lim 320 384 = true) : Rw m b t st' :=
  ⟨iv_keep hpre hf hin hrbp hdf hk hR.iv hav hpw,
    (fwL hpre hf hav2 (o := 272) (by decide) (by decide) (by decide)).trans hR.w272,
    (fwL hpre hf hav2 (o := 264) (by decide) (by decide) (by decide)).trans hR.w264,
    (fwL hpre hf hav2 (o := 280) (by decide) (by decide) (by decide)).trans hR.w280,
    (fwL hpre hf hav2 (o := 256) (by decide) (by decide) (by decide)).trans hR.w256⟩

theorem ww_keep (hW : Ww m b t st) (hav : limAv lim 160 288 = true) (hpw : limAv lim 320 384 = true) : Ww m b t st' :=
  ⟨rw_keep hpre hf hin hrbp hdf hk hW.rw (limAv_mono hav (by decide) (by decide))
    (limAv_mono hav (by decide) (by decide)) hpw,
    (fwL hpre hf hav (o := 248) (by decide) (by decide) (by decide)).trans hW.w248,
    (fwL hpre hf hav (o := 240) (by decide) (by decide) (by decide)).trans hW.w240⟩

end

/-- An item's index and the frame's words as numbers. -/
theorem tLt {m : MachineData} (hpre : Pre m) {b t : Nat} (hb : b < eOf m) (ht : t < hiB m b) :
    t < 2 ^ 64 ∧ nT m ≠ 0 := by
  obtain ⟨-, hh, -, hhi⟩ := bnd hpre hb
  refine ⟨by omega, fun h => ?_⟩
  unfold hiB at ht
  rw [h, Nat.mul_zero, Nat.zero_div] at ht
  omega

/-- **An item's head**: `m = t / n_chunks`, `k = t % n_chunks`. -/
theorem istep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState)
    (hI : I43 k m b t st) : Eventually (step1 Host.exe) (D52 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hT := hI.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨htl, hnT⟩ := tLt hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC := hpre.ncMap.of_kept hk
  have nC := hpre.ncNw
  have aC := hpre.ncK
  unfold NoWrap at hnG hnS nC
  unfold Apart at aC
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (ncP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    show (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (ncP m, 8)] (fun _ => 0) 0).WF
    env_wf
  have hm : Match E SI st.data := by
    have h0 : Match E (init [3712, 56, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias ?_
    exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hT.w216
  have hnc : (Sym.load 2 0 8).eval E = word m.dmem (ncP m) := by
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmC (by decide)]
    have h0 := rdW hpre hb hB.dn.frame hpre.ncNw hpre.ncK hpre.ncO (o := 0) (by decide)
    rw [add0] at h0 ⊢
    exact h0
  have hcn : (word m.dmem (ncP m)).toNat = nc m := rfl
  have hc0 : nc m ≠ 0 := hpre.ncPos hnT
  ok_split wI_ok with h_cx h_dx
  refine walk_then hp wI hwf (by walk_ret) hI.pc hm ⟨fun st' ⟨_, hc, _⟩ => absurd hc.1 ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · intro h
    have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 2 0 8).eval E) ((Sym.load 2 0 8).eval E))
        (BitVec.ofNat 64 0) = true := h
    rw [hnc, toN (word m.dmem (ncP m)), hcn, eqz (by have := (word m.dmem (ncP m)).isLt; omega)] at h'
    exact hc0 (of_decide_eq_true h')
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hcx1 : d1.regs.get64 .rcx = word m.dmem (ncP m) := (hm1.regs .rcx _ h_cx).trans hnc
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wI_ds
  have hdp : (divD .W64 .rcx :: b6.drop 4).IsInfixAt Host.prog (k + 51) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b6.drop 4).IsInfixAt b6 3 from ⟨[], rfl⟩)
      b6_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => .done _ ?_
  · rw [hm1.getR (r := Reg.low .rdx .W64) h_dx]; rfl
  · rw [get_low, hcx1, low_W64, hcn]; exact hc0
  have hd := wI_d
  rw [hS'] at hd
  simp only [Option.map_some, Option.some.injEq] at hd
  ok_split hd with d_ax d_dx d_fr d_232 d_ww d_rg
  unfold frOk at d_fr
  ok_split d_fr with d_sp d_bp
  have hr14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 t := hI.r14
  have hf := frW (st' := ⟨d2, pc2⟩) hm2 hwf d_ww (m := m) (sz := 3712) rfl (by decide)
  have hrbp : d2.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm2.regs .rbp _ d_bp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  refine ⟨hpc2, (hm2.regs .rsp _ d_sp).trans (eval_ptr rfl 128), ?_, ?_,
    ⟨it_keep hpre hf (by decide) hrbp hm2.df (hm2.kept hwf) hT (by decide) (by decide), ?_⟩⟩
  · rw [hm2.regs .rax _ d_ax]
    show BinOp.apply .udiv .W64 ((Sym.reg .r14).eval E) ((Sym.load 2 0 8).eval E) = _
    rw [hr14, hnc, udivN htl, hcn]
    rfl
  · rw [hm2.regs .rdx _ d_dx]
    show BinOp.apply .umod .W64 ((Sym.reg .r14).eval E) ((Sym.load 2 0 8).eval E) = _
    rw [hr14, hnc, umodN htl, hcn]
    rfl
  · exact (hm2.word hwf (r := 0) (sz := 3712) (by rw [d_rg]; rfl) rfl (o := 232) (by decide)).trans
      (by rw [d_232]; exact hr14)

end

end

end X86.Pilot.NC28Steps3
