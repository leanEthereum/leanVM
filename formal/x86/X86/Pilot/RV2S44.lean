module

public import X86.Pilot.RV2S65
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the levels' head

`Hd`: at directive 44, level `l`, RCX and RBP the configuration's `folds` and `log_inv_rates`. `s44` reads the level's
fold count and rate through them (regions 1 and 2 of `E3`) and enters the rounds (`In`); a zero fold count is refuted
by the configuration's values.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

/-- The levels' head registers: the configuration's pointers, the level. -/
def RH (m : MachineData) (c : Cfg) (l : Nat) (d : MachineData) : Prop :=
  reg d .rcx = c.pF ∧ reg d .rbp = c.pL ∧ reg d .r13 = BitVec.ofNat 64 l ∧ WordsAt d.dmem (B m) (lvW m l)

/-- **The levels' head**, level `l`. -/
def Hd (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < LOf m ∧ ∃ x, At k m c 44 x (levels (wpOf m) (LOf m - l) l) (RH m c l) st

omit [XHostV] in
/-- A block's word `i`: data memory, not wrapping, fresh since the entry. -/
theorem blk_slice {m : MachineData} {d : DataMem} {p : BitVec 64} {cp : Nat} (hb : WdcModel.Blk m d p cp) {i : Nat}
    (hi : i < cp) : Mapped d (p + BitVec.ofNat 64 (8 * i)) 8 ∧ NoWrap (p + BitVec.ofNat 64 (8 * i)) 8 ∧
      (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i ∧
      ∀ j < 8, m.dmem.get? (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = none := by
  have w := hb.nw
  unfold NoWrap at w
  refine ⟨hb.map.shift (by omega), hb.nw.shift (by omega) (by omega), toNat_add_ofNat _ _ (by omega),
    fun j hj => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hb.fr _ (by omega)

/-- The head's environment: the frame, the level's fold count and rate. -/
abbrev E3 (m d : MachineData) (c : Cfg) (l : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 280), (c.pF + BitVec.ofNat 64 (8 * l), 8), (c.pL + BitVec.ofNat 64 (8 * l), 8)]
    (fun _ => 0) ret

theorem E3_wf {m : MachineData} (hpre : Pre m) {c : Cfg} {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hc : CfgB m c d.dmem) {l : Nat} (hl : l < LOf m) (ret : BitVec 64) : (E3 m d c l ret).WF := by
  obtain ⟨fM, fN, fT, fF⟩ := blk_slice hc.bF (i := l) (by have := hc.hF; omega)
  obtain ⟨lM, lN, lT, lF⟩ := blk_slice hc.bL (i := l) (by have := hc.hL; omega)
  obtain ⟨bM, bN⟩ := B_ok hpre hk
  have bM0 := (B_ok hpre (Kept.refl m.dmem)).1
  have a1 := (apart_fresh (by decide) (by decide) fN fF bM0).symm
  have a2 := (apart_fresh (by decide) (by decide) lN lF bM0).symm
  have a3 : Apart (c.pF + BitVec.ofNat 64 (8 * l)) 8 (c.pL + BitVec.ofNat 64 (8 * l)) 8 := by
    have ap := hc.ap
    have h1 := hc.hL
    have h2 := hc.hF
    unfold Apart at ap ⊢
    rw [fT, lT]
    omega
  refine Env.wf_of ⟨⟨bM, bN⟩, ⟨fM, fN⟩, ⟨lM, lN⟩, trivial⟩
    (.cons (fun e he => ?_) (.cons (fun e he => ?_)
    (List.pairwise_singleton _ _)))
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact a1
    · exact a2
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    subst he
    exact a3

theorem s44 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {c : Cfg} {l : Nat}
    {st : MachineState} (hH : Hd k m c l st) : Eventually stepX (In k m c l (WdcModel.foldAt l)) st := by
  obtain ⟨hl, x, hA⟩ := hH
  obtain ⟨rcx, rbp, r13, hw⟩ := hA.regs
  have hwf := E3_wf hpre hA.b.ko hA.b.cfg hl (Host.addrOf (k + 88)).toBitVec
  obtain ⟨fM, -, -, -⟩ := blk_slice hA.b.cfg.bF (i := l) (by have := hA.b.cfg.hF; omega)
  obtain ⟨lM, -, -, -⟩ := blk_slice hA.b.cfg.bL (i := l) (by have := hA.b.cfg.hL; omega)
  have hm : Match (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec) S44 st.data := by
    have h0 : Match (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec) (init [280, 8, 8] [(.rsp, .ptr 0 8)])
        st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.b.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    refine Match.withAlias (Match.withAlias h0 ?_) ?_
    · show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 8)) =
        (c.pF + BitVec.ofNat 64 (8 * l)) + BitVec.ofInt 64 0
      rw [rcx, r13, mulN, Nat.mul_comm]
      simp [BinOp.apply]
    · show BinOp.apply .add .W64 (reg st.data .rbp) (BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 8)) =
        (c.pL + BitVec.ofNat 64 (8 * l)) + BitVec.ofInt 64 0
      rw [rbp, r13, mulN, Nat.mul_comm]
      simp [BinOp.apply]
  have ef : (Sym.load 1 0 8).eval (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec) =
      BitVec.ofNat 64 (WdcModel.foldAt l) := by
    rw [show (Sym.load 1 0 8).eval (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec) = _ from
      load_eq (r := 1) rfl fM (by decide), add_ofNat_zero]
    exact hA.b.cfg.vF l hl
  have er : (Sym.load 2 0 8).eval (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec) =
      BitVec.ofNat 64 (WdcModel.rateAt (rOf m) l) := by
    rw [show (Sym.load 2 0 8).eval (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec) = _ from
      load_eq (r := 2) rfl lM (by decide), add_ofNat_zero]
    exact hA.b.cfg.vL l hl
  have hf64 : WdcModel.foldAt l < 2 ^ 64 := by unfold WdcModel.foldAt; split <;> omega
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval
      (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec)) ((Sym.load 1 0 8).eval
      (E3 m st.data c l (Host.addrOf (k + 88)).toBitVec))) (BitVec.ofNat 64 0) = false := by
    rw [andZ, eqN, ef, lt64 hf64, lt64 (n := 0) (by decide)]
    unfold WdcModel.foldAt
    split <;> rfl
  ok_split w44_ok with k0 ax0 bx0 cx0 bp0 sp0 r0 m0 ww0 rg0 k1 ax1 bx1 cx1 si1 di1 bp1 sp1 r1 n0 n56 n32 ww1 rg1 k2 bx2
    bp2 sp2 r2 mem2 rg2
  refine walk_then hp w44 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc := hc1.2.1
    exact absurd (hz.symm.trans hc) (by decide)
  · have hc := hc1.2.1
    exact absurd (hz.symm.trans hc) (by decide)
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem2
    have hcs : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k2 hq
    have hfp : 1 ≤ WdcModel.foldAt l := by unfold WdcModel.foldAt; split <;> omega
    refine .done _ ⟨hl, hfp, Nat.le_refl _, x, hpc1,
      hA.b.same hd (hcs .r14 (by simp)) ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) hm1.df, ?_,
      ⟨(reg_of hm1 r2).trans ef, (reg_of hm1 bx2).trans ef, (reg_of hm1 bp2).trans er,
        (hcs .r13 (by simp)).trans r13, by rw [hd]; exact hw⟩, by rw [hd]; exact hA.mem, by rw [hd]; exact hA.gnd⟩
    rw [hA.run, show LOf m - l = ((wpOf m).R - l) + 1 by
      unfold LOf at hl; show WdcModel.rounds (nOf m) + 1 - l = WdcModel.rounds (nOf m) - l + 1; omega]
    rfl

end

end X86.Pilot.RV2
