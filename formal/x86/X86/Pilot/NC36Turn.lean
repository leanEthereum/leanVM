module

public import X86.Pilot.NC36Scan

/-!
# The claim blocks task: a turn of the forward scan

`w37` reads `gamma`'s entry `t` (a region of its own at `p + 16 t`): nonzero, the backward scan starts with
`first = t` (`firstNZ_hit`); zero and `t + 1 < len`, the next turn; zero and `t + 1 = len`, the backward scan starts
with `first = 0` (`firstNZ_none`).
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)

@[expose] public section

/-- The binary's zero test of an entry: the OR of its words. -/
theorem orZ (g : El) : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 g.2 g.1) (BitVec.ofNat 64 0) =
    decide (g = (0, 0)) := by
  obtain ⟨a, b⟩ := g
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.or_eq_zero_iff, Prod.mk.injEq]
  exact And.comm

section
variable [XHostV] [AllocModel]

/-- **A turn of the forward scan.** -/
theorem turn37 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64}
    {c t : Nat} (st : MachineState) (hF : F37 k m i p c t st) :
    Eventually (stepX) (fun st' => F37 k m i p c (t + 1) st' ∨ Bk k m i p c (G m) 50 st') st := by
  have hk := hF.cur.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hB := hF.cur.blk
  have hpn := hB.nw
  unfold NoWrap at hpn
  have hcl := hF.cur.cl
  have htG := hF.tG
  have hGl := G_le hpre
  have hc0 : 0 < c * 16 := by have := G_pos m; omega
  have eM : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * t)) 16 := hB.map.shift (by omega)
  have eN : NoWrap (p + BitVec.ofNat 64 (16 * t)) 16 := NoWrap.shift hB.nw (by omega) (by decide)
  have aRE : Apart (R 80 m) 88 (p + BitVec.ofNat 64 (16 * t)) 16 := by
    have a := AllocZeroed.fresh_apart hB.fr hc0 (frame_ok hpre (d := m.dmem) fun _ h => h).1 (by decide) hFn
    unfold Apart at a ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  let E := Env.ofMachine st.data [(R 80 m, 88), (p + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0)
    (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨eM, eN⟩, trivial⟩ (List.pairwise_pair.mpr aRE)
  have h0 : Match E (init [88, 16] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hF.cur.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S37 st.data := h0.withAlias (by
    show st.data.regs.get64 .rdi = _
    rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * t)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hF.rdi)
  obtain ⟨t0, t1⟩ := hF.cur.tbl t htG
  have hl0 : E.load 1 0 8 = (gam m i t).1 := (load_eq (r := 1) rfl eM (by decide)).trans (by
    rw [BitVec.add_zero]
    exact t0)
  have hl8 : E.load 1 8 8 = (gam m i t).2 := (load_eq (r := 1) rfl eM (by decide)).trans t1
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
      decide (gam m i t = (0, 0)) := by rw [hl0, hl8]; exact orZ _
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi) = p + BitVec.ofNat 64 (16 * (t + 1)) := by
    rw [show E.regs .rdi = _ from hF.rdi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * t + 16 = 16 * (t + 1) by omega]
  have hend : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi)) (E.regs .rdx) =
      decide (t + 1 = G m) := by
    rw [e1, show E.regs .rdx = _ from hF.rdx]
    simp only [CmpOp.apply, low_W64]
    by_cases h : t + 1 = G m
    · rw [h]
      simp
    · have hne : p + BitVec.ofNat 64 (16 * (t + 1)) ≠ p + BitVec.ofNat 64 (16 * G m) := fun he => h (by
        have e := congrArg BitVec.toNat he
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
        omega_only [e, hpn, hcl, htG, h])
      simp [h, hne]
  have hcs := hF.cur
  have hdi1 : BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    rw [show E.regs .r14 = _ from hcs.rg.r14, addN]
  have hneg : UnOp.apply .neg .W64 (E.regs .rax) = -BitVec.ofNat 64 (16 * G m) := by
    rw [show E.regs .rax = _ from hF.rax]
    simp only [UnOp.apply, low_W64, ext_W64]
  refine walk_then hp w37 hwf ?_ hF.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w37_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
  refine ⟨fun st1 hl => .done _ (.inr ?_), fun st1 hl => .done _ (.inl ?_), fun st1 hl => .done _ (.inr ?_)⟩
  · have hm1 : Match E w37.S0 st1.data := hl.1
    have hnz : gam m i t ≠ (0, 0) := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8))
        (BitVec.ofNat 64 0)) = true := hl.2.1.1
      rw [hz] at h
      simpa using h
    refine ⟨hl.2.2, hcs.same (hm1.dmem_eq hwf o7) hm1.df (hm1.calleeSaved o1) ((hm1.regs .rsp _ o5).trans
      ((eval_ptr rfl 8).trans hcs.rg.rsp.symm)), Nat.le_refl _, ?_, (hm1.regs .rdi _ o4).trans hdi1,
      (hm1.regs .rax _ o3).trans hneg, (reg_all hm1 o2 (q := .rdx) (by simp)).trans hF.rdx,
      (reg_all hm1 o2 (q := .rsi) (by simp)).trans hF.rsi, fun j h1 h2 => absurd h2 (by omega)⟩
    rw [firstNZ_hit hF.z hnz htG]
    exact (reg_all hm1 o2 (q := .rcx) (by simp)).trans hF.rcx
  · have hm1 : Match E w37.S1 st1.data := hl.1
    have hne : t + 1 ≠ G m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi))
        (E.regs .rdx)) = true := hl.2.1.1
      rw [hend] at h
      simpa using h
    have hzt : gam m i t = (0, 0) := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8))
        (BitVec.ofNat 64 0)) = false := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    refine ⟨hl.2.2, hcs.same (hm1.dmem_eq hwf o15) hm1.df (hm1.calleeSaved o9) ((hm1.regs .rsp _ o13).trans
      ((eval_ptr rfl 8).trans hcs.rg.rsp.symm)), by omega, (hm1.regs .rdi _ o12).trans e1, ?_,
      (reg_all hm1 o10 (q := .rdx) (by simp)).trans hF.rdx, (reg_all hm1 o10 (q := .rax) (by simp)).trans hF.rax,
      (reg_all hm1 o10 (q := .rsi) (by simp)).trans hF.rsi, fun j hj => ?_⟩
    · refine (hm1.regs .rcx _ o11).trans ?_
      show BinOp.apply .add .W64 (E.regs .rcx) (BitVec.ofNat 64 1) = _
      rw [show E.regs .rcx = _ from hF.rcx, addN]
    · rcases Nat.lt_or_ge j t with h | h
      · exact hF.z j h
      · rw [show j = t by omega]
        exact hzt
  · have hm1 : Match E w37.S2 st1.data := hl.1
    have heq : t + 1 = G m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi))
        (E.regs .rdx)) = false := hl.2.1.1
      rw [hend] at h
      simpa using h
    have hzt : gam m i t = (0, 0) := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8))
        (BitVec.ofNat 64 0)) = false := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    have hall : ∀ j < G m, gam m i j = (0, 0) := fun j hj => by
      rcases Nat.lt_or_ge j t with h | h
      · exact hF.z j h
      · rw [show j = t by omega]
        exact hzt
    refine ⟨hl.2.2, hcs.same (hm1.dmem_eq hwf o24) hm1.df (hm1.calleeSaved o17) ((hm1.regs .rsp _ o22).trans
      ((eval_ptr rfl 8).trans hcs.rg.rsp.symm)), Nat.le_refl _, ?_, (hm1.regs .rdi _ o21).trans hdi1,
      (hm1.regs .rax _ o19).trans hneg, (reg_all hm1 o18 (q := .rdx) (by simp)).trans hF.rdx,
      (reg_all hm1 o18 (q := .rsi) (by simp)).trans hF.rsi, fun j h1 h2 => absurd h2 (by omega)⟩
    rw [firstNZ_none hall]
    exact hm1.regs .rcx _ o20

end

end

end X86.Pilot.NC36Model
