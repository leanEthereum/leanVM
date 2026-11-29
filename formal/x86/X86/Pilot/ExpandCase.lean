module

public import X86.Pilot.ExpandHead
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): the column's case and the `Lin`

Past the division, the column's parity: odd to the odd path's head (`AtOdd`, 138), even to its `Lin`'s header
(`AtJ2`, 49) (`dStep`); from the header, an empty `Lin` to `reduce` of zeros, else the term loop's head with zero
accumulators (`jStep`).
-/

namespace X86.Pilot.ExpandCase

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead
open X86.Pilot.ReduceMap (red64)

@[expose] public section

theorem jz : ((List.range 8).all fun r => wJ.S1.vreg (ymms.getD r .mm1) ==
    some (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0))) = true := by decide +kernel
theorem jz0 : ((List.range 32).all fun w => loadSym wJ.S0.mem 0 (160 + 8 * w) 8 == .lit 0) = true := by decide +kernel

/-- The parity test on RDX. -/
theorem oddCond [Labels] {E : Env} {c : Nat} (hc : c < 2 ^ 64) (hr : (Sym.reg .rdx).eval E = BitVec.ofNat 64 c)
    {b : Bool} (h : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rdx) (.lit 1)) (.lit 0))).eval E = b) :
    b = !decide (c % 2 = 0) := by
  rw [← h]
  show (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((Sym.reg .rdx).eval E) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)))
    = _
  rw [hr, par8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The zero test of a register. -/
theorem zCond [Labels] {E : Env} {x : Sym} {c : Nat} (hc : c < 2 ^ 64) (hr : x.eval E = BitVec.ofNat 64 c) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = b) : b = decide (c = 0) := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval E) (x.eval E)) (BitVec.ofNat 64 0) = _
  rw [hr, eqz hc]

section
variable [Host]

/-- An even column's `Lin` header chosen (`AtJ` with R12, which the empty `Lin`'s `reduce` path keeps). -/
structure AtJ2 (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 49)
  ge : sOf m ≤ v
  lt : v < eOf m
  even : cOf m v % 2 = 0
  rax : st.data.regs.get64 .rax = linHdr m (cOf m v)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (bOf m v)
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  base : Base m v st

/-- At the odd path's head: block and column. -/
structure AtOdd (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 138)
  ge : sOf m ≤ v
  lt : v < eOf m
  odd : cOf m v % 2 = 1
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (cOf m v)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (bOf m v)
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = outP m
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  base : Base m v st

theorem cb_lt {m : MachineData} (hpre : Pre m) {v : Nat} (hlt : v < eOf m) :
    cOf m v < 2 ^ 64 ∧ bOf m v ≤ v ∧ v < 2 ^ 64 := by
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hw : 0 < widthOf m := Nat.pos_of_ne_zero hpre.wNZ
  have := Nat.mod_lt v hw
  have : widthOf m < 2 ^ 64 := (word m.dmem (widthP m)).isLt
  unfold cOf bOf
  exact ⟨by omega, Nat.div_le_self _ _, by omega⟩

/-- **The column's case**: odd to the odd path; even to its `Lin`'s header (`lin` at 0, else the group's). -/
theorem dStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hA : AtD k m v st) : Eventually (step1 Host.exe) (fun st' => AtJ2 k m v st' ∨ AtOdd k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hI := hpre.items v hge hlt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hS := sep hpre
  have tF := hS.tF
  unfold Apart at tF
  have f0 := hpre.fNw
  unfold NoWrap at f0
  let E := Env.ofMachine st.data [(FB m, 896), (formP m, 48)] (fun _ => 0) 0
  have a1 : Apart (FB m) 896 (formP m) 48 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.fMap.of_kept hk, hpre.fNw⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SD st.data := by
    have h0 : Match E (init [896, 48] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · rw [show (Sym.load 0 104 8).eval E = fwd m st.data.dmem 104 from load_eq (r := 0) rfl hmF (by decide),
        hB.cst.c104, Env.base_eq (b := formP m) (n := 48) rfl]
      exact (BitVec.add_zero _).symm
  have hfw : ∀ o, o + 8 ≤ 48 → (Sym.load 1 o 8).eval E = word m.dmem (formP m + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hpre.fMap hpre.fNw (Apart.symm hS.tF)
      (Apart.symm hS.oF) ho
  have hrdx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (cOf m v) := hA.rdx
  ok_split andL (andL wD_ok) with a13 asp akp amem
  ok_split andR (andL wD_ok) with b_ax b13 bsp bkp bmem
  ok_split andR wD_ok with c_ax c13 csp ckp cmem
  have hgn : grN m < 2 ^ 64 := (fw m 40).isLt
  refine walk_then hp wD hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨_, hc, _⟩ => absurd hc.1 ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Odd.
    have ho := oddCond hcl hrdx hc.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf amem
    refine ⟨hpc', hge, hlt, by
        rcases Nat.mod_two_eq_zero_or_one (cOf m v) with h | h
        · simp [h] at ho
        · exact h, (keeps_reg hm' akp (by simp)).trans hA.rdx, (hm'.regs .r13 _ a13).trans hA.rax,
      (keeps_reg hm' akp (by simp)).trans hA.r12, (keeps_reg hm' akp (by simp)).trans hA.r15,
      by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ asp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' akp (by simp)) (keeps_reg hm' akp (by simp)) hm'.df⟩
  · -- `lin`.
    have hev := oddCond hcl hrdx hc.2.1
    have h0 := zCond hcl hrdx hc.1
    have hc0 : cOf m v = 0 := of_decide_eq_true h0.symm
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf bmem
    refine ⟨hpc', hge, hlt, by rw [hc0], ?_, (hm'.regs .r13 _ b13).trans hA.rax,
      (keeps_reg hm' bkp (by simp)).trans hA.r12, by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ bsp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' bkp (by simp)) (keeps_reg hm' bkp (by simp)) hm'.df⟩
    rw [hm'.regs .rax _ b_ax, show (Sym.load 0 104 8).eval E = fwd m st.data.dmem 104 from
      load_eq (r := 0) rfl hmF (by decide), hB.cst.c104, hc0]
    rfl
  · -- The group's index past the groups: refuted.
    intro h
    have hev := oddCond hcl hrdx hc.2.2.1
    have h0 := zCond hcl hrdx hc.2.1
    have hne : cOf m v ≠ 0 := fun h' => by simp [h'] at h0
    have heven : cOf m v % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (cOf m v) with h' | h'
      · exact h'
      · simp [h'] at hev
    have hg := (hI.even heven).1 hne
    have h' : (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 ((Sym.reg .rdx).eval E)
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1)) ((Sym.load 1 40 8).eval E)) = true := h
    have hc2 : 1 ≤ cOf m v / 2 := by omega
    rw [hrdx, hfw 40 (by decide), shr1 hcl, subW _ (by rw [lt64 (n := cOf m v / 2) (by omega)]; omega),
      lt64 (n := cOf m v / 2) (by omega), toN (word m.dmem (formP m + BitVec.ofNat 64 40)),
      ultN (a := cOf m v / 2 - 1) (by omega) (by exact (fw m 40).isLt)] at h'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
    exact h' hg
  · -- A group's `Lin`.
    have hev := oddCond hcl hrdx hc.2.2.1
    have h0 := zCond hcl hrdx hc.2.1
    have hne : cOf m v ≠ 0 := fun h' => by simp [h'] at h0
    have heven : cOf m v % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (cOf m v) with h' | h'
      · exact h'
      · simp [h'] at hev
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf cmem
    refine ⟨hpc', hge, hlt, heven, ?_, (hm'.regs .r13 _ c13).trans hA.rax,
      (keeps_reg hm' ckp (by simp)).trans hA.r12, by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ csp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' ckp (by simp)) (keeps_reg hm' ckp (by simp)) hm'.df⟩
    rw [hm'.regs .rax _ c_ax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
      (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 ((Sym.reg .rdx).eval E) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 5)) ((Sym.load 1 32 8).eval E)) = _
    have hc2 : 1 ≤ cOf m v / 2 := by omega
    rw [hrdx, hfw 32 (by decide), shr1 hcl, subW _ (by rw [lt64 (n := cOf m v / 2) (by omega)]; omega),
      lt64 (n := cOf m v / 2) (by omega), shl5, lt64 (n := cOf m v / 2 - 1) (by omega)]
    unfold linHdr
    simp only [hne, ↓reduceIte]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
    unfold grP fw
    ac_rfl

end

end

end X86.Pilot.ExpandCase
