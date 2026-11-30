module

public import X86.Pilot.LayoutBuildMallocStep

/-!
# `cpu::layout::build`: `MallocOk` from the entry

The entry walk `wE` in `E0`: the count's trap refuted (`Checks.gp`), a zero count to block 6 with the dangling 8, else
`malloc(8 count)` and `afterM`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildWalks
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The walk's frame: its writes within the first 752 bytes of region 0. -/
theorem frOf {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {ret : BitVec 64} {S : SState}
    {d : MachineData} (hm : Match (E0 m ret) S d) (hwf : (E0 m ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true)
    (hlim : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 752)) = true) :
    SameOutside m.dmem d.dmem (InRange (B0 m) 752) := by
  have b0n := (reg0 h).2.1
  have h' := hm.sameOutside_range hwf hw (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl (b0n.mono (by decide))
    hlim
  simp only [BitVec.add_zero, Nat.sub_zero] at h'
  exact h'

/-- **`MallocOk`**: from the entry to block 6. -/
theorem mallocOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) : MallocOk D TP k := by
  intro m h
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  obtain ⟨em, pm, hwf⟩ := hdrOk h (Host.addrOf (k + 28)).toBitVec
  have hg := gS_E (ret := (Host.addrOf (k + 28)).toBitVec) em pm
  have hgp := h.ck.gp
  have hgl : gpn m < 2 ^ 64 := by omega_only [hgp]
  have hm : Match (E0 m (Host.addrOf (k + 28)).toBitVec) S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨(below_add (rspOf m) 752).symm.trans (eval_ptr rfl 752).symm, (ptr0 rfl).symm, (ptr0 rfl).symm, trivial⟩
      trivial trivial trivial
  ok_split wE_ok with a_ax a_di a_bx a_13 a_14 a_15 a_sp a_fr a_ww a_rg c_di c_bx c_13 c_14 c_15 c_sp c_fr c_ww
    c_rg
  refine walk_then hp wE hwf (by walk_ret) (by rw [Nat.add_zero]) hm
    ⟨fun st ⟨_, hc, _⟩ => ?_, fun st ⟨hm1, hc, hpc1⟩ => .done _ ?_, fun st ⟨hm2, hc, hpc2⟩ => ?_,
      trivial⟩
  · -- The count's trap: excluded.
    exfalso
    have h1 : trapC.eval (E0 m (Host.addrOf (k + 28)).toBitVec) = true := hc.1
    simp only [trapC, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hg] at h1
    rw [ult_lit (by omega_only [hgp]) (by decide)] at h1
    exact absurd h1 (by decide)
  · -- A zero count: the dangling buffer.
    have hz : gpn m = 0 := by
      have h1 : zC.eval (E0 m (Host.addrOf (k + 28)).toBitVec) = true := hc.1
      simp only [zC, SBool.eval, Sym.eval, hg, andz, ofNat_eq0 hgl, decide_eq_true_eq] at h1
      exact h1
    have hfr := frOf h hm1 hwf a_ww (by decide)
    have hcf := cfOf h hm1 hwf a_fr a_rg em
    have g0 : Apart base size (B0 m) 752 := Apart.mono (Or.symm b0g) (Nat.le_refl _) (by decide)
    have hl : ∀ q, live st.data.dmem q = live m.dmem q :=
      live_eq hfr fun i hi hx => not_inRange_of_apart g0 base_nw (b0n.mono (by decide)) hi hx
    refine ⟨8#64, hpc1, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), hm1.regs .rax _ a_ax,
      (hm1.regs .rdi _ a_di).trans (by rw [hz]; rfl), (hm1.regs .rbx _ a_bx).trans hg, hm1.regs .r13 _ a_13,
      (hm1.regs .r14 _ a_14).trans (ptr0 rfl), hm1.regs .r15 _ a_15,
      ⟨fun p hp => hcf.words p (List.mem_append_left _ hp), hcf.df, hcf.kept⟩,
      fun p hp => hcf.words p (List.mem_append_right _ hp), ⟨fun _ => rfl, fun h0 => absurd (by rw [hz]) h0⟩,
      keepOf h hfr, fun q hq => absurd (hl q) hq⟩
  · -- `malloc`.
    have hz : gpn m ≠ 0 := by
      have h1 : zC.eval (E0 m (Host.addrOf (k + 28)).toBitVec) = false := hc.1
      simp only [zC, SBool.eval, Sym.eval, hg, andz, ofNat_eq0 hgl, decide_eq_false_iff_not] at h1
      exact h1
    have hsp2 : rspOf st.data = R 752 m := (hm2.regs .rsp _ c_sp).trans (ptr0 rfl)
    have hk2 : Kept m.dmem st.data.dmem := hm2.kept hwf
    have hfr2 : SameOutside m.dmem st.data.dmem (InRange (R 752 m) 752) := frOf h hm2 hwf c_ww (by decide)
    have hcf2 := cfOf h hm2 hwf c_fr c_rg em
    have hdi : (reg st.data .rdi).toNat = 8 * gpn m := by
      rw [show reg st.data .rdi = _ from hm2.regs .rdi _ c_di]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hg, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hgl, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega_only [hgp] : gpn m * 8 < 2 ^ 64), Nat.mul_comm]
    exact call_leaf hpc2 hmal (mallocPre (stk h) hsp2 hk2 hm2.df) fun st3 hpc3 hsp3 hq =>
      afterM hp h hz hdi ((hm2.regs .rbx _ c_bx).trans hg) (hm2.regs .r13 _ c_13)
        ((hm2.regs .r14 _ c_14).trans (ptr0 rfl)) (hm2.regs .r15 _ c_15) hsp2 hk2 hfr2 hcf2 hpc3 hsp3 hq

end

end

end X86.Pilot.LayoutBuild
