module

public import X86.Pilot.FvPHdPre
public import X86.Pilot.SOCStepKit

/-!
# `leanvm_fv_prove`'s guest: `Program::from`'s precondition, assembled

`isaPre`: at `AtFrom`'s machine, with the instructions read into the vector at 480 (`OpsAt`), their buffer's bytes not
data memory at the entry and their count passing the check, `IsaFrom.Pre`.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [AllocModel] in
theorem apart_of (hb : image.AtBinary) {l l' : Label} {n n' : Nat} (h : apartI l l' n n' = true)
    {ds ds' : List Directive} {a b : Nat} (hl : image.find l = some (ds, a)) (ha : a < 2 ^ 64)
    (hl' : image.find l' = some (ds', b)) (hb' : b < 2 ^ 64) :
    Apart (Labels.label l).toBitVec n (Labels.label l').toBitVec n' := by
  unfold apartI at h
  rw [hl, hl'] at h
  simp only [decide_eq_true_eq] at h
  rw [Apart, lab_nat hb hl ha, lab_nat hb hl' hb']
  exact h

/-- The walk's writes are in the stack window, data memory at the entry. -/
theorem wrF_nat (hpre : Pre K Kn M m) {q : BitVec 64} (h : WrF m q) :
    (rspOf m).toNat - 19664 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 2040 := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have h8 := FvPNode.g8_nat hpre
  have f1 := FvPNode.fa_nat hpre (o := 1920) (by omega)
  rcases h with h | h
  · rw [inRange_iff (by rw [h8]; omega), h8] at h; omega
  · rw [inRange_iff (by rw [f1]; omega), f1] at h; omega

theorem wrF_wr (hpre : Pre K Kn M m) {q : BitVec 64} (h : WrF m q) : InAny (wrL K m) q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := wrF_nat hpre h
  have hkl := hpre.kLo
  unfold frame at hkl
  exact ⟨(W K m, stack + K), by simp [wrL], by dsimp only; rw [inRange_iff (by rw [n4]; omega), n4]; omega⟩

theorem wrF_data (hpre : Pre K Kn M m) {q : BitVec 64} (h : WrF m q) : (m.dmem.get? q).isSome := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := wrF_nat hpre h
  have hkl := hpre.kLo
  unfold frame at hkl
  exact win_data hpre (by rw [n4]; omega)

/-- **`Program::from`'s precondition** at its entry. -/
theorem isaPre (hpre : Pre K Kn M m) {st : MachineState} (hbd : Body K m st) {mc : MachineData}
    (ha : AtFrom m st.data.dmem mc) {ops : List (List Nat)} (hops : OpsAt st.data.dmem (fa m 480) ops)
    (hcnt : ops.length ≠ 0 ∧ ops.length &&& (ops.length - 1) = 0 ∧ ops.length ≤ 2 ^ 30)
    (hfr : ∀ i < 40 * ops.length, m.dmem.get? (ptrAt st.data.dmem (fa m 480) + BitVec.ofNat 64 i) = none) :
    IsaFrom.Pre mc := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  have hal := hpre.al
  unfold frame at hkl
  have hk : Kept m.dmem mc.dmem := hbd.kept.trans ha.kept
  have hkk := k_nat hpre ha.rsp
  have h8 := FvPNode.g8_nat hpre
  have hsp : (rspOf mc).toNat = (rspOf m).toNat - 19664 := by rw [ha.rsp, h8]
  have himg : ImageLoaded mc := img_at hpre fun q hq =>
    (ha.wr q fun hw => hq (.inl (wrF_wr hpre hw))).trans (hbd.fr q hq)
  have hb := base_nw
  rw [NoWrap] at hb
  -- The instructions' vector.
  have hv := hops.vec
  have hlen : lenAt st.data.dmem (fa m 480) = ops.length := hops.len
  have hc0 : capAt st.data.dmem (fa m 480) ≠ 0 := fun h => by have := hv.le; rw [h, hlen] at this; omega
  obtain ⟨-, -, hvm, hvn, hvg, -⟩ := hv.own hc0
  have hle : 40 * ops.length ≤ capAt st.data.dmem (fa m 480) * 40 := by have := hv.le; rw [hlen] at this; omega
  have hP : IsaFrom.progP mc = ptrAt st.data.dmem (fa m 480) := by
    unfold IsaFrom.progP IsaFrom.compOf ptrAt
    rw [ha.rsi, FvPNode.fa_add, FvPNode.fa_add]
    exact ha.w8
  have hN : IsaFrom.nOf mc = ops.length := by
    unfold IsaFrom.nOf IsaFrom.compOf
    rw [ha.rsi, FvPNode.fa_add, ha.w16, ← hlen]
    unfold lenAt
    rw [FvPNode.fa_add]
  rw [NoWrap] at hvn
  rw [Apart] at hvg
  have hw0 : Mapped m.dmem (IsaFrom.K mc) (stack + 1808) ∧ NoWrap (IsaFrom.K mc) (stack + 1808) :=
    part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by rw [hkk, n4]; omega_only [n2, hkl, hkn])
      (by rw [hkk, n4]; omega_only [n2, hkl, hkn])
  have fo := FvPNode.fa_nat hpre (o := 11792) (by omega)
  have fc := FvPNode.fa_nat hpre (o := 1920) (by omega)
  obtain ⟨hio1, hio2, hio3, hio4, hio5, hio6, hio7, hio8⟩ := isa_items
  obtain ⟨dl, al, hfl, hll, hsl⟩ := FvPNode.lo_item
  obtain ⟨dh, ah, hfh, hlh, hsh⟩ := FvPNode.hi_item
  obtain ⟨drh, arh, hfrh, hlrh, -⟩ := item_le hio4
  obtain ⟨dpi, api, hfpi, hlpi, -⟩ := item_le hio5
  obtain ⟨djt, ajt, hfjt, hljt, hsjt⟩ := item_le hio2
  have hpw : ops.length = 2 ^ ops.length.log2 := FvPPop.pow_of_and hcnt.1 hcnt.2.1
  refine ⟨himg, by rw [hsp]; omega_only [n2, hkl, hkn], by rw [hsp]; omega_only [n2, hkl, hkn, hal], ha.df,
    (part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [hkk, n4]; omega_only [n2, hkl, hkn])
      (by rw [hkk, n4]; omega_only [n2, hkl, hkn])).1, hw0.2,
    by rw [Apart, hkk]; omega_only [n2, n4, n9, hkl, hkn], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨ops.length.log2, by rw [hN]; exact hpw⟩, by rw [hN]; omega_only [hcnt.2.2], ?_,
    src_item hpre ha.rsp himg ⟨dl, al, hfl, hll, Nat.le_of_eq hsl.symm⟩,
    src_item hpre ha.rsp himg ⟨dh, ah, hfh, hlh, Nat.le_of_eq hsh.symm⟩, src_item hpre ha.rsp himg (item_le hio1),
    apart_of hpre.atBinary hio6 hfl (by omega) hfh (by omega), src_item hpre ha.rsp himg (item_le hio2),
    src_item hpre ha.rsp himg (item_le hio3), ?_, src_item hpre ha.rsp himg (item_le hio4),
    src_item hpre ha.rsp himg (item_le hio5), apart_of hpre.atBinary hio7 hfrh (by omega) hfpi (by omega), ?_⟩
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi]
    exact (FvPNode.frm hpre hk (o := 11792) (n := 228) (by omega) (by omega)).1
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi]
    exact (FvPNode.frm hpre hk (o := 11792) (n := 228) (by omega) (by omega)).2
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi, Apart, fo, hkk]; omega_only [n2, hkl, hkn]
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi]; exact FvPNode.frg hpre (by omega) (by omega)
  · rw [show IsaFrom.compOf mc = fa m 1920 from ha.rsi]
    exact src_fr hpre ha.rsp hk (by omega) (by omega)
  · rw [show IsaFrom.compOf mc = fa m 1920 from ha.rsi, show IsaFrom.outOf mc = fa m 11792 from ha.rdi, Apart, fc,
      fo]
    omega
  · rw [hP, hN]
    refine ⟨fun i hi => ha.kept _ (hvm i (by omega)), by rw [NoWrap]; omega, ?_, by rw [Apart]; omega⟩
    exact (SOCStep.apart_new hw0.1 hw0.2 (by omega) (by omega) hfr).symm
  · intro pc hpc
    rw [hN] at hpc
    unfold IsaFrom.opA
    rw [hP]
    refine opOk_keep (hops.op pc hpc).2.1 fun i hi => ha.wr _ fun hw => ?_
    have := wrF_data hpre hw
    rw [← add_ofNat_add, hfr _ (by omega)] at this
    cases this
  · unfold lowI at hio8
    split at hio8
    · rename_i ds a hf
      simp only [decide_eq_true_eq] at hio8
      show (Labels.label KeccakF.rcL).toBitVec.toNat < _
      rw [lab_nat hpre.atBinary hf (by omega)]
      exact hio8
    · cases hio8
  · rw [hP, hN]
    have hjm : Mapped m.dmem IsaFrom.jtT 48 := fun i hi =>
      SOCImg.DirsAt.mapped (DataTree.All.find hpre.image hfjt) i (by omega)
    have hjn : NoWrap IsaFrom.jtT 48 := by
      show (Labels.label IsaFrom.jtL).toBitVec.toNat + 48 ≤ _
      rw [lab_nat hpre.atBinary hfjt (by omega)]; omega
    exact (SOCStep.apart_new hjm hjn (by omega) (by omega) hfr).symm

end

end

end X86.Pilot.FvPHd
