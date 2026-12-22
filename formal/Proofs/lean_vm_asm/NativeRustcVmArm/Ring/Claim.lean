module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingClaimWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingWeight.Names
public import NativeRustcVmArm.Ring.Claim.Call

/-!
# `ring_claim_weight`'s contract

The prologue and `eq_eval_fn` (`b0`, `stepEntry`), `ring_weight` (`b1`, `stepWeight`), the
branch on its `Option<EW>` (`b2`, never taken: the tag is `1`), `EW::mul` writing into the
output payload (`b3`), the tag `1` stored and the epilogue (`b4`, `b5`).
-/

namespace NativeRustcVmArm.Ring.Claim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.RingClaimWeight NativeRustcVmArm.Whir NativeRustcVm.Ring

set_option linter.concreteInstances false

public section

variable {m0 : MachineData}

private theorem matchR [Labels] (h : RingClaimWeightPre m0) {m : MachineData}
    (hsp : m.regs.SP.toBitVec = fb m0) (hx19 : m.regs.getXReg .X19 = m0.regs.X0) :
    Match (envR m0 m) retS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide), rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [hsp]; simp [Sym.eval])
    ⟨by show (m.regs.getXReg .X19).toBitVec = _; rw [hx19]; simp [Sym.eval, oA], trivial⟩
    trivial trivial trivial

private theorem out_in (h : RingClaimWeightPre m0)
    {o n : Nat} (hon : o + n ≤ 32) {q : BitVec 64}
    (hq : InRange (oA m0 + BitVec.ofNat 64 o) n q) : InRange (oA m0) 32 q := by
  have hn0 : 0 < n := by unfold InRange at hq; omega
  have ho : NoWrap (oA m0) 32 := h.2.2.2.2.2.2.1.2
  have hb : (oA m0 + BitVec.ofNat 64 o).toNat = (oA m0).toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at ho; omega)
  have hn : NoWrap (oA m0 + BitVec.ofNat 64 o) n := by unfold NoWrap at *; omega
  rw [Sym.inRange_iff hn, hb] at hq
  rw [Sym.inRange_iff ho]
  omega

private theorem store_word [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz)
    {v : Sym} (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    NativeRustcVm.WordAt m.dmem (b + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env)) := by
  have h := hm.bytesAt_write hb hle hw
  rw [wordBytes_reg] at h
  exact h

private theorem finish [Labels] (h : RingClaimWeightPre m0) {m st : MachineData} {S : SState}
    (hfr : RetFr m0 m) (hm : Match (envR m0 m) S st) (hok : exitOk S 144 slots keep = true)
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off = 0 ∧ w.n = 8)
    (htag : ∀ i < 8, findWrite 1 (0 + i) S.mem = some (.lit 1, i))
    (hv : NativeRustcVm.EWAt m.dmem (oA m0 + 8#64) (eqOf m0 * wOf m0)) :
    retOf st = retOf m0 ∧ RingClaimWeightPost m0 st := by
  have hwf := envR_wf h hfr.kept
  obtain ⟨hret, hS⟩ := hfr.exit hm hwf hok
  have hs : SameOutside m.dmem st.dmem (InRange (oA m0) 8) := by
    refine NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun q ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_
    obtain ⟨hr, ho, hn⟩ := hw w hw'
    rw [hr] at hb
    change some (oA m0, 32) = some (b, sz) at hb
    cases hb
    have hn : NoWrap (oA m0) 8 := by
      have := hwf.noWrap 1 (oA m0) 32 rfl
      unfold NoWrap at *; omega
    rw [Sym.inRange_iff hn]
    omega
  have hw0 := store_word hm (r := 1) (o := 0) rfl (by native_decide) htag
  rw [NativeRustcVm.addr_add_zero] at hw0
  have hprod := NativeRustcVm.BytesAt.of_sameOutside hv hs (by
    intro i hi hin
    have hn : NoWrap (oA m0) 32 := h.2.2.2.2.2.2.1.2
    rw [NativeRustcVm.length_ewBytes] at hi
    have hn8 : NoWrap (oA m0) 8 := by unfold NoWrap at *; omega
    rw [Sym.inRange_iff hn8, show 8#64 = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add,
      NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)] at hin
    omega)
  refine ⟨hret, ⟨hw0, hprod⟩, ?_, hS⟩
  intro q hq
  rw [hs q (fun h8 ↦ hq (.inl (out_in h (o := 0) (n := 8) (by native_decide)
    (by simpa only [NativeRustcVm.addr_add_zero] using h8))))]
  exact hfr.same q (fun hx ↦ hx.elim (fun hstk ↦ hq (.inr hstk)) (fun hout ↦ hq (.inl hout)))

variable [Host] {k : Nat}

/-- **`ring_claim_weight`'s contract.** -/
theorem ringClaimWeight_spec (hp : Placed code k)
    (hee : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel) EqEvalFnOfProgramEvaluatePre
      EqEvalFnOfProgramEvaluatePost)
    (hrw : Spec (Labels.label NativeRustcVmArm.Vm.RingWeight.entryLabel) RingWeightPre RingWeightPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.RingClaimWeight.entryLabel) RingClaimWeightPre RingClaimWeightPost := by
  intro m0 h
  rw [show Labels.label NativeRustcVmArm.Vm.RingClaimWeight.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.RingClaimWeight.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.RingClaimWeight.entryOffset) NativeRustcVmArm.Vm.RingClaimWeight.entry_at]
  refine stepEntry hp h hee fun m1 hM1 ↦ stepWeight hp h hrw hM1 fun m2 hM ↦ ?_
  have hwf := envR_wf h hM.fr.kept
  have hm := matchR h hM.fr.sp hM.x19
  refine exec_then (hb b2_in_code (by simp [b2]) hp) run_b2 hwf hm fun st3 hm3 hpc3 ↦ ?_
  have hc : (SBool.cmp .eq .W64 (.load 0 24 8) (.lit 0)).eval (envR m0 m2) = false := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
    rw [load_word (env := envR m0 m2) (r := 0) (off := 24) hM.w.1]
    rfl
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc3
  rw [show k + b2Offset + b2.length = k + b3Offset from by rw [Nat.add_assoc, b2_next]] at hpc3
  refine exec_at (hb b3_in_code (by simp [b3]) hp) run_b3 hwf hpc3 hm3 fun st4 hm4 hpc4 ↦ ?_
  have hfr4 : CFr m0 st4.data :=
    hM.fr.ofBlockW hm hm4 hwf rfl rfl
      (fun r hr ↦ ⟨.reg r, keep_regs rfl rfl rfl rfl rfl hr, keep_regs rfl rfl rfl rfl rfl hr⟩)
      rfl (by native_decide) (hN h) slots_le (by
        intro w hw
        left
        change w ∈ [⟨0, 72, 8, .load 0 48 8⟩, ⟨0, 64, 8, .load 0 40 8⟩,
          ⟨0, 56, 8, .load 0 32 8⟩] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> native_decide)
  obtain ⟨hw0, hw1, hw2⟩ := NativeRustcVm.ewAt_iff.mp hM.w.2
  have hl0 : (envR m0 m2).load 0 32 8 = (wOf m0).c0.toBitVec :=
    load_word (env := envR m0 m2) (r := 0) (off := 32) (by
      change NativeRustcVm.WordAt _ (fb m0 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) _ at hw0
      rw [NativeRustcVm.addr_add_add] at hw0
      exact hw0)
  have hl1 : (envR m0 m2).load 0 40 8 = (wOf m0).c1.toBitVec :=
    load_word (env := envR m0 m2) (r := 0) (off := 40) (by
      change NativeRustcVm.WordAt _ (fb m0 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) _ at hw1
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at hw1
      exact hw1)
  have hl2 : (envR m0 m2).load 0 48 8 = (wOf m0).c2.toBitVec :=
    load_word (env := envR m0 m2) (r := 0) (off := 48) (by
      change NativeRustcVm.WordAt _ (fb m0 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) _ at hw2
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at hw2
      exact hw2)
  have e0 : st4.data.regs.X0.toBitVec = oA m0 + 8#64 := hm4.regs .X0 (.ptr 1 8) rfl
  have e1 : st4.data.regs.X1.toBitVec = fb m0 := by
    have := hm4.regs .X1 (.ptr 0 0) rfl
    change (st4.data.regs.getXReg .X1).toBitVec = _
    simpa [Sym.eval] using this
  have e2 : st4.data.regs.X2.toBitVec = fb m0 + 56#64 := hm4.regs .X2 (.ptr 0 56) rfl
  have hwarg : NativeRustcVm.EWAt st4.data.dmem st4.data.regs.X2.toBitVec (wOf m0) := by
    rw [e2, NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    have h0 := store_word hm4 (r := 0) (o := 56) rfl (by native_decide)
      (v := .load 0 32 8) (by native_decide)
    have h1 := store_word hm4 (r := 0) (o := 64) rfl (by native_decide)
      (v := .load 0 40 8) (by native_decide)
    have h2 := store_word hm4 (r := 0) (o := 72) rfl (by native_decide)
      (v := .load 0 48 8) (by native_decide)
    simpa only [Sym.eval, hl0, hl1, hl2, UInt64.ofBitVec_toBitVec] using And.intro h0 (And.intro h1 h2)
  have heqarg : NativeRustcVm.EWAt st4.data.dmem st4.data.regs.X1.toBitVec (eqOf m0) := by
    rw [e1]
    refine NativeRustcVm.BytesAt.of_sameOutside hM.eqv (hm4.sameOutside hwf) ?_
    intro i hi ⟨w, hw, b, sz, hb, h1, h2⟩
    rw [NativeRustcVm.length_ewBytes] at hi
    have hw' : w.r = 0 ∧ 56 ≤ w.off := by
      change w ∈ [⟨0, 72, 8, .load 0 48 8⟩, ⟨0, 64, 8, .load 0 40 8⟩,
        ⟨0, 56, 8, .load 0 32 8⟩] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> native_decide
    rw [hw'.1] at hb
    change some (fb m0, 144) = some (b, sz) at hb
    cases hb
    rw [NativeRustcVm.toNat_add_ofNat (by have := fbw h; unfold NoWrap at this; omega)] at h1
    omega
  have hrdF : Readable st4.data (fb m0) 144 :=
    readable_of hfr4 ⟨frame_mapped h.1 (by native_decide), fbw h⟩
  have hrdO := readable_of hfr4 h.2.2.2.2.2.2.1
  have hoffO := hfr4.apart (hN h) h.2.2.2.2.2.2.2 (N' := ewMulStack) (by native_decide)
  have hpre : EWMulPre st4.data := by
    unfold EWMulPre
    rw [e0, e1, e2]
    refine ⟨hfr4.stackOk h.1 (by native_decide) (by native_decide),
      Readable.sub hrdO (by native_decide), OffStack.sub hoffO hrdO.2 (by native_decide),
      Readable.mono hrdF (by native_decide), ?_,
      Readable.sub hrdF (by native_decide), apart_callee h hfr4 (by decide : 56 + 24 ≤ 144) (by native_decide)⟩
    rw [← NativeRustcVm.addr_add_zero (fb m0)]
    exact apart_callee h hfr4 (by decide : 0 + 24 ≤ 144) (by native_decide)
  have hx19 : st4.data.regs.getXReg .X19 = m0.regs.X0 :=
    (Match.reg_eq hm hm4 (r := .X19) rfl rfl).trans hM.x19
  have hfR : RetFr m0 st4.data :=
    ⟨hfr4.sp, hfr4.keep, hfr4.slots, NativeRustcVm.SameOutside.mono hfr4.same
      (fun _ hr ↦ hr.elim Or.inl False.elim), hfr4.kept⟩
  have ho : NoWrap (oA m0) 32 := h.2.2.2.2.2.2.1.2
  refine Fr.leafAt hfR (hN h) (N' := ewMulStack) (by native_decide) keep_cs slots_le
    (fun _ hq ↦ NativeRustcVm.Apart.not_inRange (out_frame h) ho (fbw h) hq)
    hmul hpc4 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hw ↦
      hw.elim (fun hw ↦ .inr (out_in h (by decide : 8 + 24 ≤ 32) (e0 ▸ hw))) Or.inl, hq.2.2⟩)
    fun m5 hfr5 hq hcs ↦ ?_
  rw [show k + b3Offset + b3.length = k + b4Offset from by rw [Nat.add_assoc, b3_next]]
  have hval := hq.1 _ _ heqarg hwarg
  rw [e0] at hval
  have hwf5 := envR_wf h hfr5.kept
  have hm5 := matchR h hfr5.sp ((hcs .X19 rfl).trans hx19)
  refine exec_then (hb b4_in_code (by simp [b4]) hp) run_b4 hwf5 hm5 fun st6 hm6 hpc6 ↦ ?_
  simp only [PcOk] at hpc6
  rw [show k + b4Offset + b4.length = k + b5Offset from by rw [Nat.add_assoc, b4_next]] at hpc6
  refine exec_at (hb b5_in_code (by simp [b5]) hp) run_b5 hwf5 hpc6 hm6 fun st7 hm7 hpc7 ↦ ?_
  obtain ⟨hret, hpost⟩ := finish h hfr5 hm7 (by native_decide) (by native_decide)
    (by native_decide) hval
  exact .done _ ⟨by simp only [PcOk] at hpc7; rw [hpc7, hret], hpost⟩

end

end NativeRustcVmArm.Ring.Claim
