module

public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Spec.Scaled
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldBase
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Ok

/-!
# `keccak_open`'s fold: a round's `Scaled`

A block from `pS ks` that loads round `t`'s challenge from the slot point and calls
`Scaled::fill` on the `Scaled` (X20) (`fillRound`): the `Scaled` then holds the challenge's tables;
the state around the fold, the known registers `ks'` after the block and the rows are kept.
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region)
open NativeRustcVm.Field (scaledBytes ScaledAt)

@[expose] public section

/-- A fill block's result: the `Scaled` in X0, entry `t` of the slot point in X1, X2, nothing
written, the known registers `ks'` after it. -/
def FillOk (t : Nat) (ks' : List (XReg × Sym)) (S : SState) : Bool :=
  S.reg .X0 == some SC && S.reg .X1 == some (.load 1 (16 * t) 8) &&
    S.reg .X2 == some (.load 1 (16 * t + 8) 8) && S.mem.isEmpty && regsOk S ks'

end

public section

variable [NativeRustcArm.Host] {k : Nat} {c : Cx} {m0 : MachineData}

/-- **Round `t`'s `Scaled`**: `Scaled::fill` on entry `t` of the slot point. -/
theorem fillRound (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (ok : Ok c.a m0) {ks ks' : List (XReg × Sym)} (hw : wfK ks = true)
    {vars : Nat → BitVec 64} (hv0 : vars 0 = c.v.c0.toBitVec)
    {bF : List Directive} {kF : Nat} (hin : bF.IsInfixAt code kF) (hne : bF ≠ [])
    {SF : SState}
    (hx : exec bF (pS ks) = some (SF, .call NativeRustcVmArm.Vm.ScaledFill.entryLabel))
    {t : Nat} (ht : t < 6) (hok : FillOk t ks' SF = true)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + kF)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 vars ks s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + kF + bF.length) ∧
      Mid c m0 s'.data ∧ KAt m0 vars ks' s'.data ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD t 0)) ∧
      ∀ f, ElemsAt s.data.dmem (rwA m0) f 4096 → ElemsAt s'.data.dmem (rwA m0) f 4096) s := by
  have hn := ok.nums
  have hN := hn.hN
  have hsl := spN_lt m0
  simp only [FillOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, hmem⟩, hk'⟩ := hok
  have hsp : SF.sp = .ptr 0 0 := by
    simp only [regsOk, Bool.and_eq_true, beq_iff_eq] at hk'; exact hk'.2
  have hwf := wf_fold (vars := vars) ok hmid.body
  have hm := match_pS ok hk hw hmid.sw
  refine exec_at (hin.trans hp.1 hne) hx hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 : Body m0 s1.data :=
    hmid.body.of_block hm hm1 hwf rfl all_slots (by simp [keepsAll, hmem, hsp, pS, init])
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf hmem
  have hmid1 := hmid.of_dmem hb1 hd1
  have hk1 : KAt m0 vars ks' s1.data := KAt.after hm1 hv0 hmid hk'
  have hts : t < c.sl.size := by rw [hmid.sl_size]; exact ht
  have hew := ewsAt_getD hmid.slot hts
  obtain ⟨hl0, hl1⟩ := load_ew (env := Env.ofMachine s.data (envR m0) vars) (r := 1)
    (o := 16 * t) hew
  have e0 : s1.data.regs.X0.toBitVec = scA m0 := by
    show (s1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ h0]
    show scA m0 + BitVec.ofInt 64 0 = scA m0
    rw [show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, NativeRustcVm.addr_add_zero]
  have e1 : s1.data.regs.X1 = (c.sl.getD t 0).c0 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X1 _ h1).trans hl0)
  have e2 : s1.data.regs.X2 = (c.sl.getD t 0).c1 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X2 _ h2).trans hl1)
  have ef : scaledFillStack = 272 := by decide
  have hcs : (stackBelow s1.data 272).toNat = spN m0 - 2208 - 272 :=
    callee_toNat ok hb1 (n := 272) (by omega)
  have hxS := hn.xS
  have hxW := hn.xW
  have ex : scaledBytes = 22528 := by decide
  refine call_then hpc1 hfill ⟨hb1.stackOk ok.stack (by decide) (by decide),
    by rw [e0]; exact ⟨Mapped.kept' ok.scM hb1.kept, by unfold NoWrap; rw [ex]; exact hxW⟩,
    by rw [e0]; unfold OffStack Apart; rw [ef, hcs, ex]
       exact sep_stack hxS (by omega) (by omega)⟩ fun s2 hpc2 hpost ↦ ?_
  obtain ⟨hsc2, hch, hsv⟩ := hpost
  rw [e0, e1, e2] at hsc2
  rw [e0] at hch
  have hR : ∀ q, (InRange (scA m0) scaledBytes q ∨
      InRange (stackBelow s1.data scaledFillStack) scaledFillStack q) →
      ((scA m0).toNat ≤ q.toNat ∧ q.toNat < (scA m0).toNat + 22528) ∨
        (spN m0 - 2208 - 272 ≤ q.toNat ∧ q.toNat < spN m0 - 2208) := by
    rintro q (hq | hq)
    · rw [ex, inRange_nat hxW] at hq; exact .inl hq
    · rw [ef, inRange_nat (by rw [hcs]; omega), hcs] at hq
      exact .inr ⟨by omega, by omega⟩
  have hb2 : Body m0 s2.data :=
    hb1.call ok.stack (n := scaledFillStack) (by decide) slots_le' ok.wsOff hch
      (fun _ h ↦ h.elim (fun h ↦ Or.inr ⟨_, mem_sc, h⟩) Or.inl) hsv
  refine .done _ ⟨hpc2, hmid1.keep hn hb2 hsv.2.2 hch fun q hq ↦ ?_, hk1.call
    (wfK_of_regsOk hk') hsv, hsc2, fun f hf ↦ ?_⟩
  · have := hR q hq
    unfold Safe
    omega
  · have := hn.rS; have := hn.rW; have := hn.r_x
    rw [← hd1] at hf
    exact ElemsAt.keepN hf hch (by omega) fun q hq ↦ by have := hR q hq; omega

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
