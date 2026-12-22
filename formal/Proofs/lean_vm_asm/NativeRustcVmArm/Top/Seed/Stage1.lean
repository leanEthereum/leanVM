module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Top.Seed.Basic

/-!
# `seed`: the IV and the zeros

From the entry, the prologue (`b0`) saves the callee-saved registers in the frame's last 32 bytes
and copies the IV to the frame's byte 8; `memset` zeroes its bytes 72 to 207: `stage1`, to `S1`.
-/

namespace NativeRustcVmArm.Top.Seed

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Seed NativeVm.Model
open NativeRustcVm (WordsAt Region)

public section

variable [Host] {k : Nat}

theorem stage1 (hp : Placed code k)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {m0 : MachineData} (hpre : SeedPre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.Seed.b1Offset) ∧ S1 m0 st.data)
      ⟨m0, Host.addrOf (k + NativeRustcVmArm.Vm.Seed.b0Offset)⟩ := by
  have g := geo_of hpre
  obtain ⟨⟨-, -, hmap⟩, -, ⟨hivM, -⟩, -, -, -, -, -⟩ := hpre
  obtain ⟨hs640, hs16, hF, hF8, hF72, hsb0, -, -, -, -, -, -, hivA, hivN⟩ := g
  have hS : seedStack = 640 := rfl
  have hsl := m0.regs.SP.toBitVec.isLt
  set F := frameOf m0 with hFdef
  set iv := m0.regs.X1.toBitVec with hivdef
  have hFm : Mapped m0.dmem F 240 :=
    Mapped.within hmap (by rw [hsb0]; omega) (by rw [hsb0, hF]; omega) (by rw [hsb0, hF]; omega)
  have hivF : F.toNat + 240 ≤ iv.toNat ∨ iv.toNat + 32 ≤ F.toNat := by omega
  -- The prologue, the IV.
  have hwf0 : (Env.ofMachine m0 [(F, 240), (iv, 32)]).WF :=
    Env.wf_of ⟨⟨hFm, show F.toNat + 240 ≤ 2 ^ 64 by omega⟩, ⟨hivM, hivN⟩, trivial⟩
      (List.pairwise_pair.mpr hivF)
  have hm0 : Match (Env.ofMachine m0 [(F, 240), (iv, 32)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ show F.toNat % 16 = 0 by omega, rfl, fun h ↦ absurd h (by decide),
      trivial⟩
      (show m0.regs.SP.toBitVec = F + BitVec.ofInt 64 240 by
        rw [show BitVec.ofInt 64 240 = BitVec.ofNat 64 240 from rfl, hFdef, frameOf,
          BitVec.sub_add_cancel])
      ⟨show (m0.regs.getXReg .X1).toBitVec = iv + BitVec.ofInt 64 0 by
        show m0.regs.X1.toBitVec = _; simp [hivdef], trivial⟩
      trivial trivial trivial
  refine exec_then (hb0 hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  have hb0m := b0_mem
  rw [after_eq run_b0] at hb0m
  have hw1 : ∀ q, Written (Env.ofMachine m0 [(F, 240), (iv, 32)]) (after b0 entryS) q →
      F.toNat + 8 ≤ q.toNat ∧ q.toNat < F.toNat + 240 := by
    intro q hq
    rw [after_eq run_b0] at hq
    exact written_sub (r := 0) rfl hb0m hq
  have hB1 : Body m0 240 slots (InStack m0 640) st1.data := by
    refine ⟨?_, fun p hp ↦ ?_, fun r hr hn ↦ ?_, fun q hq ↦ ?_, hm1.kept hwf0⟩
    · rw [hm1.sp]; show F + BitVec.ofInt 64 0 = F; simp
    · have hw := b0_slots p hp
      rw [after_eq run_b0] at hw
      have hsl' := slotsIn p hp
      exact hm1.bytesAt_write (r := 0) (b := F) (sz := 240) rfl (by omega) hw
    · have hr' : r ∈ [XReg.X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] := by
        cases r <;> simp_all [calleeSaved, slots]
      have h := b0_regs r hr'
      rw [after_eq run_b0] at h
      exact UInt64.toBitVec_inj.mp (hm1.regs r _ h)
    · refine hm1.get?_mem0 hwf0 fun hw ↦ hq ?_
      have := hw1 q (by rw [after_eq run_b0]; exact hw)
      unfold InStack
      omega
  have hsame1 : SameOutside m0.dmem st1.data.dmem
      (fun q ↦ F.toNat + 8 ≤ q.toNat ∧ q.toNat < F.toNat + 240) := fun q hq ↦
    hm1.get?_mem0 hwf0 fun hw ↦ hq (hw1 q (by rw [after_eq run_b0]; exact hw))
  have hiv1 : ∀ I : Vector UInt64 4, WordsAt m0.dmem iv I.toList →
      WordsAt st1.data.dmem (F + BitVec.ofNat 64 8) I.toList := by
    intro I hI
    refine NativeRustcVm.wordsAt_iff.mpr fun q hq ↦ ?_
    have hq4 : q < 4 := by simpa using hq
    have hw := b0_words q hq4
    rw [after_eq run_b0] at hw
    have h := hm1.bytesAt_write (r := 0) (o := 8 + 8 * q) (n := 8) (b := F) (sz := 240) rfl
      (by omega) hw
    have hl : (Sym.load 1 (8 * q) 8).eval (Env.ofMachine m0 [(F, 240), (iv, 32)]) =
        I.toList[q].toBitVec :=
      load_wordAt (hI.getElem hq)
    rw [hl, ← wordBytes_byteOf, ← addr_add] at h
    exact h
  obtain ⟨a0, a1, a2, a19, a20⟩ := b0_args
  rw [after_eq run_b0] at a0 a1 a2 a19 a20
  have hX0_1 : st1.data.regs.X0.toBitVec = F + BitVec.ofNat 64 72 := by
    have h := hm1.regs .X0 _ a0
    refine h.trans ?_
    show F + BitVec.ofInt 64 72 = _
    rfl
  have hX1_1 : st1.data.regs.X1 = 0 := UInt64.toBitVec_inj.mp (hm1.regs .X1 _ a1)
  have hX2_1 : st1.data.regs.X2.toNat = 136 := by
    show (st1.data.regs.getXReg .X2).toBitVec.toNat = 136
    rw [hm1.regs .X2 _ a2]; rfl
  have hX19_1 : st1.data.regs.X19 = m0.regs.X2 := UInt64.toBitVec_inj.mp (hm1.regs .X19 _ a19)
  have hX20_1 : st1.data.regs.X20 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm1.regs .X20 _ a20)
  have hF72' : (F + BitVec.ofNat 64 72).toNat = m0.regs.SP.toBitVec.toNat - 168 := hF72
  have hpre1 : MemsetPre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hX0_1, hX2_1]
      exact Mapped.kept (Mapped.within hFm (by omega) (by rw [hF72']; omega) (by rw [hF72']; omega))
        hB1.kept
    · show st1.data.regs.X0.toBitVec.toNat + st1.data.regs.X2.toNat ≤ 2 ^ 64
      rw [hX0_1, hX2_1, hF72']; omega
  refine call_then hpc1 hmemset hpre1 fun st2 hpc2 hpost2 ↦ ?_
  obtain ⟨-, hz2, hsame2, hsaved2⟩ := hpost2
  rw [hX0_1, hX2_1, hX1_1] at hz2
  rw [hX0_1, hX2_1] at hsame2
  have hB2 : Body m0 240 slots (InStack m0 640) st2.data := by
    refine hB1.call slotsIn (by show 240 ≤ m0.regs.SP.toBitVec.toNat; omega) hsame2 hsaved2
      fun q hq ↦ ?_
    rw [inRange_nat (by rw [hF72']; omega), hF72'] at hq
    unfold InStack; omega
  have hiv2 : ∀ I : Vector UInt64 4, WordsAt m0.dmem iv I.toList →
      WordsAt st2.data.dmem (F + BitVec.ofNat 64 8) I.toList := by
    intro I hI
    refine wordsAt_keep (hiv1 I hI) hsame2 (by simp; omega) fun q hq ↦ ?_
    rw [inRange_nat (by rw [hF72']; omega), hF72'] at hq
    simp; omega
  rw [show k + NativeRustcVmArm.Vm.Seed.b0Offset + b0.length = k + NativeRustcVmArm.Vm.Seed.b1Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.Seed.b0_next]] at hpc2
  exact Eventually.done _ ⟨hpc2, hB2, (hsaved2.1 .X19 rfl).trans hX19_1,
    (hsaved2.1 .X20 rfl).trans hX20_1, hiv2, hz2⟩

end

end NativeRustcVmArm.Top.Seed
