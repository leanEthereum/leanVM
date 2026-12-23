module

public import NativeRustcVmArm.Top.Leanvm.Checks
public import NativeRustcVm.Arrays.ReadLemmas
public meta import NativeRustcVm.Top.Entry

/-! The in-place program, raw proof bytes and stack-backed public input at the call to `verify`. -/

namespace NativeRustcVmArm.Top.Leanvm

open NativeRustcArm hiding Apart NoWrap BytesAt InRange SameOutside
open NativeRustcArm.Sym NativeRustcVm NativeRustcVm.Transcript NativeVm
open NativeRustcVm.Top (ApartFrom Checks usedRegions entryRegions workAreaBytes usedRegions_cover)

set_option linter.concreteInstances false

@[expose] public section

/-- The empty slice uses a non-null dummy pointer but does not occupy any memory. Use the zero-size
region at address zero, which is apart from all other regions. -/
def proofRegion (a : Entry.Areas) (L : Nat) : Region := if L = 0 then ⟨0, 0⟩ else ⟨a.proof.toBitVec, L⟩

/-- The state after allocating the wrapper frame and setting the call arguments. -/
structure CallState (a : Entry.Areas) (bytes : List UInt8) (words : List UInt64) (pub : Vector UInt64 4)
    (m st : MachineData) : Prop where
  body : Body m 48 slots (InStack m leanvmVerifyStack) st
  program : st.regs.X0 = a.program
  count : st.regs.X1 = words.length.toUInt64
  publicPtr : st.regs.X2.toBitVec = frameOf m
  proof : st.regs.X3 = proofPtr a bytes.length
  length : st.regs.X4 = bytes.length.toUInt64
  work : st.regs.X5 = a.work
  publicWords : WordsAt st.dmem (frameOf m) pub.toList

end

public section

theorem frame_end {m : MachineData} (h : StackOk m leanvmVerifyStack) :
    (frameOf m).toNat + 48 = m.regs.SP.toBitVec.toNat := by
  have hs : leanvmVerifyStack ≤ m.regs.SP.toBitVec.toNat := h.2.1
  rw [stack_size] at hs
  rw [frame_nat h]
  omega

theorem stack_end {m : MachineData} (h : StackOk m leanvmVerifyStack) :
    (stackBelow m leanvmVerifyStack).toNat + leanvmVerifyStack = m.regs.SP.toBitVec.toNat := by
  rw [stack_nat h]
  exact Nat.sub_add_cancel h.2.1

theorem callee_nat {m st : MachineData} (h : StackOk m leanvmVerifyStack)
    (hsp : st.regs.SP.toBitVec = frameOf m) :
    (stackBelow st verifyStack).toNat = (stackBelow m leanvmVerifyStack).toNat := by
  have hF := frame_end h
  have hS := stack_end h
  have hsize : leanvmVerifyStack = verifyStack + 48 := by simp [leanvmVerifyStack, Nat.add_comm]
  change (st.regs.SP.toBitVec - BitVec.ofNat 64 verifyStack).toNat = _
  rw [hsp, toNat_subAddr (by omega)]
  omega

theorem length_toNat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem offStack_work {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {m : MachineData} [Labels] (hpre : LeanvmVerifyPre a bytes words pub m)
    (hc : Entry.CountsOk a bytes.length words.length) :
    Apart a.work.toBitVec workAreaBytes (stackBelow m leanvmVerifyStack) leanvmVerifyStack :=
  (hpre.2.2.2.1.used hc) ⟨a.work.toBitVec, workAreaBytes⟩ (by simp [usedRegions])
    (show 0 < workAreaBytes by native_decide)

private theorem keepInput {m st : MachineData} {r : Region} {bs : List UInt8}
    (hs : StackOk m leanvmVerifyStack) (hB : Body m 48 slots (InStack m leanvmVerifyStack) st)
    (ha : Apart r.addr r.size (stackBelow m leanvmVerifyStack) leanvmVerifyStack)
    (hn : NoWrap r.addr r.size) (hl : bs.length = r.size) (hb : BytesAt m.dmem r.addr bs) :
    BytesAt st.dmem r.addr bs := by
  have hS := stack_end hs
  refine bytesAt_keep hb hB.same (by rw [hl]; exact hn) fun q hq ↦ ?_
  unfold InStack at hq
  have hbase := stack_nat hs
  unfold Apart at ha
  rw [hl]
  omega

/-- The call meets `verify`'s contract, and its in-memory program is the caller's prepared words. -/
theorem verifyPre [Labels] {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64} {pub : Vector UInt64 4}
    {m st : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m)
    (hchk : Checks a bytes.length words.length) (hN : 5 ≤ words.length)
    (h : CallState a bytes words pub m st) :
    VerifyPre (proofRegion a bytes.length) bytes st ∧ progOf st st.regs.X0 st.regs.X1 = ⟨words.toArray⟩ := by
  obtain ⟨hs, hrod, hin, hsa, hra⟩ := hpre
  have hc := hin.checked hchk.1 hchk.2
  have hS := stack_end hs
  have hF := frame_end hs
  have hV := callee_nat hs h.body.sp
  have hv : leanvmVerifyStack = verifyStack + 48 := by simp [leanvmVerifyStack, Nat.add_comm]
  have hap := hsa.used hchk.1
  have hgp : Apart a.program.toBitVec (8 * words.length) (stackBelow m leanvmVerifyStack) leanvmVerifyStack :=
    hap ⟨a.program.toBitVec, 8 * words.length⟩ (by simp [usedRegions]) (show 0 < 8 * words.length by omega)
  have hwp := offStack_work ⟨hs, hrod, hin, hsa, hra⟩ hchk.1
  have hpp : 0 < bytes.length → Apart a.proof.toBitVec bytes.length (stackBelow m leanvmVerifyStack) leanvmVerifyStack :=
    fun hp ↦ hap ⟨a.proof.toBitVec, bytes.length⟩ (by simp [usedRegions]) hp
  have hrodUsed : ∀ r ∈ usedRegions m.regs.X0 a bytes.length words.length,
      0 < r.size → RodataApart r.addr r.size := by
    intro r hr hn t
    obtain ⟨s, hs', ha, hn'⟩ := usedRegions_cover hchk.1 hr
    exact (hra s hs' (by omega) t).mono (by rw [ha]) (by rw [ha]; omega) (Nat.le_refl _) (Nat.le_refl _)
  have hSN : NoWrap (stackBelow m leanvmVerifyStack) leanvmVerifyStack := by
    unfold NoWrap; rw [hS]; exact Nat.le_of_lt m.regs.SP.toBitVec.isLt
  have hFrameRod : RodataApart (frameOf m) 32 := fun t ↦
    ((hrod.apart t).mono_right (by omega) (by omega)).symm
  have hstk : StackOk st verifyStack := by
    have hal : m.regs.SP.toBitVec.toNat % 16 = 0 := hs.1
    have hm0 : NativeRustcArm.Mapped m.dmem (stackBelow m leanvmVerifyStack) leanvmVerifyStack := hs.2.2
    have hm := Mapped.within hm0 (a' := stackBelow st verifyStack) (n' := verifyStack)
      hSN (by omega) (by omega)
    have hsp : st.regs.SP.toBitVec = frameOf m := h.body.sp
    exact ⟨by change st.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp]; omega,
      by change verifyStack ≤ st.regs.SP.toBitVec.toNat; rw [hsp]; omega,
      Mapped.kept hm h.body.kept⟩
  have hrodV : RodataAt st verifyStack := hrod.mono
    (fun q hq ↦ h.body.same q (fun hq' ↦ hq ((inRange_below hs.2.1).2 hq'))) hSN (by omega) (by omega)
  have hgN := noWrap_of_fits hc.fitProgram
  have hwN : NoWrap a.work.toBitVec workAreaBytes := noWrap_of_fits hc.fitWork
  have hgOk : Region.Ok st.dmem ⟨a.program.toBitVec, 8 * words.length⟩ :=
    ⟨Mapped.kept (mapped_of_wordView fun i hi ↦ by rw [hc.programWords i hi]; rfl) h.body.kept, hgN⟩
  have hwOk : Region.Ok st.dmem ⟨a.work.toBitVec, workAreaBytes⟩ :=
    ⟨Mapped.kept (mapped_of_wordView hc.workSome) h.body.kept, hwN⟩
  have huOk : Region.Ok st.dmem ⟨frameOf m, 32⟩ :=
    ⟨NativeRustcVm.Mapped.mono (Mapped.kept (frame_mapped hs) h.body.kept) (show 32 ≤ 48 by native_decide),
      by change (frameOf m).toNat + 32 ≤ 2 ^ 64; have := m.regs.SP.toBitVec.isLt; omega⟩
  have subCallee : ∀ {p n}, Apart p n (stackBelow m leanvmVerifyStack) leanvmVerifyStack →
      Apart (stackBelow st verifyStack) verifyStack p n := fun hp ↦ (hp.mono_right (by omega) (by omega)).symm
  have subPub : ∀ {p n}, Apart p n (stackBelow m leanvmVerifyStack) leanvmVerifyStack →
      Apart p n (frameOf m) 32 := fun hp ↦ hp.mono_right (by omega) (by omega)
  have hfApart : Apart (stackBelow st verifyStack) verifyStack (frameOf m) 32 :=
    Or.inl (by omega)
  have hwg := (apart_of_disj (hc.disjProgramWork (by omega))).symm
  have hrg : RodataApart a.program.toBitVec (8 * words.length) :=
    hrodUsed ⟨a.program.toBitVec, 8 * words.length⟩ (by simp [usedRegions]) (show 0 < 8 * words.length by omega)
  have hrw : RodataApart a.work.toBitVec workAreaBytes :=
    hrodUsed ⟨a.work.toBitVec, workAreaBytes⟩ (by simp [usedRegions]) (show 0 < workAreaBytes by native_decide)
  have partRod : ∀ r, RodataApart r.addr r.size →
      ApartRodata [r, ⟨frameOf m, 32⟩, ⟨a.work.toBitVec, workAreaBytes⟩, ⟨a.program.toBitVec, 8 * words.length⟩] := by
    intro r hr s hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> assumption
  have hwords : WordsAt st.dmem a.program.toBitVec words :=
    keepInput (r := ⟨a.program.toBitVec, 8 * words.length⟩) hs h.body hgp hgN
      (length_wordsBytes words) (wordsAt_of_wordView hc.programWords)
  refine ⟨?_, ?_⟩
  · unfold VerifyPre
    rw [h.program, h.count, h.publicPtr, h.proof, h.length, h.work, length_toNat hin.n64, length_toNat hin.L64]
    have hgd' : Disjoint [stackR st verifyStack, ⟨a.work.toBitVec, workAreaBytes⟩,
        ⟨a.program.toBitVec, 8 * words.length⟩] := by
      simp only [disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff, false_implies,
        implies_true, disjoint_nil, and_true]
      exact ⟨⟨subCallee hwp, subCallee hgp⟩, hwg⟩
    by_cases hz : bytes.length = 0
    · have hnil := List.length_eq_zero_iff.mp hz
      rw [proofRegion, proofPtr, ite_eq_left hz, ite_eq_left hz]
      have hzApart : ∀ p n, Apart 0 0 p n := fun p n ↦ Or.inl (Nat.zero_le p.toNat)
      refine ⟨hstk, hrodV, hN, hc.n32, by native_decide, rfl, ?_, ?_, by native_decide, ?_, hgOk, huOk, hwOk,
        disjoint_four (hzApart _ _).symm hfApart (subCallee hwp) (hzApart _ _) (hzApart _ _)
          (subPub hwp).symm, hgd', partRod _ (fun t ↦ hzApart _ _)⟩
      · rw [hnil]; intro i hi; simp at hi
      · intro hp; omega
      · exact ⟨fun i hi ↦ False.elim (Nat.not_lt_zero _ hi), show (0#64).toNat + 0 ≤ 2 ^ 64 by decide⟩
    · rw [proofRegion, proofPtr, ite_eq_right hz, ite_eq_right hz]
      have hp : 0 < bytes.length := by omega
      have hpN : NoWrap a.proof.toBitVec bytes.length := Nat.le_of_lt hin.fitProof
      have hpBytes := keepInput (r := ⟨a.proof.toBitVec, bytes.length⟩) hs h.body (hpp hp) hpN rfl hin.proofBytes
      refine ⟨hstk, hrodV, hN, hc.n32, ?_, rfl, hpBytes, fun _ ↦ ⟨le_rfl, le_rfl⟩,
        hin.fitProof, ⟨Mapped.kept hin.proofBytes.mapped h.body.kept, hpN⟩, hgOk, huOk, hwOk,
        disjoint_four (subCallee (hpp hp)) hfApart (subCallee hwp) (subPub (hpp hp))
          (hc.disjProofWork hp) (subPub hwp).symm, hgd',
        partRod _ (hrodUsed ⟨a.proof.toBitVec, bytes.length⟩ (by simp [usedRegions]) hp)⟩
      intro hzero
      exact hc.areas.2.2.2.2 hp (UInt64.toBitVec_inj.mp hzero)
  · rw [h.program, h.count]
    unfold progOf
    rw [length_toNat hin.n64, wordsOf_of_wordsAt hwords]

end

end NativeRustcVmArm.Top.Leanvm
