module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Defs
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.Transcript.Loop

/-!
# `slot_weights`: the precondition's regions (x86-64)

What `SlotWeightsPre` gives the proofs (`PreOk`): the rows, the `Scaled`, the point, the bit
weights and the stack arguments data memory, not wrapping, the rows and the `Scaled` apart from
each other, from the stack and from the read regions, the read regions apart from the stack.
Then: the frame and the stack arguments as a block's regions (`wf_body`, `match_callS`), the
rows' and the `Scaled`'s addresses loaded from the stack arguments (`load_rows`, `load_scaled`),
the weights kept (`weights_keep`).
-/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm (Region)
open NativeRustcVm.Field (scaledBytes)
open NativeRustcVm.Transcript (off inRange_iff' not_inRange_of_apart Mapped.keeps toNat_off
  inRange_off_self)
open NativeRustcVm.KeccakGkr (rowsFlat weightsBytes WeightsAt)

public section

variable {c : KeccakClaimW} {m0 d : MachineData}

/-- The rows' size. -/
abbrev rowsN : Nat := NativeRustcVm.KeccakGkr.rowsBytes

/-- **The precondition's regions.** -/
structure PreOk (m0 : MachineData) (c : KeccakClaimW) : Prop where
  st : StackOk m0 slotWeightsStack
  args : NativeRustcVm.Mapped m0.dmem (argA m0) 16 ∧ (rspOf m0).toNat + 8 + 16 ≤ 2 ^ 64
  rows : Region.Ok m0.dmem ⟨rowsA m0, rowsN⟩
  sc : Region.Ok m0.dmem ⟨scA m0, scaledBytes⟩
  pt : Region.Ok m0.dmem (ewsRegion (ptA m0) c.point.size)
  w : Region.Ok m0.dmem ⟨wA m0, weightsBytes⟩
  rowsS : NativeRustcVm.Apart (rowsA m0) rowsN (stackBelow m0 slotWeightsStack)
    (slotWeightsStack + 8)
  scS : NativeRustcVm.Apart (scA m0) scaledBytes (stackBelow m0 slotWeightsStack)
    (slotWeightsStack + 8)
  rowsSc : NativeRustcVm.Apart (rowsA m0) rowsN (scA m0) scaledBytes
  rowsPt : NativeRustcVm.Apart (rowsA m0) rowsN (ptA m0) (16 * c.point.size)
  rowsW : NativeRustcVm.Apart (rowsA m0) rowsN (wA m0) weightsBytes
  rowsArg : NativeRustcVm.Apart (rowsA m0) rowsN (argA m0) 16
  scW : NativeRustcVm.Apart (scA m0) scaledBytes (wA m0) weightsBytes
  scArg : NativeRustcVm.Apart (scA m0) scaledBytes (argA m0) 16
  ptS : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) (ptA m0)
    (16 * c.point.size)
  wS : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) (wA m0)
    weightsBytes
  sz : c.point.size = (reg m0 .rdx).toNat
  ptAt : NativeRustcVm.EWsAt m0.dmem (ptA m0) c.point.toList
  wAt : WeightsAt m0.dmem (wA m0) c
  fit : SegmentsFit (reg m0 .rdi).toNat c
  cnt1 : 1 ≤ (reg m0 .r9).toNat
  cnt2 : (reg m0 .r8).toNat + (reg m0 .r9).toNat ≤ 2

theorem preOk (h : SlotWeightsPre c m0) : PreOk m0 c := by
  unfold SlotWeightsPre at h
  have hst := h.1
  have hargs := h.2.1
  have hA := h.2.2.2.2.2.2.2.2
  have hw : (⟨rowsA m0, rowsN⟩ : Region) ∈
      [⟨slotRows m0, NativeRustcVm.KeccakGkr.rowsBytes⟩, ⟨slotScaled m0, scaledBytes⟩] :=
    List.mem_cons_self
  have hs : (⟨scA m0, scaledBytes⟩ : Region) ∈
      [⟨slotRows m0, NativeRustcVm.KeccakGkr.rowsBytes⟩, ⟨slotScaled m0, scaledBytes⟩] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hp : ewsRegion (ptA m0) c.point.size ∈ [ewsRegion (reg m0 .rsi) c.point.size,
      ⟨reg m0 .rcx, weightsBytes⟩, argsRegion m0 2] := List.mem_cons_self
  have hq : (⟨wA m0, weightsBytes⟩ : Region) ∈ [ewsRegion (reg m0 .rsi) c.point.size,
      ⟨reg m0 .rcx, weightsBytes⟩, argsRegion m0 2] := List.mem_cons_of_mem _ List.mem_cons_self
  have ha : argsRegion m0 2 ∈ [ewsRegion (reg m0 .rsi) c.point.size,
      ⟨reg m0 .rcx, weightsBytes⟩, argsRegion m0 2] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hdis : NativeRustcVm.Disjoint
      [⟨slotRows m0, NativeRustcVm.KeccakGkr.rowsBytes⟩, ⟨slotScaled m0, scaledBytes⟩] :=
    List.Pairwise.of_cons hA.2.1
  have hrs := (List.pairwise_pair
    (R := fun r r' : Region ↦ NativeRustcVm.Apart r.addr r.size r'.addr r'.size)).mp hdis
  beta_reduce at hrs
  have f1 : Region.Ok m0.dmem ⟨rowsA m0, rowsN⟩ := Areas.ok hA (List.mem_append_left _ hw)
  have f2 : Region.Ok m0.dmem ⟨scA m0, scaledBytes⟩ := Areas.ok hA (List.mem_append_left _ hs)
  have f3 : Region.Ok m0.dmem (ewsRegion (ptA m0) c.point.size) :=
    Areas.ok hA (List.mem_append_right _ hp)
  have f4 : Region.Ok m0.dmem ⟨wA m0, weightsBytes⟩ := Areas.ok hA (List.mem_append_right _ hq)
  have f5 := Areas.apart_stack hA hw
  have f6 := Areas.apart_stack hA hs
  have f7 := Areas.apart_read hA hw hp
  have f8 := Areas.apart_read hA hw hq
  have f9 := Areas.apart_read hA hw ha
  have f10 := Areas.apart_read hA hs hq
  have f11 := Areas.apart_read hA hs ha
  have f12 := Areas.stack_read hA hp
  have f13 := Areas.stack_read hA hq
  exact ⟨hst, hargs, f1, f2, f3, f4, f5, f6, hrs, f7, f8, f9, f10, f11, f12, f13, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem keccakSegments_eq : LeanVM.Protocol.Verifier.keccakSegments = 2 := rfl

theorem stack_eq : slotWeightsStack = 400 := by decide

theorem argA_toNat (h : PreOk m0 c) : (argA m0).toNat = (rspOf m0).toNat + 8 := by
  have := h.args.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The frame's base as a number. -/
theorem fbA_toNat (h : PreOk m0 c) : (fbA m0).toNat = (rspOf m0).toNat - 144 :=
  stackBelow_toNat (by have := h.st.1; rw [stack_eq] at this; omega)

/-- The frame's region and the stack arguments' are a block's regions. -/
theorem wf_body (h : PreOk m0 c) (hk : Kept m0.dmem d.dmem) {vars : Nat → BitVec 64}
    {ret : BitVec 64} : (frameEnv m0 d 144 [(argA m0, 16)] vars ret).WF := by
  have h1 := argA_toNat h
  have h2 := fbA_toNat h
  have hs := h.st.1
  rw [stack_eq] at hs
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; decide)) hk,
      frame_noWrap h.st (by rw [stack_eq]; decide)⟩
    (fun x hx ↦ ?_) (List.pairwise_pair.mpr ?_)
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨Mapped.keeps h.args.1 hk, by show (argA m0).toNat + 16 ≤ 2 ^ 64; have := h.args.2; omega⟩
  · show (fbA m0).toNat + (144 + 8) ≤ (argA m0).toNat ∨ _
    omega

/-- The stack arguments' aliases: the frame's offsets `152` and `160`. -/
theorem arg_alias [Labels] {more : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} :
    AllOf (fun p : Sym × Nat × Int ↦
      p.1.eval (frameEnv m0 d 144 ((argA m0, 16) :: more) vars ret) =
        (frameEnv m0 d 144 ((argA m0, 16) :: more) vars ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
      argAliases := by
  refine ⟨?_, ?_, trivial⟩
  · show (Sym.ptr 0 ((152 : Nat) : Int)).eval _ = _
    rw [eval_ptr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact frame_add 144 8
  · show (Sym.ptr 0 ((160 : Nat) : Int)).eval _ = _
    rw [eval_ptr0, show (160 : Nat) = 144 + 16 from rfl, frame_add 144 16]
    show rspOf m0 + BitVec.ofNat 64 16 = (rspOf m0 + 8#64) + BitVec.ofInt 64 8
    rw [BitVec.add_assoc]
    rfl

/-- The body's start in a frame. -/
theorem match_callS [Labels] (hf : Frame m0 144 slots 8 d) {vars : Nat → BitVec 64}
    {ret : BitVec 64} : Match (frameEnv m0 d 144 [(argA m0, 16)] vars ret) callS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial arg_alias

/-- The stack arguments' bytes are the entry's in a state changed only in `Out`. -/
theorem arg_keep (h : PreOk m0 c) (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) :
    ∀ i < 16, d.dmem.get? (argA m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (argA m0 + BitVec.ofNat 64 i) := by
  intro i hi
  have hA : (argA m0).toNat + 16 ≤ 2 ^ 64 := by
    have e := argA_toNat h
    have := h.args.2
    omega
  have hq : NativeRustcVm.InRange (argA m0) 16 (off (argA m0) i) :=
    NativeRustcVm.Transcript.inRange_off_self hi (by omega)
  refine hs _ fun hO ↦ ?_
  rcases hO with hO | hO | hO
  · exact not_inRange_of_apart h.rowsArg h.rows.2 hA hO hq
  · exact not_inRange_of_apart h.scArg h.sc.2 hA hO hq
  · have hS := noWrap_stackBelow h.st
    have hsb := stackBelow_toNat (m := m0) (n := slotWeightsStack) h.st.1
    have e := argA_toNat h
    rw [inRange_iff' (hS.mono (by omega))] at hO
    have e2 : (argA m0 + BitVec.ofNat 64 i).toNat = (argA m0).toNat + i :=
      NativeRustcVm.Transcript.toNat_off (by omega)
    have hs1 := h.st.1
    rw [e2, hsb] at hO
    omega

/-- The stack's bottom as a number. -/
theorem sb_toNat (h : PreOk m0 c) :
    (stackBelow m0 slotWeightsStack).toNat = (rspOf m0).toNat - slotWeightsStack :=
  stackBelow_toNat h.st.1

/-- The rows and the frame with the return address share no byte. -/
theorem rows_frame_disj (h : PreOk m0 c) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (rowsA m0) rowsN q) :
    ¬ NativeRustcVm.InRange (fbA m0) (144 + 8) q := fun hq' ↦
  not_inRange_of_apart (apart_frame h.rowsS h.st.1 (by rw [stack_eq]; decide)) h.rows.2
    (frame_noWrap h.st (by rw [stack_eq]; decide)) hq hq'

/-- The `Scaled` and the frame with the return address share no byte. -/
theorem sc_frame_disj (h : PreOk m0 c) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (scA m0) scaledBytes q) :
    ¬ NativeRustcVm.InRange (fbA m0) (144 + 8) q := fun hq' ↦
  not_inRange_of_apart (apart_frame h.scS h.st.1 (by rw [stack_eq]; decide)) h.sc.2
    (frame_noWrap h.st (by rw [stack_eq]; decide)) hq hq'

/-- A byte of the frame or the return address is not in the rows. -/
theorem rows_not_frame (h : PreOk m0 c) {o n j : Nat} (hon : o + n ≤ rowsN) (hj : j < 152) :
    ¬ NativeRustcVm.InRange (off (rowsA m0) o) n (off (fbA m0) j) := by
  have hfnw := frame_noWrap h.st (F := 144) (by rw [stack_eq]; decide)
  unfold NativeRustcVm.NoWrap at hfnw
  exact fun hq ↦ rows_frame_disj h (off_in h.rows.2 hon hq) (inRange_off_self hj (by omega))

/-- **The bit weights kept** in a state changed only in `Out`. -/
theorem weights_keep (h : PreOk m0 c) (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) :
    WeightsAt d.dmem (wA m0) c := by
  refine ⟨h.wAt.1, NativeRustcVm.Transcript.bytesAt_congr h.wAt.2 fun i hi ↦ hs _ ?_⟩
  have hl : (c.weights.toList.flatMap NativeRustcVm.ewBytes).length = 25600 := by
    rw [NativeRustcVm.Transcript.length_flatMap_ewBytes, Array.length_toList, h.wAt.1]; rfl
  rw [hl] at hi
  have hw : (wA m0).toNat + 25600 ≤ 2 ^ 64 := h.w.2
  have hq : NativeRustcVm.InRange (wA m0) weightsBytes (wA m0 + BitVec.ofNat 64 i) :=
    inRange_off_self (N := 25600) hi (by omega)
  rintro (hO | hO | hO)
  · exact not_inRange_of_apart (Apart.symm' h.rowsW) h.w.2 h.rows.2 hq hO
  · exact not_inRange_of_apart (Apart.symm' h.scW) h.w.2 h.sc.2 hq hO
  · exact not_inRange_of_apart (Apart.symm' h.wS) h.w.2 (noWrap_stackBelow h.st) hq
      (inRange_mono hO (by omega))

/-- A stack argument's word, loaded from region 1 at `8 i`. -/
theorem load_arg [Labels] (h : PreOk m0 c)
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {i : Nat} (hi : i < 2)
    {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (frameEnv m0 d 144 [(argA m0, 16)] vars ret).load 1 (8 * i) 8 = stackArg m0 i := by
  have hA : (argA m0).toNat + 16 ≤ 2 ^ 64 := by have := argA_toNat h; have := h.args.2; omega
  have e : off (argA m0) (8 * i) = rspOf m0 + BitVec.ofNat 64 (8 + 8 * i) := by
    rw [off, argA, BitVec.add_assoc, BitVec.ofNat_add]
  have hm : NativeRustcVm.Mapped m0.dmem (off (argA m0) (8 * i)) 8 := mapped_off h.args.1 (by omega)
  have hw : NativeRustcVm.WordAt m0.dmem (off (argA m0) (8 * i))
      (UInt64.ofBitVec (stackArg m0 i)) := by
    rw [stackArg, UInt64.ofBitVec_toBitVec, ← e]
    exact NativeRustcVm.wordAt_of_mapped hm
  have hw' : NativeRustcVm.WordAt d.dmem (off (argA m0) (8 * i))
      (UInt64.ofBitVec (stackArg m0 i)) :=
    NativeRustcVm.Transcript.bytesAt_congr hw fun j hj ↦ by
      rw [NativeRustcVm.length_wordBytes] at hj
      rw [NativeRustcVm.Transcript.off_add]
      exact arg_keep h hs _ (by omega)
  rw [load_of_wordAt (env := frameEnv m0 d 144 [(argA m0, 16)] vars ret) (r := 1) (o := 8 * i)
    hw']

/-- **The rows' address**, loaded from the stack arguments. -/
theorem load_rows [Labels] (h : PreOk m0 c)
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {vars : Nat → BitVec 64}
    {ret : BitVec 64} : (frameEnv m0 d 144 [(argA m0, 16)] vars ret).load 1 0 8 = rowsA m0 :=
  load_arg h hs (i := 0) (by decide)

/-- **The `Scaled`'s address**, loaded from the stack arguments. -/
theorem load_scaled [Labels] (h : PreOk m0 c)
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {vars : Nat → BitVec 64}
    {ret : BitVec 64} : (frameEnv m0 d 144 [(argA m0, 16)] vars ret).load 1 8 8 = scA m0 :=
  load_arg h hs (i := 1) (by decide)

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
