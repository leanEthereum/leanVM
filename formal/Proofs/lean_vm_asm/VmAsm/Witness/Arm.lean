module

public import VmAsm.Witness.Arm.Layout
public import VmAsm.Witness.Arm.Caller
import VmAsm.Arm
import NativeRustcVm.WordView

/-!
# Non-vacuity of the AArch64 leanVM verifier contract

The host uses the layout recovered by the linked-ELF checker from the AArch64 bindings library.
The caller supplies a prepared program, one proof byte, a full working area and an aligned stack.
The witness checks placement and the caller's obligations, including the verifier's own entry
checks. It does not assert that the proof byte is accepted as a proof. `theorems_apply` applies the
end theorems to this host and entry state.
-/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm VmAsm.Statement.Arm
open SphincsAsm.Witness (HoldsAt storeBytes holdsAt_storeBytes holdsAt_storeBytes_other)
open NativeRustcVm (wordBytes length_wordsBytes)

private abbrev Buffer := BitVec 64 × List UInt8
private abbrev Range := BitVec 64 × Nat
private def range (b : Buffer) : Range := (b.1, b.2.length)
private def before (r s : Range) : Prop := r.1.toNat + r.2 ≤ s.1.toNat
private instance (r s : Range) : Decidable (before r s) := inferInstanceAs (Decidable (_ ≤ _))

/-- Write each buffer to the data memory. -/
private def load : List Buffer → DataMem
  | [] => {}
  | b :: bs => storeBytes (load bs) b.1 b.2

private theorem load_holds {bs : List Buffer} (horder : (bs.map range).Pairwise before)
    (hfit : ∀ r ∈ bs.map range, r.1.toNat + r.2 ≤ 2 ^ 64) {b : Buffer} (hb : b ∈ bs) :
    HoldsAt (load bs) b.1 b.2 := by
  induction bs with
  | nil => simp at hb
  | cons c rest ih =>
    have hcFit := hfit (range c) List.mem_cons_self
    have hbFit := hfit (range b) (List.mem_map_of_mem hb)
    obtain ⟨hbefore, hrest⟩ := List.pairwise_cons.mp horder
    rcases List.mem_cons.mp hb with rfl | hb
    · exact holdsAt_storeBytes _ _ _ (by change b.1.toNat + b.2.length ≤ _ at hcFit; omega)
    · have hkeep := ih hrest (fun r hr => hfit r (List.mem_cons_of_mem _ hr)) hb
      exact holdsAt_storeBytes_other hkeep hbFit hcFit
        (.inr (hbefore (range b) (List.mem_map_of_mem hb)))

private def tableBuffers : List Buffer :=
  List.ofFn (n := NativeRustcVmArm.tableLabels.length) fun i =>
    (BitVec.ofNat 64 (lay.rodataAddrs.getD i 0), tableBytes NativeRustcVmArm.tableLabels[i])

private theorem tableBuffer_mem (l : Label) (hl : l ∈ NativeRustcVmArm.tableLabels) :
    ((Kraken.label! l).toBitVec, tableBytes l) ∈ tableBuffers := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [tableAddress i hi]
  exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩

private abbrev sp : UInt64 := 0x70000000
private abbrev ctxBuffer : Buffer := (Caller.ctx.toBitVec, Caller.context.flatMap wordBytes)
private abbrev proofBuffer : Buffer := (Caller.areas.proof.toBitVec, Caller.proofBytes)
private abbrev programBuffer : Buffer := (Caller.areas.program.toBitVec, Caller.program.flatMap wordBytes)
private abbrev workBuffer : Buffer := (Caller.areas.work.toBitVec, Caller.work.flatMap wordBytes)
private abbrev stackBuffer : Buffer :=
  (sp.toBitVec - BitVec.ofNat 64 stackSize, List.replicate stackSize 0)

private def callerBuffers : List Buffer := [ctxBuffer, proofBuffer, programBuffer, workBuffer]
private def buffers : List Buffer := tableBuffers ++ callerBuffers ++ [stackBuffer]

private def stackRange : Range := range stackBuffer
private def tableRanges : List Range := tableBuffers.map range
private def callerRanges : List Range := callerBuffers.map range

private theorem callerRanges_eq : callerRanges =
    callerRegions Caller.ctx Caller.areas Caller.proofBytes.length Caller.program.length := by
  simp only [callerRanges, callerBuffers, List.map_cons, List.map_nil, range, length_wordsBytes,
    Caller.context, Caller.work, List.length_replicate]
  rfl

private theorem callerRanges_values : callerRanges =
    [(0x10000000, 80), (0x10001000, 1), (0x10002000, 48), (0x10003000, 801568)] := by
  rw [callerRanges_eq, Caller.programLength]
  rfl

private theorem stackRange_value : stackRange = (0x70000000 - 19344, 19344) := by
  simp only [stackRange, range, List.length_replicate]
  rfl

private theorem ranges_order : (tableRanges ++ callerRanges ++ [stackRange]).Pairwise before := by
  rw [callerRanges_values, stackRange_value]
  decide +kernel

private theorem ranges_fit : ∀ r ∈ tableRanges ++ callerRanges ++ [stackRange],
    r.1.toNat + r.2 ≤ 2 ^ 64 := by
  have h : (tableRanges ++ callerRanges ++ [stackRange]).all
      (fun r => decide (r.1.toNat + r.2 ≤ 2 ^ 64)) = true := by
    rw [callerRanges_values, stackRange_value]
    decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem range_mem_table (l : Label) (hl : l ∈ NativeRustcVmArm.tableLabels) :
    ((Kraken.label! l).toBitVec, (tableBytes l).length) ∈ tableRanges :=
  List.mem_map_of_mem (tableBuffer_mem l hl)

private theorem ranges_from_buffers : buffers.map range = tableRanges ++ callerRanges ++ [stackRange] := by
  simp only [buffers, List.map_append, List.map_cons, List.map_nil, callerRanges, tableRanges, stackRange]

private theorem bytes_at {b : Buffer} (hb : b ∈ buffers) : HoldsAt (load buffers) b.1 b.2 :=
  load_holds (ranges_from_buffers ▸ ranges_order) (ranges_from_buffers ▸ ranges_fit) hb

private theorem in_tables {b : Buffer} (hb : b ∈ tableBuffers) : b ∈ buffers :=
  List.mem_append_left _ (List.mem_append_left _ hb)

private theorem in_caller {b : Buffer} (hb : b ∈ callerBuffers) : b ∈ buffers :=
  List.mem_append_left _ (List.mem_append_right _ hb)

private theorem in_stack : stackBuffer ∈ buffers :=
  List.mem_append_right _ List.mem_cons_self

private def state : MachineData :=
  { regs := { SP := sp, X0 := Caller.ctx, X30 := 0x10000 }, dmem := load buffers }

private theorem caller_entry : NativeVm.Entry.EntryPre state.dmem (ctxOf state) Caller.areas
    Caller.proofBytes Caller.program Caller.pubWords :=
  Caller.entry (bytes_at (in_caller (b := ctxBuffer) List.mem_cons_self))
    (bytes_at (in_caller (b := proofBuffer) (List.mem_cons_of_mem _ List.mem_cons_self)))
    (bytes_at (in_caller (b := programBuffer)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (bytes_at (in_caller (b := workBuffer)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

private theorem stack_ok : StackOk state stackSize := by
  refine ⟨by decide, by decide, fun i hi => ?_⟩
  have h := bytes_at in_stack i (List.length_replicate ▸ hi)
  change ((load buffers).get? (stackBuffer.1 + BitVec.ofNat 64 i)).isSome
  rw [h]; rfl

private theorem state_ret_outside (j : Nat) : retOf state ≠ Host.addrOf j := by
  intro h
  have heq := congrArg (fun x : Int64 => x.toBitVec.toNat) h
  have hret : (retOf state).toBitVec.toNat = 0x10000 := by decide
  rw [hret] at heq
  have hbound := addrLowerBound j
  omega

private theorem tables_readable (l : Label) (hl : l ∈ NativeRustcVmArm.tableLabels) :
    ReadOnlyBuf state.dmem (Kraken.label! l).toBitVec (tableBytes l) state := by
  have hr := range_mem_table l hl
  have hr' := List.mem_append_left [stackRange] (List.mem_append_left callerRanges hr)
  have hbefore := (List.pairwise_append.mp ranges_order).2.2 _
    (List.mem_append_left callerRanges hr) stackRange List.mem_cons_self
  exact ⟨bytes_at (in_tables (tableBuffer_mem l hl)), ranges_fit _ hr', .inl hbefore⟩

private theorem caller_apart {r : Range}
    (hr : r ∈ callerRegions (ctxOf state) Caller.areas Caller.proofBytes.length Caller.program.length) :
    Apart r.1 r.2 (stackBottom state stackSize) stackSize ∧
      ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2 := by
  change r ∈ callerRegions Caller.ctx Caller.areas Caller.proofBytes.length Caller.program.length at hr
  rw [← callerRanges_eq] at hr
  have h := List.pairwise_append.mp ranges_order
  refine ⟨.inl (h.2.2 r (List.mem_append_right tableRanges hr) stackRange List.mem_cons_self), ?_⟩
  intro t ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
  exact .inr ((List.pairwise_append.mp h.1).2.2 _ (range_mem_table l hl) r hr)

/-- The placed verifier has a concrete entry satisfying all its caller obligations and entry checks. -/
public theorem hypotheses_hold_together :
    AllPlaced ∧ ∃ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
      (a : NativeVm.Entry.Areas) (s : MachineData),
      (NativeVm.Entry.EntryPre s.dmem (ctxOf s) a bytes (NativeVm.Model.prepare bytecode) pub ∧
        bytecode.length < 2 ^ 64 ∧
        StackOk s stackSize ∧
        (∀ F ∈ vmFunctions, ∀ k, Placed F.2 k → ∀ j < F.2.length, retOf s ≠ Host.addrOf (k + j)) ∧
        (∀ l ∈ NativeRustcVmArm.tableLabels, ReadOnlyBuf s.dmem (Kraken.label! l).toBitVec (tableBytes l) s) ∧
        (∀ r ∈ callerRegions (ctxOf s) a bytes.length (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
          Apart r.1 r.2 (stackBottom s stackSize) stackSize ∧ ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2)) ∧
      NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
      NativeVm.Entry.AreasOk a bytes.length :=
  ⟨allPlaced, Caller.proofBytes, Caller.bytecode, Caller.pubWords, Caller.areas, state,
    ⟨caller_entry, by decide, stack_ok, (fun _ _ k _ j _ => state_ret_outside (k + j)),
      tables_readable, (fun _ hr _ => caller_apart hr)⟩, Caller.entryChecks⟩

/-- **The theorems of `VmAsm.Arm.theorems_hold` apply on the witness.** Each field of the end
statement is applied to the placement and the entry state of `hypotheses_hold_together`, so its
hypothesis list is the one the theorems take, and each conclusion holds there. -/
public theorem theorems_apply : True := by
  obtain ⟨hP, bytes, bytecode, pub, a, s, ⟨h1, h2, h3, h4, h5, h6⟩, -, -⟩ := hypotheses_hold_together
  have t := VmAsm.Arm.theorems_hold
  have _ : Eventually (step1 Host.exe) _ _ := t.verifyCorrect hP bytes bytecode pub a s h1 h2 h3 h4 h5 h6
  have ⟨_, _⟩ := t.verifyConfined hP bytes bytecode pub a s h1 h2 h3 h4 h5 h6
  trivial

end VmAsm.Witness.Arm
