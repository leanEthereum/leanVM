module

public import VmAsm.Witness.X64.Layout
import VmAsm.X64
import NativeRustcVm.WordView
import SphincsAsm.Witness.Mem

/-!
# Non-vacuity witness for the x86-64 linked-ELF statement

One `Host` from the linked verifier layout places every function, and one entry state meets every
premise of `VerifyCorrect` with the count and address checks enabled. This does not exhibit an accepting proof.
`theorems_apply` applies the end theorems to this host and entry state.
-/

namespace VmAsm.Witness.X64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open VmAsm.Statement VmAsm.Statement.X64 VmAsm.Statement.BinaryX64
open NativeVm.Transcript (wd Fits Disj)
open NativeRustcVm (wordView wordView_of_wordsAt toBitVec_wd length_wordsBytes)
open LeanVM.Protocol.KeccakHash (wordBytes)
open SphincsAsm.Witness (HoldsAt storeBytes holdsAt_storeBytes holdsAt_storeBytes_other)

/-- The host constructed by the linked-ELF statement at the extracted layout. -/
public instance host : Host := mkX64Host vmX64ElfSpec lay lay_structuralOk

private theorem placement :
    AllPlaced ∧
      (∀ j (hj : j < vmX64ElfSpec.rodataSecs.length),
        Kraken.label! vmX64ElfSpec.rodataSecs[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
      (∀ l a, lay.lookupGot l = some a → Kraken.label! (gotLabel l) = Int64.ofNat a) :=
  X64ElfLayout.structuralOk_layout vmX64ElfSpec lay lay_structuralOk

private def ctx : UInt64 := 0x10000000
private def rsp : UInt64 := 0x70000008
private def ret : Int64 := 0x12345678
private def areas : NativeVm.Entry.Areas := ⟨0, 0x10001000, 0x10002000, workWords.toUInt64⟩
private def pub : Vector UInt64 4 := Vector.replicate 4 0
private def words : List UInt64 := NativeVm.Model.prepare []

private theorem wordsLen : words.length = 5 := by
  simp [words, NativeVm.Model.prepare, NativeVm.Model.chunksOf]

private def contextWords : List UInt64 :=
  [areas.proof, 0, areas.program, words.length.toUInt64, 0, 0, 0, 0, areas.work, areas.workCount]

private abbrev Segment := BitVec 64 × List UInt8
private abbrev Span := BitVec 64 × Nat
private def span (x : Segment) : Span := (x.1, x.2.length)
private def separate (x y : Span) : Prop := Apart x.1 x.2 y.1 y.2
private instance (x y : Span) : Decidable (separate x y) :=
  inferInstanceAs (Decidable (_ ≤ _ ∨ _ ≤ _))

private def stackStart : BitVec 64 := rsp.toBitVec - BitVec.ofNat 64 leanvmStackSizeX64
private def retBytes : List UInt8 := wordBytes (UInt64.ofBitVec ret.toBitVec)
private def stack : Segment := (stackStart, List.replicate leanvmStackSizeX64 0 ++ retBytes)
private def context : Segment := (ctx.toBitVec, contextWords.flatMap wordBytes)
private def program : Segment := (areas.program.toBitVec, words.flatMap wordBytes)
private def work : Segment := (areas.work.toBitVec, List.replicate (8 * workWords) 0)

private def tables : List Segment :=
  vmX64ElfSpec.rodataSecs.zipWith (fun t a => ((Int64.ofNat a).toBitVec, t.2)) lay.rodataAddrs

private def gotSymbols : List Label := ["memcpy", "memset"]
private def slot (l : Label) : BitVec 64 := (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec
private def slotBytes (l : Label) : List UInt8 := Int.toBytes 8 (Kraken.label! l).toBitVec.toInt
private def got : List Segment := gotSymbols.map fun l => (slot l, slotBytes l)

private theorem slot_eq {l : Label} (hl : l ∈ gotSymbols) : gotAddr l = slot l := by
  have h : lay.lookupGot l = some ((lay.lookupGot l).getD 0) := by
    simp only [gotSymbols, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  exact congrArg Int64.toBitVec (placement.2.2 l _ h)

private theorem table_segment {l : Label} (hl : l ∈ NativeRustcVmX64.tableLabels) :
    ((Kraken.label! l).toBitVec, tableBytes l) ∈ tables := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
  have ht : vmX64ElfSpec.rodataSecs.length = NativeRustcVmX64.tableLabels.length := by
    simp [vmX64ElfSpec]
  have ha : lay.rodataAddrs.length = NativeRustcVmX64.tableLabels.length := by decide
  have hlabel := placement.2.1 j (by omega : j < vmX64ElfSpec.rodataSecs.length)
  have he : vmX64ElfSpec.rodataSecs[j]'(by omega) =
      (NativeRustcVmX64.tableLabels[j], tableBytes NativeRustcVmX64.tableLabels[j]) := by
    simp [vmX64ElfSpec]
  rw [he] at hlabel
  apply List.mem_iff_getElem.mpr
  refine ⟨j, by simp only [tables, List.length_zipWith, ht, ha]; omega, ?_⟩
  simp only [tables, List.getElem_zipWith, he, hlabel]
  simp [List.getD, show j < lay.rodataAddrs.length by omega]

private theorem table_spans {r : Span} (hr : r ∈ tableRegions) : r ∈ tables.map span := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
  exact List.mem_map_of_mem (f := span) (table_segment hl)

private def caller : List Segment := [context, program, work]
private def regions : List Segment := (got ++ tables) ++ (stack :: caller)

private theorem span_stack : span stack = (stackStart, leanvmStackSizeX64 + retAddrSize) := by
  simp [span, stack, retBytes, NativeRustcVm.length_wordBytes]

private theorem span_got : got.map span = gotSymbols.map (fun l => (slot l, 8)) := by
  simp [got, span, slotBytes, Function.comp_def, Int.toBytes_length]

private theorem span_caller : caller.map span =
    [(ctx.toBitVec, 8 * ctxWords), (areas.program.toBitVec, 8 * words.length),
      (areas.work.toBitVec, 8 * areas.workCount.toNat)] := by
  simp only [caller, List.map_cons, List.map_nil, span, context, program, work,
    length_wordsBytes, List.length_replicate]
  rfl

private theorem spans_eq : regions.map span =
    (gotSymbols.map (fun l => (slot l, 8)) ++ tables.map span) ++
      ((stackStart, leanvmStackSizeX64 + retAddrSize) :: caller.map span) := by
  simp only [regions, List.map_append, List.map_cons, span_got, span_stack]

private theorem separated : (regions.map span).Pairwise separate := by
  rw [spans_eq, span_caller, wordsLen]
  decide +kernel

private theorem bounded : (regions.map span).all (fun (a, n) => decide (a.toNat + n ≤ 2 ^ 64)) = true := by
  rw [spans_eq, span_caller, wordsLen]
  decide +kernel

private def storeRegions : List Segment → DataMem
  | [] => {}
  | x :: xs => storeBytes (storeRegions xs) x.1 x.2

/-- A non-wrapping, pairwise disjoint family of stores leaves every payload readable. -/
private theorem holdsAt_storeRegions {rs : List Segment}
    (hb : ∀ x ∈ rs, NoWrap x.1 x.2.length) (hd : (rs.map span).Pairwise separate)
    {x : Segment} (hx : x ∈ rs) : HoldsAt (storeRegions rs) x.1 x.2 := by
  induction rs with
  | nil => cases hx
  | cons y ys ih =>
    have hy := hb y List.mem_cons_self
    have hb' : ∀ z ∈ ys, NoWrap z.1 z.2.length :=
      fun z hz => hb z (List.mem_cons_of_mem _ hz)
    have ⟨hsep, htail⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact holdsAt_storeBytes _ _ _ (by unfold NoWrap at hy; omega)
    · have hxy := hsep (span x) (List.mem_map_of_mem hx')
      exact holdsAt_storeBytes_other (ih hb' htail hx') (hb' _ hx') hy
        (by exact Or.symm hxy)

private def memory : DataMem := storeRegions regions
private def state : MachineData := { regs := { rsp := rsp, rdi := ctx }, dmem := memory }

private theorem inBounds {x : Segment} (hx : x ∈ regions) : x.1.toNat + x.2.length ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp bounded (span x) (List.mem_map_of_mem hx))

private theorem inMemory {x : Segment} (hx : x ∈ regions) : HoldsAt memory x.1 x.2 :=
  holdsAt_storeRegions (fun _ hy => inBounds hy) separated hx

private theorem ctxAt : NativeVm.Entry.ContextAt memory ctx areas [] words pub := by
  have hctx : NativeRustcVm.WordsAt memory ctx.toBitVec contextWords :=
    inMemory (x := context) (by simp [regions, caller])
  have readCtx (i : Nat) (hi : i < contextWords.length) :
      wordView memory (wd ctx i) = some contextWords[i] := wordView_of_wordsAt hctx hi
  refine ⟨?_, readCtx 0 (by decide), readCtx 1 (by decide), readCtx 2 (by decide),
    readCtx 3 (by decide), ?_, readCtx 8 (by decide), readCtx 9 (by decide),
    by decide, by rw [wordsLen]; decide, by unfold Fits; decide, by decide, by decide⟩
  · intro k hk
    rw [readCtx k (by simpa [contextWords, NativeVm.Entry.ctxWords] using hk)]
    rfl
  · intro i hi
    rw [readCtx (4 + i) (by simp [contextWords]; omega)]
    have hz : pub[i] = 0 := by simp [pub]
    rw [hz]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rfl

private theorem entry : NativeVm.Entry.EntryPre memory ctx areas [] words pub := by
  have hprog : NativeRustcVm.WordsAt memory areas.program.toBitVec words :=
    inMemory (x := program) (by simp [regions, caller])
  have hwork := inMemory (x := work) (by simp [regions, caller])
  refine ⟨ctxAt, fun i h => (Nat.not_lt_zero i h).elim, fun _ hi => wordView_of_wordsAt hprog hi,
    ?_, by decide, by unfold Fits; rw [wordsLen]; decide, by unfold Fits; decide, by simp,
    by unfold Disj; rw [wordsLen]; decide, by unfold Disj; decide, by simp,
    by unfold Disj; rw [wordsLen]; decide⟩
  intro k hk
  have hword : NativeRustcVm.WordAt memory (wd areas.work k).toBitVec 0 := by
    rw [toBitVec_wd]
    intro i hi
    have hi' : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
    have hk' : k < workWords := hk
    change memory.get? (work.1 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i) = _
    have hwlen : 8 * k + i < (List.replicate (8 * workWords) (0 : UInt8)).length := by
      rw [List.length_replicate]
      omega
    rw [NativeRustcVm.addr_add_add, hwork (8 * k + i) hwlen]
    have hzero : (NativeRustcVm.wordBytes 0)[i] = 0 := by
      simp only [show NativeRustcVm.wordBytes 0 = List.replicate 8 0 by decide,
        List.getElem_replicate]
    exact congrArg some (Eq.trans (List.getElem_replicate hwlen) hzero.symm)
  rw [hword.wordView]
  rfl

private theorem stack_at : HoldsAt memory stackStart stack.2 :=
  inMemory (x := stack) (by simp [regions])

private theorem stackOk : StackOk state leanvmStackSizeX64 := by
  refine ⟨by change leanvmStackSizeX64 ≤ rsp.toNat; decide,
    by change rsp.toNat + 8 ≤ 2 ^ 64; decide, fun i hi => ?_⟩
  have hlen : stack.2.length = leanvmStackSizeX64 + 8 := congrArg Prod.snd span_stack
  have h := stack_at i (by rwa [hlen])
  change (memory.get? (stackStart + BitVec.ofNat 64 i)).isSome
  rw [h]
  rfl

private theorem ret_at : BytesAt state.dmem (rspOf state) retBytes := by
  have hs : NativeRustcVm.BytesAt memory stackStart
      (List.replicate leanvmStackSizeX64 0 ++ retBytes) := stack_at
  have h := hs.right
  rw [List.length_replicate] at h
  exact h

private theorem caller_span {r : Span}
    (hr : r ∈ callerRegions ctx areas 0 words.length) (hp : 0 < r.2) :
    r ∈ caller.map span := by
  rw [span_caller]
  simp only [callerRegions, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with h | rfl | h | h
  · exact Or.inl h
  · exact (Nat.not_lt_zero _ hp).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem got_caller {r : Span} (hr : r ∈ callerRegions ctx areas 0 words.length)
    (l : Label) (hl : l ∈ gotSymbols) : separate (slot l, 8) r := by
  have pair := separated
  rw [spans_eq] at pair
  by_cases hp : 0 < r.2
  · exact (List.pairwise_append.mp pair).2.2 _
      (List.mem_append_left _ (List.mem_map_of_mem hl)) _
      (List.mem_cons_of_mem _ (caller_span hr hp))
  · simp only [callerRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hp (by decide)).elim
    · exact Or.inr (Nat.zero_le _)
    · exact (hp (by rw [wordsLen]; decide)).elim
    · exact (hp (by decide)).elim

private theorem pre :
    (NativeVm.Entry.EntryPre state.dmem (ctxOf state) areas ([] : List UInt8)
        (NativeVm.Model.prepare ([] : List UInt64)) pub ∧
     ([] : List UInt64).length < 2 ^ 64 ∧
     StackOk state leanvmStackSizeX64 ∧
     BytesAt state.dmem (rspOf state)
       (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ret.toBitVec)) ∧
     (∀ l ∈ NativeRustcVmX64.tableLabels, ReadOnlyBuf state.dmem (Kraken.label! l).toBitVec (tableBytes l) state) ∧
     (∀ r ∈ callerRegions (ctxOf state) areas ([] : List UInt8).length
         (NativeVm.Model.prepare ([] : List UInt64)).length, 0 < r.2 →
       Apart r.1 r.2 (stackBottom state leanvmStackSizeX64) (leanvmStackSizeX64 + retAddrSize) ∧
         ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2) ∧
     GotAt state leanvmStackSizeX64
       (callerRegions (ctxOf state) areas ([] : List UInt8).length
         (NativeVm.Model.prepare ([] : List UInt64)).length ++ tableRegions)
       ["memcpy", "memset"]) := by
  have pair := separated
  rw [spans_eq] at pair
  have ⟨left, right, cross⟩ := List.pairwise_append.mp pair
  have ⟨gotPair, _, gotTables⟩ := List.pairwise_append.mp left
  have stackCaller := (List.pairwise_cons.mp right).1
  refine ⟨entry, by decide, stackOk, ret_at, ?_, ?_, ?_⟩
  · intro l hl
    have ht := table_segment hl
    have hm := table_spans (List.mem_map_of_mem (f := fun l => ((Kraken.label! l).toBitVec, (tableBytes l).length)) hl)
    have hmem := List.mem_append_left (stack :: caller) (List.mem_append_right got ht)
    refine ⟨inMemory hmem, inBounds hmem, ?_⟩
    exact cross _ (List.mem_append_right _ hm) (stackStart, leanvmStackSizeX64 + retAddrSize)
      List.mem_cons_self
  · intro r hr hp
    have hr' := caller_span hr hp
    exact ⟨Or.symm (stackCaller r hr'), fun t ht =>
      Or.symm (cross t (List.mem_append_right _ (table_spans ht)) r
        (List.mem_cons_of_mem _ hr'))⟩
  · refine ⟨?_, ?_⟩
    · intro l hl
      have hl' : l ∈ gotSymbols := hl
      have hg := List.mem_map_of_mem (f := fun l => (slot l, slotBytes l)) hl'
      have hr := List.mem_append_left (stack :: caller) (List.mem_append_left tables hg)
      have hspan := List.mem_map_of_mem (f := fun l => (slot l, 8)) hl'
      have hn := inBounds hr
      rw [slot_eq hl']
      refine ⟨inMemory hr, ?_, ?_, ?_⟩
      · simpa only [NoWrap, slotBytes, Int.toBytes_length] using hn
      · exact cross _ (List.mem_append_left _ hspan)
          (stackStart, leanvmStackSizeX64 + retAddrSize) List.mem_cons_self
      · intro r h
        rcases List.mem_append.mp h with h | h
        · exact got_caller h l hl'
        · exact gotTables _ hspan _ (table_spans h)
    · change gotSymbols.Pairwise _
      refine List.Pairwise.imp_of_mem (fun ha hb hab => ?_) (List.pairwise_map.mp gotPair)
      simpa only [separate, slot_eq ha, slot_eq hb] using hab

/-- A single host and entry state meet all x86-64 verifier assumptions, including the verifier's
own size and address checks. The empty proof is not asserted to verify. -/
public theorem hypotheses_hold_together :
    AllPlaced ∧ ∃ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
      (a : NativeVm.Entry.Areas) (s : MachineData) (retAddr : Int64),
      (NativeVm.Entry.EntryPre s.dmem (ctxOf s) a bytes (NativeVm.Model.prepare bytecode) pub ∧
       bytecode.length < 2 ^ 64 ∧
       StackOk s leanvmStackSizeX64 ∧
       BytesAt s.dmem (rspOf s)
         (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
       (∀ l ∈ NativeRustcVmX64.tableLabels, ReadOnlyBuf s.dmem (Kraken.label! l).toBitVec (tableBytes l) s) ∧
       (∀ r ∈ callerRegions (ctxOf s) a bytes.length
           (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
         Apart r.1 r.2 (stackBottom s leanvmStackSizeX64) (leanvmStackSizeX64 + retAddrSize) ∧
           ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2) ∧
       GotAt s leanvmStackSizeX64
         (callerRegions (ctxOf s) a bytes.length (NativeVm.Model.prepare bytecode).length ++ tableRegions)
         ["memcpy", "memset"]) ∧
      NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
      NativeVm.Entry.AreasOk a bytes.length :=
  ⟨placement.1, [], [], pub, areas, state, ret, pre,
    by change NativeVm.Entry.CountsOk areas 0 words.length
       unfold NativeVm.Entry.CountsOk
       rw [wordsLen]
       decide,
    by unfold NativeVm.Entry.AreasOk; decide⟩

/-- **The theorems of `VmAsm.X64.theorems_hold` apply on the witness.** Each field of the end
statement is applied to the placement and the entry state of `hypotheses_hold_together`, so its
hypothesis list is the one the theorems take, and each conclusion holds there. -/
public theorem theorems_apply : True := by
  obtain ⟨hP, bytes, bytecode, pub, a, s, r, ⟨h1, h2, h3, h4, h5, h6, h7⟩, -, -⟩ :=
    hypotheses_hold_together
  have t := VmAsm.X64.theorems_hold
  have _ : Eventually (step1 Host.exe) _ _ :=
    t.verifyCorrect hP bytes bytecode pub a s r h1 h2 h3 h4 h5 h6 h7
  have ⟨_, _⟩ := t.verifyConfined hP bytes bytecode pub a s r h1 h2 h3 h4 h5 h6 h7
  trivial

end VmAsm.Witness.X64

/-- info: 'VmAsm.Witness.X64.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.Witness.X64.hypotheses_hold_together

/-- info: 'VmAsm.Witness.X64.theorems_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.Witness.X64.theorems_apply
