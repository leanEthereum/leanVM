module

public import ProverX64V3Clmul.Mle.MleEval.Head
public import ProverX64V3Clmul.Mle.FoldLadder.Contract
public import ProverX64V3Clmul.Mle.FillTab.Mid
public import ProverX64V3Clmul.Mle.EqTab.Proof
public import ProverX64V3Clmul.Field.Powers.Facts
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Mle.FillTab.Bridge
public import ProverAsm.Runtime.DispatchRt

/-!
# `mle_eval`'s runtime bookkeeping

What the paths share about the runtime and the frame:

- `Area.below`: a region of the entry (`FoldLadder.Area`: data memory, off the stack, none of the
  runtime's, apart from its GOT) is one of a callee's below the frame, after a run that gives the
  runtime none of it.
- `apart_handed`: a block `malloc` hands out is apart from bytes mapped at its call and not the
  runtime's.
- `frame_writes`: the frame's own writes, below the entry's RSP, keep the runtime's state.
- `live_of_pos`: with every live block of a byte (`LivePos`), a callee's live blocks of a byte
  that are no scratch line are the old blocks that are none of the scratches' blocks.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FoldLadder (Area)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_sub_of)

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G : BitVec 64 → Prop} {m0 m : MachineData}

/-- **An entry's region is a callee's**, `d` bytes below the entry's RSP with `T` bytes of stack,
after a run from the entry that gives the runtime none of it. -/
theorem Area.below {S T d : Nat} {a : BitVec 64} {n : Nat} (h : Area S σ m0 a n) (hS : S ≤ (rspOf m0).toNat)
    (hf : Frame rt σ σ' W G m0 m) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 d) (hT : T + d ≤ S)
    (hG : ∀ i < n, ¬ G (a + BitVec.ofNat 64 i)) : Area T σ' m a n := by
  obtain ⟨hm, hnw, hap, hga, hown⟩ := h
  have hrd : (rspOf m).toNat = (rspOf m0).toNat - d := by rw [hr, toNat_sub_of (by omega)]
  refine ⟨fun i hi ↦ KeccakGkr.Frame.kept_at hf (hm i hi) (hown i hi) (hG i hi), hnw, ?_, hga, fun i hi ↦
    FillTab.Frame.not_own hf (hm i hi) (hown i hi) (hG i hi)⟩
  unfold Apart at hap ⊢
  rw [toNat_sub_of (by omega)] at hap
  rw [toNat_sub_of (by omega), hrd]
  omega

omit [Kraken.Labels] in
/-- Apartness of a region's bytes from offset `o`. -/
theorem Apart.sub_left {a b : BitVec 64} {n N o : Nat} (h : Apart a n b N) (hnw : NoWrap a n) (ho : o ≤ n) :
    Apart (a + BitVec.ofNat 64 o) (n - o) b N := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  have := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem Apart.sub_right {a b : BitVec 64} {n N o : Nat} (h : Apart b N a n) (hnw : NoWrap a n) (ho : o ≤ n) :
    Apart b N (a + BitVec.ofNat 64 o) (n - o) := by
  have := Apart.sub_left (by unfold Apart at h ⊢; omega) hnw ho (b := b) (N := N)
  unfold Apart at this ⊢; omega

/-- The first `n'` bytes of a region. -/
theorem Area.take {S : Nat} {a : BitVec 64} {n n' : Nat} (h : Area S σ m0 a n) (hn : n' ≤ n) :
    Area S σ m0 a n' := by
  obtain ⟨hm, hnw, hap, hga, hown⟩ := h
  refine ⟨fun i hi ↦ hm i (by omega), by unfold NoWrap at *; omega, by unfold Apart at *; omega,
    fun l hl i hi hin ↦ hga l hl i hi (by unfold InRange at *; omega), fun i hi ↦ hown i (by omega)⟩

/-- The bytes of a region from offset `o`. -/
theorem Area.sub {S : Nat} {a : BitVec 64} {n o : Nat} (h : Area S σ m0 a n) (hon : o ≤ n) :
    Area S σ m0 (a + BitVec.ofNat 64 o) (n - o) := by
  obtain ⟨hm, hnw, hap, hga, hown⟩ := h
  refine ⟨fun i hi ↦ ?_, ?_, Apart.sub_right hap hnw hon, fun l hl i hi hin ↦ ?_, fun i hi ↦ ?_⟩
  · rw [FillDbl.addr_ofNat_add]; exact hm _ (by omega)
  · unfold NoWrap at hnw ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · refine hga l hl i hi ?_
    obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Mle.EqTabSer.eq_add_of_inRange hin
    rw [he, FillDbl.addr_ofNat_add]
    exact FillTab.inRange_add_of_lt (by omega)
  · rw [FillDbl.addr_ofNat_add]; exact hown _ (by omega)

/-- **A block `malloc` hands out is apart** from `n` bytes mapped at its call, none of the runtime's. -/
theorem apart_handed {S : Nat} {σ1 : RtState} {m1 m2 : MachineData} {buf a : BitVec 64} {N n : Nat}
    (hh : Handed S σ σ1 (fun _ ↦ False) m1 m2 buf N) (hN : 0 < N) (hn : 0 < n)
    (hm : ∀ j < n, (m1.dmem.get? (a + BitVec.ofNat 64 j)).isSome)
    (ho : ∀ j < n, ¬ σ.own (a + BitVec.ofNat 64 j)) : Apart buf N a n :=
  ProverX64V3Clmul.Field.Powers.apart_of_ne hN hn hh.2.1 fun _ hi j hj ↦
    ProverX64V3Clmul.Field.Powers.handed_ne hh (hm j hj) (ho j hj) hi

set_option linter.unusedSectionVars false in
/-- The bytes of a block `malloc` hands out are off its caller's stack. -/
theorem apart_handed_stack {S : Nat} {σ1 : RtState} {m1 m2 : MachineData} {buf : BitVec 64} {N : Nat}
    (hh : Handed S σ σ1 (fun _ ↦ False) m1 m2 buf N) (hN : 0 < N) (hS : S ≤ (rspOf m1).toNat)
    (hR : (rspOf m1).toNat + 8 ≤ 2 ^ 64) :
    Apart (rspOf m1 - BitVec.ofNat 64 S) (S + 8) buf N := by
  have hnw : buf.toNat + N ≤ 2 ^ 64 := hh.2.1
  refine ProverX64V3Clmul.Field.Powers.apart_of_ne (by omega) hN
    (by unfold NoWrap; rw [toNat_sub_of hS]; omega) fun i hi j hj he ↦ (hh.2.2 j hj).2.2 ?_
  rw [← he]
  unfold scratchRet InRange
  rw [show rspOf m1 - BitVec.ofNat 64 S + BitVec.ofNat 64 i - (rspOf m1 - BitVec.ofNat 64 S) =
    BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
  omega

/-- **The caller's writes in its frame keep the runtime's state**: from the entry `m0`, with `S`
bytes of stack below its RSP, a run that changes only bytes of the frame (`F` the `n` bytes from
`rspOf m0 - d`, `n ≤ d ≤ S`). -/
theorem frame_writes {S d n : Nat} (h : RtPre rt S σ m0) (hk : Kept m0.dmem m.dmem)
    (hs : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 d) n)) (hnd : n ≤ d)
    (hdS : d ≤ S) : Frame rt σ σ (scratch m0 S) (fun _ ↦ False) m0 m := by
  obtain ⟨⟨hS, hR, -⟩, hinv, hla, hsc, hgs, hgo⟩ := h
  have hF : (rspOf m0 - BitVec.ofNat 64 d).toNat = (rspOf m0).toNat - d := toNat_sub_of (by omega)
  have hin : ∀ q, InRange (rspOf m0 - BitVec.ofNat 64 d) n q → scratch m0 S q := fun q hq ↦ by
    unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of hS]; omega), toNat_sub_of hS]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega), hF] at hq
    omega
  refine (EqTab.frame_of_rtAt ⟨hinv, hla, hgs⟩ hk hs (fun q hq ↦ hsc q
      (Trace.scratchRet_of_scratch (hin q hq))) fun l hl i hi hq ↦
    hgo l hl i hi (Trace.scratchRet_of_scratch (hin _ hq))).mono (fun q hq ↦ hin q hq) fun _ h ↦ h

omit [Kraken.Labels] in
/-- **The caller's writes in its frame leave the hole alone**: the frame, as in `frame_writes`, is
mapped at the entry. -/
theorem hole_writes {S d n : Nat} (h : StackOk m0 S)
    (hs : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 d) n)) (hnd : n ≤ d)
    (hdS : d ≤ S) : HoleKept m0 m :=
  HoleKept.of_sameOutside hs fun _ hq ↦ h.isSome_of_scratch hdS (by unfold scratch InRange at *; omega)

/-- Every live block has a byte. -/
@[expose] def LivePos (σ : RtState) : Prop := ∀ b ∈ σ.live, 0 < b.2

omit [Kraken.Labels] in
/-- The runtime's live blocks are data memory of at least one byte (`LiveMapped`), so each has a byte. -/
theorem livePos_of_liveMapped {σ : RtState} {d : DataMem} (h : LiveMapped σ d) : LivePos σ :=
  fun b hb ↦ (h b hb).2.2.2.2.1

omit [Kraken.Labels] in
/-- **The live blocks kept**, with every live block of a byte (`LivePos`): a callee keeping the
live blocks of a byte that are no scratch line keeps those that are none of the scratches'
blocks (`DispatchRt`'s form). -/
theorem live_of_pos {σ σ' : RtState} {T : Nat} {sc : ProverAsm.Statement.Commit.X64.Scratches}
    (hp : LivePos σ)
    (h : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∈ σ'.live) :
    ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∈ σ'.live := fun b hb hn ↦
  h b hb (hp b hb) fun i hi he ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩)

end

end ProverX64V3Clmul.Mle.MleEval
