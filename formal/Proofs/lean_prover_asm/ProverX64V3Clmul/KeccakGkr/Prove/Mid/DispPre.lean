module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispEnter
public import ProverAsm.Runtime.FirstDispatch

/-!
# A dispatch's call entry and end: the runtime, the stack and the run's blocks (x86-64)

At `drain`'s or the trampoline's entry `m` (RSP `8` into the frame's region), memory changed from
the head's `d0` only as the publication changes it (`PubKeep`), for any site `K`:

- `pubW_off`: a byte the publication may change (`IN_TASK`, the frame, the pool's memory, the
  callees' stack below the frame) is not the runtime's and holds no GOT slot;
- `PubKeep.rtAt`, `PubKeep.tls`: the runtime's state and the workers' scratches, from the head's;
- `stack_entry`: the callee's `S` bytes and return address are the call's stack, below the frame's
  region's `16`;
- `capBl_byte`: a byte of a `Vec`'s first entries is a byte of its block.

After the dispatch (`AtDone`): `notDispW_block`, a byte of a block of the run is none of the
dispatch's writes; `apart_new`, a new block is apart from the head's; `AtDone.block_get`, a byte of
a block of the head's run keeps its value.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Mle.FillTab (Disp)

public section

/-- A byte in `n` bytes of a `capBl` block of `size`-byte entries, `len ≤ cap` of them, is in the
block. -/
theorem capBl_byte {a cap : BitVec 64} {size len : Nat} (hl : len ≤ cap.toNat) {p : BitVec 64}
    {n : Nat} (hn : n ≤ size * len) (hp : InRange a n p) :
    ∃ b ∈ capBl a cap size, InRange b.1 b.2 p := by
  unfold capBl
  by_cases h0 : cap = 0
  · subst h0
    have hl0 : len = 0 := by simpa using hl
    subst hl0
    unfold InRange at hp
    omega
  · simp only [h0, ↓reduceIte, List.mem_singleton, exists_eq_left]
    unfold InRange at hp ⊢
    have : size * len ≤ size * cap.toNat := Nat.mul_le_mul_left _ hl
    omega

end

public section

variable [Host] {c : Call} {K : DispSite} {sl : List (Nat × Nat × DVal)}
  {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
  {σc : RtState} {d0 : MachineData} {m : DataMem}

/-- **A byte the publication may change** is not the runtime's and holds no GOT slot. -/
theorem pubW_off (he : Entry c) (hr : RunAt c lines bl sp σc d0) {q : BitVec 64}
    (hq : q = c.X.it ∨ InRange c.base 2016 q ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨
      InRange c.lo (c.S - 8) q) : ¬σc.own q ∧ GotApart q 1 := by
  rcases hq with hq | hq | hq | hq
  · exact hr.disp.own_W (.inr (.inl (by subst hq; unfold InRange; simp)))
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    have := frame_off he hr (he.frame_stack hj)
    exact ⟨this.1, this.2.1⟩
  · exact hr.disp.own_W (.inl hq)
  · have := frame_off he hr (he.out_stack hq).1
    exact ⟨this.1, this.2.1⟩

/-- **The runtime's state at the call's entry.** -/
theorem PubKeep.rtAt (he : Entry c) (hr : RunAt c lines bl sp σc d0) (hk : PubKeep K c sl d0 m) :
    RtAt c.rt σc m :=
  ProverX64V3Clmul.Runtime.RtAt.of_same ⟨hr.frame.2.1, hr.frame.2.2.1, hr.frame.2.2.2.2.2⟩ hk.kept hk.same
    (fun _ hq ↦ (pubW_off he hr hq).1) fun l hl i hi hq ↦
      (pubW_off he hr hq).2 l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)

/-- **The workers' scratches at the call's entry.** -/
theorem PubKeep.tls (he : Entry c) (hr : RunAt c lines bl sp σc d0) (hk : PubKeep K c sl d0 m) :
    TlsScratch σc c.X.T c.X.tbs c.X.off lines m := by
  refine fun i hi ↦ ⟨(hr.disp.tls i hi).1.of_sameOutside hk.kept hk.same fun j hj _ ↦ ?_,
    (hr.disp.tls i hi).2.1, (hr.disp.tls i hi).2.2.1, (hr.disp.tls i hi).2.2.2⟩
  intro hW
  have hq : InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes
      (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := inRange_of_lt _ hj
  generalize scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j = q at hq hW
  have hsh : c.X.Shared lines d0.dmem q := .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
  rcases hW with hW | hW | hW | hW
  · subst hW
    exact (hr.disp.apart _ (.inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi
      hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hW
    exact hr.stackX _ (.inl (he.frame_stack hj)) hsh
  · exact (hr.disp.apart q (.inl hW)).2.2.2.1 i hi hq
  · exact hr.stackX _ (.inl (he.out_stack hW).1) hsh

/-- **The callee's stack** at a call from RSP `8` into the frame's region, `S + 8 ≤ c.S`: the call's
stack, below the region's byte `16`. -/
theorem stack_entry (he : Entry c) {m : MachineData} (hrsp : rspOf m = c.base + 8#64) {S : Nat}
    (hS : S + 8 ≤ c.S) {p : BitVec 64} (hp : scratchRet m S p) :
    scratchRet c.m0 c.n p ∧ p.toNat < c.base.toNat + 16 := by
  obtain ⟨h1, h2, h3, h4, hn, hS8⟩ := he.rsp_toNat
  have hr : (rspOf m).toNat = c.base.toNat + 8 := by
    rw [hrsp, toNat_add_ofNat _ _ (by omega)]
  have hlo : (rspOf m - BitVec.ofNat 64 S).toNat = c.base.toNat + 8 - S := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, hr]
    omega
  unfold scratchRet at hp
  rw [inRange_iff (by omega), hlo] at hp
  refine ⟨?_, by omega⟩
  rw [he.stack_iff]
  omega

end

/-! ## After the dispatch -/

public section

variable [Host] {c : Call} {K : DispSite} {lines lines' : Nat → BitVec 64 × Nat}
  {bl bl' : List Region} {sp sp' : LeanVM.Protocol.Compile.Sponge} {σc σ' : RtState}
  {d0 d : MachineData}

/-- **A byte of a block of the run is none of the dispatch's writes** (`DispW` from the head's
`d0`), the run at `d` (the head's own, or the one the dispatch leaves): the blocks are off the
call's stack and the shared bytes, and the pool's memory is the same at `d0` and `d` (the workers'
array the entry's at both). -/
theorem notDispW_block (he : Entry c) (hK : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 2016)
    (hr0 : RunAt c lines bl sp σc d0) (hr : RunAt c lines' bl' sp' σ' d) {b : Region}
    (hb : b ∈ bl') {p : BitVec 64} (hin : InRange b.1 b.2 p) : ¬DispW K c d0 p := by
  have hns := he.block_not_stack hr hb hin
  rintro (hx | hx | ⟨s, hs, hx⟩ | ⟨hT, hx⟩ | hx)
  · exact (hr.blOff b hb p hin).1 (shared_it hx)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
    exact hns (he.frame_stack (by omega))
  · obtain ⟨j, hj, rfl⟩ := off_of_inRange hx
    exact hns (he.frame_stack (by have := hK s hs; omega))
  · have hf : c.X.Fixed d.dmem p := (Disp.fixed_congr (fun hT q hq ↦
      (hr.arr hT q hq).trans (hr0.arr hT q hq).symm) p).mpr (.inl ⟨hT, hx⟩)
    exact (hr.blOff b hb p hin).1 (Disp.shared_iff.mpr (.inl hf))
  · exact hns (he.out_stack hx).1

/-- **A new block of the run is apart from the head's blocks**: its bytes were the runtime's,
unmapped or a scratch line's at the head (`NewBlocks`), none of which a block of the run is. -/
theorem apart_new (hr : RunAt c lines bl sp σc d0) {nb : List Region}
    (hnb : NewBlocks c σc lines d0 σ' lines' nb) {a b : Region} (ha : a ∈ bl) (hb : b ∈ nb)
    (hpa : 0 < a.2) (hpb : 0 < b.2) : Apart a.1 a.2 b.1 b.2 :=
  apart_of_bytes hpa hpb fun i hi hin ↦ by
    have hoff := hr.block_off ha hin
    rcases ((hnb b hb).2 _ (inRange_of_lt _ hi)).1 with h | h | ⟨j, hj, hl⟩
    · exact hoff.1 h
    · exact not_isNone_of_isSome hoff.2 h
    · exact (hr.blOff a ha _ hin).1 (.inl (.inr (.inr ⟨j, hj, hl⟩)))

/-- **A byte of a block of the run keeps its value** across the dispatch (`AtDone.same`): it is
none of the dispatch's writes, apart from the output's bytes `Bf`, off the runtime's memory. -/
theorem AtDone.block_get {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st0 st : MachineState} {W Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    (he : Entry c) (hK : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 2016)
    (h : AtDone K k c A P g st0 W lines bl σc Bf Val d0 σ' lines' st)
    (hr : RunAt c lines bl sp σc d0) {b : Region} (hb : b ∈ bl) {p : BitVec 64}
    (hin : InRange b.1 b.2 p) (hBf : ¬Bf p) : st.data.dmem.get? p = d0.dmem.get? p :=
  h.same.2 p fun hx ↦ by
    have hoff := hr.block_off hb hin
    rcases hx with hx | hx | hx | hx | ⟨j, hj, hl⟩
    · exact notDispW_block he hK hr hr hb hin hx
    · exact hBf hx
    · exact hoff.1 hx
    · exact not_isNone_of_isSome hoff.2 hx
    · exact (hr.blOff b hb p hin).1 (.inl (.inr (.inr ⟨j, hj, hl⟩)))

end


#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.PubKeep.rtAt
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.PubKeep.tls

end ProverX64V3Clmul.KeccakGkr.Prove
