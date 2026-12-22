module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsCall
public import ProverAsm.Runtime.FirstDispatch

/-!
# A dispatch's call entry: the runtime and the callee's stack (x86-64)

At `drain`'s or the trampoline's entry `m` (RSP `8` into the frame's region), memory changed from
the head's `d0` only as the publication changes it (`PubKeep`), for any site `K`:

- `pubW_off`: a byte the publication may change (`IN_TASK`, the frame, the pool's memory, the
  callees' stack below the frame) is not the runtime's and holds no GOT slot;
- `PubKeep.rtAt`, `PubKeep.tls`: the runtime's state and the workers' scratches, from the head's;
- `stack_entry`: the callee's `S` bytes and return address are the call's stack, below the frame's
  region's `16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Mle.FillTab (Disp)

public section

variable [Host] {c : Call} {K : DispSite} {sl : List (Nat × Nat × DVal)}
  {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
  {σc : RtState} {d0 : MachineData} {m : DataMem}

/-- **A byte the publication may change** is not the runtime's and holds no GOT slot. -/
theorem pubW_off (he : Entry c) (hr : RunAt c lines bl sp σc d0) {q : BitVec 64}
    (hq : q = c.X.it ∨ InRange c.base 2016 q ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨
      InRange c.lo (c.S - 8) q) : ¬σc.own q ∧ GotApart q 1 := by
  rcases hq with hq | hq | hq | hq
  · exact hr.disp.own q (shared_it hq)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    have := frame_off he hr (he.frame_stack hj)
    exact ⟨this.1, this.2.1⟩
  · exact hr.disp.own q (.inl (.inl hq))
  · have := frame_off he hr (he.out_stack hq).1
    exact ⟨this.1, this.2.1⟩

/-- **The runtime's state at the call's entry.** -/
theorem PubKeep.rtAt (he : Entry c) (hr : RunAt c lines bl sp σc d0) (hk : PubKeep K c sl d0 m) :
    RtAt c.rt σc m :=
  ProverX64V3Clmul.Runtime.RtAt.of_same ⟨hr.frame.2.1, hr.frame.2.2.1, hr.frame.2.2.2.2.2⟩ hk.kept hk.same
    (fun q hq ↦ (pubW_off he hr hq).1) fun l hl i hi hq ↦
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

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.PubKeep.rtAt
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.PubKeep.tls

end ProverX64V3Clmul.KeccakGkr.Prove
