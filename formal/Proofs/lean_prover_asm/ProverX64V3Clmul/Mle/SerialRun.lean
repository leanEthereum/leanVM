module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FillTab.Bridge
public import ProverX64V3Clmul.Mle.FillTab.Mid
public import ProverX64V3Clmul.Mle.FoldLadder.Contract
public import ProverX64V3Clmul.Mle.EqTab.Proof
public import ProverX64V3Clmul.Field.Powers.Facts
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Mono

/-!
# A run without a dispatch, as one `Frame` (x86-64)

`mle_eval` and `packed_eq` on any thread call the allocator and return their value at RDI. A run from
the entry `m0` is one `Frame` (`Run`), which writes the stack, the result's 24 bytes and bytes the
runtime handed out (`TW`: they were its own, or unmapped, at the entry, `FillTab.Born`) and gives
nothing back but those. No thread pool is in its state.

- `Run.step`, `Run.walk`: a call's or a walk's effect added to the run's.
- `Run.rtPre`, `Run.stack_own`, `Run.born`, `Run.agree`: what the run keeps.
- `area_off`, `area_not_born`, `stack_not_born`, `apart_born`: the caller's areas and the stack against
  the blocks handed out.
-/

namespace ProverX64V3Clmul.Mle.SerialRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Born)

@[expose] public section

/-- What a run from `m0` that returns at RDI writes: the stack, the result, and bytes the runtime owned or that
were unmapped at the entry. -/
def TW [Kraken.Labels] (S : Nat) (σ : RtState) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨ Born σ m0 q

/-- **The run from the entry `m0` to `m`**, the runtime from `σ` to `σc`. -/
abbrev Run [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (σc : RtState)
    (m : MachineData) : Prop :=
  Frame rt σ σc (TW S σ m0) (fun _ ↦ False) m0 m

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σc' : RtState} {m0 m m' : MachineData}

/-- An area is off the stack. -/
theorem area_off {a : BitVec 64} {n : Nat} (hA : FoldLadder.Area S σ m0 a n) (hst : StackOk m0 S) :
    ∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i) := fun i hi hs ↦ by
  have hap := hA.2.2.1
  have hnw := hA.2.1
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [EqTabSer.toNat_sub_of hst.1] at hap
  rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1, EqTabSer.toNat_add (by omega)] at hs
  omega

/-- An area's bytes are neither the runtime's nor unmapped at the entry. -/
theorem area_not_born {a : BitVec 64} {n : Nat} (hA : FoldLadder.Area S σ m0 a n) {i : Nat} (hi : i < n) :
    ¬ Born σ m0 (a + BitVec.ofNat 64 i) := fun hb ↦
  hb.elim (hA.2.2.2.2 i hi) (KeccakGkr.not_isNone_of_isSome (hA.1 i hi))

/-- The stack's bytes are neither the runtime's nor unmapped at the entry. -/
theorem stack_not_born (hrt : RtPre rt S σ m0) {q : BitVec 64} (hq : scratchRet m0 S q) :
    ¬ Born σ m0 q := fun hb ↦
  hb.elim (hrt.2.2.2.1 q hq) (KeccakGkr.not_isNone_of_isSome (mapped_of_scratchRet hrt.1 hq))

omit [Kraken.Labels] in
/-- A block of `Born` bytes is apart from a range with none. -/
theorem apart_born {a buf : BitVec 64} {n N : Nat} (hn : 0 < n) (hN : 0 < N) (hnw : NoWrap a n)
    (hnb : ∀ i < n, ¬ Born σ m0 (a + BitVec.ofNat 64 i)) (hb : ∀ j < N, Born σ m0 (buf + BitVec.ofNat 64 j)) :
    Apart a n buf N :=
  ProverX64V3Clmul.Field.Powers.apart_of_ne hn hN hnw fun i hi j hj he ↦ hnb i hi (he ▸ hb j hj)

/-- Nothing has run. -/
theorem run_refl (hrt : RtPre rt S σ m0) : Run rt S σ m0 σ m0 :=
  KeccakGkr.Frame.mono (EqTab.frame_of_rtAt (W := fun _ ↦ False) (G := fun _ ↦ False)
    ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    fun _ _ _ _ h ↦ h.elim) (fun _ h ↦ h.elim) fun _ h ↦ h

/-- A `Frame` from the entry whose writes are the run's. -/
theorem run_of_frame {W : BitVec 64 → Prop} (hf : Frame rt σ σc W (fun _ ↦ False) m0 m)
    (hW : ∀ q, W q → TW S σ m0 q) : Run rt S σ m0 σc m :=
  KeccakGkr.Frame.mono hf hW fun _ h ↦ h

/-- **A step of the run**: its writes among the run's, its gifts bytes the runtime handed out. -/
theorem Run.step (C : Run rt S σ m0 σc m) {W G : BitVec 64 → Prop} (hf : Frame rt σc σc' W G m m')
    (hW : ∀ q, W q → TW S σ m0 q) (hG : ∀ q, G q → Born σ m0 q) : Run rt S σ m0 σc' m' :=
  FillTab.Frame.drop_born ((KeccakGkr.Frame.trans C hf).mono (W' := fun q ↦ TW S σ m0 q ∨ Born σ m0 q)
    (G' := fun q ↦ False ∨ Born σ m0 q) (fun q hq ↦ .inl (hq.elim id (hW q)))
    fun q hq ↦ hq.elim (fun h ↦ h.elim) fun h ↦ .inr (hG q h))

/-- The entry's stack is none of the runtime's during the run. -/
theorem Run.stack_own (C : Run rt S σ m0 σc m) (hrt : RtPre rt S σ m0) {q : BitVec 64}
    (hq : scratchRet m0 S q) : ¬ σc.own q :=
  FillTab.Frame.not_own C (mapped_of_scratchRet hrt.1 hq) (hrt.2.2.2.1 q hq) id

/-- A byte mapped at the entry and not the runtime's stays mapped during the run, which gives nothing. -/
theorem Run.kept_at (C : Run rt S σ m0 σc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) :
    (m.dmem.get? q).isSome := KeccakGkr.Frame.kept_at C hm ho id

/-- The entry's stack stays mapped. -/
theorem Run.stack_kept (C : Run rt S σ m0 σc m) (hrt : RtPre rt S σ m0) (q : BitVec 64)
    (hq : scratchRet m0 S q) : (m.dmem.get? q).isSome :=
  Run.kept_at C (mapped_of_scratchRet hrt.1 hq) (hrt.2.2.2.1 q hq)

/-- An area of the entry stays mapped. -/
theorem Run.area_kept (C : Run rt S σ m0 σc m) {a : BitVec 64} {n : Nat} (hA : FoldLadder.Area S σ m0 a n) :
    Mapped m.dmem a n := fun i hi ↦ Run.kept_at C (hA.1 i hi) (hA.2.2.2.2 i hi)

/-- What the run keeps of data memory: all but the runtime's memory at the entry. -/
theorem Run.keep (C : Run rt S σ m0 σc m) : KeptOff σ.own m0.dmem m.dmem :=
  C.1.mono fun _ h ↦ h.elim id False.elim

/-- **A walk's writes on the entry's stack** keep the run. -/
theorem Run.walk (C : Run rt S σ m0 σc m) (hrt : RtPre rt S σ m0) {Wr : BitVec 64 → Prop}
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem Wr) (hWr : ∀ q, Wr q → scratch m0 S q) :
    Run rt S σ m0 σc m' := by
  have F : Frame rt σc σc Wr (fun _ ↦ False) m m' :=
    EqTab.frame_of_rtAt (EqTab.rtAt_of_frame C) hk hs
      (fun q hq ↦ Run.stack_own C hrt (FillTab.scratchRet_of_scratch (hWr q hq)))
      fun l hl i hi hq ↦ hrt.2.2.2.2.2 l hl i hi (FillTab.scratchRet_of_scratch (hWr _ hq))
  exact Run.step C F (fun q hq ↦ .inl (hWr q hq)) fun _ h ↦ h.elim

/-- **The runtime's precondition during the run**, `d` bytes below the entry's RSP with `T` of its stack. -/
theorem Run.rtPre (C : Run rt S σ m0 σc m) (hrt : RtPre rt S σ m0) {T d : Nat}
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 d) (hT : T + d ≤ S) : RtPre rt T σc m :=
  EqTab.RtPre.of_frame_below hrt C hr hT fun _ h ↦ h.elim

/-- A byte the runtime owns during the run, or that is unmapped then, is `Born`. -/
theorem Run.born (C : Run rt S σ m0 σc m) {q : BitVec 64} (h : σc.own q ∨ (m.dmem.get? q).isNone) :
    Born σ m0 q := by
  rcases h with h | h
  · rcases C.2.2.2.2.1 q h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  · rcases KeccakGkr.Frame.none_at C h with (h | h) | h
    · exact .inl h
    · exact h.elim
    · exact .inr h

/-- **An area apart from the result** is as at the entry. -/
theorem Run.agree (C : Run rt S σ m0 σc m) (hrt : RtPre rt S σ m0) (hnO : NoWrap (reg m0 .rdi) 24)
    {a : BitVec 64} {n : Nat} (hA : FoldLadder.Area S σ m0 a n) (hap : Apart a n (reg m0 .rdi) 24) :
    ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := fun i hi ↦
  KeccakGkr.Frame.get_eq C (hA.2.2.2.2 i hi) (fun hw ↦ by
    rcases hw with hw | hw | hw
    · exact area_off hA hrt.1 i hi (FillTab.scratchRet_of_scratch hw)
    · exact not_both_of_apart hap hA.2.1 hnO (EqTabSer.inRange_add hA.2.1 hi) hw
    · exact area_not_born hA hi hw) id (hA.1 i hi)

end

end ProverX64V3Clmul.Mle.SerialRun
