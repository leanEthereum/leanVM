module

public import ProverX64V3Clmul.Ntt.Transform.ValKit
public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import ProverX64V3Clmul.Runtime.DispKit.Drain
public import ProverAsm.Runtime.Drain

/-!
# The kit's calls' preconditions from the head's facts

`drainIn_of_head` and `trampIn_of_head`: at `drain`'s entry (`AtDrain`) and at the trampoline's (`AtTramp`) the
calls' preconditions beyond their registers (`DrainIn`, `TrampIn`, for a job without heap) hold, from the head's
facts (`HeadInv`), for a job whose invariant and readiness read only bytes off the call's stack and the shared
bytes, or bytes of the frame the dispatch does not write (`DispW`), all of which the publication keeps, whose bytes `J` are off the call's stack and the runtime's state, and an
output off the call's stack and the shared bytes (the kit's `KitAt.bf`), the workers' `SCRATCH` cells off both.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (RtAt.of_same)

@[expose] public section

/-- The workers' scratches survive a change of memory away from their cells. -/
theorem tlsScratch_of_sameOutside [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hk : Kept d d') (hs : SameOutside d d' R)
    (hr : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ R q) :
    TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun _ hj _ ↦ hr i hi _ (inRange_of_lt _ hj),
    (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2⟩

section
variable [Kraken.Labels] {K : DispSite} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
  {d0 : MachineData} {sl : List (Nat × Nat × DVal)} {d : DataMem}

/-- A byte the publication may write: the call's stack or a shared byte. -/
theorem pubSet_stk_or_shared {q : BitVec 64} (hI : HeadInv K c σc lines d0)
    (hq : q = c.X.it ∨ InRange c.base K.fsz q ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨
      InRange c.lo (c.S - 8) q) : K.Stk c q ∨ c.X.Shared lines d0.dmem q := by
  rcases hq with h | h | h | h
  · exact .inr (shared_it h)
  · exact .inl (hI.fr.frame_stk h)
  · exact .inr (.inl (.inl h))
  · exact .inl (hI.fr.out_stack h).1

/-- **The runtime and the scratches survive the publication**, the cells off the call's stack and the shared
bytes. -/
theorem rt_tls_of_pubKeep (hI : HeadInv K c σc lines d0) (hk : PubKeep K c sl d0 d)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) :
    RtAt c.rt σc d ∧ TlsScratch σc c.X.T c.X.tbs c.X.off lines d := by
  refine ⟨RtAt.of_same hI.rt hk.kept hk.same (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_,
    tlsScratch_of_sameOutside hI.tls hk.kept hk.same fun i hi q hq hw ↦ ?_⟩
  · rcases pubSet_stk_or_shared hI hq with h | h
    · exact hI.stkOwn q h
    · exact (hI.own q h).1
  · rcases pubSet_stk_or_shared hI hq with h | h
    · exact hI.stkGot l hl i hi h
    · exact (hI.own _ h).2 l hl i hi (ProverX64V3Clmul.DispKit.inRange_self _)
  · rcases pubSet_stk_or_shared hI hw with h | h
    · exact (hcell i hi q hq).1 h
    · exact (hcell i hi q hq).2 h

/-- A byte of the call's stack is off the runtime's state, the cells off the stack. -/
theorem offRt_of_stk (hI : HeadInv K c σc lines d0)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) {p : BitVec 64} (h : K.Stk c p) :
    OffRt σc c.X.T c.X.tbs c.X.off lines p := by
  refine ⟨hI.stkOwn p h, fun l hl i hi hin ↦ ?_, fun i hi hs ↦ ?_⟩
  · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero] at he
    exact hI.stkGot l hl i hi (he ▸ h)
  · rcases hs with hs | hs
    · exact (hcell i hi p hs).1 h
    · exact hI.stackX p h (.inl (.inr (.inr ⟨i, hi, hs⟩)))

end

/-- **A frame byte from offset `16`** is none of a callee's stack at a call from region `0`'s `8` (`drain`'s and
the trampoline's). -/
theorem scratchRet_frame {K : DispSite} {c : DispCtx} (hf : FrameOk K c) {m : MachineData}
    (hr : rspOf m = c.base + 8#64) {S : Nat} (hS : S + 8 ≤ c.S) {o : Nat} (h16 : 16 ≤ o) (ho : o < K.fsz) :
    ¬ scratchRet m S (c.base + BitVec.ofNat 64 o) := by
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have e1 : (c.base + 8#64 - BitVec.ofNat 64 S).toNat = c.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold scratchRet
  rw [hr, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hf.base_add ho]
  omega

section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
  {d0 : MachineData} {n Sd Si : Nat} {st : MachineState} {job : Job} {Inv : DataMem → Prop}
  {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop} {Bf : BitVec 64 → Prop}

/-- **`drain`'s precondition beyond `DrainPre` at its entry**, from the head's facts. -/
theorem drainIn_of_head (hI : HeadInv K c σc lines d0) (hA : AtDrain K k c n Sd d0 st)
    (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hInv : ∀ d, (∀ q, (¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) ∨ (InRange c.base K.fsz q ∧ ¬ DispW K c d0 q) →
      d.get? q = d0.dmem.get? q) → Kept d0.dmem d → Inv d ∧ AllReady c.X.T job 0 Ready d)
    (hJ : ∀ p, J p → (¬ K.Stk c p ∧ OffRt σc c.X.T c.X.tbs c.X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < K.fsz ∧ p = c.base + BitVec.ofNat 64 o)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) :
    DrainIn c.rt Sd c.X.T c.X.tbs c.X.off job Inv J Ready (fun _ ↦ []) Bf σc lines st.data := by
  have hk := hA.keep
  have stk : ∀ q, scratchRet st.data (Sd + drainFrame) q → K.Stk c q := fun q hq ↦
    scratchRet_stk hI.fr hA.rsp hSd hq
  obtain ⟨hinv, hall⟩ := hInv _ (fun q hq ↦ hq.elim (fun h ↦ hk.keepOff hI h.1 h.2) fun h ↦ hk.frame q h.2 h.1) hk.kept
  obtain ⟨hrt, htls⟩ := rt_tls_of_pubKeep hI hk hcell
  refine ⟨hinv, hall, ⟨jobHeap_nil, fun _ h ↦ nomatch h⟩, hrt, htls, fun p hp ↦ ?_,
    fun p hp hj ↦ ?_, fun q hq hb ↦ (hBf q hb).1 (stk q ?_), fun q hq hb ↦ ?_⟩
  · rcases hp with hp | hp
    · rcases hJ p hp with h | ⟨o, -, ho, rfl⟩
      · exact h.2
      · exact offRt_of_stk hI hcell (hI.fr.frame_stack ho)
    · exact offRt_of_stk hI hcell (stk p hp)
  · rcases hJ p hj with h | ⟨o, h16, ho, rfl⟩
    · exact h.1 (stk p hp)
    · exact scratchRet_frame hI.fr hA.rsp (by omega) h16 ho hp
  · unfold scratch at hq
    unfold scratchRet InRange
    unfold InRange at hq
    omega
  · rw [hA.rdi] at hq
    refine (hBf q hb).2 (.inl (.inl ⟨hA.T2, .inl ?_⟩))
    unfold InRange at hq ⊢
    unfold poolCounter at hq
    unfold poolBytes
    have : (q - c.X.p).toNat = (q - (c.X.p + BitVec.ofNat 64 128)).toNat + 128 := by bv_omega
    omega

/-- **The trampoline's precondition beyond its registers and stack at its entry**, from the head's facts, the
job's readiness on its one claim from `WORKER_ID`'s word. -/
theorem trampIn_of_head (hI : HeadInv K c σc lines d0) (hA : AtTramp K k c n d0 st) (hSi : Si + 8 ≤ c.S)
    (hInv : ∀ d, (∀ q, (¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) ∨ (InRange c.base K.fsz q ∧ ¬ DispW K c d0 q) →
      d.get? q = d0.dmem.get? q) → Kept d0.dmem d → Inv d ∧ ∀ w, WordAt d c.X.cell 8 w → Ready ⟨0, job.tasks, w⟩ d)
    (hJ : ∀ p, J p → (¬ K.Stk c p ∧ OffRt σc c.X.T c.X.tbs c.X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < K.fsz ∧ p = c.base + BitVec.ofNat 64 o)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) :
    TrampIn c.rt Si c.X.T c.X.tbs c.X.off job c.X.cell Inv J Ready (fun _ ↦ []) Bf σc lines st.data := by
  have hk := hA.keep
  have stk : ∀ q, scratchRet st.data Si q → K.Stk c q := fun q hq ↦ scratchRet_stk hI.fr hA.rsp hSi hq
  obtain ⟨hinv, hrdy⟩ := hInv _ (fun q hq ↦ hq.elim (fun h ↦ hk.keepOff hI h.1 h.2) fun h ↦ hk.frame q h.2 h.1) hk.kept
  obtain ⟨hrt, htls⟩ := rt_tls_of_pubKeep hI hk hcell
  refine ⟨hinv, hrdy, fun p hp hj ↦ ?_, ⟨jobHeap_nil, fun _ h ↦ nomatch h⟩, hrt, htls,
    fun p hp ↦ ?_, fun q hq hb ↦ (hBf q hb).1 (stk q ?_)⟩
  · rcases hJ p hj with h | ⟨o, h16, ho, rfl⟩
    · exact h.1 (stk p hp)
    · exact scratchRet_frame hI.fr hA.rsp hSi h16 ho hp
  · rcases hp with hp | hp
    · rcases hJ p hp with h | ⟨o, -, ho, rfl⟩
      · exact h.2
      · exact offRt_of_stk hI hcell (hI.fr.frame_stack ho)
    · exact offRt_of_stk hI hcell (stk p hp)
  · unfold scratch at hq
    unfold scratchRet InRange
    unfold InRange at hq
    omega

end

end

end ProverX64V3Clmul.Ntt.Transform
