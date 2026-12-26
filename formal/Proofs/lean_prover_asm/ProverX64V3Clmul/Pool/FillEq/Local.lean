module

public import ProverX64V3Clmul.Pool.FillEq.Trampoline
public import ProverAsm.Heavy

/-!
# `fill_eq_table`'s dispatch from the pool's one contract (x86-64)

`fill_dispatch`: the dispatch of `fill_eq_table`'s job under `DrainSpecMachine`, from the trampoline's confined walk (`fill_run`).
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool

public section

/-- **The job's invariant needs only what the trampoline reads, and the job's bytes mapped.** -/
theorem fillInv_of_mapped [Kraken.Labels] {y : FillLayout} {d d' : DataMem} (h : FillInv y d)
    (hag : ∀ p, FillR y p → d'.get? p = d.get? p) (hm : ∀ p, FillJ y p → (d'.get? p).isSome) : FillInv y d' := by
  have hb := h.ok.base_lt
  have hh := h.ok.hp_lt
  have hl := h.ok.lp_lt
  exact ⟨fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ hag _ (.inr (.inl ⟨w, hw, inRange_ofNat hi (by decide)⟩)), h.ok,
    fun i hi ↦ hm _ (.inl (inRange_ofNat hi (by omega))), fun i hi ↦ hm _ (.inr (.inl (.inl (inRange_ofNat hi (by omega))))),
    fun i hi ↦ hm _ (.inr (.inl (.inr (inRange_ofNat hi (by omega))))),
    h.const_word.of_agree fun i hi ↦ hag _ (.inr (.inr (inRange_ofNat hi (by decide)))), h.const_aligned, h.words_apart,
    h.const_apart, h.env_lt⟩

/-- **`fill_eq_table`'s dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's wait. -/
theorem fill_dispatch [Host] {k : Nat} (hp : Placed Closure0Closure02.code k) {rt : Runtime} {S T off : Nat}
    {cell wp : BitVec 64} (hd : DrainSpecMachine rt S cell off) (hS : 24 ≤ S) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {y : FillLayout}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (fillJob y vt) cell σ lines wp o m slot priv out J₀ I stop) (hinv : FillInv y m.dmem)
    (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i) ∧ ¬ FillR y (cell + BitVec.ofNat 64 i))
    (happ : ∀ p, FillR y p → ¬ y.Out p)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob y vt) cell σ lines 0 m slot priv stop stk mem) (FillJ y) (fun _ ↦ FillR y)
      (fillW y)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob y vt) 0 (fillEff fieldMul y) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have h0 := fill_confined fieldMul (cell := cell) hinv.ok fun i hi ↦ ⟨(hcell i hi).1, fun h ↦ (hcell i hi).2 (.inl h)⟩
  refine (fill_run hp rt hS y vt cell stop).dispatch hd hA
    ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (hp.imp_left .inl), fun c i hi ↦ ⟨(h0.2.2 c i hi).1, (hcell i hi).2⟩⟩
    (fun c c' _ _ hra q hw ↦ ⟨fun hw' ↦ ?_, fun hr ↦ happ q hr (FInTasks.out hw)⟩) hJ
    fun c d _ hag hm ↦ fillInv_of_mapped hinv (fun q hq ↦ hag q (.inl hq)) hm
  simp only [fillW, FInTasks] at hw hw'
  rcases hra with h | h
  · have := fLo_mono y h; omega
  · have := fLo_mono y h; omega

#guard_axioms fill_dispatch

end

end ProverX64V3Clmul.Pool.FillEq
