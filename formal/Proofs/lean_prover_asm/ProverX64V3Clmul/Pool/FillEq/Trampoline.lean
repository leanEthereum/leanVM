module

public import ProverX64V3Clmul.Pool.FillEq.Task
public import ProverX64V3Clmul.Pool.FillEq.Ends
public import ProverX64V3Clmul.Pool.GPowers.Trampoline

/-!
# `fill_eq_table`'s trampoline (x86-64)

`loop`: the trampoline placed at `k` in a host `h`, given its vector code's behaviour
(`VecSpecs`), from task `t`'s head to the epilogue (`L22`): a task (`task_spec`) and the loop's end
(`next_spec`) for each task to `stop`. Memory in the loop is the prologue's with the entries of the
tasks `[start, t)` written (`LoopAt`).
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverAsm.Runtime (WordAt FillLayout FillOk FillInv FillJ fLo fillEff fieldMul fillByte
  FInTasks addrOf fillConst get?_fillEff scratch)
open ProverX64V3Clmul.Calib (stackBelow_toNat)
open ProverX64V3Clmul.Pool.GPowers (inStack_iff stackOk_mono)

@[expose] public section

/-- The task loop's head at task `t` of a claim from `start`, in a run from `m`, with `d1` the
memory after the prologue and `lo` the claim's first output byte. -/
def LoopAt (y : FillLayout) (m : MachineData) (d1 : DataMem) (lo t : Nat) (m' : MachineData) :
    Prop :=
  reg m' .rsi = BitVec.ofNat 64 t ∧ reg m' .rcx = reg m .rdx ∧ reg m' .r9 = y.e ∧
    rspOf m' = stackBelow m 24 ∧ (∀ r ∈ [Reg64.rbp, .r12, .r13], reg m' r = reg m r) ∧
    m'.zmms.get (.ymm .mm0) = gSpill ∧ m'.df = m.df ∧ Written y d1 m'.dmem lo (24 * fLo y t)

end

public section

/-! ## The frame -/

theorem inFrame_iff {m : MachineData} {F : Nat} (hF : F ≤ (rspOf m).toNat) {q : BitVec 64} :
    InRange (stackBelow m F) F q ↔ (rspOf m).toNat - F ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := by
  have h := stackBelow_toNat (m0 := m) hF
  rw [inRange_iff (by rw [h]; have := (rspOf m).isLt; omega), h]
  omega

/-- `n` bytes none of which lies in the stack are apart from a frame below it. -/
theorem apart_frame {m : MachineData} {S F : Nat} (hst : StackOk m S) (hF : F ≤ S) {a : BitVec 64}
    {n : Nat} (hn : 0 < n) (ha : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < n, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (a + BitVec.ofNat 64 i)) :
    Apart (stackBelow m F) (F + 8) a n := by
  have hf := stackBelow_toNat (m0 := m) (show F ≤ (rspOf m).toNat by have := hst.1; omega)
  unfold Apart
  rw [hf]
  by_contra hc
  let i := if (rspOf m).toNat - F ≤ a.toNat then 0 else (rspOf m).toNat - F - a.toNat
  have hi : i < n := by simp only [i]; split <;> omega
  have := hst.1
  have := hst.2.1
  refine h i hi ((inStack_iff hst).mpr ?_)
  rw [toNat_add_ofNat _ _ (by omega)]
  simp only [i]
  split <;> omega

theorem fLo_of_lt {y : FillLayout} (hok : FillOk y) {t : Nat} (ht : t < y.tasks) :
    fLo y t = y.width * t := by
  obtain ⟨hrt, hwe, -⟩ := chunk_rows hok ht
  simp only [fLo]
  rw [hwe, hok.n_eq]
  exact Nat.min_eq_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hrt))

variable [h : Host] {k : Nat}

/-! ## The loop -/

/-- **The task loop**: from task `t`'s head, the epilogue (`L22`) with the tasks to `stop`
written. -/
theorem loop (hp : Placed Closure0Closure02.code k) (hv : VecSpecs k) {y : FillLayout}
    (hok : FillOk y) {m : MachineData} {d1 : DataMem} (hlowm : Mapped d1 y.lp (24 * y.L))
    (houtm : Mapped d1 y.base (24 * y.n)) (hhighm : Mapped d1 y.hp (24 * y.H))
    (hwd : ∀ w ∈ y.words, WordAt d1 w.1 8 w.2)
    (hwa : ∀ w ∈ y.words, w.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ y.Out (w.1 + BitVec.ofNat 64 i))
    (henv : y.e.toNat + 16 ≤ 2 ^ 64 ∧ y.v.toNat + 24 ≤ 2 ^ 64 ∧ y.caps.toNat + 24 ≤ 2 ^ 64 ∧
      (y.lowV + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ (y.highV + 8#64).toNat + 16 ≤ 2 ^ 64)
    {start stop : Nat} (hrdx : reg m .rdx = BitVec.ofNat 64 stop) (hstop : stop ≤ y.tasks)
    (hstop64 : stop < 2 ^ 64) :
    ∀ j t (st : MachineState), t + j = stop → start ≤ t → 0 < j →
      st.pc = Host.addrOf (k + b4Offset) → LoopAt y m d1 (24 * fLo y start) t st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset) ∧
        rspOf st'.data = stackBelow m 24 ∧ (∀ r ∈ [Reg64.rbp, .r12, .r13], reg st'.data r = reg m r) ∧
        st'.data.df = m.df ∧ Written y d1 st'.data.dmem (24 * fLo y start) (24 * fLo y stop)) st
  | 0, _, _, _, _, hj, _, _ => absurd hj (Nat.lt_irrefl 0)
  | j + 1, t, st, htj, hst, _, hpc, ⟨hrsi, hrcx, hr9, hrsp, hk, hz, hdf, hw⟩ => by
    have hS := scalarAt_strip (h := h) hp
    have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
    have ht : t < y.tasks := by omega
    have hlo : 24 * fLo y start ≤ 24 * (y.width * t) := by
      have := ProverAsm.Runtime.fLo_mono y hst
      rw [fLo_of_lt hok ht] at this
      omega
    rw [fLo_of_lt hok ht] at hw
    refine Eventually.bind (task_spec hp hv hok hlowm houtm hhighm hwd hwa henv ht hlo hpc hr9 hrsi hz
      hw) fun st1 ⟨hpc1, hk1, hz1, hdf1, hw1⟩ ↦ ?_
    have hnx := Eventually.lift_stripZmmsDf (@next_spec (stripZmmsDfHost h) k hS st1
      (by rw [hA]; exact hpc1))
    simp only [hA] at hnx
    refine Eventually.bind hnx fun st2 ⟨⟨hrsi2, hpc2, hk2, hd2⟩, hz2, hdf2⟩ ↦ ?_
    have hk12 : ∀ r ∈ [Reg64.rcx, .r9, .rbp, .r12, .r13, .rsp], reg st2.data r = reg st.data r :=
      fun r hr ↦ (hk2 r (by revert hr; cases r <;> simp)).trans
        (hk1 r (by revert hr; cases r <;> simp [taskKept]))
    have hrsi2' : reg st2.data .rsi = BitVec.ofNat 64 (t + 1) := by
      rw [hrsi2, hk1 .rsi (by simp [taskKept]), hrsi, BitVec.ofNat_add]
    have heq : (reg st1.data .rsi + 1#64 = reg st1.data .rcx) ↔ j = 0 := by
      rw [hk1 .rsi (by simp [taskKept]), hk1 .rcx (by simp [taskKept]), hrsi, hrcx, hrdx,
        show BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) by rw [BitVec.ofNat_add]]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h
        congr 1
        omega
    have hw2 : Written y d1 st2.data.dmem (24 * fLo y start) (24 * fLo y (t + 1)) := by
      rw [hd2]; exact hw1
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left (heq.mpr rfl)] at hpc2
      refine .done _ ⟨hpc2, (hk12 .rsp (by simp)).trans hrsp, fun r hr ↦ ?_,
        by rw [hdf2, hdf1, hdf], by rw [show stop = t + 1 by omega]; exact hw2⟩
      exact (hk12 r (by revert hr; cases r <;> simp)).trans (hk r hr)
    · rw [ite_eq_right (fun h ↦ hj (heq.mp h))] at hpc2
      exact loop hp hv hok hlowm houtm hhighm hwd hwa henv hrdx hstop hstop64 j (t + 1) st2 (by omega)
        (by omega) (by omega) hpc2
        ⟨hrsi2', (hk12 .rcx (by simp)).trans hrcx, (hk12 .r9 (by simp)).trans hr9,
          (hk12 .rsp (by simp)).trans hrsp,
          fun r hr ↦ (hk12 r (by revert hr; cases r <;> simp)).trans (hk r hr),
          by rw [hz2]; exact hz1, by rw [hdf2, hdf1, hdf], hw2⟩

end

end ProverX64V3Clmul.Pool.FillEq
