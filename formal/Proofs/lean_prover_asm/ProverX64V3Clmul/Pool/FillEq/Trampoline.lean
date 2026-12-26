module

public import ProverX64V3Clmul.Pool.FillEq.Task
public import ProverX64V3Clmul.Pool.FillEq.Ends
public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public import ProverX64V3Clmul.Pool.FillEq.Group
import ProverAsm.Heavy
import ProverX64V3Clmul.Runtime.Live

/-!
# `fill_eq_table`'s trampoline (x86-64)

`trampoline_run`: the trampoline placed at `k` in a host `h`, given its vector code's behaviour
(`VecSpecs`), run on a claim `[start, stop)` of `fill_eq_table`'s job from a state with the job's
invariant `FillInv`, `S ≥ 24` bytes of stack below RSP and the job's bytes apart from them and from
the return address, writes the claim's tasks (`fillEff fieldMul`) and returns, with the
callee-saved registers and the direction flag kept, memory the claim's effect but for the scratch
stack.

The run: the prologue (`prologue_spec`), `b1`'s load of the constant (`ConstSpec`) and jump
(`jump_spec`), then a task (`task_spec`) and the loop's end (`next_spec`) for each `t` from `start`
to `stop` (`loop`), then the pops (`pops_spec`), `vzeroupper` (`VzSpec`) and `ret` (`ret_spec`).
Memory in the loop is the prologue's with the entries of the tasks `[start, t)` written
(`LoopAt`); the words, the tables, the constant, the saved registers and the return address lie
outside the output, and all but the output and the tables apart from the stack, so they keep their
values.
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

variable [h : Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-! ## The loop -/

/-- **The task loop**: from task `t`'s head, the epilogue (`L22`) with the tasks to `stop`
written. -/
theorem loop (hp : Placed Closure0Closure02.code k) (hv : VecSpecs k Rd Wr) {y : FillLayout}
    (hok : FillOk y) {m : MachineData} {d1 : DataMem} (hlowm : Mapped d1 y.lp (24 * y.L))
    (houtm : Mapped d1 y.base (24 * y.n)) (hhighm : Mapped d1 y.hp (24 * y.H))
    (hwd : ∀ w ∈ y.words, WordAt d1 w.1 8 w.2)
    (hwa : ∀ w ∈ y.words, w.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ y.Out (w.1 + BitVec.ofNat 64 i))
    (henv : y.e.toNat + 16 ≤ 2 ^ 64 ∧ y.v.toNat + 24 ≤ 2 ^ 64 ∧ y.caps.toNat + 24 ≤ 2 ^ 64 ∧
      (y.lowV + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ (y.highV + 8#64).toNat + 16 ≤ 2 ^ 64)
    {start stop : Nat} (hrdx : reg m .rdx = BitVec.ofNat 64 stop) (hstop : stop ≤ y.tasks)
    (hstop64 : stop < 2 ^ 64) (hR : ∀ q, FillR y q → Rd q)
    (hWo : ∀ i, 24 * fLo y start ≤ i → i < 24 * fLo y stop →
      Rd (y.base + BitVec.ofNat 64 i) ∧ Wr (y.base + BitVec.ofNat 64 i)) :
    ∀ j t (st : MachineState), t + j = stop → start ≤ t → 0 < j →
      st.pc = Host.addrOf (k + b4Offset) → LoopAt y m d1 (24 * fLo y start) t st.data →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset) ∧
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
    refine Eventually.bindR (task_spec hp hv hok hlowm houtm hhighm hwd hwa henv ht hlo hR
      (fun i h1 h2 ↦ hWo i (by have := ProverAsm.Runtime.fLo_mono y hst; omega)
        (by have := ProverAsm.Runtime.fLo_mono y (show t + 1 ≤ stop by omega); omega)) hpc hr9 hrsi hz
      hw) fun st1 ⟨hpc1, hk1, hz1, hdf1, hw1⟩ ↦ ?_
    have hnx := Eventually.lift_stripZmmsDfAcc (@next_spec (stripZmmsDfHost h) k Rd Wr hS st1
      (by rw [hA]; exact hpc1))
    simp only [hA] at hnx
    refine Eventually.bindR hnx fun st2 ⟨⟨hrsi2, hpc2, hk2, hd2⟩, hz2, hdf2⟩ ↦ ?_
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
      exact loop hp hv hok hlowm houtm hhighm hwd hwa henv hrdx hstop hstop64 hR hWo j (t + 1) st2 (by omega)
        (by omega) (by omega) hpc2
        ⟨hrsi2', (hk12 .rcx (by simp)).trans hrcx, (hk12 .r9 (by simp)).trans hr9,
          (hk12 .rsp (by simp)).trans hrsp,
          fun r hr ↦ (hk12 r (by revert hr; cases r <;> simp)).trans (hk r hr),
          by rw [hz2]; exact hz1, by rw [hdf2, hdf1, hdf], hw2⟩

/-! ## A claim -/

/-- **The trampoline on a claim** `c` of `fill_eq_table`'s job, from memory with the job's
invariant: the claim's tasks written, every other byte the same outside the scratch stack, the
return to `retOf m` with RSP 8 above, the callee-saved registers and the direction flag kept. -/
theorem trampoline_run (hp : Placed Closure0Closure02.code k) (hv : VecSpecs k Rd Wr) {S : Nat}
    (hS : 24 ≤ S) {y : FillLayout} {c : ProverAsm.Runtime.Claim} (hc : c.start < c.stop)
    (hcn : c.stop ≤ y.tasks) {m : MachineData} (hrdi : reg m .rdi = y.data)
    (hrsi : (reg m .rsi).toNat = c.start) (hrdx : (reg m .rdx).toNat = c.stop) (hst : StackOk m S)
    (hJ : ∀ p, InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p → ¬ FillJ y p)
    (hinv : FillInv y m.dmem) (hR : ∀ q, FillR y q → Rd q)
    (hWo : ∀ i, 24 * fLo y c.start ≤ i → i < 24 * fLo y c.stop →
      Rd (y.base + BitVec.ofNat 64 i) ∧ Wr (y.base + BitVec.ofNat 64 i))
    (hfr : ∀ i < 32, Rd (stackBelow m 24 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 24 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SameOutside (fillEff fieldMul y c m.dmem) st.data.dmem (scratch m S) ∧
      Saved m st.data ∧ st.data.df = m.df)
      ⟨m, Kraken.label! ProverAsm.Runtime.fillTrampoline⟩ := by
  have hS' := scalarAt_strip (h := h) hp
  have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
  have hentry : Kraken.label! ProverAsm.Runtime.fillTrampoline = Host.addrOf (k + b0Offset) :=
    hp.label entry_at
  rw [hentry]
  have hok := hinv.ok
  have hst24 := stackOk_mono hst hS
  have hr24 : 24 ≤ (rspOf m).toNat := by have := hst.1; omega
  have hin8 : ∀ (a : BitVec 64) (N i : Nat), i < N → InRange a N (a + BitVec.ofNat 64 i) :=
    fun a N i hi ↦ by
      rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
  have hwJ : ∀ w ∈ y.words, ∀ i < 8,
      ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (w.1 + BitVec.ofNat 64 i) :=
    fun w hw i hi hin ↦ hJ _ hin (.inr (.inr (.inl ⟨w, hw, hin8 w.1 8 i hi⟩)))
  have hframe : ∀ q, InRange (stackBelow m 24) 24 q →
      InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q := fun q hq ↦ by
    rw [inFrame_iff hr24] at hq
    rw [inStack_iff hst]
    omega
  have hframeS : ∀ q, InRange (stackBelow m 24) 24 q → scratch m S q := fun q hq ↦ by
    rw [inFrame_iff hr24] at hq
    show InRange (rspOf m - BitVec.ofNat 64 S) S q
    have hs := stackBelow_toNat (m0 := m) (F := S) hst.1
    rw [stackBelow] at hs
    rw [inRange_iff (by rw [hs]; have := hst.1; omega), hs]
    omega
  have hstackOut : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q → ¬ y.Out q :=
    fun q hq ho ↦ hJ q hq (.inl ho)
  have hstackReads : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q → ¬ y.Reads q :=
    fun q hq hr ↦ hJ q hq (.inr (.inl hr))
  have hdataw : (y.data, y.e.toNat) ∈ y.words := by simp [FillLayout.words]
  -- The prologue.
  have he0 : WordAt m.dmem y.data 8 y.e.toNat := hinv.words _ hdataw
  have hnw0 : y.data.toNat + 8 ≤ 2 ^ 64 := (hinv.words_apart _ hdataw).1
  have hap0 : Apart (stackBelow m 24) 32 y.data 8 :=
    apart_frame (F := 24) (n := 8) hst hS (by decide) hnw0 (hwJ (y.data, y.e.toNat) hdataw)
  have hlt0 : (reg m .rsi).toNat < (reg m .rdx).toNat := by rw [hrsi, hrdx]; exact hc
  have hpro := Eventually.lift_stripZmmsDfAcc (@prologue_spec (stripZmmsDfHost h) k Rd Wr hS' m y.data y.e
    hst24 hrdi he0 hnw0 hap0 hlt0 (word_in hR hdataw) hfr)
  simp only [hA] at hpro
  refine Eventually.bindR hpro fun st1 ⟨⟨hpc1, hrcx1, hr91, hrsp1, hk1, hso1, hkept1, hsv1⟩, hz1,
    hdf1⟩ ↦ ?_
  let d1 := st1.data.dmem
  have hagree : ∀ q, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q →
      d1.get? q = m.dmem.get? q := fun q hq ↦ hso1 q fun h ↦ hq (hframe q h)
  have hwd1 : ∀ w ∈ y.words, WordAt d1 w.1 8 w.2 := fun w hw ↦
    (hinv.words w hw).of_agree fun i hi ↦ hagree _ (hwJ w hw i hi)
  -- `b1`'s load of the constant.
  have hconst1 : WordAt d1 (addrOf fillConst) 32 ProverAsm.Runtime.fillConstWord :=
    hinv.const_word.of_agree fun i hi ↦ hagree _ fun hin ↦
      hJ _ hin (.inr (.inr (.inr (hin8 _ 32 i hi))))
  refine Eventually.bindR (hv.const st1 hpc1 hconst1
      (fun i hi ↦ hR _ (.inr (.inr (hin8 _ 32 i hi)))) hinv.const_aligned)
    fun st2 ⟨hpc2, hreg2, hd2, hdf2, hz2⟩ ↦ ?_
  have hjump := Eventually.lift_stripZmmsDfAcc (@jump_spec (stripZmmsDfHost h) k Rd Wr hS' st2
    (by rw [hA]; exact hpc2))
  simp only [hA] at hjump
  refine Eventually.bindR hjump fun st3 ⟨⟨hpc3, hreg3, hd3⟩, hz3, hdf3⟩ ↦ ?_
  have hr3 : ∀ r, reg st3.data r = reg st1.data r := fun r ↦ (hreg3 r).trans (hreg2 r)
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by
    rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The task loop.
  have hloop := loop (d1 := d1) (start := c.start) hp hv hok
    (fun i hi ↦ hkept1 _ (hinv.low_mapped i hi)) (fun i hi ↦ hkept1 _ (hinv.out_mapped i hi))
    (fun i hi ↦ hkept1 _ (hinv.high_mapped i hi)) hwd1 hinv.words_apart hinv.env_lt hrdx' hcn
    (by rw [← hrdx]; exact BitVec.isLt _) hR hWo (c.stop - c.start) c.start st3 (by omega) le_rfl
    (by omega) hpc3
    ⟨by rw [hr3, hk1 .rsi (by simp), ← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by rw [hr3, hrcx1], by rw [hr3, hr91], by show reg st3.data .rsp = _; rw [hr3]; exact hrsp1,
      fun r hr ↦ by rw [hr3, hk1 r (by revert hr; cases r <;> simp)],
      by rw [hz3]; exact hz2, by rw [hdf3, hdf2, hdf1],
      by rw [hd3, hd2]; exact Written.refl y d1 _⟩
  refine Eventually.bindR hloop fun st4 ⟨hpc4, hrsp4, hk4, hdf4, hw4⟩ ↦ ?_
  have hfl : fLo y c.stop ≤ y.n := ProverAsm.Runtime.fLo_le y _
  have hout4 : ∀ q, ¬ y.Out q → st4.data.dmem.get? q = d1.get? q := fun q hq ↦
    hw4.outside (by omega) hq
  have hstack4 : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q →
      st4.data.dmem.get? q = d1.get? q := fun q hq ↦ hout4 q (hstackOut q hq)
  -- The pops, `vzeroupper` and `ret`.
  have hsv4 : Saves m st4.data.dmem := by
    have hslot : ∀ (o x : Nat), o + 8 ≤ 24 →
        WordAt d1 (stackBelow m 24 + BitVec.ofNat 64 o) 8 x →
        WordAt st4.data.dmem (stackBelow m 24 + BitVec.ofNat 64 o) 8 x := fun o x ho hx ↦
      hx.of_agree fun i hi ↦ hstack4 _ (hframe _ (by
        rw [inFrame_iff hr24, BitVec.add_assoc, ← BitVec.ofNat_add,
          toNat_add_ofNat _ _ (by have := stackBelow_toNat (m0 := m) hr24; omega),
          stackBelow_toNat hr24]
        omega))
    refine ⟨?_, hslot 8 _ (by decide) hsv1.2.1, hslot 16 _ (by decide) hsv1.2.2⟩
    have := hslot 0 _ (by decide) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsv1.1)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hmapf : Mapped st4.data.dmem (stackBelow m 24) 32 := fun i hi ↦ by
    rw [hw4]
    split
    · rfl
    · exact hkept1 _ (by
        have := hst24.2.2 i hi
        rwa [show rspOf m - BitVec.ofNat 64 24 = stackBelow m 24 from rfl] at this)
  have hpops := Eventually.lift_stripZmmsDfAcc (@pops_spec (stripZmmsDfHost h) k Rd Wr hS' m hst24 st4
    (by rw [hA]; exact hpc4) hrsp4 hsv4 hmapf hfr)
  simp only [hA] at hpops
  refine Eventually.bindR hpops fun st5 ⟨⟨hpc5, hrsp5, hd5, hk5, hk5'⟩, _, hdf5⟩ ↦ ?_
  refine Eventually.bindR (hv.vz st5 hpc5) fun st6 ⟨hpc6, hr6, hd6, hdf6⟩ ↦ ?_
  have hret6 : ∀ j < 8, st6.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (rspOf m + BitVec.ofNat 64 j) := by
      rw [inStack_iff hst, toNat_add_ofNat _ _ (by have := hst.2.1; omega)]
      have := hst.1
      omega
    rw [hd6, hd5, hstack4 _ hin, hso1 _ fun h ↦ by
      rw [inFrame_iff hr24, toNat_add_ofNat _ _ (by have := hst.2.1; omega)] at h
      omega]
  have hret := Eventually.lift_stripZmmsDfAcc (@ret_spec (stripZmmsDfHost h) k Rd Wr hS' m hst24 st6
    (by rw [hA]; exact hpc6) (by show reg st6.data .rsp = _; rw [hr6]; exact hrsp5)
    (by rw [hd6, hd5]; exact hmapf) hret6 hfr)
  refine hret.monoR fun st7 ⟨⟨hpc7, hrsp7, hd7, hk7⟩, _, hdf7⟩ ↦
    ⟨hpc7, hrsp7, fun q hq ↦ ?_, ⟨fun r hr ↦ ?_, fun q hq ↦ ?_⟩, by
      rw [hdf7, hdf6, hdf5, hdf4]⟩
  · -- Memory: the claim's effect outside the scratch stack.
    rw [hd7, hd6, hd5, hw4 q, get?_fillEff fieldMul hok]
    simp only [FInTasks]
    by_cases hin : 24 * fLo y c.start ≤ (q - y.base).toNat ∧ (q - y.base).toNat < 24 * fLo y c.stop
    · -- An entry of the claim's tasks: its factors, read outside the stack, are as at the start.
      have hreads : ∀ q', y.Reads q' → d1.get? q' = m.dmem.get? q' := fun q' hr ↦ by
        by_cases hs : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q'
        · exact absurd hr (hstackReads q' hs)
        · exact hagree q' hs
      simp only [hin, and_self, ↓reduceIte]
      unfold fillByte
      rw [ProverAsm.Runtime.fillEntry_congr fieldMul hok hreads (by have := hin.2; omega)]
    · simp only [hin, ↓reduceIte]
      exact hso1 q fun h ↦ hq (hframeS q h)
  · -- The callee-saved registers.
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hk7 .rbx (by simp)).trans ((hr6 .rbx).trans (hk5 .rbx (by simp)))
    · exact (hk7 .rbp (by simp)).trans ((hr6 .rbp).trans ((hk5' .rbp (by simp)).trans
        (hk4 .rbp (by simp))))
    · exact (hk7 .r12 (by simp)).trans ((hr6 .r12).trans ((hk5' .r12 (by simp)).trans
        (hk4 .r12 (by simp))))
    · exact (hk7 .r13 (by simp)).trans ((hr6 .r13).trans ((hk5' .r13 (by simp)).trans
        (hk4 .r13 (by simp))))
    · exact (hk7 .r14 (by simp)).trans ((hr6 .r14).trans (hk5 .r14 (by simp)))
    · exact (hk7 .r15 (by simp)).trans ((hr6 .r15).trans (hk5 .r15 (by simp)))
  · -- Mapped memory stays mapped.
    rw [hd7, hd6, hd5, hw4]
    split
    · rfl
    · exact hkept1 q hq

/-! ## The job's contract -/

/-- **`fill_eq_table`'s trampoline is a confined walk**: placed at `k`, with a stack of `S ≥ 24` bytes, its code reads only
`FillR`, the claim's chunks and its stack, and writes only the chunks and its stack; it returns with the claim's tasks run. -/
theorem fill_run (hp : Placed Closure0Closure02.code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (hS : 24 ≤ S)
    (y : FillLayout) (vt cell : BitVec 64) (stop : MachineState → Prop) :
    ProverAsm.Runtime.ClaimRunIn rt S T (ProverAsm.Runtime.fillJob y vt) cell (FillInv y) (FillJ y) (fillEff fieldMul y)
      (ProverAsm.Runtime.fillW y) (fun _ ↦ FillR y) stop := by
  intro c ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  refine Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) ?_
  refine (trampoline_run hp ⟨const_spec hp, row_spec hp, group_spec hp, vz_spec hp⟩ hS hc hcn hrdi hrsi hrdx hst hJ hinv
    (fun _ h ↦ .inl h) (fun i h1 h2 ↦ ?_) (fun i hi ↦ ?_)).monoR
    fun st ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1, h2, h3, h4, h5.trans hdf⟩
  · have hw : ProverAsm.Runtime.fillW y c (y.base + BitVec.ofNat 64 i) := by
      have := ProverAsm.Runtime.fLo_le y c.stop
      have := hinv.ok.base_lt
      unfold ProverAsm.Runtime.fillW FInTasks
      rw [sub_base _ _ (by omega)]
      exact ⟨h1, h2⟩
    exact ⟨.inr (.inl hw), .inl hw⟩
  · have h := ProverAsm.Runtime.frame_scratchRet hst hS (show 32 ≤ 24 + 8 by decide) i hi
    exact ⟨.inr (.inr h), .inr h⟩

/-- **`fill_eq_table`'s trampoline meets the job's contract**: placed at `k` (its vector code meets
`VecSpecs` by `const_spec`, `row_spec`, `group_spec`, `vz_spec`), with a stack of `S ≥ 24` bytes (its
three pushes), on every
claim of the job its effect is the claim's tasks, the entries `fillByte fieldMul`
(`fillEff fieldMul`). It needs no readiness of the claims: it holds for every `Ready`. It writes
only the output and its stack, off the runtime's state (`OffRt`), so the runtime's state and the
workers' scratches stay as they were (`RtStep` to `σ` and `lines`); the live blocks are kept
(`KeepsLiveJob`). -/
theorem fillTrampoline_live (hp : Placed Closure0Closure02.code k)
    (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (tbs : Nat → BitVec 64) (off : Nat) (hS : 24 ≤ S)
    (y : FillLayout) (vt cell : BitVec 64) (Ready : ProverAsm.Runtime.Claim → DataMem → Prop) :
    ProverAsm.Runtime.KeepsLiveJob rt S T tbs off (ProverAsm.Runtime.fillJob y vt) cell (FillInv y)
      (FillJ y) Ready (fillEff fieldMul y) Eq (fun _ ↦ []) := by
  intro _ c ⟨hc, hcn, _⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, _, hrt, htls, hoff⟩
  have hv : VecSpecs k (fun _ ↦ True) (fun _ ↦ True) := ⟨const_spec hp, row_spec hp, group_spec hp, vz_spec hp⟩
  refine (trampoline_run hp hv hS hc hcn hrdi hrsi hrdx hst hJ hinv (fun _ _ ↦ trivial)
    (fun _ _ _ ↦ ⟨trivial, trivial⟩) fun _ _ ↦ ⟨trivial, trivial⟩).step1.mono
    fun st ⟨hpc, hrsp, hso, hsv, hdf'⟩ ↦ Or.inl ⟨hpc, hrsp, σ, lines,
      ⟨⟨_, rfl, fun p hp ↦ hso p fun h ↦ hp (Or.inl h)⟩, ⟨hsv.1, fun q _ ↦ hsv.2 q⟩, hdf'.trans hdf, ?_⟩, ?_⟩
  -- The hole: memory changed only in the output and the stack, both mapped.
  · refine ProverAsm.Runtime.HoleKept.of_sameOutside (R := fun p ↦ scratch m S p ∨ y.Out p)
      (fun p hp ↦ ?_) fun p hp ↦ hp.elim (hst.isSome_of_scratch le_rfl) hinv.out_mapped.isSome_of_inRange
    rw [hso p fun h ↦ hp (.inl h), get?_fillEff fieldMul hinv.ok,
      ite_eq_right fun h ↦ hp (.inr h.out)]
  -- Memory changed only in the output and the stack.
  have hW : SameOutside m.dmem st.data.dmem
      (fun p ↦ FillJ y p ∨ ProverAsm.Runtime.scratchRet m S p) := fun p hp ↦ by
    rw [hso p fun h ↦ hp (Or.inr (by
      simp only [scratch, ProverAsm.Runtime.scratchRet, InRange] at h ⊢; omega)),
      get?_fillEff fieldMul hinv.ok, ite_eq_right fun h ↦ hp (Or.inl (Or.inl h.out))]
  exact ⟨ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt htls hsv.2 hW hoff,
    fun _ h ↦ (nomatch h), .of_live_eq rfl⟩

/-- **`fill_eq_table`'s trampoline meets the job's contract** (`JobSpec`): `fillTrampoline_live`
without its live blocks' clause. -/
theorem fillTrampoline_spec (hp : Placed Closure0Closure02.code k)
    (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (tbs : Nat → BitVec 64) (off : Nat) (hS : 24 ≤ S)
    (y : FillLayout) (vt cell : BitVec 64) (Ready : ProverAsm.Runtime.Claim → DataMem → Prop) :
    ProverAsm.Runtime.JobSpec rt S T tbs off (ProverAsm.Runtime.fillJob y vt) cell (FillInv y)
      (FillJ y) Ready (fillEff fieldMul y) Eq (fun _ ↦ []) := fun hcg c hc σ lines m hm ↦
  (fillTrampoline_live hp rt tbs off hS y vt cell Ready hcg c hc σ lines m hm).mono
    fun _ h ↦ h.imp_left fun ⟨h1, h2, σ', lines', h3, h4, h5, _⟩ ↦ ⟨h1, h2, σ', lines', h3, h4, h5⟩

end

#guard_axioms ProverX64V3Clmul.Pool.FillEq.fillTrampoline_live

end ProverX64V3Clmul.Pool.FillEq
