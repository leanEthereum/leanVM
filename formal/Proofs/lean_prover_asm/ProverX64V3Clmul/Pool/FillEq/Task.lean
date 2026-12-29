module

public import ProverX64V3Clmul.Pool.FillEq.Rows
public import ProverX64V3Clmul.Pool.FillEq.RowsHead

/-!
# One task of the trampoline (x86-64)

`task_spec`: from the task loop's head (`L2`) at task `t`, the trampoline placed at `k` in a host
`h` writes task `t`'s chunk, the entries `w t` to `min n (w (t + 1))` (`Written`), and reaches the
loop's end (`L21`), keeping the loop's registers (`taskKept`), YMM0 and the direction flag.

The head (`head_spec`), the rows' head (`rows_head_spec`) and the setup (`setup_spec`) run in
`stripZmmsDfHost h`, lifted to `h` with the vector registers and the direction flag kept; then the
rows (`row_loop`). With `n = H L` and `w = rows L`, the chunk has `min (H - rows t) rows` rows of
`L` entries (`chunk_rows`).
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverAsm.Runtime (WordAt FillLayout FillOk fLo wordOf)
open ProverX64V3Clmul.Pool.GPowers (words2 words3)

@[expose] public section

/-- The registers a task keeps: the loop's. -/
def taskKept : List Reg64 := [.rcx, .rsi, .r9, .rbp, .r12, .r13, .rsp]

end

public section

theorem WordAt.lt64 {d : DataMem} {a : BitVec 64} {x : Nat} (h : WordAt d a 8 x) : x < 2 ^ 64 := by
  rw [← h.2]
  exact wordOf_lt d a 8

/-- **The rows of a chunk**: below the task count, the chunk's first row `rows t` is below `H`, its
length is `min (H - rows t) rows` rows of `L` entries, and its end is the next chunk's start. -/
theorem chunk_rows {y : FillLayout} (hok : FillOk y) {t : Nat} (ht : t < y.tasks) :
    y.rows * t < y.H ∧ y.width * t = y.rows * t * y.L ∧
    min (y.n - y.width * t) y.width = min (y.H - y.rows * t) y.rows * y.L ∧
    min (min (y.n - y.width * t) y.width / y.L) (y.H - y.rows * t) = min (y.H - y.rows * t) y.rows ∧
    fLo y (t + 1) = y.rows * t * y.L + min (y.H - y.rows * t) y.rows * y.L := by
  have hL := hok.L_pos
  have hw0 : 0 < y.width := Nat.mul_pos hok.rows_pos hL
  have hwt : y.width * t < y.n := by
    have h := (Nat.le_div_iff_mul_le hw0).mp (show t + 1 ≤ (y.n + y.width - 1) / y.width from ht)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t] at h
    omega
  have hwe : y.width * t = y.rows * t * y.L := by
    simp only [FillLayout.width]; rw [Nat.mul_right_comm]
  have hrt : y.rows * t < y.H := by
    have : y.rows * t * y.L < y.H * y.L := by rw [← hwe, ← hok.n_eq]; exact hwt
    exact Nat.lt_of_mul_lt_mul_right this
  have hsub : y.n - y.width * t = (y.H - y.rows * t) * y.L := by
    rw [hok.n_eq, hwe, Nat.sub_mul]
  have hmin : ∀ a b : Nat, min (a * y.L) (b * y.L) = min a b * y.L := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right _ h)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_right _ h)]
  have hlen : min (y.n - y.width * t) y.width = min (y.H - y.rows * t) y.rows * y.L := by
    rw [hsub, show y.width = y.rows * y.L from rfl, hmin]
  refine ⟨hrt, hwe, hlen, ?_, ?_⟩
  · rw [hlen, Nat.mul_div_cancel _ hL]
    exact Nat.min_eq_left (Nat.min_le_left _ _)
  · have e1 : y.width * (t + 1) = y.rows * t * y.L + y.rows * y.L := by
      rw [Nat.mul_add, Nat.mul_one, hwe]; rfl
    have e2 : y.n = y.rows * t * y.L + (y.H - y.rows * t) * y.L := by
      rw [hok.n_eq, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hrt)]
    simp only [fLo]
    rw [e1, e2, ← hmin]
    omega

variable [h : Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **One task.** -/
theorem task_spec (hp : Placed Closure0Closure02.code k) (hv : VecSpecs k Rd Wr) {y : FillLayout}
    (hok : FillOk y) {d0 : DataMem} (hlowm : Mapped d0 y.lp (24 * y.L))
    (houtm : Mapped d0 y.base (24 * y.n)) (hhighm : Mapped d0 y.hp (24 * y.H))
    (hwd : ∀ w ∈ y.words, WordAt d0 w.1 8 w.2)
    (hwa : ∀ w ∈ y.words, w.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ y.Out (w.1 + BitVec.ofNat 64 i))
    (henv : y.e.toNat + 16 ≤ 2 ^ 64 ∧ y.v.toNat + 24 ≤ 2 ^ 64 ∧ y.caps.toNat + 24 ≤ 2 ^ 64 ∧
      (y.lowV + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ (y.highV + 8#64).toNat + 16 ≤ 2 ^ 64)
    {lo t : Nat} (ht : t < y.tasks) (hlo : lo ≤ 24 * (y.width * t))
    (hR : ∀ q, FillR y q → Rd q) (hWo : ∀ i, 24 * fLo y t ≤ i → i < 24 * fLo y (t + 1) →
      Rd (y.base + BitVec.ofNat 64 i) ∧ Wr (y.base + BitVec.ofNat 64 i)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hr9 : reg st.data .r9 = y.e)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 t) (hz0 : st.data.zmms.get (.ymm .mm0) = gSpill)
    (hw : Written y d0 st.data.dmem lo (24 * (y.width * t))) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      (∀ r ∈ taskKept, reg st'.data r = reg st.data r) ∧ st'.data.zmms.get (.ymm .mm0) = gSpill ∧
      st'.data.df = st.data.df ∧ Written y d0 st'.data.dmem lo (24 * fLo y (t + 1))) st := by
  have hS := scalarAt_strip (h := h) hp
  have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
  obtain ⟨hrt, hwe, hlen, hnr, hfl⟩ := chunk_rows hok ht
  have hL0 := hok.L_pos
  have hrows0 := hok.rows_pos
  have hwn : y.width * t ≤ y.n := by
    rw [hwe, hok.n_eq]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hrt)
  have hword : ∀ {a : BitVec 64} {x : Nat}, (a, x) ∈ y.words → WordAt st.data.dmem a 8 x :=
    fun hm ↦ (hwd _ hm).of_agree fun i hi ↦ hw.outside (by omega) ((hwa _ hm).2 i hi)
  have hn64 : y.n < 2 ^ 64 := WordAt.lt64 (hword (a := y.v + 16#64) (x := y.n) (by simp [FillLayout.words]))
  have hw64 : y.width < 2 ^ 64 := WordAt.lt64 (hword (a := y.v + 8#64) (x := y.width) (by simp [FillLayout.words]))
  have hL64 : y.L < 2 ^ 64 := WordAt.lt64 (hword (a := y.lowV + 16#64) (x := y.L) (by simp [FillLayout.words]))
  have hH64 : y.H < 2 ^ 64 := WordAt.lt64 (hword (a := y.highV + 16#64) (x := y.H) (by simp [FillLayout.words]))
  have hrows64 : y.rows < 2 ^ 64 := WordAt.lt64 (hword (a := y.rowsp) (x := y.rows) (by simp [FillLayout.words]))
  have wIn : ∀ {a : BitVec 64} {x : Nat}, (a, x) ∈ y.words → ∀ i < 8, Rd (a + BitVec.ofNat 64 i) := fun hm ↦ word_in hR hm
  have h16 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by rw [BitVec.add_assoc]; rfl
  -- The head.
  refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@head_spec (stripZmmsDfHost h) k Rd Wr hS st
    (by rw [hA]; exact hpc) y.e y.f y.v y.base y.width y.n t hr9 hrsi
    (hword (by simp [FillLayout.words])) (hword (by simp [FillLayout.words]))
    (hword (by simp [FillLayout.words])) (hword (by simp [FillLayout.words]))
    (hword (by simp [FillLayout.words])) henv.1 henv.2.1 hn64 hw64
    (Nat.mul_pos hrows0 hL0) ht
    (words2 (wIn (x := y.f.toNat) (by simp [FillLayout.words])) (wIn (x := y.v.toNat) (by simp [FillLayout.words])))
    (words3 (wIn (x := y.base.toNat) (by simp [FillLayout.words])) (wIn (x := y.width) (by simp [FillLayout.words]))
      (wIn (x := y.n) (by simp [FillLayout.words])))))
    fun st1 ⟨⟨hpc1, hd1, hk1, hr101, hr81, hrdi1⟩, hz1, hdf1⟩ ↦ ?_
  simp only [hA] at hpc1
  rw [hlen] at hr81
  -- The rows' head.
  have hc : CapsAt st1.data.dmem y.f y.caps y.lowV y.highV y.rowsp y.lp y.hp y.L y.H y.rows := by
    rw [hd1]
    exact ⟨hword (by simp [FillLayout.words]), hword (by simp [FillLayout.words]),
      hword (by simp [FillLayout.words]), hword (by simp [FillLayout.words]),
      hword (by simp [FillLayout.words]), hword (by simp [FillLayout.words]),
      hword (by simp [FillLayout.words]), hword (by simp [FillLayout.words]),
      hword (by simp [FillLayout.words]), (hwa (y.f, y.caps.toNat) (by simp [FillLayout.words])).1,
      henv.2.2.1, henv.2.2.2.1, henv.2.2.2.2,
      (hwa (y.rowsp, y.rows) (by simp [FillLayout.words])).1⟩
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hd1 hk1 hr101 hr81 hrdi1 hz1 hdf1 hc
  subst hpc1
  have hk1' : ∀ r ∈ Reg64.r9 :: headKept, reg d1 r = reg st.data r := hk1
  have hlen64 : min (y.H - y.rows * t) y.rows * y.L < 2 ^ 64 := by
    rw [← hlen]
    have := Nat.min_le_right (y.n - y.width * t) y.width
    omega
  have hrh := @rows_head_spec (stripZmmsDfHost h) k Rd Wr hS d1 y.f y.caps y.lowV y.highV y.rowsp y.lp
    y.hp _ y.L y.H y.rows t hc hrdi1 (by rw [hk1' .rsi (by simp [headKept]), hrsi]) hr81 hlen64
    hL64 hH64 hrows64 hL0 (Nat.le_of_lt hrt) (wIn (x := y.caps.toNat) (by simp [FillLayout.words]))
    (words3 (wIn (x := y.lowV.toNat) (by simp [FillLayout.words])) (wIn (x := y.highV.toNat) (by simp [FillLayout.words]))
      (wIn (x := y.rowsp.toNat) (by simp [FillLayout.words])))
    (words2 (wIn (x := y.lp.toNat) (by simp [FillLayout.words])) (by
      rw [h16]; exact wIn (x := y.L) (by simp [FillLayout.words])))
    (words2 (wIn (x := y.hp.toNat) (by simp [FillLayout.words])) (by
      rw [h16]; exact wIn (x := y.H) (by simp [FillLayout.words])))
    (wIn (x := y.rows) (by simp [FillLayout.words]))
  simp only [hA] at hrh
  refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc hrh)
    fun st2 ⟨⟨hpc2, hd2, hk2, hrdi2, hrbx2, hr112, hrax2⟩, hz2, hdf2⟩ ↦ ?_
  have hnr' : min (min (y.H - y.rows * t) y.rows * y.L / y.L) (y.H - y.rows * t) =
      min (y.H - y.rows * t) y.rows := by rw [← hlen]; exact hnr
  rw [hnr'] at hpc2 hrax2
  have hnr0 : min (y.H - y.rows * t) y.rows ≠ 0 := by omega
  rw [ite_eq_right hnr0] at hpc2
  have hk2' : ∀ r ∈ rowKept, reg st2.data r = reg d1 r := hk2
  -- The setup.
  have hr102 : reg st2.data .r10 = y.base + BitVec.ofNat 64 (24 * (y.width * t)) :=
    (hk2' .r10 (by simp [rowKept])).trans hr101
  have hsu := @setup_spec (stripZmmsDfHost h) k Rd Wr hS st2 y.lowV y.lp _ y.L (by rw [hA]; exact hpc2)
    hr112 hrbx2 hr102 (by rw [hd2, hd1]; exact hword (by simp [FillLayout.words]))
    (hwa (y.lowV + 8#64, y.lp.toNat) (by simp [FillLayout.words])).1 hL64
    (by have := hok.L_four; omega) (wIn (x := y.lp.toNat) (by simp [FillLayout.words]))
  refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc hsu)
    fun st3 ⟨⟨hpc3, hd3, hk3, hrdx3, hr83, hr103, hr113, hrbx3⟩, hz3, hdf3⟩ ↦ ?_
  simp only [hA] at hpc3
  have hk3' : ∀ r ∈ setupKept, reg st3.data r = reg st2.data r := hk3
  -- The rows.
  have hw3 : Written y d0 st3.data.dmem lo (24 * (y.rows * t * y.L + 0 * y.L)) := by
    rw [hd3, hd2, hd1, Nat.zero_mul, Nat.add_zero, ← hwe]
    exact hw
  refine (row_loop hp hv hok hlowm houtm hhighm (R0 := y.rows * t)
    (nr := min (y.H - y.rows * t) y.rows) (by rw [← hwe]; exact hlo) (by omega)
    (by have := hok.L_four; omega)
    (fun i hi ↦ hR _ (.inl (.inr (ProverAsm.Runtime.inRange_ofNat hi (by have := hok.lp_lt; omega)))))
    (fun i hi ↦ hR _ (.inl (.inl (ProverAsm.Runtime.inRange_ofNat hi (by have := hok.hp_lt; omega)))))
    (fun i h1 h2 ↦ hWo i (by rw [show fLo y t = y.width * t from Nat.min_eq_right hwn, hwe]; exact h1)
      (by rw [hfl]; exact h2)) _ 0 st3 (Nat.zero_add _) (by omega) hpc3 hrbx3
    ((hk3' .rax (by simp [setupKept])).trans hrax2) hrdx3 hr83
    (by rw [hr103, Nat.zero_mul, Nat.add_zero, ← hwe]) hr113
    ((hk3' .rdi (by simp [setupKept])).trans hrdi2) (by rw [hz3, hz2, hz1]; exact hz0) hw3).monoR
    fun st4 ⟨hpc4, hk4, hz4, hdf4, hw4⟩ ↦ ⟨hpc4, fun r hr ↦ ?_, hz4,
      by rw [hdf4, hdf3, hdf2, hdf1], by rw [hfl]; exact hw4⟩
  exact ((hk4 r (by revert hr; cases r <;> simp [taskKept, rowsKept])).trans
    (hk3' r (by revert hr; cases r <;> simp [taskKept, setupKept]))).trans
    ((hk2' r (by revert hr; cases r <;> simp [taskKept, rowKept])).trans
      (hk1' r (by revert hr; cases r <;> simp [taskKept, headKept])))

end

end ProverX64V3Clmul.Pool.FillEq
