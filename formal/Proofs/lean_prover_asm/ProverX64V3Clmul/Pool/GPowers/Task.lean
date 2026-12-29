module

public import ProverX64V3Clmul.Pool.GPowers.Contract

/-!
# One task of the trampoline (x86-64)

`task_spec`: from the task loop's head (`L2`) at task `t`, the trampoline placed at `k` in a host
`h` writes task `t`'s chunk, the words `gWord j` of `[4096 t, min n (4096 (t + 1)))` at
`base + 8 j`, and reaches the loop's end (`L24`), keeping the loop's registers (`taskKept`), the
seed's constants and the direction flag.

The head (`head_spec`), task `0`'s seed (`seed0_spec`) and the fill (`fill_spec`) run in
`stripZmmsDfHost h`, lifted to `h` with the vector registers and the direction flag kept
(`Eventually.lift_stripZmmsDfAcc`); the other tasks' seed is `SeedSpec`. The fill's words
`gIter (gWord (4096 t)) j` are `gWord (4096 t + j)` (`gWord_add`), the bytes of `gPowersTask'`
(`filled_task`). The run reads the view's address, the view and the chunk, and writes the chunk (`step1Acc`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (WordAt gLo InTasks gByte)
open scoped Classical

@[expose] public section

/-- The registers a task keeps: the loop's. -/
def taskKept : List Reg64 := [.rcx, .rsi, .r8, .r9, .rbp, .r13, .rsp]

end

public section

theorem symByteOf_eq (x : BitVec 64) (i : Nat) : Sym.byteOf x i = ProverAsm.Runtime.byteOf x i := by
  rw [Sym.byteOf, ProverAsm.Runtime.byteOf, Nat.pow_mul]

/-- **The fill's words are task `t`'s bytes.** -/
theorem filled_task {d0 d : DataMem} {base : BitVec 64} {n t : Nat} (hn : base.toNat + 8 * n < 2 ^ 64)
    (ht : 4096 * t < n)
    (hf : Filled d0 d (base + BitVec.ofNat 64 (8 * (4096 * t))) (gWord (4096 * t))
      (min (n - 4096 * t) 4096)) (q : BitVec 64) :
    d.get? q = if InTasks base n t (t + 1) q then some (gByte gWord base q) else d0.get? q := by
  rw [hf q]
  have hlo : gLo n t = 4096 * t := by simp only [gLo]; omega
  have hhi : gLo n (t + 1) = 4096 * t + min (n - 4096 * t) 4096 := by simp only [gLo]; omega
  have h8 : (BitVec.ofNat 64 (8 * (4096 * t))).toNat = 8 * (4096 * t) := by
    rw [BitVec.toNat_ofNat]; omega
  have key : (q - (base + BitVec.ofNat 64 (8 * (4096 * t)))).toNat < 8 * min (n - 4096 * t) 4096 ↔
      InTasks base n t (t + 1) q := by
    simp only [InTasks, hlo, hhi]
    constructor <;> intro h <;> bv_omega
  by_cases h : InTasks base n t (t + 1) q
  · have h' := h
    simp only [InTasks, hlo] at h'
    have he : (q - (base + BitVec.ofNat 64 (8 * (4096 * t)))).toNat =
        (q - base).toNat - 8 * (4096 * t) := by bv_omega
    rw [ite_eq_left (key.mpr h), ite_eq_left h, gByte, he, ← gWord_add, symByteOf_eq,
      show 4096 * t + ((q - base).toNat - 8 * (4096 * t)) / 8 = (q - base).toNat / 8 by omega,
      show ((q - base).toNat - 8 * (4096 * t)) % 8 = (q - base).toNat % 8 by omega]
  · rw [ite_eq_right (fun h' ↦ h (key.mp h')), ite_eq_right h]

variable [h : Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **One task.** -/
theorem task_spec (hp : Placed Closure0Closure0.code k) (hs : SeedSpec k Rd Wr) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) {e v base : BitVec 64} {n t : Nat}
    (hr8 : reg st.data .r8 = e) (hrsi : reg st.data .rsi = BitVec.ofNat 64 t)
    (hr9 : reg st.data .r9 = evenMask) (hc : Consts st.data.zmms)
    (hv : WordAt st.data.dmem (e + 8#64) 8 v.toNat) (hb : WordAt st.data.dmem v 8 base.toNat)
    (hw : WordAt st.data.dmem (v + 8#64) 8 4096) (hn : WordAt st.data.dmem (v + 16#64) 8 n)
    (hev : (e + 8#64).toNat + 8 ≤ 2 ^ 64) (hvw : v.toNat + 24 ≤ 2 ^ 64)
    (hn64 : base.toNat + 8 * n < 2 ^ 64) (ht : t < (n + 4096 - 1) / 4096)
    (hmap : Mapped st.data.dmem base (8 * n))
    (hRe : ∀ i < 8, Rd (e + 8#64 + BitVec.ofNat 64 i)) (hRv : ∀ i < 24, Rd (v + BitVec.ofNat 64 i))
    (hW : ∀ i, 8 * gLo n t ≤ i → i < 8 * gLo n (t + 1) →
      Rd (base + BitVec.ofNat 64 i) ∧ Wr (base + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      (∀ r ∈ taskKept, reg st'.data r = reg st.data r) ∧ Consts st'.data.zmms ∧
      st'.data.df = st.data.df ∧
      ∀ q, st'.data.dmem.get? q =
        if InTasks base n t (t + 1) q then some (gByte gWord base q) else st.data.dmem.get? q) st := by
  have hS := scalarAt_strip (h := h) hp
  obtain ⟨hH, hF, -⟩ := id hS
  have hA : ∀ j, @Host.addrOf (stripZmmsDfHost h) j = Host.addrOf j := addrOf_stripZmmsDfHost h
  have ht' : 4096 * t < n := by omega
  -- The head.
  refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@head_spec (stripZmmsDfHost h) k Rd Wr hH st
    (by rw [hA]; exact hpc) e v base n t hr8 hrsi hv hb hw hn hev hvw hn64 ht hRe hRv))
    fun st1 ⟨⟨hpc1, hd1, hk1, hrdx1, hrdi1, hr101⟩, hz1, hdf1⟩ ↦ ?_
  simp only [hA] at hpc1
  have hk1' : ∀ r ∈ Reg64.r8 :: keptRegs, reg st1.data r = reg st.data r := hk1
  -- The seed `gWord (4096 t)`, at `L16`.
  have seed : Eventually (step1Acc Rd Wr Host.exe) (fun st2 ↦ st2.pc = Host.addrOf (k + b17Offset) ∧
      reg st2.data .rax = gWord (4096 * t) ∧ (∀ r ∈ seedKept, reg st2.data r = reg st1.data r) ∧
      st2.data.dmem = st1.data.dmem ∧ st2.data.df = st1.data.df ∧ Consts st2.data.zmms) st1 := by
    by_cases h0 : t = 0
    · rw [ite_eq_left h0] at hpc1
      refine (Eventually.lift_stripZmmsDfAcc (@seed0_spec (stripZmmsDfHost h) k Rd Wr hS st1
        (by rw [hA]; exact hpc1))).monoR fun st2 ⟨⟨hpc2, hrax2, hk2, hd2⟩, hz2, hdf2⟩ ↦
          ⟨by rw [← hA]; exact hpc2, by rw [hrax2, h0]; rfl,
            fun r hr ↦ hk2 r (by rintro rfl; simp [seedKept] at hr), hd2, hdf2,
            by rw [hz2, hz1]; exact hc⟩
    · rw [ite_eq_right h0] at hpc1
      exact hs st1 hpc1 (by rw [hz1]; exact hc) ((hk1' .r9 (by simp [keptRegs])).trans hr9)
        (4096 * t) (by omega) (by omega) hr101
  refine Eventually.bindR seed fun st2 ⟨hpc2, hrax2, hk2, hd2, hdf2, hc2⟩ ↦ ?_
  -- The fill.
  have hrdx2 : reg st2.data .rdx = base + BitVec.ofNat 64 (8 * (4096 * t)) :=
    (hk2 .rdx (by simp [seedKept])).trans hrdx1
  have hrdi2 : reg st2.data .rdi = BitVec.ofNat 64 (min (n - 4096 * t) 4096) :=
    (hk2 .rdi (by simp [seedKept])).trans hrdi1
  have hp8 : (base + BitVec.ofNat 64 (8 * (4096 * t))).toNat = base.toNat + 8 * (4096 * t) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine (Eventually.lift_stripZmmsDfAcc (@fill_spec (stripZmmsDfHost h) k Rd Wr hF st2
    (by rw [hA]; exact hpc2) (min (n - 4096 * t) 4096) (by omega) (by omega) hrdi2
    (by rw [hrdx2, hp8]; omega)
    (by rw [hrdx2, hd2, hd1]; exact mapped_sub hmap (by omega)) (by
      rw [hrdx2]
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hW _ ?_ ?_ <;> simp only [gLo] <;> omega))).monoR
    fun st3 ⟨⟨hpc3, hk3, _, _, hf3⟩, hz3, hdf3⟩ ↦ ⟨by rw [← hA]; exact hpc3, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact (hk3 r (by revert hr; cases r <;> simp [taskKept, fillKept])).trans
      ((hk2 r (by revert hr; cases r <;> simp [taskKept, seedKept])).trans
        (hk1' r (by revert hr; cases r <;> simp [taskKept, keptRegs])))
  · rw [hz3]
    exact hc2
  · rw [hdf3, hdf2, hdf1]
  · rw [hrdx2, hrax2, hd2, hd1] at hf3
    exact filled_task hn64 ht' hf3

end

end ProverX64V3Clmul.Pool.GPowers
