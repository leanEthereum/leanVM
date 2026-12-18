module

public import FieldAsm.X64.Narrow
public import FieldAsm.X64.Inv
public import FieldAsm.Common.EInv

/-!
# The `E` inverse

`eInvAvx512` and `eInvAvx` run three glue fragments between proved contracts, each used as a black box.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- A fragment then the next: the first runs into a state from which the second runs. -/
theorem wp_append [Host] {p q : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (h : p.wp (fun s' => q.wp Q E s') E s) : (p ++ q).wp Q E s := by
  intro k hk
  obtain ⟨hp, hq⟩ := List.IsInfixAt.append hk
  refine eventually_trans _ _ _ _ (h k hp) ?_
  rintro ⟨s', a⟩ (⟨ha, hrun⟩ | hE)
  · dsimp only at ha hrun
    subst ha
    refine eventually_trans _ _ _ _ (hrun (k + p.length) hq) fun _ hb => Eventually.done _ ?_
    rcases hb with ⟨hend, hq⟩ | hE
    · exact Or.inl ⟨by rw [hend, List.length_append, Nat.add_assoc], hq⟩
    · exact Or.inr hE
  · exact Eventually.done _ (Or.inr hE)

/-- A fragment's contract, then the rest from wherever it ends. -/
theorem wp_runs [Host] {p q : Program} {P Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (h : Runs p s P) (hk : ∀ s', P s' → q.wp Q E s') : (p ++ q).wp Q E s :=
  wp_append (Program.wp_mono hk (fun _ _ h => h.elim) h)

/-- A write of a general register leaves the vector registers. -/
theorem get_setReg (s : MachineData) (r : Reg64) (v : BitVec 64) (a : AvxReg .W128) :
    (s.setReg (.low r .W64) v).zmms.get a = s.zmms.get a := rfl

/-- A write of a vector register leaves the general ones. -/
theorem regs_setAvxReg (s : MachineData) (r : AvxReg .W128) (v : BitVec 128) : (s.setAvxReg r v).regs = s.regs :=
  rfl

/-- A quadword zero-extended to 128 bits. -/
theorem zeroExtend_q2 (v : BitVec 64) : v.zeroExtend 128 = q2 0 v := by
  show v.setWidth 128 = _
  rw [q2, BitVec.setWidth_eq_append (by decide)]
  rfl

/-- The low quadword of `q2 h l`, as `vmovq` takes it. -/
theorem extractLsb'_q2 (h l : BitVec 64) : (q2 h l).extractLsb' 0 64 = l :=
  (extractLsb'_eq_low _).trans (low_q2 h l)

/-- Discharges the frame of a run of listed register writes, vector or general. -/
scoped macro "einv_keeps" : tactic => `(tactic| (
  repeat (first
    | with_reducible refine KeepsGprs.set ?_ (by simp)
    | with_reducible refine KeepsGprs.setReg ?_ (by simp))
  exact KeepsGprs.refl _ _ _))

/-- `e_inv_frob_avx.s` loads `EMul`'s operands `σ(x)` and `σ²(x)`, and keeps `x` in `xmm15` and `r8`. -/
theorem wp_frob [Host] {q : Program} {Q : MachineData → Prop} {X : Int64 → MachineData → Prop} (x : E)
    (s : MachineData) (h0 : xmm s .mm0 = pair x.c0 x.c1) (h1 : low (xmm s .mm1) = bits x.c2)
    (hk : ∀ s', xmm s' .mm0 = pair (E.frobenius x).c0 (E.frobenius x).c1 →
      xmm s' .mm1 = pair (E.frobenius x).c2 (E.frobenius x).c2 →
      xmm s' .mm2 = pair (E.frobenius (E.frobenius x)).c0 (E.frobenius (E.frobenius x)).c1 →
      xmm s' .mm3 = pair (E.frobenius (E.frobenius x)).c2 (E.frobenius (E.frobenius x)).c2 →
      xmm s' .mm15 = pair x.c0 x.c1 → s'.regs.get64 .r8 = bits x.c2 → KeepsGprs eInvGprs eInvWrites s s' →
      q.wp Q X s') :
    (Code.X64.eInvFrobAvx ++ q).wp Q X s := by
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  simp only [Code.X64.eInvFrobAvx, List.cons_append, List.nil_append]
  repeat field_step
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_ (by einv_keeps)
  all_goals simp only [xmm, E.frobenius, pair_eq_q2, bits_add] at h0 h1 ⊢
  all_goals field_eval [get_setReg, h0, h1]
  · rw [BitVec.xor_comm]
  · rw [BitVec.xor_comm]
  · rw [BitVec.xor_comm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp only [regs_setAvxReg, regs_setReg, get64_set64, ite_true]
    exact extractLsb'_q2 _ _

/-- `e_inv_norm_avx.s` loads `EMul`'s operands `x` and `m`, and keeps `m` in `xmm15` and `r9`. -/
theorem wp_norm [Host] {q : Program} {Q : MachineData → Prop} {X : Int64 → MachineData → Prop} (x m : E)
    (s : MachineData) (h0 : xmm s .mm0 = pair m.c0 m.c1) (h1 : low (xmm s .mm1) = bits m.c2)
    (h15 : xmm s .mm15 = pair x.c0 x.c1) (h8 : s.regs.get64 .r8 = bits x.c2)
    (hk : ∀ s', xmm s' .mm0 = pair x.c0 x.c1 → xmm s' .mm1 = pair x.c2 x.c2 → xmm s' .mm2 = pair m.c0 m.c1 →
      xmm s' .mm3 = pair m.c2 m.c2 → xmm s' .mm15 = pair m.c0 m.c1 → s'.regs.get64 .r9 = bits m.c2 →
      KeepsGprs eInvGprs eInvWrites s s' → q.wp Q X s') :
    (Code.X64.eInvNormAvx ++ q).wp Q X s := by
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  simp only [Code.X64.eInvNormAvx, List.cons_append, List.nil_append]
  have h8' (v : BitVec 64) : (s.regs.set64 .r9 v).get64 .r8 = bits x.c2 :=
    (get64_set64 _ _ _ _).trans h8
  repeat field_step
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_ (by einv_keeps)
  all_goals simp only [xmm, pair_eq_q2] at h0 h1 h15 ⊢
  all_goals field_eval [get_setReg, h0, h1, h15, regs_setAvxReg, regs_setReg, get_low64, AvxWidth.bits,
    zeroExtend_q2, h8', get64_set64, ite_true, Width.bits, extractLsb'_q2]

/-- `e_inv_mul_avx.s` loads `EMulK`'s operands `m` and `n`. -/
theorem wp_mul [Host] {q : Program} {Q : MachineData → Prop} {X : Int64 → MachineData → Prop} (m : E) (n : K)
    (s : MachineData) (h0 : low (xmm s .mm0) = bits n) (h15 : xmm s .mm15 = pair m.c0 m.c1)
    (h9 : s.regs.get64 .r9 = bits m.c2)
    (hk : ∀ s', xmm s' .mm0 = pair m.c0 m.c1 → low (xmm s' .mm1) = bits m.c2 → low (xmm s' .mm2) = bits n →
      KeepsGprs eInvGprs eInvWrites s s' → q.wp Q X s') :
    (Code.X64.eInvMulAvx ++ q).wp Q X s := by
  obtain ⟨u, h0⟩ := exists_eq_q2 h0
  simp only [Code.X64.eInvMulAvx, List.cons_append, List.nil_append]
  repeat field_step
  refine hk _ ?_ ?_ ?_ (by einv_keeps)
  all_goals simp only [xmm, pair_eq_q2] at h0 h15 ⊢
  all_goals field_eval [get_setReg, h0, h15, regs_setAvxReg, get_low64, AvxWidth.bits, zeroExtend_q2, h9]

/-- The `E` inverse's fragments compute `x⁻¹`, around any `E` product that meets its contract. -/
theorem e_inv_of (eMul : Program) (hMul : EMul eMul eMulWrites) :
    EInv (Code.X64.eInvFrobAvx ++ eMul ++ Code.X64.eInvNormAvx ++ eMul ++ Code.X64.kInvAvx ++ Code.X64.eInvMulAvx ++
      Code.X64.eMulKAvx) eInvGprs eInvWrites := by
  intro _ x s h0 h1 h4 hP
  have spill_of {s' : MachineData} (h : KeepsGprs eInvGprs eInvWrites s s') : xmm s' .mm4 = spill := by
    rw [xmm_eq_of_get512 (h.2.2.2 .mm4 (by simp)), h4]
  have widen {s' s'' : MachineData} (h : Keeps eMulWrites s' s'') : KeepsGprs eInvGprs eInvWrites s' s'' :=
    (h.keepsGprs eInvGprs).mono (fun _ h => h) (by simp)
  simp only [Runs, List.append_assoc]
  refine wp_frob x s h0 h1 fun s1 a0 a1 a2 a3 a15 a8 f1 => ?_
  refine wp_runs (hMul _ _ s1 a0 a1 a2 a3 (spill_of f1)) fun s2 ⟨b0, b1, f2⟩ => ?_
  have f2' := f1.trans (widen f2)
  refine wp_norm x _ s2 b0 b1 (by rw [xmm_eq_of_get512 (f2.2.2.2.2 .mm15 (by simp)), a15]) (by rw [f2.1, a8])
    fun s3 c0 c1 c2 c3 c15 c9 f3 => ?_
  have f3' := f2'.trans f3
  refine wp_runs (hMul _ _ s3 c0 c1 c2 c3 (spill_of f3')) fun s4 ⟨d0, d1, f4⟩ => ?_
  have f4' := f3'.trans (widen f4)
  have hP4 : Powers s4.dmem (s4.regs.get64 .rdi) := by
    rw [f4'.1 .rdi (by simp), f4'.2.2.1]
    exact hP
  have d0' : low (xmm s4 .mm0) = bits (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0 := by
    rw [d0, pair_eq_q2, low_q2]
  refine wp_runs (k_inv_avx _ s4 d0' (spill_of f4') hP4) fun s5 ⟨e0, f5⟩ => ?_
  have f5' := f4'.trans (f5.mono (by simp) (by simp))
  refine wp_mul _ _ s5 e0
    (by rw [xmm_eq_of_get512 (f5.2.2.2 .mm15 (by simp)), xmm_eq_of_get512 (f4.2.2.2.2 .mm15 (by simp)), c15])
    (by rw [f5.1 .r9 (by simp), f4.1, c9]) fun s6 g0 g1 g2 f6 => ?_
  have f6' := f5'.trans f6
  refine Program.wp_mono (fun s7 ⟨k0, k1, f7⟩ => ?_) (fun _ _ h => h) (e_mul_k_avx _ _ s6 g0 g1 g2 (spill_of f6'))
  rw [inv_eq_mul_ofK]
  exact ⟨k0, k1, f6'.trans ((f7.keepsGprs eInvGprs).mono (fun _ h => h) (by simp))⟩

/-- `eInvAvx512` computes the `E` inverse. -/
theorem e_inv_avx512 : EInv Code.X64.eInvAvx512 eInvGprs eInvWrites :=
  e_inv_of _ e_mul_avx512

/-- `eInvAvx` computes the `E` inverse. -/
theorem e_inv_avx : EInv Code.X64.eInvAvx eInvGprs eInvWrites :=
  e_inv_of _ e_mul_avx

end FieldAsm.X64
