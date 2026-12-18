module

public import FieldAsm.Arm.Narrow
public import FieldAsm.Arm.Inv
public import FieldAsm.Common.EInv

/-!
# The AArch64 `E` inverse

`eInvNeonSha3` and `eInvNeon` run four glue fragments between proved contracts, each used as a black box.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm NativeRustcArm

/-- Two doublewords side by side, as `zip1` writes them. -/
theorem append_eq_q2 (h l : BitVec 64) : h ++ l = q2 h l := rfl

/-- Evaluates the vector registers a glue fragment left, from the inputs `hs`. -/
scoped macro "einv_eval" " [" hs:ident,* "]" : tactic => `(tactic| (
  arm_eval [$[$hs],*]
  simp only [BitVec.or_self, append_eq_q2, lane0_q2, lane1_q2, q2_xor, low_q2]))

/-- A fragment then the next: the first runs into a state from which the second runs. -/
theorem runs_append [Host] {p q : Program} {Q : MachineData → Prop} {s : MachineData}
    (h : Runs p s fun s' => Runs q s' Q) : Runs (p ++ q) s Q := by
  intro k hk
  obtain ⟨hp, hq⟩ := List.IsInfixAt.append hk
  refine eventually_trans _ _ _ _ (h k hp) ?_
  rintro ⟨s', a⟩ ⟨ha, hrun⟩
  dsimp only at ha hrun
  subst ha
  refine eventually_trans _ _ _ _ (hrun (k + p.length) hq) fun _ ⟨hend, hQ⟩ => Eventually.done _ ⟨?_, hQ⟩
  rw [hend, List.length_append, Nat.add_assoc]

/-- A fragment's contract, then the rest from wherever it ends. -/
theorem runs_runs [Host] {p q : Program} {P Q : MachineData → Prop} {s : MachineData} (h : Runs p s P)
    (hk : ∀ s', P s' → Runs q s' Q) : Runs (p ++ q) s Q :=
  runs_append fun k hk' => eventually_weaken _ _ _ _ (fun _ ⟨ha, hp⟩ => ⟨ha, hk _ hp⟩) (h k hk')

/-- `e_inv_frob_neon.s` loads `EMul`'s operands `σ(x)` and `σ²(x)`, and keeps `x` in `v29` and `v30`. -/
theorem runs_frob [Host] {q : Program} {Q : MachineData → Prop} (x : E) (s : MachineData)
    (h0 : vreg s .V0 = pair x.c0 x.c1) (h1 : low (vreg s .V1) = bits x.c2)
    (hk : ∀ s', vreg s' .V0 = pair (E.frobenius x).c0 (E.frobenius x).c1 →
      vreg s' .V1 = pair (E.frobenius x).c2 (E.frobenius x).c2 →
      vreg s' .V2 = pair (E.frobenius (E.frobenius x)).c0 (E.frobenius (E.frobenius x)).c1 →
      vreg s' .V3 = pair (E.frobenius (E.frobenius x)).c2 (E.frobenius (E.frobenius x)).c2 →
      vreg s' .V29 = pair x.c0 x.c1 → low (vreg s' .V30) = bits x.c2 →
      Keeps [.V0, .V1, .V2, .V3, .V5, .V29, .V30] s s' → Runs q s' Q) :
    Runs (Code.Arm.eInvFrobNeon ++ q) s Q := by
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  simp only [Code.Arm.eInvFrobNeon, List.cons_append, List.nil_append]
  repeat arm_step
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_ (by arm_keeps)
  all_goals simp only [vreg, E.frobenius, pair_eq_q2, bits_add] at h0 h1 ⊢
  all_goals einv_eval [h0, h1]
  rw [BitVec.xor_comm (bits x.c2), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `e_inv_norm_neon.s` loads `EMul`'s operands `x` and `m`, and keeps `m` in `v29` and `v30`. -/
theorem runs_norm [Host] {q : Program} {Q : MachineData → Prop} (x m : E) (s : MachineData)
    (h0 : vreg s .V0 = pair m.c0 m.c1) (h1 : low (vreg s .V1) = bits m.c2) (h29 : vreg s .V29 = pair x.c0 x.c1)
    (h30 : low (vreg s .V30) = bits x.c2)
    (hk : ∀ s', vreg s' .V0 = pair x.c0 x.c1 → vreg s' .V1 = pair x.c2 x.c2 → vreg s' .V2 = pair m.c0 m.c1 →
      vreg s' .V3 = pair m.c2 m.c2 → vreg s' .V29 = pair m.c0 m.c1 → vreg s' .V30 = pair m.c2 m.c2 →
      Keeps [.V0, .V1, .V2, .V3, .V29, .V30] s s' → Runs q s' Q) :
    Runs (Code.Arm.eInvNormNeon ++ q) s Q := by
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  obtain ⟨v, h30⟩ := exists_eq_q2 h30
  simp only [Code.Arm.eInvNormNeon, List.cons_append, List.nil_append]
  repeat arm_step
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_ (by arm_keeps)
  all_goals simp only [vreg, pair_eq_q2] at h0 h1 h29 h30 ⊢
  all_goals einv_eval [h0, h1, h29, h30]

/-- `e_inv_modulus_neon.s` copies the modulus to `v2`, where the `K` inverse reads it. -/
theorem runs_modulus [Host] {q : Program} {Q : MachineData → Prop} (s : MachineData) (h4 : vreg s .V4 = modulus)
    (hk : ∀ s', vreg s' .V2 = modulus → Keeps [.V2] s s' → Runs q s' Q) :
    Runs (Code.Arm.eInvModulusNeon ++ q) s Q := by
  simp only [Code.Arm.eInvModulusNeon, List.cons_append, List.nil_append]
  repeat arm_step
  refine hk _ ?_ (by arm_keeps)
  simp only [vreg] at h4 ⊢
  einv_eval [h4]

/-- `e_inv_mul_neon.s` loads `EMulK`'s operands `m` and `n`, and the modulus back to `v4`. -/
theorem runs_mul [Host] {q : Program} {Q : MachineData → Prop} (m : E) (n : K) (s : MachineData)
    (h0 : low (vreg s .V0) = bits n) (h2 : vreg s .V2 = modulus) (h29 : vreg s .V29 = pair m.c0 m.c1)
    (h30 : vreg s .V30 = pair m.c2 m.c2)
    (hk : ∀ s', vreg s' .V0 = pair m.c0 m.c1 → low (vreg s' .V1) = bits m.c2 → vreg s' .V2 = pair n n →
      vreg s' .V4 = modulus → Keeps [.V0, .V1, .V2, .V4] s s' → Runs q s' Q) :
    Runs (Code.Arm.eInvMulNeon ++ q) s Q := by
  obtain ⟨u, h0⟩ := exists_eq_q2 h0
  simp only [Code.Arm.eInvMulNeon, List.cons_append, List.nil_append]
  repeat arm_step
  refine hk _ ?_ ?_ ?_ ?_ (by arm_keeps)
  all_goals simp only [vreg, pair_eq_q2] at h0 h2 h29 h30 ⊢
  all_goals einv_eval [h0, h2, h29, h30]

/-- A run whose end state meets a weaker condition. -/
theorem runs_mono [Host] {p : Program} {P Q : MachineData → Prop} {s : MachineData} (h : Runs p s P)
    (hQ : ∀ s', P s' → Q s') : Runs p s Q :=
  fun k hk => eventually_weaken _ _ _ _ (fun _ ⟨ha, hp⟩ => ⟨ha, hQ _ hp⟩) (h k hk)

/-- The `E` inverse's fragments compute `x⁻¹`, around any products and `K` inverse that meet their contracts. -/
theorem e_inv_of (eMul kInv eMulK : Program) (hMul : EMul eMul eMulWrites) (hInv : KInv kInv kInvGprs kInvWrites)
    (hMulK : EMulK eMulK eNarrowWrites) :
    EInv (Code.Arm.eInvFrobNeon ++ eMul ++ Code.Arm.eInvNormNeon ++ eMul ++ Code.Arm.eInvModulusNeon ++ kInv ++
      Code.Arm.eInvMulNeon ++ eMulK) kInvGprs eInvWrites := by
  intro _ x s h0 h1 h4 hP
  have widen {w : List VReg} {s' s'' : MachineData} (h : Keeps w s' s'') (hw : ∀ r ∈ w, r ∈ eInvWrites) :
      KeepsGprs kInvGprs eInvWrites s' s'' :=
    (KeepsGprs.of_keeps kInvGprs h).mono (fun _ h => h) hw
  simp only [List.append_assoc]
  refine runs_frob x s h0 h1 fun s1 a0 a1 a2 a3 a29 a30 f1 => ?_
  refine runs_runs (hMul _ _ s1 a0 a1 a2 a3 ((f1.get .V4 (by simp)).trans h4)) fun s2 ⟨b0, b1, f2⟩ => ?_
  refine runs_norm x _ s2 b0 b1 ((f2.get .V29 (by simp)).trans a29)
    (by simp only [vreg] at a30 ⊢; rw [f2.get .V30 (by simp), a30]) fun s3 c0 c1 c2 c3 c29 c30 f3 => ?_
  have v4 : vreg s3 .V4 = modulus :=
    ((f3.get .V4 (by simp)).trans (f2.get .V4 (by simp))).trans ((f1.get .V4 (by simp)).trans h4)
  refine runs_runs (hMul _ _ s3 c0 c1 c2 c3 v4) fun s4 ⟨d0, d1, f4⟩ => ?_
  refine runs_modulus s4 ((f4.get .V4 (by simp)).trans v4) fun s5 e2 f5 => ?_
  have F5 : KeepsGprs kInvGprs eInvWrites s s5 :=
    ((((widen f1 (by simp)).trans (widen f2 (by simp))).trans (widen f3 (by simp))).trans
      (widen f4 (by simp))).trans (widen f5 (by simp))
  have d0' : low (vreg s5 .V0) = bits (x * (E.frobenius x * E.frobenius (E.frobenius x))).c0 := by
    simp only [vreg] at d0 ⊢
    rw [f5.get .V0 (by simp), d0, pair_eq_q2, low_q2]
  have hP5 : Powers s5.dmem (s5.regs.getXReg .X0).toBitVec := by
    rw [F5.gpr .X0 (by simp), F5.dmem]
    exact hP
  refine runs_runs (hInv _ s5 d0' e2 hP5) fun s6 ⟨g0, f6⟩ => ?_
  refine runs_mul _ _ s6 g0 ((f6.get .V2 (by simp)).trans e2)
    (((f6.get .V29 (by simp)).trans (f5.get .V29 (by simp))).trans ((f4.get .V29 (by simp)).trans c29))
    (((f6.get .V30 (by simp)).trans (f5.get .V30 (by simp))).trans ((f4.get .V30 (by simp)).trans c30))
    fun s7 k0 k1 k2 k4 f7 => ?_
  refine runs_mono (hMulK _ _ s7 k0 k1 k2 k4) fun s8 ⟨l0, l1, f8⟩ => ?_
  rw [inv_eq_mul_ofK]
  exact ⟨l0, l1, ((F5.trans (f6.mono (fun _ h => h) (by simp))).trans (widen f7 (by simp))).trans
    (widen f8 (by simp))⟩

/-- `eInvNeonSha3` computes the `E` inverse. -/
theorem e_inv_neon_sha3 : EInv Code.Arm.eInvNeonSha3 kInvGprs eInvWrites :=
  e_inv_of _ _ _ e_mul_neon_sha3 k_inv_neon_sha3 e_mul_k_neon_sha3

/-- `eInvNeon` computes the `E` inverse. -/
theorem e_inv_neon : EInv Code.Arm.eInvNeon kInvGprs eInvWrites :=
  e_inv_of _ _ _ e_mul_neon k_inv_neon e_mul_k_neon

end FieldAsm.Arm
