/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.Vals

  The copy loop's values in `verify_stacked_opening` (66): one pass (`vals_step`) loads claim `j`'s value (its words
  at `c + 80 j + 64`, `c + 80 j + 72`, below the entry's `NEXT`, so kept, `Kp`) and stores it at `q + 16 j` in the
  block from `alloc` (fresh, so `Kp` and the values before kept); after `n` passes the block holds the values
  (`mx_of`).

  ## Main results

  * `vals_step`, `mx_of`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Defs

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir

/-- **One pass of the copy loop**: claim `j`'s value from `y - 8`, `y` stored at `x - 8`, `x`, the block's
    element `j`. -/
theorem vals_step {env : Env} {top q x y a : Word} {m M : MachineState} {c : Word}
    {cs : List (Model.StackWeightRust × E)} {j : Nat}
    (hK : Kp env top m M a 0) (hV : ValsTo M q cs j) (hc : StackedOpening.ClaimsAt env m c cs)
    (hj : j < cs.length) (hx : x.toNat = q.toNat + 16 * j + 8) (hy : y.toNat = c.toNat + 80 * j + 72)
    (hq : (env.next m).toNat ≤ q.toNat) (hqM : q.toNat + 16 * cs.length ≤ (env.next M).toNat)
    (hhe : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    Kp env top m ((M.setMem (x + 18446744073709551608#64) (M.getMem (y + 18446744073709551608#64))).setMem x
        (M.getMem y)) a 0 ∧
      ValsTo ((M.setMem (x + 18446744073709551608#64) (M.getMem (y + 18446744073709551608#64))).setMem x
        (M.getMem y)) q cs (j + 1) := by
  have hlay := env.layout
  have hb := (env.next M).isLt
  have hx8 : (x + 18446744073709551608#64).toNat = x.toNat - 8 := Runtime.CloneT.toNat_add_neg rfl (by omega)
  have hnA : ∀ b : Word, b.toNat < env.heapEnd.toNat → b ≠ env.nextAddr := fun b h e => by subst e; omega
  have hK1 := hK.store (c := x + 18446744073709551608#64) (v := M.getMem (y + 18446744073709551608#64))
    (by omega) (by omega) (hnA _ (by omega))
  refine ⟨hK1.store (by omega) (by omega) (hnA _ (by omega)), fun i hi hij => ?_⟩
  obtain ⟨hl, hcl⟩ := hc
  unfold Env.Live at hl
  simp only [Layouts.StackClaim.byteSize] at hl
  have hbm := (env.next m).isLt
  have hm := hK.1
  have hqi : ∀ d, d ≤ 8 → (q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 d).toNat = q.toNat + 16 * i + d :=
    fun d hd => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have ne : ∀ d, d ≤ 8 → ∀ w : Word, w.toNat ≠ q.toNat + 16 * i + d →
      q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 d ≠ w := fun d hd w hw e => by
    rw [← e, hqi d hd] at hw; exact hw rfl
  unfold EAt
  simp only [Layouts.E.c0, Layouts.E.c1]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | rfl
  · obtain ⟨h0, h8⟩ := hV i hi hlt
    simp only [Layouts.E.c0, Layouts.E.c1] at h0 h8
    rw [MachineState.getMem_setMem_ne (ne 0 (by omega) _ (by omega)),
      MachineState.getMem_setMem_ne (ne 0 (by omega) _ (by rw [hx8]; omega)),
      MachineState.getMem_setMem_ne (ne 8 (by omega) _ (by omega)),
      MachineState.getMem_setMem_ne (ne 8 (by omega) _ (by rw [hx8]; omega))]
    exact ⟨h0, h8⟩
  · obtain ⟨-, hv0, hv8⟩ := hcl i hi
    simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f1, Layouts.E.c0, Layouts.E.c1] at hv0 hv8
    have hci : ∀ d, d ≤ 8 →
        (c + BitVec.ofNat 64 (80 * i + 64) + BitVec.ofNat 64 d).toNat = c.toNat + 80 * i + 64 + d :=
      fun d hd => by
        have : 80 * i + 80 ≤ 80 * cs.length := by omega
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    have e0 : q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0 = x + 18446744073709551608#64 :=
      BitVec.eq_of_toNat_eq (by rw [hqi 0 (by omega), hx8]; omega)
    have e8 : q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 = x :=
      BitVec.eq_of_toNat_eq (by rw [hqi 8 (by omega)]; omega)
    have f0 : y + 18446744073709551608#64 = c + BitVec.ofNat 64 (80 * i + 64) + BitVec.ofNat 64 0 :=
      BitVec.eq_of_toNat_eq (by
        rw [hci 0 (by omega), Runtime.CloneT.toNat_add_neg (k := 8) rfl (by omega)]; omega)
    have f8 : y = c + BitVec.ofNat 64 (80 * i + 64) + BitVec.ofNat 64 8 :=
      BitVec.eq_of_toNat_eq (by rw [hci 8 (by omega)]; omega)
    have n0 : ∀ b : Word, ¬ InRange a 0 b := fun b h => by unfold InRange at h; omega
    have k0 : M.getMem (y + 18446744073709551608#64) = m.getMem (y + 18446744073709551608#64) :=
      hK.2 _ (n0 _) (.inl (by rw [f0, hci 0 (by omega)]; omega))
    have k8 : M.getMem y = m.getMem y := hK.2 y (n0 _) (.inl (by rw [hy]; omega))
    rw [e0, e8, MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h; rw [hx8] at this; omega),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, k0, k8, f0, f8]
    exact ⟨hv0, hv8⟩

/-- **The block holds the values** once all `n` are copied. -/
theorem mx_of {env : Env} {top q a : Word} {m M : MachineState} {cs : List (Model.StackWeightRust × E)}
    (hK : Kp env top m M a 0) (hV : ValsTo M q cs cs.length)
    (hqM : q.toNat + 16 * cs.length ≤ (env.next M).toNat) :
    Kp env top m M a 0 ∧ EListAt M q ((valsOf cs).map Model.limbs) ∧ env.Live M q (16 * cs.length) := by
  have hb := (env.next M).isLt
  refine ⟨hK, ⟨by simp only [List.length_map, Layouts.E.byteSize]; omega, fun k hk => ?_⟩, hqM⟩
  simp only [List.length_map] at hk
  simp only [List.getElem_map, Layouts.E.byteSize]
  exact hV k hk hk

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
