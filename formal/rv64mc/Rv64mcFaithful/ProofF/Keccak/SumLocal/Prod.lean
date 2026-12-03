/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Prod

  **The second half of one pair of `E::sum` over `verify_layer`'s closure 3**, from the return of `dot` (label 50,
  `pc` 100): `eq_lane[j]`'s limbs in `s5`, `s6`, `dot`'s value `d` in `a0`, `a1`, the running sum `a` in the frame
  (`top - 120`, `top - 112`). The product by three `clmul`s (`ClmulC`) and the inlined reduction, added to the sum
  (`step_eq`); then the loop's head with `k - 1` pairs left (`LInv`, the sum `Acc.step`), or for the last pair the
  return with the sum (`post_of`). One executor run.

  ## Main results

  * `prod`
-/

import Rv64mcFaithful.ProofF.Keccak.SumLocal.Loop
import Rv64mcFaithful.ProofF.Keccak.SumLocal.Step

namespace Rv64mc.ProofF.Keccak.SumLocal
open Rv64mc.ProofF.Shared (eMul_eq_halves keepAbove)

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared.Contracts (ESliceH ClmulC)
open Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (Link tmpl)

set_option rv_sym.heap true in
/-- **The product and the sum**, from `dot`'s return to the loop's head or the return. -/
theorem prod {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnC : 160 + needC ≤ need) (hC : ClmulC env p L.clmul.idx needC)
    {ws zs ls : List E} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env (SumLocalPost ws zs ls) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)
      ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (h2r : regs .x2 = top)
    {P Qp Z : Word} (hn64 : ws.length < 2 ^ 64) (k : Nat)
    (ih : ∀ k' R' M', k' < k → LInv env top ret regs m P Qp Z ws zs ls k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R', M'⟩)
    (j : Nat) (hjk : j = (pairs ws ls).length - k) (hk0 : 0 < k) (hkN : k ≤ (pairs ws ls).length)
    (a : Model.Limbs) (hacc : Acc ws zs ls j a) (hj : j < (pairs ws ls).length) {d : E}
    (hd : Model.dotRust zs (chunk ws j) = some d) (e0 e1 : Word)
    (hlimbs : Model.limbs (ls[j]'(by rw [pairs_length] at hj; omega)) = (e0, e1)) (M : MachineState)
    (hS : Slots top ret regs Z (BitVec.ofNat 64 zs.length) M) (hA1 : M.getMem (top + 18446744073709551496#64) = a.1)
    (hA2 : M.getMem (top + 18446744073709551504#64) = a.2)
    (hfr : FrameW (fun a => StackW env top (fun _ => False) a) m M) (hst : env.Static M) (hcode : M.code = m.code)
    (R : Reg → Word) (h2 : R .x2 = top + 18446744073709551456#64) (h19 : R .x19 = BitVec.ofNat 64 k)
    (h20 : R .x20 = P + BitVec.ofNat 64 (1024 * j)) (h8 : R .x8 = Qp + BitVec.ofNat 64 (16 * j + 8))
    (h9 : R .x9 = BitVec.ofNat 64 (ws.length - 64 * j)) (h21 : R .x21 = e0) (h22 : R .x22 = e1)
    (h10 : R .x10 = (Model.limbs d).1) (h11 : R .x11 = (Model.limbs d).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  have ht' : 160 ≤ top.toNat := by omega
  have e20 : 1024 * j + 1024 = 1024 * ((pairs ws ls).length - (k - 1)) := by omega
  have e8 : 16 * j + 8 + 16 = 16 * ((pairs ws ls).length - (k - 1)) + 8 := by omega
  have e9 : ws.length - 64 * j - 64 = ws.length - 64 * ((pairs ws ls).length - (k - 1)) := by omega
  have h64 : 2 ≤ k → 64 ≤ ws.length - 64 * j := fun h => by have := pairs_length ws ls; omega
  have hk64 : k < 2 ^ 64 := by have := pairs_length ws ls; omega
  have hval : Model.eAdd a (Model.limbs (ls[j]'(by rw [pairs_length] at hj; omega) * d)) =
      Model.eAdd a (Model.eMul (e0, e1) ((Model.limbs d).1, (Model.limbs d).2)) := by
    rw [← Model.eMul_eq, hlimbs]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := id hS
  have hC' := keepAbove hC
  have hR := And.intro h2 (And.intro h19 (And.intro h20 (And.intro h8 (And.intro h9 (And.intro h21
    (And.intro h22 (And.intro h10 h11)))))))
  rv_introT hR
  rv_symTH hp stop [228] with [hL, hnC, hstk] using [hC']
  · exact ⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · simp only [h2r]
    exact frame_call ht' (frame_call ht' (frame_call ht' hfr hret1_14) hret2_14) hret3_14
  · have hk1 : k - 1 = 0 := by
      rw [ofNat_pred hk0] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this; omega
    refine post_of hacc (by omega) hd ?_
    rw [hval, eMul_eq_halves]
    simp only [Model.eAdd, Tactic.rf, Prod.mk.injEq, hA1, hA2]
    exact step_eq a.1 a.2 _ _ _ _
  · have hk2 : 2 ≤ k := by
      by_contra h; apply hc; rw [ofNat_pred hk0, show k - 1 = 0 by omega]
    refine ih (k - 1) _ _ (by omega) ⟨rfl, s17, ofNat_pred hk0, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      hret3_15, ?_⟩
    · exact (show P + BitVec.ofNat 64 (1024 * j) + M.getMem (top + 18446744073709551464#64) =
          P + BitVec.ofNat 64 (1024 * ((pairs ws ls).length - (k - 1))) by
        rw [s16, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, addk, e20])
    · exact (show Qp + BitVec.ofNat 64 (16 * j + 8) + 16#64 =
          Qp + BitVec.ofNat 64 (16 * ((pairs ws ls).length - (k - 1)) + 8) by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, addk, e8])
    · exact (show BitVec.ofNat 64 (ws.length - 64 * j) - M.getMem (top + 18446744073709551488#64) =
          BitVec.ofNat 64 (ws.length - 64 * ((pairs ws ls).length - (k - 1))) by
        rw [s17, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl,
          subk (h64 hk2) (lt_of_le_of_lt (Nat.sub_le _ _) hn64), e9])
    · refine Acc.step hacc hj hd (by omega) ?_
      rw [hval, eMul_eq_halves]
      simp only [Model.eAdd, Tactic.rf, Prod.mk.injEq, hA1, hA2]
      exact step_eq a.1 a.2 _ _ _ _
    · exact Slots.call ht' (Slots.call ht' (Slots.call ht' hS hret1_18) hret2_18) hret3_18
    · exact frame_call ht' (frame_call ht' (frame_call ht' hfr hret1_14) hret2_14) hret3_14
    · rw [hret3_19, hret2_19, hret1_19, hcode]

end Rv64mc.ProofF.Keccak.SumLocal
