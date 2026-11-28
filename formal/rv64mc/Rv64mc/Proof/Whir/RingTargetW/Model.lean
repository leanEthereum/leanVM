/-
  Rv64mc.Proof.Whir.RingTargetW.Model

  `Model.ringTargetRust` as the compiled loops compute it, and `ring_target`'s callees with their values on the
  registers and the bytes at the call. `ims` are the images `s_i ↦ ring_psi(s_i, g)`, `acc images f d` the target and
  `z` after `d` of the eight passes (pass `7 - d` next), so the target is `(acc _ f 8).1` (`target_eq`). `psiVal`,
  `polyVal` and `frobVal` restate `RingPsiOwnT.specT`, `PolyEvalOwnT.specT` and `Frobenius8T.specT` for the value the
  limbs in the registers name (`Model.ofLimbsW`) and the elements memory holds (`ReadSliceT.rdList`), with
  `ReadSliceT`'s preconditions, the posts sealed (`PsiQ`, `PolyQ`, `FrobQ`); `rdList_eq` reads a slice's elements
  back.

  ## Main definitions

  * `ims`, `pass`, `acc`, `PsiQ`, `PolyQ`, `FrobQ`

  ## Main results

  * `target_eq`, `acc_succ_limbs`, `rdList_eq`, `psiVal`, `polyVal`, `frobVal`
-/

import Rv64mc.Proof.Multilinear.ReadSliceT
import Rv64mc.Proof.Whir.RingPsiOwnT
import Rv64mc.Proof.Multilinear.PolyEvalOwnT
import Rv64mc.Proof.Whir.RingWeightW.Model

namespace Rv64mc.Proof.Whir.RingTargetW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.ReadSliceT (rdList length_rdList sliceArgs_rdList)
open Rv64mc.Proof.Whir.Frobenius8SafeT (limbs_ofLimbsW)

/-- The images: `ring_psi(s_i, g)` for every `s_i`. -/
def ims (s g : List E) : List E := s.map (Model.ringPsiRust · g)

/-- Pass `p` of the target's loop: `z` advanced, then `f[p] * frobenius_8(poly_eval(images, z), p)` added. -/
def pass (images f : List E) (a : E × E) (p : Nat) : E × E :=
  (a.1 + f.getD p 0 * Model.frobenius8Rust (Model.polyEvalRust images (Model.frobenius8Rust a.2 1)) p,
    Model.frobenius8Rust a.2 1)

/-- The target and `z` after `d` passes, from `(ZERO, GEN)`. -/
def acc (images f : List E) : Nat → E × E
  | 0 => (0, LeanVM.Protocol.Verifier.gen)
  | d + 1 => pass images f (acc images f d) (7 - d)

theorem target_eq (s f g : List E) : Model.ringTargetRust s f g = (acc (ims s g) f 8).1 := rfl

/-- **One pass on limbs**, as the code computes it: `z' = frobenius_8(z, 1)`, the product of `f[p]`'s limbs with
    `frobenius_8(poly_eval(images, z'), p)`'s, added into the target second term first. -/
theorem acc_succ_limbs (images f : List E) (d : Nat) (hp : 7 - d < f.length) :
    Model.limbs (acc images f (d + 1)).2 = Model.limbs (Model.frobenius8Rust (acc images f d).2 1) ∧
      (Model.limbs (acc images f (d + 1)).1).1 =
        (Model.eMul (Model.limbs f[7 - d]) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust images
          (Model.frobenius8Rust (acc images f d).2 1)) (7 - d)))).1 ^^^ (Model.limbs (acc images f d).1).1 ∧
      (Model.limbs (acc images f (d + 1)).1).2 =
        (Model.eMul (Model.limbs f[7 - d]) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust images
          (Model.frobenius8Rust (acc images f d).2 1)) (7 - d)))).2 ^^^ (Model.limbs (acc images f d).1).2 := by
  have h : Model.limbs (acc images f (d + 1)).1 =
      ((Model.eMul (Model.limbs f[7 - d]) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust images
          (Model.frobenius8Rust (acc images f d).2 1)) (7 - d)))).1 ^^^ (Model.limbs (acc images f d).1).1,
        (Model.eMul (Model.limbs f[7 - d]) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust images
          (Model.frobenius8Rust (acc images f d).2 1)) (7 - d)))).2 ^^^ (Model.limbs (acc images f d).1).2) := by
    rw [acc, pass, RingWeightW.limbs_add, Model.eMul_eq, List.getD_eq_getElem _ _ hp]
  exact ⟨rfl, by rw [h], by rw [h]⟩

/-- **A slice's elements read back**: where memory holds `xs`' limbs from `a`, `rdList` is `xs`. -/
theorem rdList_eq {m : MachineState} {a : Word} {xs : List E} (h : EListAt m a (xs.map Model.limbs)) :
    rdList m a xs.length = xs := by
  refine List.ext_getElem (by rw [length_rdList]) fun k h1 h2 => ?_
  have hk : k < (xs.map Model.limbs).length := by simpa using h2
  obtain ⟨e0, e1⟩ := h.2 k hk
  simp only [rdList, List.getElem_map, List.getElem_range]
  rw [e0, e1, List.getElem_map]
  exact Model.ofLimbsW_limbs _

/-- `ring_psi`'s value at the call, sealed. -/
@[irreducible] def PsiQ (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) : Prop :=
  r' .x10 = (Model.limbs (Model.ringPsiRust (Model.ofLimbsW (regs .x10, regs .x11))
      (rdList m (regs .x12) (regs .x13).toNat))).1 ∧
    r' .x11 = (Model.limbs (Model.ringPsiRust (Model.ofLimbsW (regs .x10, regs .x11))
      (rdList m (regs .x12) (regs .x13).toNat))).2

theorem psiQ {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} (h : PsiQ regs m r') :
    r' .x10 = (Model.limbs (Model.ringPsiRust (Model.ofLimbsW (regs .x10, regs .x11))
      (rdList m (regs .x12) (regs .x13).toNat))).1 ∧
    r' .x11 = (Model.limbs (Model.ringPsiRust (Model.ofLimbsW (regs .x10, regs .x11))
      (rdList m (regs .x12) (regs .x13).toNat))).2 := by
  unfold PsiQ at h; exact h

/-- `poly_eval`'s value at the call, sealed. -/
@[irreducible] def PolyQ (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) : Prop :=
  r' .x10 = (Model.limbs (Model.polyEvalRust (rdList m (regs .x10) (regs .x11).toNat)
      (Model.ofLimbsW (regs .x12, regs .x13)))).1 ∧
    r' .x11 = (Model.limbs (Model.polyEvalRust (rdList m (regs .x10) (regs .x11).toNat)
      (Model.ofLimbsW (regs .x12, regs .x13)))).2

theorem polyQ {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} (h : PolyQ regs m r') :
    r' .x10 = (Model.limbs (Model.polyEvalRust (rdList m (regs .x10) (regs .x11).toNat)
      (Model.ofLimbsW (regs .x12, regs .x13)))).1 ∧
    r' .x11 = (Model.limbs (Model.polyEvalRust (rdList m (regs .x10) (regs .x11).toNat)
      (Model.ofLimbsW (regs .x12, regs .x13)))).2 := by
  unfold PolyQ at h; exact h

/-- `frobenius_8`'s value at the call, sealed. -/
@[irreducible] def FrobQ (regs : Reg → Word) (r' : Reg → Word) : Prop :=
  r' .x10 = (Model.limbs (Model.frobenius8Rust (Model.ofLimbsW (regs .x10, regs .x11)) (regs .x12).toNat)).1 ∧
    r' .x11 = (Model.limbs (Model.frobenius8Rust (Model.ofLimbsW (regs .x10, regs .x11)) (regs .x12).toNat)).2

theorem frobQ {regs r' : Reg → Word} (h : FrobQ regs r') :
    r' .x10 = (Model.limbs (Model.frobenius8Rust (Model.ofLimbsW (regs .x10, regs .x11)) (regs .x12).toNat)).1 ∧
    r' .x11 = (Model.limbs (Model.frobenius8Rust (Model.ofLimbsW (regs .x10, regs .x11)) (regs .x12).toNat)).2 := by
  unfold FrobQ at h; exact h

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

/-- **`ring_psi` with its value**, from `ReadSliceT.ringPsiSafe`'s precondition. -/
theorem psiVal (h : Whir.RingPsiOwnT.specT env p i need) :
    HoldsT env p i need (fun regs m => env.Live m (regs .x12) (16 * (regs .x13).toNat) ∧
      ((regs .x13).toNat = 0 ∨ InWin env (regs .x12) (16 * (regs .x13).toNat) ∧ (regs .x12).toNat % 8 = 0))
      (fun regs m r' _ => PsiQ regs m r') :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hl, hw⟩, ha⟩, hW⟩ hstop hk =>
    have hv := limbs_ofLimbsW (regs .x10, regs .x11)
    have hb : (regs .x12).toNat + 16 * (regs .x13).toNat < 2 ^ 64 := by
      have := env.layout; have := env.stackLimit.isLt; unfold Env.Live at hl; omega
    h (Model.ofLimbsW (regs .x10, regs .x11)) (rdList m (regs .x12) (regs .x13).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨by rw [hv], by rw [hv], sliceArgs_rdList hb,
        OwnSlice.of_live (by simpa [length_rdList] using hl) (by simpa [length_rdList] using hw)⟩, ha⟩, hW⟩ hstop
      fun r' m' ⟨⟨h1, h2, h3, hP⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, by unfold PsiQ; exact hP⟩, h5⟩

/-- **`poly_eval` with its value**, from `ReadSliceT.polyEvalSafe`'s precondition. -/
theorem polyVal (h : Multilinear.PolyEvalOwnT.specT env p i need) :
    HoldsT env p i need (fun regs m => env.Live m (regs .x10) (16 * (regs .x11).toNat) ∧
      ((regs .x11).toNat = 0 ∨ InWin env (regs .x10) (16 * (regs .x11).toNat) ∧ (regs .x10).toNat % 8 = 0))
      (fun regs m r' _ => PolyQ regs m r') :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hl, hw⟩, ha⟩, hW⟩ hstop hk =>
    have hv := limbs_ofLimbsW (regs .x12, regs .x13)
    have hb : (regs .x10).toNat + 16 * (regs .x11).toNat < 2 ^ 64 := by
      have := env.layout; have := env.stackLimit.isLt; unfold Env.Live at hl; omega
    h (rdList m (regs .x10) (regs .x11).toNat) (Model.ofLimbsW (regs .x12, regs .x13)) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨sliceArgs_rdList hb,
        OwnSlice.of_live (by simpa [length_rdList] using hl) (by simpa [length_rdList] using hw),
        by rw [hv], by rw [hv]⟩, ha⟩, hW⟩ hstop
      fun r' m' ⟨⟨h1, h2, h3, hP⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, by unfold PolyQ; exact hP⟩, h5⟩

/-- **`frobenius_8` with its value**, from `Frobenius8SafeT.frobSafe`'s precondition. -/
theorem frobVal (h : Whir.Frobenius8T.specT env p i need) :
    HoldsT env p i need (fun regs _ => 8 * (regs .x12).toNat < 2 ^ 64) (fun regs _ r' _ => FrobQ regs r') :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp, ha⟩, hw⟩ hstop hk =>
    have hl := limbs_ofLimbsW (regs .x10, regs .x11)
    h (Model.ofLimbsW (regs .x10, regs .x11)) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨by rw [hl], by rw [hl], hp⟩, ha⟩, hw⟩ hstop
      fun r' m' ⟨⟨h1, h2, h3, hP⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, by unfold FrobQ; exact hP⟩, h5⟩

end Rv64mc.Proof.Whir.RingTargetW
