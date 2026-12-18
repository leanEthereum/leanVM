module

public import FieldAsm.Arm.Table
import Kraken.AArch64.Parser

/-!
# The `K` inverse

`k_inv_neon*.s` runs `Spec`'s addition chain: products by `k_mul_neon*.s`'s body, copies to `v6` and `v7`, and three
table blocks.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm NativeRustcArm

/-- The reduction's last instruction: `v0 ← v3 ^^^ v4 ^^^ v5`, by `eor3` with SHA3 and two `eor`s without. -/
def foldTail : Bool → Program
  | true => ⸨prog| eor3 v0.16b, v3.16b, v4.16b, v5.16b ⸩
  | false => ⸨prog|
      eor v3.16b, v3.16b, v4.16b
      eor v0.16b, v3.16b, v5.16b
    ⸩

/-- `k_mul_neon*.s`'s body with second operand `y`: `v0 ← v0 * y`. -/
def prodBlock (sha3 : Bool) (y : VReg) : Program :=
  ⸨prog|
    pmull v3.1q, v0.1d, v❰y❱
    pmull2 v4.1q, v3.2d, v2.2d
    pmull2 v5.1q, v4.2d, v2.2d
  ⸩ ++ foldTail sha3

/-- The product block multiplies `v0`'s low word by `y`'s. -/
theorem runs_prod [Host] {rest : Program} {Q : MachineData → Prop} (sha3 : Bool) (y : VReg) (a b : K)
    (s : MachineData) (h0 : low (vreg s .V0) = bits a) (h1 : low (vreg s y) = bits b) (h2 : vreg s .V2 = modulus)
    (hk : ∀ s', low (vreg s' .V0) = bits (a * b) → Keeps kMulWrites s s' → Runs rest s' Q) :
    Runs (prodBlock sha3 y ++ rest) s Q := by
  simp only [vreg] at h0 h1 h2
  cases sha3 <;> simp only [prodBlock, foldTail, List.cons_append, List.nil_append] <;> repeat arm_step
  all_goals
    refine hk _ ?_ (by arm_keeps)
    simp only [vreg, get_set, reduceCtorEq, ↓reduceIte, modulus_lane1, h2]
    rw [fold_eq_reduceBV, lane0_eq_low, lane0_eq_low, h0, h1]
    simp only [bits, lane_mul]

/-- `mov r.16b, v0.16b`. -/
def copy (r : VReg) : Program := ⸨prog| mov v❰r❱, v0.16b ⸩

/-- The copy writes `v0` to `r`. -/
theorem runs_copy [Host] {rest : Program} {Q : MachineData → Prop} (r : VReg) (s : MachineData)
    (hk : ∀ s', vreg s' r = vreg s .V0 → Keeps [r] s s' → Runs rest s' Q) : Runs (copy r ++ rest) s Q := by
  refine runs_step _ (fun _ _ _ _ hn => all_mov hn) ?_
  exact hk _ (VRegs.get_set_self _ _ _) (Keeps.of_frame (Keeps.Frame.set (Keeps.Frame.refl _ _) (by simp)))

/-- A run that keeps `Keeps`' frame, after one that keeps the inverse's. -/
theorem keepsGprs_keeps {s₀ s s' : MachineData} {ws : List VReg} (h : KeepsGprs kInvGprs kInvWrites s₀ s)
    (h' : Keeps ws s s') (hws : ∀ r ∈ ws, r ∈ kInvWrites) : KeepsGprs kInvGprs kInvWrites s₀ s' :=
  h.trans ((KeepsGprs.of_keeps kInvGprs h').mono (fun _ h => h) hws)

/-- Two runs that keep the inverse's frame. -/
theorem keepsGprs_trans {s₀ s s' : MachineData} {ws : List VReg} (h : KeepsGprs kInvGprs kInvWrites s₀ s)
    (h' : KeepsGprs kInvGprs ws s s') (hws : ∀ r ∈ ws, r ∈ kInvWrites) :
    KeepsGprs kInvGprs kInvWrites s₀ s' :=
  h.trans (h'.mono (fun _ h => h) hws)

/-- Between steps of the chain: `v0`, `v6` and `v7` hold `x.1`, `x.2.1` and `x.2.2`, in the inverse's frame. -/
structure InvState (s₀ s : MachineData) (x : K × K × K) : Prop where
  v0 : low (vreg s .V0) = bits x.1
  v6 : low (vreg s .V6) = bits x.2.1
  v7 : low (vreg s .V7) = bits x.2.2
  keep : KeepsGprs kInvGprs kInvWrites s₀ s

/-- A step's code: `v0` the accumulator, `v6` the input, `v7` the copy. -/
def stepCode (sha3 : Bool) : ChainStep → Program
  | .sq => prodBlock sha3 .V0
  | .mulA => prodBlock sha3 .V6
  | .mulT => prodBlock sha3 .V7
  | .keep => copy .V7
  | .table j => tableBlock j

/-- A step's code runs the step on `(v0, v6, v7)`. -/
theorem runs_stepCode [Host] {rest : Program} {Q : MachineData → Prop} (sha3 : Bool) (s₀ : MachineData)
    (h2 : vreg s₀ .V2 = modulus) (hP : Powers s₀.dmem (s₀.regs.getXReg .X0).toBitVec) (c : ChainStep)
    (x : K × K × K) (s : MachineData) (hs : InvState s₀ s x)
    (hk : ∀ s', InvState s₀ s' (c.run x) → Runs rest s' Q) :
    Runs (stepCode sha3 c ++ rest) s Q := by
  obtain ⟨x0, x6, x7⟩ := x
  have h2s : vreg s .V2 = modulus := by rw [vreg, hs.keep.get .V2 (by simp)]; exact h2
  have hPs : Powers s.dmem (s.regs.getXReg .X0).toBitVec := by
    rw [hs.keep.gpr .X0 (by simp), hs.keep.dmem]
    exact hP
  have hlow {s' : MachineData} {r : VReg} {b : BitVec 64} (h : s'.vregs.get r = s.vregs.get r)
      (hb : low (vreg s r) = b) : low (vreg s' r) = b := by rw [vreg, h]; exact hb
  have prod (y : VReg) (b : K) (hy : low (vreg s y) = bits b)
      (hk : ∀ s', InvState s₀ s' (x0 * b, x6, x7) → Runs rest s' Q) : Runs (prodBlock sha3 y ++ rest) s Q :=
    runs_prod sha3 y x0 b s hs.v0 hy h2s fun s' h0 h' => hk s' ⟨h0, hlow (h'.get .V6 (by simp)) hs.v6,
      hlow (h'.get .V7 (by simp)) hs.v7, keepsGprs_keeps hs.keep h' (by simp)⟩
  cases c with
  | sq => exact prod .V0 x0 hs.v0 hk
  | mulA => exact prod .V6 x6 hs.v6 hk
  | mulT => exact prod .V7 x7 hs.v7 hk
  | keep =>
    exact runs_copy .V7 s fun s' h7 h' => hk s'
      ⟨hlow (h'.get .V0 (by simp)) hs.v0, hlow (h'.get .V6 (by simp)) hs.v6, by rw [h7]; exact hs.v0,
        keepsGprs_keeps hs.keep h' (by simp)⟩
  | table j =>
    exact runs_table j x0 s hs.v0 hPs fun s' h0 h' => hk s'
      ⟨h0, hlow (h'.get .V6 (by simp)) hs.v6, hlow (h'.get .V7 (by simp)) hs.v7,
        keepsGprs_trans hs.keep h' (by simp)⟩

/-- Steps' code runs the steps in order. -/
theorem runs_steps [Host] {rest : Program} {Q : MachineData → Prop} (sha3 : Bool) (s₀ : MachineData)
    (h2 : vreg s₀ .V2 = modulus) (hP : Powers s₀.dmem (s₀.regs.getXReg .X0).toBitVec) :
    ∀ (cs : List ChainStep) (x : K × K × K) (s : MachineData), InvState s₀ s x →
      (∀ s', InvState s₀ s' (cs.foldl (fun x c => c.run x) x) → Runs rest s' Q) →
      Runs (cs.flatMap (stepCode sha3) ++ rest) s Q
  | [], _, _, hs, hk => hk _ hs
  | c :: cs, x, s, hs, hk => by
    rw [List.flatMap_cons, List.append_assoc]
    exact runs_stepCode sha3 s₀ h2 hP c x s hs fun s' hs' => runs_steps sha3 s₀ h2 hP cs _ s' hs' hk

/-- The copy of `a` to `v6`, then the chain, computes the `K` inverse. -/
theorem k_inv (sha3 : Bool) : KInv (copy .V6 ++ (invChain.flatMap (stepCode sha3) ++ [])) kInvGprs kInvWrites := by
  intro _ a s h0 h2 hP
  refine runs_copy .V6 s fun s' h6 h' => ?_
  have hs : InvState s s' (a, a, ⟨.ofBitVec (low (vreg s' .V7))⟩) :=
    ⟨by rw [vreg, h'.get .V0 (by simp)]; exact h0, by rw [h6, h0], rfl,
      keepsGprs_keeps (KeepsGprs.refl _ _ _) h' (by simp)⟩
  exact runs_steps sha3 s h2 hP invChain _ s' hs fun s'' hs'' =>
    runs_nil ⟨by rw [hs''.v0, invChain_run], hs''.keep⟩

/-- `k_inv_neon_sha3.s` is the copy of `a` to `v6`, then the chain with `eor3`. -/
theorem kInvNeonSha3_eq : Code.Arm.kInvNeonSha3 = copy .V6 ++ (invChain.flatMap (stepCode true) ++ []) := by
  decide +kernel

/-- `k_inv_neon.s` is the copy of `a` to `v6`, then the chain with `eor`. -/
theorem kInvNeon_eq : Code.Arm.kInvNeon = copy .V6 ++ (invChain.flatMap (stepCode false) ++ []) := by
  decide +kernel

/-- `k_inv_neon_sha3.s` computes the `K` inverse. -/
theorem k_inv_neon_sha3 : KInv Code.Arm.kInvNeonSha3 kInvGprs kInvWrites := by
  rw [kInvNeonSha3_eq]
  exact k_inv true

/-- `k_inv_neon.s` computes the `K` inverse. -/
theorem k_inv_neon : KInv Code.Arm.kInvNeon kInvGprs kInvWrites := by
  rw [kInvNeon_eq]
  exact k_inv false

end FieldAsm.Arm
