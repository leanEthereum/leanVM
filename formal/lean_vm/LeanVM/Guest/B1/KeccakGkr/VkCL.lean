/-
  LeanVM.Guest.B1.KeccakGkr.VkCL

  `verify_keccak`'s honest valuation on a memory holding its layout: the head and the first
  claim's record.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.VkCJ
public import LeanVM.Guest.B1.KeccakGkr.VkCI
public import LeanVM.Guest.Value.Bits
import LeanVM.Guest.B1.KeccakGkr.VkCDK
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The head and the first record, on the layout

`D.val rd B …`: `verify_keccak`'s honest valuation (`vkσ`) at its arguments `D.args …`, the oracle
`D.w B curE`. `D.Mem rd …`: the memory holds the buffers, the caller's words and the layers'
buffers. `head_first`: there, the head and the first claim's record hold, and the values the rest
reads are the honest ones.
-/

/-!
# The oracle

`D.w B curE`: the values `Fwd.ev` takes from its oracle, honestly: the bits of `y = τ - 3`, the
seven buffers' bases from `B`, the layers' and the openings' rounds' returns (the cursors from
`curE`). `own_mem`: a memory holding the buffers holds each of them.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

/-- Where step `s` ends. -/
def stepE (s : ℕ) : ℕ :=
  [484, 519, 553, 596, 637, 680, 713, 754, 792, 835, 876, 916].getD s 0

theorem stepE_eq : ∀ s < 12, stepT0 s (stepB s) + stepTailSz s = stepE s := by decide +kernel

namespace VkData

variable (D : VkData)

/-- **The oracle.** -/
def w (B curE : ℕ) (i : ℕ) : E :=
  if 22 ≤ i ∧ i < 27 then Value.bitE ((D.τ - 3).testBit (i - 22))
  else if i = 62 then ptr B
  else if i = 87 then ptr (B + (D.τ - 3))
  else if i = 156 then ptr (B + D.o201)
  else if i = 158 then ptr (B + D.τ + 288)
  else if i = 229 then ptr (B + D.o274)
  else if i = 337 then ptr (B + D.τ + 380)
  else if i = 1205 then ptr (B + D.τ + 382)
  else if 919 ≤ i ∧ i < 926 then (D.oRets curE).getD (i - 919) 0
  else if 1198 ≤ i ∧ i < 1205 then (D.iRets curE).getD (i - 1198) 0
  else if 1328 ≤ i ∧ i < 1335 then (D.sRets curE).getD (i - 1328) 0
  else match (List.range 12).find? (fun s ↦ stepE s - 6 ≤ i && i < stepE s) with
    | some s => ((D.layer s).rets (firstOf s) (ptr (curE + D.lcur s))).getD (i - (stepE s - 6)) 0
    | none => 0

variable {D} {B curE : ℕ}

theorem w_bits {j : ℕ} (hj : j < 5) : D.w B curE (22 + j) = Value.bitE ((D.τ - 3).testBit j) := by
  simp only [w, Nat.le_add_right, true_and, show 22 + j < 27 by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem w_o {j : ℕ} (hj : j < 7) : D.w B curE (919 + j) = (D.oRets curE).getD j 0 := by
  interval_cases j <;> rfl

theorem w_i {j : ℕ} (hj : j < 7) : D.w B curE (1198 + j) = (D.iRets curE).getD j 0 := by
  interval_cases j <;> rfl

theorem w_s {j : ℕ} (hj : j < 7) : D.w B curE (1328 + j) = (D.sRets curE).getD j 0 := by
  interval_cases j <;> rfl

theorem w_layer {s : ℕ} (hs : s < 12) {j : ℕ} (hj : j < 6) :
    D.w B curE (stepE s - 6 + j) =
      ((D.layer s).rets (firstOf s) (ptr (curE + D.lcur s))).getD j 0 := by
  interval_cases s <;> interval_cases j <;> rfl

theorem bufL_eq (h3 : 3 ≤ D.τ) (B : ℕ) (ls : ℕ → ℕ) :
    bufL B D.sizes (D.own B ls) =
      [(B, D.c0.point), (B + (D.τ - 3), D.rl), (B + D.o201, D.claims B ls),
        (B + D.τ + 288, eqLevels (D.chis.take 4) 4), (B + D.o274, eqLevels D.rl 5),
        (B + D.τ + 380, eqKernel D.seg), (B + D.τ + 382, eqLevels D.I.1 4)] := by
  rw [bufL, bases_eq D B h3, own]
  simp

/-- **The buffers, each in memory.** -/
theorem own_mem (h3 : 3 ≤ D.τ) {rd : Reader} {B : ℕ} {ls : ℕ → ℕ}
    (hm : MemL rd (bufL B D.sizes (D.own B ls))) :
    ReadsAt rd (ptr B) D.c0.point ∧ ReadsAt rd (ptr (B + (D.τ - 3))) D.rl ∧
      ReadsAt rd (ptr (B + D.o201)) (D.claims B ls) ∧
      ReadsAt rd (ptr (B + D.τ + 288)) (eqLevels (D.chis.take 4) 4) ∧
      ReadsAt rd (ptr (B + D.o274)) (eqLevels D.rl 5) ∧
      ReadsAt rd (ptr (B + D.τ + 380)) (eqKernel D.seg) ∧
      ReadsAt rd (ptr (B + D.τ + 382)) (eqLevels D.I.1 4) := by
  rw [bufL_eq h3] at hm
  exact ⟨memL_entry hm (by simp), memL_entry hm (by simp), memL_entry hm (by simp),
    memL_entry hm (by simp), memL_entry hm (by simp), memL_entry hm (by simp),
    memL_entry hm (by simp)⟩

end VkData

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

namespace VkData

variable (D : VkData)

/-- `verify_keccak`'s arguments. -/
def args (curE chiE olE zvE slE tbE stE : ℕ) : List E :=
  D.f ++ [ptr curE, gen ^ D.τ, ptr chiE, ptr olE, ptr zvE, ptr slE, ptr tbE, ptr stE]

/-- **The honest valuation.** -/
def val (rd : Reader) (B curE chiE olE zvE slE tbE stE : ℕ) : Val :=
  vkσ rd (D.w B curE) (D.args curE chiE olE zvE slE tbE stE)

/-- The memory holds the buffers, the caller's words and the layers' buffers. -/
structure Mem (rd : Reader) (B curE chiE olE zvE slE tbE : ℕ) (ls : ℕ → ℕ) : Prop where
  own : MemL rd (bufL B D.sizes (D.own B ls))
  lin : MemL rd (D.lin curE chiE olE zvE slE tbE)
  lay : ∀ s < 12, MemL rd (layerBufs (D.layer s) (firstOf s) (ptr (curE + D.lcur s)) (ls s))

variable {D}

theorem op_getD (h : D.Ok) {i : ℕ} (hi : i < D.τ) : D.op.getD i 0 = D.chis.getD i 0 := by
  rw [op_eq, List.getD_append _ _ _ _ (by rw [inst_length h]; exact hi),
    inst_getD h hi]

theorem c0_point_seg (h : D.Ok) : D.c0.point.getD (D.τ - 4) 0 = D.seg.getD 0 0 := by
  have hl := inst_length h
  simp only [c0, vkFirst]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp [hl]

theorem c0_mu_eq (h : D.Ok) : D.c0.mu = eqKernel (D.chis.take 4) := by
  have := h.1
  simp only [c0, vkFirst, inst, List.take_take, show min 4 D.τ = 4 by omega]

theorem claims_cw0 {B : ℕ} {ls : ℕ → ℕ} (h : D.Ok) {j : ℕ} (hj : j < 22) :
    (D.claims B ls).getD j 0 = (D.cw0 B).getD j 0 := by
  rw [claims, List.getD_append _ _ _ _ (by simp [cw0, c0_mu h]; omega)]

theorem alloc_goodP {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {pre : List Stmt}
    (hg : ∀ s ∈ pre, pinB s = false → GoodS rd S w σ s) :
    ∀ x ∈ pre.filterMap Main.Stmt.allocSz, σ x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have h := hg s hs
  cases s with
  | atom a =>
    cases a with
    | hint hh =>
      cases hh with
      | alloc d n =>
        simp only [Main.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        exact h rfl
      | allocDyn d sz =>
        simp only [Main.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        exact h rfl
      | _ => simp [Main.Stmt.allocSz] at hsx
    | _ => simp [Main.Stmt.allocSz] at hsx
  | _ => simp [Main.Stmt.allocSz] at hsx

theorem vk_ker2 : noStoreVia [.n (val% «verify_keccak» "cursor@1"), .n (val% «verify_keccak» "chi")] vkSt = true ∧
    (vkFirstT ++ vkStepsT ++ vkOutT ++ vkInT ++ vkFinT).all (fun s ↦ !pinB s) = true :=
  vk_stores.2.2.2

variable {rd : Reader} {B curE chiE olE zvE slE tbE stE : ℕ} {ls : ℕ → ℕ}

theorem args_length (h : D.Ok) : (D.args curE chiE olE zvE slE tbE stE).length = 13 := by
  simp [args, h.2.2.2.2.1]

/-- The facts every section starts from: the values by index, the equations, the arguments. -/
theorem val_good (h : D.Ok) :
    (∀ v, D.val rd B curE chiE olE zvE slE tbE stE v = D.val rd B curE chiE olE zvE slE tbE stE (.n v.idx)) ∧
    (∀ s ∈ vkT, pinB s = false → GoodS rd vkSt (D.w B curE) (D.val rd B curE chiE olE zvE slE tbE stE) s) ∧
    (∀ i < 13, D.val rd B curE chiE olE zvE slE tbE stE (.n i) = (D.args curE chiE olE zvE slE tbE stE).getD i 0) :=
  ⟨fun v ↦ vkσ_idx v, fun _ hs hp ↦ vk_good (args_length h) hs hp,
    fun _ hi ↦ vk_param (args_length h) hi⟩

theorem val_tabs (h : D.Ok) : D.val rd B curE chiE olE zvE slE tbE stE (.n (val% «verify_keccak» "tabs")) = ptr tbE := by
  rw [(val_good h).2.2 11 (by norm_num), args,
    List.getD_append_right _ _ _ _ (by rw [h.2.2.2.2.1]; norm_num), h.2.2.2.2.1]
  rfl

theorem val_stream (h : D.Ok) : D.val rd B curE chiE olE zvE slE tbE stE (.n (val% «verify_keccak» "stream")) = ptr stE := by
  rw [(val_good h).2.2 12 (by norm_num), args,
    List.getD_append_right _ _ _ _ (by rw [h.2.2.2.2.1]; norm_num), h.2.2.2.2.1]
  rfl

/-- Every statement after the head satisfies its equations. -/
theorem val_good' (h : D.Ok) {s : Stmt}
    (hs : s ∈ vkFirstT ++ vkStepsT ++ vkOutT ++ vkInT ++ vkFinT) :
    GoodS rd vkSt (D.w B curE) (D.val rd B curE chiE olE zvE slE tbE stE) s :=
  (val_good h).2.1 s (by
    rw [vkT]; simp only [List.append_assoc, List.mem_append] at hs ⊢; exact Or.inr hs)
    (by have := List.all_eq_true.mp vk_ker2.2 s hs; simpa using this)

theorem val_alloc (h : D.Ok) :
    ∀ x ∈ vkAllocs, D.val rd B curE chiE olE zvE slE tbE stE x.1 = D.w B curE x.1.idx := by
  have := alloc_goodP (pre := vkPre) (fun s hs hp ↦ (val_good (rd := rd) (B := B) (curE := curE)
    (chiE := chiE) (olE := olE) (zvE := zvE) (slE := slE) (tbE := tbE) (stE := stE) h).2.1 s
    (by rw [vkT_pre]; exact List.mem_append_left _ hs) hp)
  rwa [vkPre_kernel.2.2.1] at this

end VkData

end
end LeanVM.Guest.B1.VerifySub
