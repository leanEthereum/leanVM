/-
  Rv64mc.Proof.Whir.StackWeightEvaluateW.Pro

  What `StackWeight::evaluate`'s functional proof keeps across its prologue's stores (`StackWeightEvaluateT.Pro`):
  the point `x` (`ESlice`), a weight's vectors (`EVecAt`) and its ring weight (`RingWeightAt`), when the weight lies
  below the heap's end or in the caller's frame; and the same across a callee that keeps every word below `NEXT` and
  above its frame. The partial precondition is sealed (`ExtraS`) so that the executor keeps it as one hypothesis.

  ## Main definitions

  * `ExtraS`

  ## Main results

  * `pro_keeps`, `eslice_pro`, `evec_pro`, `ring_pro`, `eslice_keep`, `evec_keep`, `ring_keep`
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateT
import Rv64mc.Spec.Whir.StackWeight

namespace Rv64mc.Proof.Whir.StackWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir.RingWeight Rv64mc.Spec.Whir.StackWeight
open Rv64mc.Proof.Whir.StackWeightEvaluateT (Pro pro_keep)

variable {env : Env}

/-- `StackWeight::evaluate`'s partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (w : Model.StackWeightRust) (x : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Pre env w x regs m

theorem extraS {w : Model.StackWeightRust} {x : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env w x regs m ↔ Pre env w x regs m := by
  unfold ExtraS; rfl

/-- **The prologue's stores keep what lies below the heap's end or at or above `top`.** -/
theorem pro_keeps {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a : Word} {n : Nat}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (h : a.toNat + n ≤ env.heapEnd.toNat ∨ top.toNat ≤ a.toNat) :
    Keeps m (Pro m top v1 v2 v3 v4 v5 v6 v7) a n :=
  fun b hb => (pro_keep hlim).2 b (by unfold InRange at hb; omega)

theorem live_pro {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a : Word} {n : Nat}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (h : env.Live m a n) :
    env.Live (Pro m top v1 v2 v3 v4 v5 v6 v7) a n := by
  unfold Env.Live at *; rw [(pro_keep hlim).1]; exact h

/-- The point across the prologue. -/
theorem eslice_pro {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a n : Word} {xs : List E}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h : ESlice env m a n xs) : ESlice env (Pro m top v1 v2 v3 v4 v5 v6 v7) a n xs := by
  refine ⟨⟨h.1.1, h.1.2.keep (pro_keeps hlim (.inl ?_))⟩, live_pro hlim h.2⟩
  have := h.2; unfold Env.Live at this; simp only [List.length_map]; omega

/-- A vector across the prologue, its header below the heap's end or at or above `top`. -/
theorem evec_pro {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a : Word} {xs : List E}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (ho : a.toNat + 24 ≤ env.heapEnd.toNat ∨ top.toNat ≤ a.toNat) (ha : a.toNat + 24 < 2 ^ 64)
    (h : EVecAt env m a xs) : EVecAt env (Pro m top v1 v2 v3 v4 v5 v6 v7) a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, hv.keep (by simpa [Layouts.Vec.byteSize] using ha)
    (pro_keeps hlim (by simpa [Layouts.Vec.byteSize] using ho)) fun he => he.keep (pro_keeps hlim (.inl ?_)),
    live_pro hlim hl⟩
  unfold Env.Live at hl; simp only [List.length_map]; omega

/-- A ring weight at `a` across the prologue. -/
theorem ring_pro {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a : Word} {w : Model.RingWeightRust}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (ho : a.toNat + 48 ≤ env.heapEnd.toNat ∨ top.toNat ≤ a.toNat) (ha : a.toNat + 48 < 2 ^ 64)
    (h : RingWeightAt env m a w) : RingWeightAt env (Pro m top v1 v2 v3 v4 v5 v6 v7) a w := by
  simp only [RingWeightAt, Layouts.RingWeight.point, Layouts.RingWeight.coefficients] at h ⊢
  refine ⟨evec_pro hlim hnx ?_ ?_ h.1, evec_pro hlim hnx ?_ ?_ h.2⟩ <;>
    rw [toNat_add_ofNat (by omega)] <;> omega

/-- The point kept by a callee that keeps every word below `NEXT` and from `t` up. -/
theorem eslice_keep {m m' : MachineState} {t a n : Word} {xs : List E}
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat ∨ t.toNat ≤ b.toNat → m'.getMem b = m.getMem b)
    (hnx : (env.next m).toNat ≤ (env.next m').toNat) (h : ESlice env m a n xs) : ESlice env m' a n xs := by
  have hl := h.2; unfold Env.Live at hl
  refine ⟨⟨h.1.1, h.1.2.keep fun b hb => hk b (.inl ?_)⟩, by unfold Env.Live; omega⟩
  unfold InRange at hb; simp only [List.length_map] at hb; omega

/-- A vector kept by such a callee, its header below `NEXT` or from `t` up. -/
theorem evec_keep {m m' : MachineState} {t a : Word} {xs : List E}
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat ∨ t.toNat ≤ b.toNat → m'.getMem b = m.getMem b)
    (hnx : (env.next m).toNat ≤ (env.next m').toNat)
    (ho : a.toNat + 24 ≤ (env.next m).toNat ∨ t.toNat ≤ a.toNat) (ha : a.toNat + 24 < 2 ^ 64)
    (h : EVecAt env m a xs) : EVecAt env m' a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  unfold Env.Live at hl
  refine ⟨ptr, cap, hv.keep (by simpa [Layouts.Vec.byteSize] using ha)
    (fun b hb => hk b (by unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; omega))
    fun he => he.keep fun b hb => hk b (.inl ?_), by unfold Env.Live; omega⟩
  unfold InRange at hb; simp only [List.length_map] at hb; omega

/-- A ring weight at `a` kept by such a callee. -/
theorem ring_keep {m m' : MachineState} {t a : Word} {w : Model.RingWeightRust}
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat ∨ t.toNat ≤ b.toNat → m'.getMem b = m.getMem b)
    (hnx : (env.next m).toNat ≤ (env.next m').toNat)
    (ho : a.toNat + 48 ≤ (env.next m).toNat ∨ t.toNat ≤ a.toNat) (ha : a.toNat + 48 < 2 ^ 64)
    (h : RingWeightAt env m a w) : RingWeightAt env m' a w := by
  simp only [RingWeightAt, Layouts.RingWeight.point, Layouts.RingWeight.coefficients] at h ⊢
  refine ⟨evec_keep hk hnx ?_ ?_ h.1, evec_keep hk hnx ?_ ?_ h.2⟩ <;>
    rw [toNat_add_ofNat (by omega)] <;> omega

end Rv64mc.Proof.Whir.StackWeightEvaluateW
