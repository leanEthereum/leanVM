/-
  Rv64mc.Proof.Whir.EvaluateBasisW.Buf

  What `evaluate_basis`'s loop carries beside `EvaluateBasisT.LInv`: where the first `j` claims' weights all
  evaluate at the point, the weights' block holds their values (`Buf`), one claim on by `buf_step`; a claim's weight
  kept by every frame that keeps the heap below `NEXT` (`sw_keep`); the block's elements read back as the values
  (`elemsAt_eq`).

  ## Main definitions

  * `ev`, `cw`, `Buf`

  ## Main results

  * `mapM_take_succ`, `buf_zero`, `buf_step`, `sw_keep`, `elemsAt_eq`
-/

import Rv64mc.Proof.Whir.EvaluateBasisT
import Rv64mc.Proof.Whir.StackWeightEvaluateW
import Rv64mc.Spec.Whir.StackedOpening

namespace Rv64mc.Proof.Whir.EvaluateBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)
open Rv64mc.Spec.Transcript (HeapKept)

/-- A claim's weight evaluated at the point. -/
abbrev ev (point : List E) (c : Model.StackWeightRust × E) : Option E := c.1.evaluate point

/-- Claim `j`'s weight. -/
def cw (cs : List (Model.StackWeightRust × E)) (j : Nat) : Model.StackWeightRust := (cs.getD j (.eq [], 0)).1

/-- **The weights stored so far**: where the first `j` claims' weights all evaluate, the block at `q` holds them. -/
def Buf (cs : List (Model.StackWeightRust × E)) (point : List E) (q : Word) (j : Nat) (M : MachineState) : Prop :=
  ∀ ws, (cs.take j).mapM (ev point) = some ws → EListAt M q (ws.map Model.limbs)

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ws : List β}, l.mapM f = some ws → ws.length = l.length
  | [], ws, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, ws, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases h1 : f a with
    | none => rw [h1] at h; cases h
    | some b =>
      cases h2 : l.mapM f with
      | none => rw [h1, h2] at h; cases h
      | some bs =>
        rw [h1, h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp [mapM_length h2]

theorem mapM_take_succ {cs : List (Model.StackWeightRust × E)} {point : List E} {j : Nat} {ws' : List E}
    (hj : j < cs.length) (h : (cs.take (j + 1)).mapM (ev point) = some ws') :
    ∃ ws w, (cs.take j).mapM (ev point) = some ws ∧ ev point cs[j] = some w ∧ ws' = ws ++ [w] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mapM_append] at h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def] at h
  cases h1 : (cs.take j).mapM (ev point) with
  | none => rw [h1] at h; cases h
  | some ws =>
    cases h2 : ev point cs[j] with
    | none => rw [h1, h2] at h; cases h
    | some w =>
      rw [h1, h2] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      exact ⟨ws, w, rfl, rfl, h.symm⟩

theorem buf_zero {cs : List (Model.StackWeightRust × E)} {point : List E} {q : Word} {M : MachineState} :
    Buf cs point q 0 M := fun ws h => by
  simp only [List.take_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
  subst h
  exact ⟨by simpa using q.isLt, fun k hk => by simp at hk⟩

/-- **One claim on**: the block kept below `q + 16 j` by the call, then claim `j`'s value stored at `x - 8` and
    `x`, `x = q + 16 j + 8`. -/
theorem buf_step {cs : List (Model.StackWeightRust × E)} {point : List E} {q x v1 v2 : Word} {j : Nat}
    {M m1 : MachineState} (h : Buf cs point q j M) (hk : Keeps M m1 q (16 * j)) (hj : j < cs.length)
    (hx : x.toNat = q.toNat + 16 * j + 8) (hb : q.toNat + 16 * (j + 1) < 2 ^ 64)
    (hv : ∀ v, ev point cs[j] = some v → v1 = (Model.limbs v).1 ∧ v2 = (Model.limbs v).2) :
    Buf cs point q (j + 1) ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2) := fun ws' h' => by
  obtain ⟨ws, w, hws, hw, rfl⟩ := mapM_take_succ hj h'
  have hl : ws.length = j := by
    have := mapM_length hws; simp at this; omega
  have hE := h ws hws
  have h8 : (x + 18446744073709551608#64).toNat = q.toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk' : Keeps M ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2) q (16 * j) := fun b hb => by
    unfold InRange at hb
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hk b ⟨hb.1, hb.2⟩
  have hE' := hE.keep (by simpa [hl, Layouts.E.byteSize] using hk')
  obtain ⟨e1, e2⟩ := hv w hw
  refine ⟨by simp [Layouts.E.byteSize]; omega, fun k hk2 => ?_⟩
  simp only [List.map_append, List.length_append, List.length_map, List.length_singleton] at hk2
  simp only [List.map_append]
  by_cases hkj : k < ws.length
  · rw [List.getElem_append_left (by simpa using hkj)]
    exact hE'.2 k (by simpa using hkj)
  · have hkj' : k = ws.length := by omega
    subst hkj'
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, Nat.sub_self, EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize,
      List.map_cons, List.map_nil, List.getElem_cons_zero]
    have a0 : q + BitVec.ofNat 64 (16 * ws.length) + BitVec.ofNat 64 0 = x + 18446744073709551608#64 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.add_zero, toNat_add_ofNat (by omega), h8, hl])
    have a8 : q + BitVec.ofNat 64 (16 * ws.length) + BitVec.ofNat 64 8 = x :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
        toNat_add_ofNat (by omega), hx, hl])
    rw [a0, a8, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    exact ⟨e1, e2⟩

/-- A vector kept across a memory keeping the heap below `NEXT`, its header live. -/
theorem evec_keep {env : Env} {m M : MachineState} {a : Word} {xs : List E} (hk : HeapKept env m M)
    (hl : env.Live m a 24) (h : EVecAt env m a xs) : EVecAt env M a xs := by
  have ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64 := by
    unfold Env.Live at hl; have := (env.next m).isLt; simp only [Layouts.Vec.byteSize]; omega
  obtain ⟨ptr, cap, hv, hlv⟩ := h
  exact ⟨ptr, cap, hv.keep ha (hk.keeps hl) fun he => Spec.Transcript.keepEList hk he (by rwa [List.length_map]),
    hk.live hlv⟩

/-- **A claim's weight kept** across a memory keeping the heap below `NEXT`, its `64` bytes live. -/
theorem sw_keep {env : Env} {m M : MachineState} {a : Word} {w : Model.StackWeightRust} (hk : HeapKept env m M)
    (hl : env.Live m a 64) (h : StackWeightAt env m a w) : StackWeightAt env M a w := by
  have hn := (env.next m).isLt
  unfold Env.Live at hl
  have kw : ∀ c : Nat, c + 8 ≤ 64 → M.getMem (a + BitVec.ofNat 64 c) = m.getMem (a + BitVec.ofNat 64 c) :=
    fun c hc => hk.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have lv : ∀ c : Nat, c + 24 ≤ 64 → env.Live m (a + BitVec.ofNat 64 c) 24 :=
    fun c hc => by unfold Env.Live; rw [toNat_add_ofNat (by omega)]; omega
  have rw' : ∀ c : Nat, c + 48 ≤ 64 → ∀ r, RingWeightAt env m (a + BitVec.ofNat 64 c) r →
      RingWeightAt env M (a + BitVec.ofNat 64 c) r := fun c hc r hr => by
    simp only [RingWeightAt, Layouts.RingWeight.point, Layouts.RingWeight.coefficients] at hr ⊢
    have e : ∀ d, a + BitVec.ofNat 64 c + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (c + d) := fun d => by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e] at hr ⊢
    rw [e] at hr ⊢
    exact ⟨evec_keep hk (lv _ (by omega)) hr.1, evec_keep hk (lv _ (by omega)) hr.2⟩
  cases w with
  | eq pt =>
    obtain ⟨h1, h2⟩ := h
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.f0] at h1 h2 ⊢
    exact ⟨(kw 0 (by omega)).trans h1, evec_keep hk (lv 8 (by omega)) h2⟩
  | ring r =>
    obtain ⟨h1, h2⟩ := h
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Ring.f0] at h1 h2 ⊢
    exact ⟨(kw 0 (by omega)).trans h1, rw' 8 (by omega) r h2⟩
  | placedRing pl r =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.StackWeight.PlacedRing.f1, Layouts.Placement.variables,
      Layouts.Placement.index] at h1 h3 h4 ⊢
    exact ⟨(kw 48 (by omega)).trans h1, h2, (kw 56 (by omega)).trans h3, rw' 0 (by omega) r h4⟩

/-- **The block's elements are the weights**, where they all evaluate. -/
theorem elemsAt_eq {M : MachineState} {q : Word} {ws : List E} (h : EListAt M q (ws.map Model.limbs)) :
    Multilinear.DotSafeT.elemsAt M q ws.length = ws := by
  apply List.ext_getElem (by simp [Multilinear.DotSafeT.elemsAt])
  intro k h1 h2
  obtain ⟨e0, e8⟩ := h.2 k (by simpa using h2)
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, List.getElem_map, BitVec.add_zero] at e0 e8
  simp only [Multilinear.DotSafeT.elemsAt, List.getElem_ofFn, e0, e8, Prod.mk.eta, Model.ofLimbsW_limbs]

end Rv64mc.Proof.Whir.EvaluateBasisW
