/-
  Rv64mc.Proof.Bus.GkrW.ValuesRun

  The mirror's values part (`afterChecked`) as `verify_gkr_grand_products` runs it, and the values' block.

  * The second grind is of `0` bits (`gb_step` in the mirror, `gbw_zero` as the code computes it), so it keeps the
    state; the samples always succeed (`samples_run`), so the rest is `VRest`: the values collected by `mapM`, then
    the next layers (`restL_afterChecked`).
  * `mapM` over a prefix: one more child (`take_mapM_succ`), a failing prefix (`mapM_none_of_take`).
  * The values' block: one `E` appended (`elist_push`); an `Option<E>` slot read back (`optE_some`, `optE_none`).

  ## Main definitions

  * `VRest`

  ## Main results

  * `gbits_small`, `gb_step`, `gbw_zero`, `samples_run`, `restL_afterChecked`, `take_mapM_succ`,
    `mapM_none_of_take`, `elist_push`,
    `optE_some`, `optE_none`
-/

import Rv64mc.Proof.Bus.GkrW.GDefs

namespace Rv64mc.Proof.Bus.GkrW.Va

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Model

/-- The rest after the samples `y` from `t2`: the values (each child at `y`), then the next layers. -/
def VRest (layer : ℕ) (x : List E) (cs : List (List E)) (y : List E) (t2 : TState) :
    Option ((List E × List E) × TState) :=
  match cs.mapM fun c ↦ multilinearEvalRust c y with
  | none => none
  | some vs => (gkrLoopRust (layer - stepOf layer) vs (y ++ x)).run t2

/-- `grindingBits` of at most `4` is `0`. -/
theorem gbits_small {n : ℕ} (h : n ≤ 4) : LeanVM.Protocol.Compile.grindingBits n = 0 := by
  unfold LeanVM.Protocol.Compile.grindingBits LeanVM.Protocol.Compile.securityBits
  split
  · rfl
  · have : (n - 1).log2 < 2 := (Nat.log2_lt (by omega)).2 (by omega)
    omega

/-- The second grind is of `0` bits. -/
theorem gb_step (layer : ℕ) :
    grindingBitsRust (BitVec.ofNat 128 (stepOf layer <<< (if layer == stepOf layer then 1 else 0))) = 0 := by
  have hs : stepOf layer <<< (if layer == stepOf layer then 1 else 0) ≤ 4 := by
    unfold stepOf; split <;> split <;> decide
  rw [grindingBitsRust_ofNat (by omega)]
  exact gbits_small hs

/-- **The second grind's bits as the code computes them**, `grinding_bits` of at most `4`, truncated: `0`. -/
theorem gbw_zero (w : Word) (hw : w.toNat ≤ 4) :
    BitVec.ofNat 64 (grindingBitsRust (0#64 ++ w)) <<< 32 >>> 32 = 0#64 := by
  have h : grindingBitsRust (0#64 ++ w) = 0 := by
    rw [grindingBitsRust_eq]
    have e : (0#64 ++ w : BitVec 128).toNat = w.toNat := by rw [BitVec.toNat_append]; simp
    rw [e]
    exact gbits_small hw
  rw [h]
  rfl

/-- **The samples always succeed**, `n` of them, keeping the proof. -/
theorem samples_run (n : ℕ) (t : TState) :
    ∃ y t', (TM.samples n).run t = some (y, t') ∧ y.length = n ∧ t'.proof = t.proof := by
  induction n generalizing t with
  | zero => exact ⟨[], t, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨y, t', h, hl, hp⟩ := ih { t with sponge := t.sponge.sample.2 }
    refine ⟨t.sponge.sample.1 :: y, t', ?_, by simp [hl], hp⟩
    simp only [TM.samples, StateT.run, bind, StateT.bind, TM.sample] at h ⊢
    simp only [Option.bind_some, h]
    rfl

/-- **The rest of the layer from the second grind**: the samples, then `VRest`. -/
theorem restL_afterChecked (layer : ℕ) (x : List E) (cs : List (List E)) (tj : TState) :
    RestL layer (afterChecked layer x cs) tj =
      match (TM.samples (stepOf layer)).run tj with
      | none => none
      | some (y, t2) => VRest layer x cs y t2 := by
  obtain ⟨y, t2, hy, -, -⟩ := samples_run (stepOf layer) tj
  rw [hy]
  unfold RestL afterChecked VRest
  rw [gb_step]
  simp only [StateT.run, bind, StateT.bind, TM.grindCheck, ite_true, Option.bind_some] at hy ⊢
  rw [hy]
  simp only [Option.bind_some]
  cases cs.mapM fun c ↦ multilinearEvalRust c y with
  | none => rfl
  | some vs => rfl

/-- `mapM` over one more element of a prefix. -/
theorem take_mapM_succ {α β : Type} (f : α → Option β) (l : List α) {n : ℕ} (hn : n < l.length) :
    (l.take (n + 1)).mapM f = ((l.take n).mapM f).bind fun vs ↦ (f l[n]).map fun v ↦ vs ++ [v] := by
  rw [List.take_succ_eq_append_getElem hn, List.mapM_append]
  cases (l.take n).mapM f with
  | none => rfl
  | some vs =>
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_some]
    cases f l[n] <;> rfl

/-- A failing prefix fails `mapM`. -/
theorem mapM_none_of_take {α β : Type} (f : α → Option β) (l : List α) {n : ℕ} (h : (l.take n).mapM f = none) :
    l.mapM f = none := by
  rw [← List.take_append_drop n l, List.mapM_append, h]
  rfl

/-- **One `E` appended to a block of them**: its limbs stored at `a + 16 |es|` and `a + 16 |es| + 8`. -/
theorem elist_push {M : MachineState} {a a1 a2 l0 l1 : Word} {es : List (Word × Word)} (h : EListAt M a es)
    (hb : a.toNat + 16 * es.length + 16 < 2 ^ 64) (h1 : a1.toNat = a.toNat + 16 * es.length)
    (h2 : a2.toNat = a.toNat + 16 * es.length + 8) :
    EListAt ((M.setMem a1 l0).setMem a2 l1) a (es ++ [(l0, l1)]) := by
  have ek : ∀ k c, k ≤ es.length → c < 16 →
      (a + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 c).toNat = a.toNat + 16 * k + c :=
    fun k c hk hc => by
      simp only [Layouts.E.byteSize]
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨by simp only [List.length_append, List.length_singleton, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [List.getElem_append_left hk]
    have hE := h.2 k hk
    have ea : (a + BitVec.ofNat 64 (Layouts.E.byteSize * k)).toNat = a.toNat + 16 * k := by
      simp only [Layouts.E.byteSize]; rw [toNat_add_ofNat (by omega)]
    refine hE.keep (by rw [ea]; simp only [Layouts.E.byteSize]; omega) fun b hb => ?_
    unfold InRange at hb
    rw [ea] at hb
    simp only [Layouts.E.byteSize] at hb
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, EAt, Layouts.E.c0, Layouts.E.c1]
    have e1 : a + BitVec.ofNat 64 (Layouts.E.byteSize * es.length) + BitVec.ofNat 64 0 = a1 :=
      BitVec.eq_of_toNat_eq (by rw [ek _ 0 le_rfl (by decide), h1]; rfl)
    have e2 : a + BitVec.ofNat 64 (Layouts.E.byteSize * es.length) + BitVec.ofNat 64 8 = a2 :=
      BitVec.eq_of_toNat_eq (by rw [ek _ 8 le_rfl (by decide), h2])
    rw [e1, e2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

/-- **A `Some` read back from an `Option<E>` slot**: the tag `1`, the limbs at `+ 8` and `+ 16`. -/
theorem optE_some {M : MachineState} {S : Word} {v : E} (h : OptionEAt M S (some v)) :
    M.getMem S = 1#64 ∧ M.getMem (S + 8#64) = (Model.limbs v).1 ∧ M.getMem (S + 16#64) = (Model.limbs v).2 := by
  simp only [OptionEAt, EAt, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, Layouts.OptionE.Some.f0,
    Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at h
  exact h

/-- **A `None` read back from an `Option<E>` slot**: the tag `0`. -/
theorem optE_none {M : MachineState} {S : Word} (h : OptionEAt M S none) : M.getMem S = 0#64 := by
  simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero] at h
  exact h

end Rv64mc.Proof.Bus.GkrW.Va
