/-
  Rv64mc.Proof.Layout.FormRegF

  The values of `Form`s that a `Form::sum` keeps in registers or copies, beside `FormRegT`'s shapes. `SelfR env lo M
  c q l acc` is a `self` value (`AddScaledVals.SelfV`) held in registers: the header words `(c, q, l)`, stored at any
  address at or above `NEXT` of a memory agreeing with `M` below `NEXT`, are a `SelfV` of `acc` there. A stored
  `SelfV` gives its words (`SelfR.of_selfV`), it is kept by a memory agreeing below `NEXT` (`SelfR.keep`), and
  `Form::zero()`'s words are one of `[]` (`selfR_zero`). `OptV lo2 hi2 M e o` is an `Option<Form>` at `e` holding
  `o`: `None` is the capacity word `-1`, `some f` a `FormIn` in `[lo2, hi2)`; it moves with its three words when the
  region is kept (`OptV.move`, a `memcpy` of the elements), and a present one's capacity is not `-1`
  (`OptV.some_ne`, `OptV.eq_some`).

  ## Main definitions

  * `SelfR`, `OptV`

  ## Main results

  * `SelfR.of_selfV`, `SelfR.keep`, `selfR_zero`, `OptV.move`, `OptV.some_ne`, `OptV.eq_some`
-/

import Rv64mc.Proof.Layout.FormAddF

namespace Rv64mc.Proof.Layout.FormRegF

open RiscvZkvm.Rv64 Lprog Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

variable {env : Env}

/-- **A `self` value in registers**: the header words `(c, q, l)`, stored at or above `NEXT` of a memory agreeing
    with `M` below `NEXT`, hold `acc` there. -/
def SelfR (env : Env) (lo : Word) (M : MachineState) (c q l : Word) (acc : List (List Nat × E)) : Prop :=
  ∀ (M' : MachineState) (a : Word), M'.getMem a = c → M'.getMem (a + 8#64) = q → M'.getMem (a + 16#64) = l →
    (∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) →
    (env.next M).toNat ≤ (env.next M').toNat → (env.next M).toNat ≤ a.toNat → SelfV env lo a M' acc

theorem words3 {M M' : MachineState} {a a' : Word} (h0 : M'.getMem a' = M.getMem a)
    (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64)) (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64)) :
    ∀ j, j < 3 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)) := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simpa using h0
  · exact h8
  · exact h16

/-- **A stored `self` value** gives its header words. -/
theorem SelfR.of_selfV {lo a : Word} {M : MachineState} {acc : List (List Nat × E)} (h : SelfV env lo a M acc) :
    SelfR env lo M (M.getMem a) (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) acc :=
  fun _ _ h0 h8 h16 hk hn ha' => FormAddF.selfV_move h (words3 h0 h8 h16) hk hn ha'

/-- **Kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem SelfR.keep {lo c q l : Word} {M M' : MachineState} {acc : List (List Nat × E)}
    (h : SelfR env lo M c q l acc) (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) : SelfR env lo M' c q l acc :=
  fun M'' a h0 h8 h16 hk' hn' ha =>
    h M'' a h0 h8 h16 (fun b hb => (hk' b (by omega)).trans (hk b hb)) (by omega) (by omega)

/-- **`Form::zero()`'s words** `(0, 8, 0)` hold no term. -/
theorem selfR_zero {lo : Word} {M : MachineState} : SelfR env lo M 0#64 8#64 0#64 [] :=
  fun _ _ hc hp hl _ _ _ => ⟨⟨8#64, 0, ⟨hp, by rw [vecCap_eq, hc], by rw [vecLen_eq, hl]; rfl, Nat.le_refl _,
    by decide, by simp, fun k hk => by simp at hk⟩, .inl rfl⟩, fun t ht => by simp at ht⟩

/-- **The `Option<Form>` at `e` holds `o`**: `None` is the capacity word `-1`, a `Form` lies in `[lo2, hi2)`. -/
def OptV (lo2 hi2 : Word) (M : MachineState) (e : Word) : Option Form → Prop
  | none => M.getMem e = 18446744073709551615#64
  | some f => FormIn lo2 hi2 M e f

/-- **Moved** with its three words, its region kept. -/
theorem OptV.move {lo2 hi2 s d : Word} {M M' : MachineState} {o : Option Form} (h : OptV lo2 hi2 M s o)
    (hw : ∀ j, j < 3 → M'.getMem (d + BitVec.ofNat 64 (8 * j)) = M.getMem (s + BitVec.ofNat 64 (8 * j)))
    (hk : KeepsIn M M' lo2 hi2) : OptV lo2 hi2 M' d o := by
  cases o with
  | none => have := hw 0 (by omega); simp only [Nat.mul_zero, BitVec.add_zero] at this; exact this.trans h
  | some f => exact FormInKeep.formIn_move h hw hk

/-- A present `Form`'s capacity word is not `-1`. -/
theorem OptV.some_ne {lo2 hi2 e : Word} {M : MachineState} {f : Form} (h : OptV lo2 hi2 M e (some f)) :
    M.getMem e ≠ 18446744073709551615#64 := by
  obtain ⟨q, cap, hv, -⟩ := h
  have hc : vecCap M e = _ := hv.cap_eq
  have hl := hv.cap_lt
  rw [vecCap_eq] at hc
  rw [hc]
  intro e'
  have := congrArg BitVec.toNat e'
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- **An element whose capacity is not `-1` is present.** -/
theorem OptV.eq_some {lo2 hi2 e : Word} {M : MachineState} {o : Option Form} (h : OptV lo2 hi2 M e o)
    (hc : M.getMem e ≠ 18446744073709551615#64) : ∃ f, o = some f ∧ FormIn lo2 hi2 M e f := by
  cases o with
  | none => exact absurd h hc
  | some f => exact ⟨f, rfl, h⟩

end Rv64mc.Proof.Layout.FormRegF
