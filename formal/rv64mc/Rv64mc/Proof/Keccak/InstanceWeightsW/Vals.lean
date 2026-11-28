/-
  Rv64mc.Proof.Keccak.InstanceWeightsW.Vals

  The values `instance_weights`' invariants carry: `powers` in the frame (`PowW`: entry `k` of `pw s n` at
  `top - 520 + 16 k`) and the weights stored so far in the block `q` (`WtW`: the first `c` of
  `Model.instanceWeightsRust s` at `q + 16 k`), with how a store or a call keeps or extends them, and how they give
  the `EListAt`s the sum's precondition and the result's `VecAt` read.

  ## Main definitions

  * `PowW`, `WtW`, `Ones` (the prologue's `[ONE; c]`)

  ## Main results

  * `Ones.step`, `PowW.keep`, `PowW.step`, `PowW.init`, `PowW.load`, `PowW.elist`, `WtW.keep`, `WtW.step`, `WtW.elist`
-/

import Rv64mc.Proof.Keccak.InstanceWeightsW.Model
import Rv64mc.Core.Repr
import Rv64mc.Tactic.Heap

namespace Rv64mc.Proof.Keccak.InstanceWeightsW

open RiscvZkvm.Rv64 LeanVM.Parameters

/-- **`powers` after `n` steps in the frame**: entry `k`'s limbs at `top - 520 + 16 k` and `top - 512 + 16 k`. -/
def PowW (s : E) (n : Nat) (top : Word) (M : MachineState) : Prop :=
  ∀ k, k < 24 → ∀ a : Word, (a.toNat = top.toNat - 520 + 16 * k → M.getMem a = (Model.limbs ((pw s n).getD k 0)).1) ∧
    (a.toNat = top.toNat - 512 + 16 * k → M.getMem a = (Model.limbs ((pw s n).getD k 0)).2)

/-- **The first `c` weights in the block `q`**: weight `k`'s limbs at `q + 16 k` and `q + 16 k + 8`. -/
def WtW (s : E) (q : Word) (c : Nat) (M : MachineState) : Prop :=
  ∀ k, k < c → ∀ a : Word,
    (a.toNat = q.toNat + 16 * k → M.getMem a = (Model.limbs ((Model.instanceWeightsRust s).getD k 0)).1) ∧
    (a.toNat = q.toNat + 16 * k + 8 → M.getMem a = (Model.limbs ((Model.instanceWeightsRust s).getD k 0)).2)

variable {s : E} {top q : Word} {M M' : MachineState}

theorem PowW.keep {n : Nat} (h : PowW s n top M)
    (hk : ∀ a : Word, top.toNat - 520 ≤ a.toNat → a.toNat < top.toNat - 136 → M'.getMem a = M.getMem a)
    (ht : 520 ≤ top.toNat) : PowW s n top M' := fun k hk' a =>
  ⟨fun ha => (hk a (by omega) (by omega)).trans ((h k hk' a).1 ha),
    fun ha => (hk a (by omega) (by omega)).trans ((h k hk' a).2 ha)⟩

/-- **One step of the powers' loop**: entry `n + 1` stored as entry `n` times `s`. -/
theorem PowW.step {n : Nat} (h : PowW s n top M) (hn : n + 1 < 24) (ht : 520 ≤ top.toNat) {x y v1 v2 : Word}
    (hx : x.toNat = top.toNat - 520 + 16 * (n + 1)) (hy : y.toNat = x.toNat + 8)
    (hv1 : v1 = (Model.limbs ((pw s n).getD n 0 * s)).1) (hv2 : v2 = (Model.limbs ((pw s n).getD n 0 * s)).2) :
    PowW s (n + 1) top ((M.setMem x v1).setMem y v2) := by
  intro k hk a
  by_cases hkn : k = n + 1
  · subst hkn
    rw [pw_getD_succ s hn]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        show a = x from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq, hv1]
    · rw [show a = y from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq, hv2]
  · rw [pw_getD_ne s hkn]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact (h k hk a).1 ha
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact (h k hk a).2 ha

/-- The entries before `c` set to `ONE`, as the prologue's stores leave them. -/
def Ones (top : Word) (c : Nat) (M : MachineState) : Prop :=
  ∀ k, k < c → ∀ a : Word, (a.toNat = top.toNat - 520 + 16 * k → M.getMem a = 1#64) ∧
    (a.toNat = top.toNat - 512 + 16 * k → M.getMem a = 0#64)

theorem Ones.zero (top : Word) (M : MachineState) : Ones top 0 M := fun _ h => absurd h (Nat.not_lt_zero _)

/-- **A prologue store pair**: entry `c` set to `ONE`. -/
theorem Ones.step {c : Nat} {X : MachineState} (h : Ones top c X) (ht : 520 ≤ top.toNat) {x y : Word}
    (hx : x.toNat = top.toNat - 520 + 16 * c) (hy : y.toNat = x.toNat + 8) :
    Ones top (c + 1) ((X.setMem x 1#64).setMem y 0#64) := by
  intro k hk a
  by_cases hkc : k = c
  · subst hkc
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        show a = x from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq]
    · rw [show a = y from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq]
  · refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact (h k (by omega) a).1 ha
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact (h k (by omega) a).2 ha

/-- **`powers` before the loop** is `pw s 0`, all `ONE`. -/
theorem PowW.init (h : Ones top 24 M) : PowW s 0 top M := by
  intro k hk a
  have e : (pw s 0).getD k 0 = 1 := by
    rw [pw_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
  rw [e, Model.limbs_one]
  exact h k hk a

/-- The loop reads entry `n` at `x - 16` and `x - 8`, `x` entry `n + 1`'s address. -/
theorem PowW.load {n : Nat} (h : PowW s n top M) (hn : n < 24) {x : Word}
    (hx : x.toNat = top.toNat - 520 + 16 * (n + 1)) (ht : 520 ≤ top.toNat) :
    M.getMem (x + 18446744073709551600#64) = (Model.limbs ((pw s n).getD n 0)).1 ∧
      M.getMem (x + 18446744073709551608#64) = (Model.limbs ((pw s n).getD n 0)).2 :=
  ⟨(h n hn _).1 (by rw [BitVec.toNat_add, hx]; simp only [BitVec.toNat_ofNat]; omega),
    (h n hn _).2 (by rw [BitVec.toNat_add, hx]; simp only [BitVec.toNat_ofNat]; omega)⟩

/-- **`powers` as the elements of a slice at `P`**, `top - 520`. -/
theorem PowW.elist {n : Nat} (h : PowW s n top M) {P : Word} (hP : P.toNat = top.toNat - 520)
    (ht : 520 ≤ top.toNat) : EListAt M P ((pw s n).map Model.limbs) := by
  have hl := P.isLt
  refine ⟨by rw [List.length_map, pw_length]; simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [List.length_map, pw_length] at hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map]
  rw [← List.getD_eq_getElem _ 0]
  refine ⟨(h k hk _).1 ?_, (h k hk _).2 ?_⟩
  · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega

theorem WtW.zero (s : E) (q : Word) (M : MachineState) : WtW s q 0 M := fun _ h => absurd h (Nat.not_lt_zero _)

theorem WtW.keep {c : Nat} (h : WtW s q c M)
    (hk : ∀ a : Word, q.toNat ≤ a.toNat → a.toNat < q.toNat + 16 * c → M'.getMem a = M.getMem a) :
    WtW s q c M' := fun k hk' a =>
  ⟨fun ha => (hk a (by omega) (by omega)).trans ((h k hk' a).1 ha),
    fun ha => (hk a (by omega) (by omega)).trans ((h k hk' a).2 ha)⟩

/-- **One weight stored**: weight `c` at `q + 16 c`, `q + 16 c + 8`. -/
theorem WtW.step {c : Nat} (h : WtW s q c M) {x y v1 v2 : Word} (hx : x.toNat = q.toNat + 16 * c)
    (hy : y.toNat = x.toNat + 8) (hv1 : v1 = (Model.limbs ((Model.instanceWeightsRust s).getD c 0)).1)
    (hv2 : v2 = (Model.limbs ((Model.instanceWeightsRust s).getD c 0)).2) :
    WtW s q (c + 1) ((M.setMem x v1).setMem y v2) := by
  intro k hk a
  by_cases hkc : k = c
  · subst hkc
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        show a = x from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq, hv1]
    · rw [show a = y from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq, hv2]
  · refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact (h k (by omega) a).1 ha
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact (h k (by omega) a).2 ha

/-- **All sixteen weights as a slice at `q`.** -/
theorem WtW.elist (h : WtW s q 16 M) (hq : q.toNat + 256 < 2 ^ 64) :
    EListAt M q ((Model.instanceWeightsRust s).map Model.limbs) := by
  refine ⟨by rw [List.length_map, weights_length]; simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [List.length_map, weights_length] at hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map]
  rw [← List.getD_eq_getElem _ 0]
  refine ⟨(h k hk _).1 ?_, (h k hk _).2 ?_⟩
  · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]

end Rv64mc.Proof.Keccak.InstanceWeightsW
