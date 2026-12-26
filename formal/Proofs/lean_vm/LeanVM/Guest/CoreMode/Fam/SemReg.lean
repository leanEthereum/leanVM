/-
  LeanVM.Guest.CoreMode.Fam.SemReg

  The registry's semantic contracts, looked up (`FnReg.semOf`), its keys as bits (`semsBits`), and the
  distinct keys of the static guarantees its functions cite (`FnReg.semPosts`).
-/

module

public import LeanVM.Guest.CoreMode.CoreRes
public meta import LeanVM.Guest.KernelLit

namespace LeanVM.Guest.CoreMode

open LeanVM.Core

@[expose] public section

/-- A key's entry, in a list whose keys are distinct. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, (l.map (·.1)).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by simp at h
  | (a', b') :: l, a, b, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [List.lookup]
    · have hne : a ≠ a' := fun e ↦ hnd.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      have hb : (a == a') = false := beq_false_of_ne hne
      simp only [List.lookup, hb]
      exact lookup_of_mem hnd.2 h

/-- **The registry's contracts are keyed by distinct functions.** -/
theorem sems_nodup : (FnReg.sems.map (·.1)).Nodup := by decide +kernel

/-- **A registry entry's contract** is its function's (`FnReg.semOf`). -/
theorem semOf_of_mem {k : FnId} {S : SemC} (h : (k, S) ∈ FnReg.sems) : FnReg.semOf k = some S :=
  lookup_of_mem sems_nodup h

/-- **The registry's static guarantees are keyed by distinct functions.** -/
theorem semPosts_nodup : (FnReg.semPosts.map (·.1)).Nodup := by decide +kernel

/-- The numbers `l` as the bits of a number (`testBit_keyBits`). -/
def keyBits : List ℕ → ℕ
  | [] => 0
  | f :: l => keyBits l ||| 1 <<< f

theorem testBit_keyBits (l : List ℕ) (f : ℕ) : (keyBits l).testBit f = l.contains f := by
  induction l with
  | nil => simp [keyBits]
  | cons g l ih =>
    rw [keyBits, Nat.testBit_or, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, List.contains_cons,
      Bool.or_comm]
    cases h : f == g
    · simp only [beq_eq_false_iff_ne, ne_eq] at h
      simp [Ne.symm h]
    · simp only [beq_iff_eq] at h
      simp [h]

theorem lookup_isSome_eq {β : Type} (l : List (ℕ × β)) (f : ℕ) : (l.lookup f).isSome = (l.map (·.1)).contains f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.contains_cons, List.lookup_cons]
    cases f == p.1 <;> simp [ih]

/-- The functions with a semantic contract, as bits (`FnReg.sems`). -/
kernel_lit semsBits : ℕ := keyBits (FnReg.sems.map (·.1))

theorem semOf_isNone (f : FnId) : (FnReg.semOf f).isNone = !semsBits.testBit f := by
  rw [← semsBits_eq, testBit_keyBits, ← lookup_isSome_eq, FnReg.semOf]
  cases FnReg.sems.lookup f <;> rfl

end

end LeanVM.Guest.CoreMode
