module

public import NativeRustcX64.WotsLeaf.Tail

/-!
# The digits' sum of `wots_leaf` (x86-64)

What `b3` computes (`sum_value`): the digits' sum, from the digits at `1560`. What the kernel
checks of `b3` and `b4` (`b3_facts`: the exit `cond (not (cmp eq e 375))`, the sum's loads, RSP,
the writes, `b4Ok`), in a form the proof takes apart.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

public section

/-- **`b3`'s and `b4`'s results**: the exit `jne` on the sum `e` of the digits' loads, `b3` and
`b4` write the frame below the saved registers and keep RSP, `b4`'s result is `b4Ok`; `b3` keeps
the word at `184`. -/
theorem b3_facts : ∃ (e : Sym) (S : SState),
    exec b3 digS = some (S, .cond (.not (.cmp .eq .W64 e (.lit 375))) label_24) ∧
      ((sumOf e).map isort == some (List.range' 1560 40)) = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ Run.frameWrites S = true ∧ Run.noWriteIn S 184 8 = true ∧
      b4Ok S = true :=
  ⟨_, _, run_b3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- A digit is below 16. -/
theorem digitAt_lt (E : List UInt8) (i : Nat) : (digitAt E i).toNat < 16 := by
  unfold digitAt
  have h : (E.getD (i / 2) 0).toNat >>> (4 - 4 * (i % 2)) % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact h

theorem sum_le_fifteen : ∀ l : List Nat, (∀ x ∈ l, x ≤ 15) → l.sum ≤ 15 * l.length
  | [], _ => by simp
  | a :: l, h => by
    have := sum_le_fifteen l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have := h a (List.mem_cons_self ..)
    simp only [List.sum_cons, List.length_cons]
    omega

theorem digits_eq_map (E : List UInt8) : digits E = (List.range 40).map (digitAt E) := by
  apply List.ext_getElem (by simp [digits])
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range]
  have := digits_getD E (i := i) (by simpa [digits] using h1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  exact this

theorem length_digits (E : List UInt8) : (digits E).length = 40 := by simp [digits]

namespace Run

variable (r : Run) [Kraken.Labels]

/-- **The sum's value**: the digits' sum. -/
theorem sum_value {m : MachineData} (vars : Nat → BitVec 64) (ret : BitVec 64) {E : List UInt8}
    (hd : ∀ t < 40, m.dmem.get? (r.off (1560 + t)) = some (digitAt E t)) {e : Sym}
    (hk : ((sumOf e).map isort == some (List.range' 1560 40)) = true) :
    (e.eval (r.encEnv m vars ret)).toNat = ((digits E).map UInt8.toNat).sum := by
  obtain ⟨os, hos, hs⟩ : ∃ os, sumOf e = some os ∧ isort os = List.range' 1560 40 := by
    revert hk
    cases sumOf e <;> simp
  rw [sumOf_eval _ e os hos]
  have hp : (os.map fun o ↦ ((r.encEnv m vars ret).load 0 o 1).toNat).Perm
      ((List.range' 1560 40).map fun o ↦ ((r.encEnv m vars ret).load 0 o 1).toNat) := by
    rw [← hs]
    exact ((perm_isort os).map _).symm
  rw [hp.sum_eq, List.range'_eq_map_range, List.map_map, digits_eq_map, List.map_map]
  have hsum : ((List.range 40).map ((fun o ↦ ((r.encEnv m vars ret).load 0 o 1).toNat) ∘
      (1560 + ·))).sum = ((List.range 40).map (UInt8.toNat ∘ digitAt E)).sum := by
    congr 1
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    have hb : BytesAt (r.encEnv m vars ret).mem0
        ((r.encEnv m vars ret).base 0 + BitVec.ofNat 64 (1560 + t)) [digitAt E t] := by
      intro i hi
      obtain rfl : i = 0 := by simpa using hi
      simpa [Run.off] using hd t ht'
    simp only [Function.comp]
    rw [load_one hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (digitAt E t).toNat_lt; omega)]
  rw [hsum]
  have : ((List.range 40).map (UInt8.toNat ∘ digitAt E)).sum < 2 ^ 64 := by
    have h2 : ∀ x ∈ (List.range 40).map (UInt8.toNat ∘ digitAt E), x ≤ 15 := by
      intro x hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      have := digitAt_lt E t
      simp only [Function.comp]
      omega
    have := sum_le_fifteen _ h2
    simp at this
    omega
  exact Nat.mod_eq_of_lt this

end Run

end

end NativeRustcX64.WotsLeafProof
