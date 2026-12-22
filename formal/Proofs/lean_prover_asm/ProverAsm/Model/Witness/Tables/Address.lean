module

public import ProverAsm.Model.Witness.Tables.Model
public import Common.FieldLaws

/-!
# Indices and addresses

The trace and the Rust's memory name a cell by its index `i`, the specification by its address
`g^i`, found through the index `powIndex κ`. `gLogIn_powIndex`: where the powers `g^i` below `2^κ`
are distinct, the index maps `g^i` back to `i`. `limbsIn_gpow`: the limbs the specification reads
at `g^f · g^o` are the Rust's at cell `f + o`, where the Rust's memory is the image's.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover

theorem lane_inj {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; cases h; rfl

/-- A key no power from `g^i` on hits keeps its value. -/
theorem powIndexFrom_getElem?_of_ne (n i : Nat) (m : Std.HashMap UInt64 Nat) (k : UInt64)
    (hk : ∀ t, i ≤ t → t < i + n → (g ^ t).lane ≠ k) :
    (powIndexFrom n i (g ^ i) m)[k]? = m[k]? := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    simp only [powIndexFrom]
    rw [← pow_succ, ih (i + 1) _ fun t h₁ h₂ ↦ hk t (by omega) (by omega),
      Std.HashMap.getElem?_insert]
    have := hk i (le_refl i) (by omega)
    simp [this]

/-- The power `g^j`, `i ≤ j < i + n`, maps to `j`, where the powers there are distinct. -/
theorem powIndexFrom_getElem? (n i : Nat) (m : Std.HashMap UInt64 Nat) (j : Nat)
    (hj : i ≤ j ∧ j < i + n)
    (hinj : ∀ t, i ≤ t → t < i + n → g ^ t = g ^ j → t = j) :
    (powIndexFrom n i (g ^ i) m)[(g ^ j).lane]? = some j := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    simp only [powIndexFrom]
    rw [← pow_succ]
    by_cases hij : i = j
    · subst hij
      rw [powIndexFrom_getElem?_of_ne _ _ _ _ fun t h₁ h₂ h ↦ by
        have := hinj t (by omega) (by omega) (lane_inj h); omega]
      simp
    · exact ih (i + 1) _ (by omega) fun t h₁ h₂ ↦ hinj t (by omega) (by omega)

/-- **The index finds `g^i`'s index**, where the powers below `2^κ` are distinct. -/
theorem gLogIn_powIndex (κ i : Nat) (hi : i < 2 ^ κ)
    (hinj : ∀ t j, t < 2 ^ κ → j < 2 ^ κ → g ^ t = g ^ j → t = j) :
    gLogIn (powIndex κ) κ (g ^ i) = some ⟨i, hi⟩ := by
  unfold gLogIn powIndex
  rw [show (1 : K) = g ^ 0 from (pow_zero g).symm,
    powIndexFrom_getElem? _ _ _ _ (by omega) fun t _ h₂ h ↦ hinj t i (by omega) hi h]
  simp [hi]

/-- `FillCtx::g_at` is `g^i` where `gpow` holds the powers. -/
theorem FillCtx.gAt_eq (ctx : FillCtx) (h : ∀ i (hi : i < ctx.gpow.size), ctx.gpow[i] = g ^ i)
    (i : Nat) : ctx.gAt i = g ^ i := by
  unfold FillCtx.gAt
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < ctx.gpow.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some, h]
  · rw [Array.getElem?_eq_none (by omega)]; rfl

/-- **The limbs at `g^f · g^o`** are the Rust's at cell `f + o`, in memory. -/
theorem limbsIn_gpow (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ)
    (hmem : ∀ i (hi : i < 2 ^ κ), ctx.mem i = img ⟨i, hi⟩) (hκ : κ ≤ 32)
    (hinj : ∀ t j, t < 2 ^ κ → j < 2 ^ κ → g ^ t = g ^ j → t = j)
    (f o : Nat) (h : f + o < 2 ^ κ) :
    limbsIn (powIndex κ) img (g ^ f * g ^ o) =
      #v[(ctx.mem (addU32 f o)).limb 0, (ctx.mem (addU32 f o)).limb 1,
        (ctx.mem (addU32 f o)).limb 2] := by
  have hw : addU32 f o = f + o := by
    unfold addU32
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hκ))
  unfold limbsIn readIn
  rw [← pow_add, gLogIn_powIndex κ _ h hinj, hw, hmem _ h]
  rfl

end ProverAsm.Model.Witness.Tables

end
