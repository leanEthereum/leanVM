/-
  LeanVM.Guest.B1.Digest.ChainSpOf

  The decoration of a sponge chain from its start state: its continued token the start, each block's written token
  the state after it.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecTok

/-!
# A chain's decoration

`ChainSpec.spOf s σ S0`: the continued token has `S0`, the token block `k` writes the state after `k + 1` blocks
(the first such block, by `findK`), every other value `zeroState`. When the chain's written tokens are distinct and
none is the continued one (`spOk`), it is a decoration of the chain (`ChainSpec.Sp`): `sp_spOf`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- The first `k` in `[i, i + n)` with `p k`. -/
def findK (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | i, n + 1 => if p i then some i else findK p (i + 1) n

theorem findK_eq {p : ℕ → Bool} : ∀ (n i k : ℕ), i ≤ k → k < i + n → p k = true → (∀ j, i ≤ j → j < k → p j = false) →
    findK p i n = some k
  | 0, _, _, _, h, _, _ => by omega
  | n + 1, i, k, h1, h2, hp, hj => by
    rw [findK]
    by_cases hi : i = k
    · subst hi; rw [hp]; rfl
    · rw [hj i le_rfl (by omega)]
      exact findK_eq n (i + 1) k (by omega) (by omega) hp fun j h1' h2' => hj j (by omega) h2'

namespace ChainSpec

variable (s : ChainSpec)

/-- Block `k` writes a token. -/
noncomputable def more (k : ℕ) : Bool := (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more

/-- Block `k`'s written token. -/
noncomputable def outTok (k : ℕ) : V := (s.outsV k).getD 2 default

/-- **The chain's decoration from `S0`.** -/
noncomputable def spOf (σ : Val) (S0 : KeccakState) (v : V) : KeccakState :=
  if s.init = some v then S0 else
    match findK (fun k => s.more k && decide (s.outTok k = v)) 0 s.nb with
    | some k => s.state σ S0 (k + 1)
    | none => zeroState

/-- **The chain's written tokens are distinct and not the continued one**, each block writing one having three
outputs. -/
noncomputable def spOk : Bool :=
  (List.range s.nb).all fun k => !s.more k ||
    (decide (2 < (s.outsV k).length) && decide (s.init ≠ some (s.outTok k)) &&
      (List.range k).all fun j => !s.more j || decide (s.outTok j ≠ s.outTok k))

variable {s}

theorem sp_spOf (h : s.spOk = true) (σ : Val) {S0 : KeccakState} (h0 : s.init = none → S0 = zeroState) :
    s.Sp (s.spOf σ S0) σ S0 := by
  refine ⟨fun v hv => by simp [spOf, hv], h0, fun k hk hm => ?_⟩
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have hm' : s.more k = true := hm
  simp only [hm', Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hk'
  obtain ⟨⟨hl, hi⟩, hd⟩ := hk'
  refine ⟨hl, ?_⟩
  have hf : findK (fun k' => s.more k' && decide (s.outTok k' = (s.outsV k).getD 2 default)) 0 s.nb = some k := by
    refine findK_eq _ 0 k (Nat.zero_le _) (by omega) (by simp [hm', outTok]) fun j _ hj => ?_
    rcases hd j hj with h' | h'
    · simp [h']
    · simp [outTok] at h' ⊢; intro _; exact h'
  have hi' : s.init ≠ some ((s.outsV k).getD 2 default) := hi
  simp only [spOf, hi', ↓reduceIte, hf]

end ChainSpec

end

end LeanVM.Guest.B1.Digest
