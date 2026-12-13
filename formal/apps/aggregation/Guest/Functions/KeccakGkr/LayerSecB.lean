/-
  Guest.Functions.KeccakGkr.LayerSecB

  `keccak_layer`'s middle sections: the product at `s` (Horner), the pack rounds'
  first record and their two loops, and the last record read.
-/

module

public import Guest.Functions.KeccakGkr.LayerT
import Guest.ValRef
import Guest.Data.ValNames.keccak_layer__L
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The pack rounds' records

`hornerT_holds`: the Horner chain is `polyEval` of the product at `s`. `packSetupT_holds`:
the first record (`RoundRec`, the capacity after `s`, the cursor past the product and the nonce, the product at
`s`), the two loops' calls (`LayerW.h0`, `hloop`, `hrem`). `lastT_holds`: the
record `rounds·step_g·rem_g` read.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Horner -/

/-- The value after `j` steps of the chain. -/
def hornerV (a : ℕ → ℕ) (b j : ℕ) : ℕ := if j = 0 then a 46 else b + 2 * j - 1

/-- **Horner**: the chain's last value is the product at `s`. -/
theorem hornerT_holds {a : ℕ → ℕ} {s b : ℕ} {cs : List E} (hl : cs.length = 47)
    (hc : ∀ k < 47, σ (.n (a k)) = cs.getD k 0) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (hornerT a s b) next kret) :
    σ (.n (b + 91)) = polyEval cs (σ (.n s)) ∧ next := by
  rw [hornerT, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  obtain ⟨hall, hn⟩ := h
  have step : ∀ j ≤ 46, σ (.n (hornerV a b j)) = polyEval (cs.drop (46 - j)) (σ (.n s)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [hornerV, ↓reduceIte]
      rw [hc 46 (by omega), List.drop_eq_getElem_cons (by omega),
        show 46 + 1 = cs.length by omega, List.drop_length]
      simp [polyEval, List.getElem?_eq_getElem (show 46 < cs.length by omega)]
    | succ j ih =>
      intro hj
      have hj' := hall j (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hj'
      obtain ⟨e1, e2⟩ := hj'
      have hv : hornerV a b (j + 1) = b + 2 * j + 1 := by simp [hornerV]; omega
      have hp : (if j = 0 then a 46 else b + 2 * j - 1) = hornerV a b j := rfl
      rw [hv, e2, e1, hp, ih (by omega), hc (45 - j) (by omega),
        show 46 - (j + 1) = 45 - j by omega, show 46 - j = 45 - j + 1 by omega,
        List.drop_eq_getElem_cons (i := 45 - j) (show 45 - j < cs.length by omega)]
      simp only [polyEval, List.foldr_cons, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 45 - j < cs.length by omega), Option.getD_some]
  have := step 46 le_rfl
  rw [show hornerV a b 46 = b + 91 by simp [hornerV]] at this
  exact ⟨by simpa using this, hn⟩

/-! ## The pack rounds' setup -/

theorem gen48 : word 281474976710656 0 = gen ^ 48 := by
  rw [show (281474976710656 : ℕ) = 2 ^ 48 from rfl]; exact word_two_pow (by decide)

/-- **The pack rounds' setup**: the first record at `rounds` (value `o + 785`, its pointer the
address of `s`'s run), the
eight-round loop's call, and the remainder loop's on `rounds·step_g`, `prev_point·step_g⁸`,
`point·step_g⁸`, both passed `tabs`. -/
theorem packSetupT_holds {o first : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (packSetupT o first) next kret) :
    LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 2 (σ (.n (o + 783))) ∧
      RoundRec rd (σ (.n (o + 785))) 0 (σ (.n (o + 786)))
        (σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ 48) (σ (.n (o + 782))) ∧
      (Atom.frameAddr (.n (o + 786)) (vRun (o + 533) 13)).Holds rd σ ∧
      IsInK (1 + σ (.n (valf% «keccak_layer» "step_g"))) ∧
      (1 + σ (.n (valf% «keccak_layer» "step_g")) ≠ 0 → C (packLoopName first)
        [1, σ (.n (valf% «keccak_layer» "step_g")), σ (.n (o + 785)), σ (.n (o + 783)),
          σ (.n (o + 784)), σ (.n (valf% «keccak_layer» "tabs"))] []) ∧
      σ (.n (o + 792)) = σ (.n (o + 785)) * σ (.n (valf% «keccak_layer» "step_g")) ∧
      IsInK (1 + σ (.n (valf% «keccak_layer» "rem_g"))) ∧
      (1 + σ (.n (valf% «keccak_layer» "rem_g")) ≠ 0 →
        C (remLoopName first) [1, σ (.n (valf% «keccak_layer» "rem_g")),
          σ (.n (o + 785)) * σ (.n (valf% «keccak_layer» "step_g")),
          σ (.n (o + 783)) * σ (.n (valf% «keccak_layer» "step_g")) ^ 8,
          σ (.n (valf% «keccak_layer» "tabs")),
          σ (.n (o + 784)) * σ (.n (valf% «keccak_layer» "step_g")) ^ 8] []) ∧
      next := by
  simp only [packSetupT, addrT, Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at h
  simp only [Atom.Holds] at h ⊢
  obtain ⟨lpp, -, -, hA, ltok, e782, e783, lcur, lclaim, e784, e785, e786, hik, hcall, e787, e788,
    e789, e790, e791, e792, e793, e794, e795, e796, e797, e798, hik', hcall', hn⟩ := h
  have e785' : σ (.n (o + 790)) = 1 + σ (.n (valf% «keccak_layer» "step_g")) := by
    rw [e785, e784, word_one]
  have e797' : σ (.n (o + 802)) = 1 + σ (.n (valf% «keccak_layer» "rem_g")) := by
    rw [e797, e796, word_one]
  have hrec : RoundRec rd (σ (.n (o + 785))) 0 (σ (.n (o + 786)))
      (σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ 48) (σ (.n (o + 782))) := by
    refine ⟨ltok, ?_, lclaim⟩
    rw [e783, e782, gen48] at lcur
    exact lcur
  have h8 : σ (.n (o + 795)) = σ (.n (valf% «keccak_layer» "step_g")) ^ 8 := by
    rw [e790, e789, e788]; ring
  have h8' : σ (.n (o + 799)) = σ (.n (valf% «keccak_layer» "step_g")) ^ 8 := by
    rw [e794, e793, e792]; ring
  refine ⟨lpp, hrec, hA, e785' ▸ hik, fun hne ↦ ?_, e787, e797' ▸ hik', fun hne ↦ ?_, hn⟩
  · have := hcall (by rw [e785']; exact hne)
    rwa [e786, word_one] at this
  · have := hcall' (by rw [e797']; exact hne)
    rwa [e798, word_one, e787, e791, h8, e795, h8'] at this

/-- **The last record**: `rounds·step_g·rem_g` (value `o + 804`) and its pointer, cursor and
claim. -/
theorem lastT_holds {o : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (lastT o) next kret) :
    σ (.n (o + 804)) = σ (.n (o + 792)) * σ (.n (valf% «keccak_layer» "rem_g")) ∧
      RoundRec rd (σ (.n (o + 804))) 0 (σ (.n (o + 805))) (σ (.n (o + 806)))
        (σ (.n (o + 807))) ∧ next := by
  rw [lastT, holdsList_append, holdsList_append, holdsList_map_atoms] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e, ⟨hc, -, hn⟩⟩ := h
  exact ⟨e, ⟨by simpa [krCap] using hc 0 (by omega), by simpa [krCap, Nat.add_assoc] using hc 1 (by omega),
    by simpa [krCap, Nat.add_assoc] using hc 2 (by omega)⟩, hn⟩

end
end LeanVM.Guest.Functions.VerifySub
