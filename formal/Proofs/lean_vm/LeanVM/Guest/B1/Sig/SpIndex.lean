/-
  LeanVM.Guest.B1.Sig.SpIndex

  The hypertree index the check's windows spell: the dispatches' arms and the index's pieces they
  pin.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SharedSpo
public import LeanVM.Guest.B1.Sig.SpValues
public import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Core.Value.Tower
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The index

`verify_lean_sphincs` hints the index's pieces `hx` and dispatches on its five windows `wins`
(`spLayers`): the bottom leaf in window `0`'s arm (`32` arms), the middle leaf in window `1`'s
(`32`), the top leaf's bits `0` to `6`, `7` to `13` and `14` to `19` in windows `2`, `3`, `4`'s arms
(`128`, `128`, `64`; `spTopArm`). The FORS windows have `32` arms. Each arm pins its pieces
(`spLowArm_eqs`, `spTopArm_eqs`), so the pieces are those of the index `spIndexOf` that the arms spell,
below `2^30` (`sp_hx_idx`). The step values `spKv` are the arms:
steps `0` to `33` the FORS windows, `34` and `35` the lower leaves, `36` to `38` the top leaf's
windows (`spIndexN`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The windows' arms -/

/-- FORS window `i`'s arm, below `SP_FORS_ARMS`. -/
noncomputable def spFwArm (ρ : SphName → E) (i : ℕ) : ℕ := logG (ρ (.fw i)) spArms

/-- Index window `j`'s arm. -/
noncomputable def spWinArm (ρ : SphName → E) (j : ℕ) : ℕ := logG (ρ (.win j)) (spWinArms j)

/-- Step `s`'s value: a FORS window's arm (`s < 34`), an index window's arm (`s - 34`). -/
noncomputable def spKv (ρ : SphName → E) (s : ℕ) : ℕ :=
  if s < 34 then spFwArm ρ s else spWinArm ρ (s - 34)

/-- **The index the windows spell.** -/
noncomputable def spIndexOf (ρ : SphName → E) : ℕ := spIndexN (spKv ρ)

/-- **The FORS leaf indices the dispatches spell**: tree `c`'s high window's arm at `32`, its low
window's. -/
noncomputable def spIndicesOf (ρ : SphName → E) : List ℕ :=
  (List.range spTrees).map fun c => 32 * spFwArm ρ (2 * c + 1) + spFwArm ρ (2 * c)

theorem spIndicesOf_eq (ρ : SphName → E) : spIndicesOf ρ = spIndicesN (spKv ρ) := by
  unfold spIndicesOf spIndicesN
  refine List.map_congr_left fun c hc => ?_
  have hc : c < 17 := List.mem_range.mp hc
  simp only [spKv, show 2 * c + 1 < 34 by omega, show 2 * c < 34 by omega, ↓reduceIte]

theorem spIndexOf_eq (ρ : SphName → E) :
    spIndexOf ρ = (spWinArm ρ 2 + 2 ^ 7 * spWinArm ρ 3 + 2 ^ 14 * spWinArm ρ 4) * 2 ^ 10 +
      spWinArm ρ 1 * 2 ^ 5 + spWinArm ρ 0 := rfl

/-! ## A dispatch -/

/-- **A dispatch takes the arm of its word**, below `n ≤ 256`. -/
theorem sp_match_arm {X : Type} {rd : Reader} {ρ : X → E} {x : X} {n : ℕ} (hn : n ≤ 256)
    {f : ℕ → List (Cmd X)} (h : Cmd.Sat rd ρ (.match_ (.v x) ((List.range n).map f))) :
    logG (ρ x) n < n ∧ Cmd.SatList rd ρ (f (logG (ρ x) n)) := by
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : logG (ρ x) n = i := logG_eq hi (by omega) e
  rw [hk]
  exact ⟨hi, by simpa using hs⟩

/-- **The hypertree's dispatches take their windows' arms.** -/
theorem sp_layers_arms (h : Cmd.SatList rd ρ spLayers) :
    (∀ l < 2, spWinArm ρ l < 32 ∧ Cmd.SatList rd ρ (spLowArm l (spWinArm ρ l))) ∧
    ∀ w < 3, spWinArm ρ (w + 2) < spWinArms (w + 2) ∧
      Cmd.SatList rd ρ (spTopArm w (spWinArm ρ (w + 2))) := by
  simp only [spLayers, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨⟨-, h0, -, h1, -⟩, ht⟩ := h
  refine ⟨fun l hl => ?_, fun w hw => ?_⟩
  · interval_cases l
    · exact sp_match_arm (by decide) h0
    · exact sp_match_arm (by decide) h1
  · have e : spTopArms w = spWinArms (w + 2) := by interval_cases w <;> rfl
    have := ht w (Nat.zero_le _) hw
    rw [e] at this
    exact sp_match_arm (by interval_cases w <;> decide) this

/-! ## The reference commands' parts -/

/-- The reference commands' parts. -/
theorem sp_ref_parts (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ spPrologue ∧ (∀ ch < spTrees, Cmd.SatList rd ρ (spForsTree ch)) ∧
      Cmd.SatList rd ρ spForsKey ∧ Cmd.SatList rd ρ spLayers ∧ Cmd.SatList rd ρ spDigest := by
  simp only [sphincsRef, Cmd.satList_append, Cmd.satList_unroll] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  exact ⟨h1, fun ch hch => h2 ch (Nat.zero_le _) hch, h3, h4, h5⟩

/-! ## The arms' equations -/

/-- A lower layer's arm: its path, its leaf's pin, its accumulator. -/
theorem spLowArm_eqs {l b : ℕ} (h : Cmd.SatList rd ρ (spLowArm l b)) :
    Cmd.SatList rd ρ (spLowPath l b) ∧ ρ (.hx l) = word b 0 ∧
      ρ (.acc 1 (34 + l)) = (spAccTerm 1 (34 + l) (b * 2 ^ (80 - 8 * l))).eval ρ := by
  simp only [spLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A top window's arm: its rows and pins, its accumulator. -/
theorem spTopArm_eqs {w b : ℕ} (h : Cmd.SatList rd ρ (spTopArm w b)) :
    Cmd.SatList rd ρ (spTopWindow w b) ∧
      ρ (.acc 1 (36 + w)) = ρ (.acc 1 (35 + w)) + wordN (spTopFold b (spTopLo w) (spTopN w)) := by
  simp only [spTopArm, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2⟩

/-- **A top window's pins**: its four index pieces, from the arm `b`. -/
theorem spTopWindow_hx {w b : ℕ} (h : Cmd.SatList rd ρ (spTopWindow w b)) :
    ρ (.hx (2 + 4 * w)) = word (spBeTree (b * 2 ^ (7 * w + 5))) 0 ∧
      ρ (.hx (3 + 4 * w)) = word (spBeTree (b * 2 ^ (7 * w))) 0 ∧
      ρ (.hx (4 + 4 * w)) = word (b * 2 ^ (7 * w) / 2 ^ 16 % 256 * 2 ^ 56) 0 ∧
      ρ (.hx (5 + 4 * w)) = word (b * 2 ^ (7 * w) / 2 ^ 8 % 256 + b * 2 ^ (7 * w) % 256 * 2 ^ 8) 0 := by
  simp only [spTopWindow, spTopLo, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  obtain ⟨⟨-, h1, h2, h3, h4⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-! ## The index's pieces -/

theorem sp_position0 (I : ℕ) : Sphincs.position I 0 = (I / 2 ^ 5, I % 2 ^ 5) := by
  simp [Sphincs.position, Sphincs.layerHeights]

theorem sp_position1 (I : ℕ) : Sphincs.position I 1 = (I / 2 ^ 10, I / 2 ^ 5 % 2 ^ 5) := by
  simp [Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]

theorem sp_position2 {I : ℕ} (h : I < 2 ^ 30) : Sphincs.position I 2 = (0, I / 2 ^ 10) := by
  simp [Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]
  constructor <;> omega

/-- **A top window's arm** is its bits of the top leaf. -/
theorem sp_topArm (h : Cmd.SatList rd ρ spLayers) {w : ℕ} (hw : w < 3) :
    spIndexOf ρ / 2 ^ 10 / 2 ^ (7 * w) % 2 ^ (7 - w / 2) = spWinArm ρ (w + 2) := by
  obtain ⟨hl, ht⟩ := sp_layers_arms h
  have a0 : spWinArm ρ 0 < 32 := (hl 0 (by omega)).1
  have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
  have a2 : spWinArm ρ 2 < 128 := (ht 0 (by omega)).1
  have a3 : spWinArm ρ 3 < 128 := (ht 1 (by omega)).1
  have a4 : spWinArm ρ 4 < 64 := (ht 2 (by omega)).1
  rw [spIndexOf_eq]
  interval_cases w <;> norm_num <;> omega

/-- **The index's pieces are the index's.** The arms pin the index `spIndexOf`, below `2^30`: the two lower
leaves and the parts of the top leaf (`IdxHx`), from which the hashes' word `1` is the layers' (`tk0_eval`
and the like). -/
theorem sp_hx_idx (h : Cmd.SatList rd ρ spLayers) :
    spIndexOf ρ < 2 ^ 30 ∧
      IdxHx ρ (spIndexOf ρ % 2 ^ 5) (spIndexOf ρ / 2 ^ 5 % 2 ^ 5) (spIndexOf ρ / 2 ^ 10) := by
  obtain ⟨hl, ht⟩ := sp_layers_arms h
  have a0 : spWinArm ρ 0 < 32 := (hl 0 (by omega)).1
  have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
  have a4 : spWinArm ρ 4 < 64 := (ht 2 (by omega)).1
  have a2 : spWinArm ρ 2 < 128 := (ht 0 (by omega)).1
  have a3 : spWinArm ρ 3 < 128 := (ht 1 (by omega)).1
  have hI := spIndexOf_eq ρ
  have hx := fun w (hw : w < 3) => spTopWindow_hx (spTopArm_eqs (ht w hw).2).1
  have hp : ∀ w < 3, topPart (spIndexOf ρ / 2 ^ 10) w = spWinArm ρ (w + 2) * 2 ^ (7 * w) := fun w hw => by
    rw [topPart, sp_topArm h hw]
  refine ⟨by omega, ?_, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [(spLowArm_eqs (hl 0 (by omega)).2).2.1, word_eq0 (by omega), show spIndexOf ρ % 2 ^ 5 = spWinArm ρ 0 by omega]
  · rw [(spLowArm_eqs (hl 1 (by omega)).2).2.1, word_eq0 (by omega),
      show spIndexOf ρ / 2 ^ 5 % 2 ^ 5 = spWinArm ρ 1 by omega]
  · have := be4_lt (spWinArm ρ (w + 2) * 2 ^ (7 * w + 5))
    rw [(hx w hw).1, spBeTree_eq, word_eq0 (by omega), hp w hw,
      show 32 * (spWinArm ρ (w + 2) * 2 ^ (7 * w)) = spWinArm ρ (w + 2) * 2 ^ (7 * w + 5) by ring]
  · have := be4_lt (spWinArm ρ (w + 2) * 2 ^ (7 * w))
    rw [(hx w hw).2.1, spBeTree_eq, word_eq0 (by omega), hp w hw]
  · rw [(hx w hw).2.2.1, word_eq0 (by omega), hp w hw]
  · rw [(hx w hw).2.2.2, word_eq0 (by omega), hp w hw]

end
end LeanVM.Guest.B1.Sig
