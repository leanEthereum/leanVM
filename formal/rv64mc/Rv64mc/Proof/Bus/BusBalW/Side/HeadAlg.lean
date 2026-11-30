/-
  Rv64mc.Proof.Bus.BusBalW.Side.HeadAlg

  The mirror and the stores of side `k`'s body before its block loop (template labels 477 to 674), with no
  executor: `eq_above` never fails in the mirror (`eqAbove_sel`: the selector point has the suffix's length), so a
  layout's selectors are its placements' (`mapM_sel`), one prefix at a time (`mapM_take`); a placement read back
  from its two words is itself when its variable count fits a word (`place_words`); a side's selectors and `known`
  exist exactly when the framework's placements and the fingerprints have one length (`sideSel_of`, `dot_none`); the
  xor loop's words are the fingerprints plus `beta` (`limbs_add_xor`); the code's block count is the zip's length
  (`zip_len`); two words stored at a table's cursor extend it (`EListAt.snocC`).

  ## Main definitions

  * `selE`

  ## Main results

  * `eqAbove_sel`, `mapM_sel`, `mapM_take`, `place_words`, `sideSel_of`, `dot_none`, `limbs_add_xor`, `zip_len`,
    `EListAt.snocC`
-/

import Rv64mc.Proof.Bus.BusBalW.Run
import Rv64mc.Core.Repr

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- A placement's selector at `point`. -/
def selE (point : List E) (p : PlacementRust) : E :=
  eqEval (selectorPointRust (p.index >>> (p.variableCount % 64)) (point.length - p.variableCount))
    (point.drop p.variableCount)

/-- **`eq_above` never fails in the mirror.** -/
theorem eqAbove_sel (p : PlacementRust) (point : List E) : p.eqAbove point = some (selE point p) :=
  eqEvalRust_eq (by simp [selectorPointRust])

/-- **A layout's selectors** are its placements'. -/
theorem mapM_sel (point : List E) : ∀ ps : List PlacementRust,
    ps.mapM (·.eqAbove point) = some (ps.map (selE point))
  | [] => rfl
  | p :: ps => by rw [List.mapM_cons, eqAbove_sel, mapM_sel point ps]; rfl

/-- **The selectors of the first `j` placements.** -/
theorem mapM_take (point : List E) (ps : List PlacementRust) (j : Nat) :
    (ps.map (selE point)).take j = (ps.take j).map (selE point) := (List.map_take ..).symm

/-- **A placement read back from its words** (its variable count as a word, its index). -/
theorem place_words {p : PlacementRust} (h : p.variableCount < 2 ^ 64) :
    (⟨(BitVec.ofNat 64 p.variableCount).toNat, p.index⟩ : PlacementRust) = p := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **A side's selectors and `known`**, when its framework's placements and its fingerprints have one length. -/
theorem sideSel_of (point : List E) (s : SideP) (h : s.layout.framework.length = s.fps.length) :
    SideSel point s (s.layout.framework.map (selE point)) (s.layout.tables.map (selE point))
      (dot (s.layout.framework.map (selE point)) (s.fps.map (s.beta + ·))) :=
  ⟨mapM_sel _ _, mapM_sel _ _, dotRust_eq (by simp [h])⟩

/-- **Lengths unequal, the side fails** in the mirror. -/
theorem dot_none {point : List E} {s : SideP} (h : s.layout.framework.length ≠ s.fps.length) :
    ∀ fwSel tabSel known, ¬ SideSel point s fwSel tabSel known := by
  rintro fwSel tabSel known ⟨h1, -, h3⟩
  rw [mapM_sel] at h1
  cases h1
  simp [dotRust, h] at h3

/-- **A sum's limbs**, `beta`'s first, as the xor loop computes them. -/
theorem limbs_add_xor (b f : E) :
    limbs (b + f) = ((limbs b).1 ^^^ (limbs f).1, (limbs b).2 ^^^ (limbs f).2) := by
  rw [← eAdd_eq]; rfl

/-- **The block count**, the smaller of the two lengths, is the zip's length. -/
theorem zip_len {α β : Type} (xs : List α) (ys : List β) : (xs.zip ys).length = min xs.length ys.length :=
  List.length_zip ..

/-- **Two words stored at a table's cursor** (`t + 16 j + 8`, the first 8 bytes below) extend its `j` elements. -/
theorem EListAt.snocC {M : MachineState} {a : Word} {es : List (Word × Word)} {e : Word × Word} {v0 v1 : Word}
    (h : EListAt M a es) (hn : a.toNat + 16 * (es.length + 1) < 2 ^ 64) (h0 : v0 = e.1) (h1 : v1 = e.2) :
    EListAt ((M.setMem (a + BitVec.ofNat 64 (16 * es.length + 8) + 18446744073709551608#64) v0).setMem
      (a + BitVec.ofNat 64 (16 * es.length + 8)) v1) a (es ++ [e]) := by
  have hs : a + BitVec.ofNat 64 (16 * es.length + 8) + 18446744073709551608#64 =
      a + BitVec.ofNat 64 (16 * es.length) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show BitVec.ofNat 64 8 + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]
  rw [hs]
  obtain ⟨hb, he⟩ := h
  simp only [EListAt, EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1] at hb he ⊢
  have ad : ∀ x y, (a + BitVec.ofNat 64 x + BitVec.ofNat 64 y) = a + BitVec.ofNat 64 (x + y) :=
    fun x y => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have tn : ∀ x, a.toNat + x < 2 ^ 64 → (a + BitVec.ofNat 64 x).toNat = a.toNat + x := fun x hx => toNat_add_ofNat hx
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rw [ad, ad]
  have ne : ∀ x y, x < 16 * (es.length + 1) → y < 16 * (es.length + 1) → x ≠ y →
      a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := fun x y hx hy hxy q => by
    have := congrArg BitVec.toNat q; rw [tn _ (by omega), tn _ (by omega)] at this; omega
  by_cases hkl : k < es.length
  · rw [List.getElem_append_left hkl]
    obtain ⟨e0, e1⟩ := he k hkl
    rw [ad] at e0 e1
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega))]
    exact ⟨e0, e1⟩
  · have hk' : k = es.length := by omega
    subst hk'
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero, Nat.add_zero]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq]
    exact ⟨h0, h1⟩

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.sideSel_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.sideSel_of

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.EListAt.snocC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.EListAt.snocC
