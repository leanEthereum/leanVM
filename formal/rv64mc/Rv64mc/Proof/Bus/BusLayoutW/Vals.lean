/-
  Rv64mc.Proof.Bus.BusLayoutW.Vals

  The values `bus_layout`'s parts carry, against `Model.busLayoutRust`: the sizes as words (`sizesW`, the
  framework's then each block's `log_rows`), their placements (`plc`, the Model's zip of the sizes with the stacked
  offsets), placements in memory (`PlW`, 16 bytes each: the variable count then the index), and the steps that build
  them: a word pushed (`wordsAt_push`), words copied byte for byte (`wordsAt_copy`, `plW_copy`), a placement written
  (`plW_push`).

  ## Main definitions

  * `fwW`, `lrW`, `sizesW`, `plc`, `PlW`

  ## Main results

  * `ns_sizesW`, `busLayout_eq`, `plc_get`, `wordsAt_push`, `wordsAt_copy`, `plW_push`, `plW_copy`, `plW_apart`
-/

import Rv64mc.Proof.Multilinear.StackOffsetsW.Vals
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Model.Bus

namespace Rv64mc.Proof.Bus.BusLayoutW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol LeanVM.Protocol.Verifier
open Rv64mc.Proof.Multilinear.StackOffsetsW (ns)
open Rv64mc.Model (stackOffsetsRust PlacementRust)

/-- The framework's sizes as words. -/
abbrev fwW (fw : List Nat) : List Word := fw.map (BitVec.ofNat 64)

/-- The blocks' `log_rows` as words. -/
abbrev lrW (bs : List BusBlock) : List Word := bs.map fun b => BitVec.ofNat 64 b.logRows

/-- **The sizes `bus_layout` stacks**, as words: the framework's, then each block's `log_rows`. -/
abbrev sizesW (fw : List Nat) (bs : List BusBlock) : List Word := fwW fw ++ lrW bs

/-- **The placements**: each size with its stacked offset, as `Model.busLayoutRust` zips them. -/
def plc (fw : List Nat) (bs : List BusBlock) : List PlacementRust :=
  ((fw ++ bs.map (·.logRows)).zip (stackOffsetsRust (fw ++ bs.map (·.logRows))).1).map
    fun (p : Nat × Word) => (⟨p.1, p.2⟩ : PlacementRust)

/-- **Placements `ps` at `Q`**, 16 bytes each: the variable count, then the index. -/
def PlW (m : MachineState) (Q : Word) (ps : List PlacementRust) : Prop :=
  Q.toNat + 16 * ps.length < 2 ^ 64 ∧ ∀ j (h : j < ps.length),
    m.getMem (Q + BitVec.ofNat 64 (16 * j)) = BitVec.ofNat 64 ps[j].variableCount ∧
      m.getMem (Q + BitVec.ofNat 64 (16 * j + 8)) = ps[j].index

theorem ns_sizesW {fw : List Nat} {bs : List BusBlock} (hf : ∀ x ∈ fw, x < 2 ^ 64)
    (hb : ∀ b ∈ bs, b.logRows < 2 ^ 64) : ns (sizesW fw bs) = fw ++ bs.map (·.logRows) := by
  simp only [ns, List.map_append, List.map_map]
  congr 1
  · conv_rhs => rw [← List.map_id fw]
    exact List.map_congr_left fun x hx => by simpa using hf x hx
  · exact List.map_congr_left fun b hb' => by simpa using hb b hb'

/-- `Model.busLayoutRust` by `plc`. -/
theorem busLayout_eq (fw : List Nat) (bs : List BusBlock) :
    Model.busLayoutRust fw bs = ⟨(stackOffsetsRust (fw ++ bs.map (·.logRows))).2, (plc fw bs).take fw.length,
      (plc fw bs).drop fw.length⟩ := rfl

theorem rust_len (sizes : List Nat) : (stackOffsetsRust sizes).1.length = sizes.length := by
  simp only [stackOffsetsRust]
  rw [Multilinear.StackOffsetsW.foldl_pass_len, List.length_replicate]

theorem plc_length (fw : List Nat) (bs : List BusBlock) : (plc fw bs).length = fw.length + bs.length := by
  simp [plc, rust_len]

/-- Placement `j`: size `j` and offset `j`. -/
theorem plc_get (fw : List Nat) (bs : List BusBlock) {j : Nat} (h : j < (plc fw bs).length) :
    (plc fw bs)[j] = ⟨(fw ++ bs.map (·.logRows))[j]'(by rw [plc_length] at h; simpa using h),
      (stackOffsetsRust (fw ++ bs.map (·.logRows))).1[j]'(by rw [plc_length] at h; rw [rust_len]; simpa using h)⟩ := by
  simp [plc]

/-- A word pushed after `l`. -/
theorem wordsAt_push {M : MachineState} {P a v : Word} {l : List Word} (h : WordsAt M P l)
    (ha : a.toNat = P.toNat + 8 * l.length) (hb : P.toNat + 8 * (l.length + 1) < 2 ^ 64) :
    WordsAt (M.setMem a v) P (l ++ [v]) := by
  refine ⟨by simpa [Nat.mul_add] using hb, fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  have ek : (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k := toNat_add_ofNat (by omega)
  by_cases e : k = l.length
  · subst e
    rw [List.getElem_append_right (Nat.le_refl _), show P + BitVec.ofNat 64 (8 * l.length) = a from
      BitVec.eq_of_toNat_eq (by rw [ek, ha]), MachineState.getMem_setMem_eq]
    simp
  · rw [List.getElem_append_left (by omega), MachineState.getMem_setMem_ne fun e' => by
      have := congrArg BitVec.toNat e'; rw [ek, ha] at this; omega]
    exact h.2 k (by omega)

theorem add_off {a : Word} {x y : Nat} (h : a.toNat + x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
  BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)

/-- The word at `dst + o` copied byte for byte from `src + o`. -/
theorem getMem_copy {M M' : MachineState} {dst src : Word} {o n : Nat} (hd : dst.toNat % 8 = 0)
    (hs : src.toNat % 8 = 0) (ho : o % 8 = 0) (hon : o + 8 ≤ n) (hd2 : dst.toNat + n < 2 ^ 64)
    (hs2 : src.toNat + n < 2 ^ 64)
    (hb : ∀ k, k < n → M'.getByte (dst + BitVec.ofNat 64 k) = M.getByte (src + BitVec.ofNat 64 k)) :
    M'.getMem (dst + BitVec.ofNat 64 o) = M.getMem (src + BitVec.ofNat 64 o) := by
  refine Runtime.GrownWords.getMem_eq_of_getByte (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) fun k hk => ?_
  rw [add_off (by omega), add_off (by omega)]
  exact hb _ (by omega)

/-- **Words copied byte for byte.** -/
theorem wordsAt_copy {M M' : MachineState} {dst src : Word} {l : List Word} (hd : dst.toNat % 8 = 0)
    (hs : src.toNat % 8 = 0) (hd2 : dst.toNat + 8 * l.length < 2 ^ 64) (h : WordsAt M src l)
    (hb : ∀ k, k < 8 * l.length → M'.getByte (dst + BitVec.ofNat 64 k) = M.getByte (src + BitVec.ofNat 64 k)) :
    WordsAt M' dst l := by
  have h1 := h.1
  refine ⟨hd2, fun k hk => ?_⟩
  rw [getMem_copy hd hs (by omega) (by omega) hd2 h1 hb]
  exact h.2 k hk

/-- **Placements copied byte for byte.** -/
theorem plW_copy {M M' : MachineState} {dst src : Word} {ps : List PlacementRust} (hd : dst.toNat % 8 = 0)
    (hs : src.toNat % 8 = 0) (hd2 : dst.toNat + 16 * ps.length < 2 ^ 64) (h : PlW M src ps)
    (hb : ∀ k, k < 16 * ps.length → M'.getByte (dst + BitVec.ofNat 64 k) = M.getByte (src + BitVec.ofNat 64 k)) :
    PlW M' dst ps := by
  have h1 := h.1
  refine ⟨hd2, fun j hj => ?_⟩
  rw [getMem_copy hd hs (by omega) (by omega) hd2 h1 hb, getMem_copy hd hs (by omega) (by omega) hd2 h1 hb]
  exact h.2 j hj

/-- The placements from index `a` on, at `Q + 16 a`. -/
theorem plW_drop {M : MachineState} {Q : Word} {ps : List PlacementRust} (a : Nat) (h : PlW M Q ps) :
    PlW M (Q + BitVec.ofNat 64 (16 * a)) (ps.drop a) := by
  have h1 := h.1
  rcases Nat.lt_or_ge a ps.length with ha | ha
  · refine ⟨by rw [List.length_drop, toNat_add_ofNat (by omega)]; omega, fun j hj => ?_⟩
    rw [List.length_drop] at hj
    rw [List.getElem_drop, add_off (by omega), add_off (by omega), show 16 * a + 16 * j = 16 * (a + j) by ring,
      show 16 * a + (16 * j + 8) = 16 * (a + j) + 8 by ring]
    exact h.2 _ (by omega)
  · rw [List.drop_of_length_le ha]
    exact ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _,
      fun j hj => absurd hj (by simp)⟩

/-- The first `a` placements. -/
theorem plW_take {M : MachineState} {Q : Word} {ps : List PlacementRust} (a : Nat) (h : PlW M Q ps) :
    PlW M Q (ps.take a) := by
  have h1 := h.1
  refine ⟨by rw [List.length_take]; omega, fun j hj => ?_⟩
  rw [List.length_take] at hj
  rw [List.getElem_take]
  exact h.2 j (by omega)

/-- A store apart from the placements keeps them. -/
theorem plW_apart {M : MachineState} {Q a v : Word} {ps : List PlacementRust} (h : PlW M Q ps)
    (ha : ps.length = 0 ∨ a.toNat + 8 ≤ Q.toNat ∨ Q.toNat + 16 * ps.length ≤ a.toNat) :
    PlW (M.setMem a v) Q ps := by
  have h1 := h.1
  refine ⟨h1, fun j hj => ?_⟩
  rw [MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [toNat_add_ofNat (by omega)] at this; omega,
    MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [toNat_add_ofNat (by omega)] at this; omega]
  exact h.2 j hj

/-- **A placement written** after `ps`: its count at `Q + 16 |ps|`, its index eight bytes on. -/
theorem plW_push {M : MachineState} {Q a b : Word} {ps : List PlacementRust} {p : PlacementRust} (h : PlW M Q ps)
    (ha : a.toNat = Q.toNat + 16 * ps.length) (hb : b.toNat = Q.toNat + 16 * ps.length + 8)
    (hQ : Q.toNat + 16 * (ps.length + 1) < 2 ^ 64) :
    PlW ((M.setMem a (BitVec.ofNat 64 p.variableCount)).setMem b p.index) Q (ps ++ [p]) := by
  refine ⟨by simpa [Nat.mul_add] using hQ, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  have e0 : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (Q + BitVec.ofNat 64 (16 * j + 8)).toNat = Q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun x y hxy e => hxy (by rw [e])
  by_cases e : j = ps.length
  · subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [show Q + BitVec.ofNat 64 (16 * ps.length + 8) = b from BitVec.eq_of_toNat_eq (by rw [e8, hb]),
      show Q + BitVec.ofNat 64 (16 * ps.length) = a from BitVec.eq_of_toNat_eq (by rw [e0, ha]),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩
  · rw [List.getElem_append_left (by omega)]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e0, hb]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e0, ha]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e8, hb]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e8, ha]; omega))]
    exact h.2 j (by omega)

end Rv64mc.Proof.Bus.BusLayoutW
