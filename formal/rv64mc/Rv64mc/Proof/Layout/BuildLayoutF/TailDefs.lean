/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailDefs

  What `build_layout` (function 45)'s tail (group C, `TailF`: from the outer loop's exit to the two tails) shares
  beside the executor runs: the placements' `mapM` one kappa at a time (`mapM_take_succ`, `mapM_none_of`), the
  placements' buffer (`ArrayAt 24 OptPlacementAt`) kept, copied and grown (`opt_copy`, `arr_keep`, `arr_snoc`), the
  heights read back (`wordsOf_eq`), `Fr` composed (`fr_trans`), the frame words the placements loop never writes
  (`Hi`: the offsets' header, the closure's environment, the slice's end), and the contract of `next` the loop needs
  (`NextR`): `PlacementNextF`'s, with the residual kept unless the step reports the error (`RKeep`).

  ## Main definitions

  * `RKeep`, `NextR`, `Hi`

  ## Main results

  * `mapM_take_succ`, `mapM_none_of`, `mapM_full`, `zipIdx_get`, `opt_copy`, `arr_keep`, `arr_snoc`, `wordsOf_eq`,
    `fr_trans`, `Hi.step`, `Hi.get`, `Hi.of_nx`, `cur_succ`, `cnt_succ`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Inv
import Rv64mc.Proof.Layout.PlacementNextF
import Rv64mc.Proof.Layout.ColumnKappasW
import Rv64mc.Proof.Layout.StackF

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (OptPlacementAt UsizesAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Layout.BuildLayoutT (Fr Kb)

/-! ## The placements' `mapM` -/

theorem mapM_take_succ {α β : Type} (f : α → Option β) (l : List α) {k : Nat} (hk : k < l.length) :
    (l.take (k + 1)).mapM f = ((l.take k).mapM f).bind fun ps => (f l[k]).map fun b => ps ++ [b] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mapM_append]
  cases (l.take k).mapM f <;> cases h : f l[k] <;> simp [h]

theorem mapM_none_of {α β : Type} {f : α → Option β} {l : List α} {k : Nat} (hk : k < l.length)
    (hf : f l[k] = none) : l.mapM f = none := by
  rw [← List.take_append_drop (k + 1) l, List.mapM_append, mapM_take_succ f l hk, hf]
  cases (l.take k).mapM f <;> simp

theorem mapM_full {α β : Type} (f : α → Option β) (l : List α) : (l.take l.length).mapM f = l.mapM f := by
  rw [List.take_length]

/-- `zipIdx`'s element `k`: the kappa and its index. -/
theorem zipIdx_get (ks : List Nat) {k : Nat} (hk : k < ks.zipIdx.length) :
    ks.zipIdx[k] = (ks[k]'(by simpa using hk), k) := by
  simp [List.getElem_zipIdx]

/-! ## The placements' buffer -/

/-- An `Option<Placement>` read from its three words. -/
theorem opt_copy {M M' : MachineState} {a b : Word} {o : Option PlacementRust} (h : OptPlacementAt M a o)
    (h0 : M'.getMem b = M.getMem a) (h8 : M'.getMem (b + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (b + 16#64) = M.getMem (a + 16#64)) : OptPlacementAt M' b o := by
  cases o with
  | none =>
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at h ⊢
    rw [h0]; exact h
  | some p =>
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.f0,
      Layouts.Placement.variables, Layouts.Placement.index, BitVec.add_zero] at h ⊢
    exact ⟨h0.trans h.1, h8.trans h.2.1, h16.trans h.2.2⟩

/-- **The placements kept** by a memory agreeing on their words. -/
theorem arr_keep {M M' : MachineState} {a : Word} {ps : List (Option PlacementRust)}
    (h : ArrayAt 24 OptPlacementAt M a ps) (hb : a.toNat + 24 * ps.length < 2 ^ 64)
    (hk : ∀ j, j < 3 * ps.length → M'.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j))) :
    ArrayAt 24 OptPlacementAt M' a ps := by
  intro k hk'
  have e : ∀ o, o < 3 →
      a + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 (8 * o) = a + BitVec.ofNat 64 (8 * (3 * k + o)) :=
    fun o ho => BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
        toNat_add_ofNat (by omega)]; omega)
  have e0 := e 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at e0
  refine opt_copy (h k hk') ?_ ?_ ?_
  · rw [e0, hk _ (by omega)]
  · rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, e 1 (by omega), hk _ (by omega)]
  · rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, e 2 (by omega), hk _ (by omega)]

/-- **One placement more**: the first `|ps|` kept, `o` at the next slot. -/
theorem arr_snoc {M' : MachineState} {a : Word} {ps : List (Option PlacementRust)} {o : Option PlacementRust}
    (h : ArrayAt 24 OptPlacementAt M' a ps) (ho : OptPlacementAt M' (a + BitVec.ofNat 64 (24 * ps.length)) o) :
    ArrayAt 24 OptPlacementAt M' a (ps ++ [o]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k ps.length with h1 | h1
  · rw [List.getElem_append_left h1]; exact h k h1
  · have : k = ps.length := by omega
    subst this
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using ho

/-! ## The heights -/

/-- The heights read back as numbers. -/
theorem wordsOf_eq {M : MachineState} {a : Word} {hs : List Nat} (h : UsizesAt M a hs)
    (hb : ∀ x ∈ hs, x < 2 ^ 64) : ColumnKappasT.wordsOf M a hs.length = hs := by
  apply List.ext_getElem (by simp [ColumnKappasT.wordsOf])
  intro k h1 h2
  have := h.2 k (by simpa using h2)
  simp only [List.getElem_map] at this
  simp only [ColumnKappasT.wordsOf, List.getElem_map, List.getElem_range, this, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))

/-! ## The frame -/

/-- **`Fr` composed** through a later frozen state. -/
theorem fr_trans {env : Env} {ret top : Word} {regs : Reg → Word} {m M0 M1 M : MachineState}
    (h1 : Fr env ret top regs m M0 M1) (h2 : Fr env ret top regs m M1 M) : Fr env ret top regs m M0 M := by
  have g1 := h1.get
  have g2 := h2.get
  unfold Fr
  exact ⟨h2.mem, g1.1, by omega, g1.2.2.1.trans g2.2.2.1 g1.2.1, fun a ha hb => (g2.2.2.2 a ha hb).trans
    (g1.2.2.2 a ha hb)⟩

/-- **The frame words the placements loop never writes**, as at its first head `M1`: the offsets' header at
    `sp + 0xb8`, the closure's environment at `sp + 0xd0`, the slice's end at `sp + 0xe0`, the shunt's pointer to the
    closure's environment at `sp + 0xf0`. -/
def Hi (top : Word) (M1 M : MachineState) : Prop :=
  ∀ a : Word, top.toNat - 360 ≤ a.toNat → a.toNat < top.toNat - 296 → a.toNat % 8 = 0 →
    a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → M.getMem a = M1.getMem a

theorem Hi.step {top : Word} {M1 M M' : MachineState} (h : Hi top M1 M)
    (hk : ∀ a : Word, top.toNat - 360 ≤ a.toNat → a.toNat < top.toNat - 296 → a.toNat % 8 = 0 →
      a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → M'.getMem a = M.getMem a) : Hi top M1 M' :=
  fun a h1 h2 h3 h4 h5 => (hk a h1 h2 h3 h4 h5).trans (h a h1 h2 h3 h4 h5)

/-- A word of `Hi` by its frame offset. -/
theorem Hi.get {top : Word} {M1 M : MachineState} (h : Hi top M1 M) (hlim : 544 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {c : Word} (hc1 : 18446744073709551256 ≤ c.toNat)
    (hc2 : c.toNat < 18446744073709551320) (hc3 : c.toNat % 8 = 0) (hc4 : c.toNat ≠ 18446744073709551288)
    (hc5 : c.toNat ≠ 18446744073709551304) : M.getMem (top + c) = M1.getMem (top + c) := by
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact h _ (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `Hi` across `next`, which writes below `sp + 0x1a0` only the cursor, the count and the residual. -/
theorem Hi.of_nx {top : Word} {M1 M M' : MachineState} (h : Hi top M1 M)
    (rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat % 8 = 0 → a.toNat < top.toNat - 128 →
      a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 232 → M'.getMem a = M.getMem a) :
    Hi top M1 M' := by
  refine h.step fun a h1 h2 h3 h4 h5 => rd a ?_ h3 ?_ h4 h5 ?_
  · exact le_trans (Nat.sub_le_sub_left (by decide) _) h1
  · exact lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _)
  · exact Nat.ne_of_lt (lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))

/-- The cursor advanced by a word. -/
theorem cur_succ (kp : Word) (k : Nat) :
    kp + BitVec.ofNat 64 (8 * k) + 8#64 = kp + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The count advanced by one. -/
theorem cnt_succ (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## `next`'s contract with the residual -/

open Rv64mc.Proof.Layout.PlacementNextT (OutT)

/-- **The residual kept** by a step of `next` that does not report the error: at the end, or where
    `Model.placementRust` gives a value. -/
def RKeep (offs : List (Option (BitVec 64))) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) ∨
      placementRust offs ((m.getMem (m.getMem (regs .x11))).toNat, (m.getMem (regs .x11 + 16#64)).toNat) ≠ none) →
    m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64))

/-- **The contract of `next` the placements loop uses**: `PlacementNextF`'s, and `RKeep`. -/
def NextR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ offs, HoldsT env p i need (PlacementNextF.PreF offs env)
    (fun regs m r' m' => PlacementNextF.PostF offs env regs m r' m' ∧ RKeep offs regs m m') OutT AbortStop

end Rv64mc.Proof.Layout.BuildLayoutF
