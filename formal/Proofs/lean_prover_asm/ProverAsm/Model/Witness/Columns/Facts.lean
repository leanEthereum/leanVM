module

public import ProverAsm.Model.Witness.Columns.Placed
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases

/-!
# The schema's numbers

The global columns of the schema: the tables' bases and widths, the `KECCAK` table's local
columns, which columns `q_keccak` carries (`keccakSlot_eq`, the Rust's `qkeccakSlotOf` too), which
are virtual (`mem_keccakVirtualColumns`), each column's log-size (`columnKappas_getD`) and the
columns with a block of their own (`mem_blockColsOf_kappas`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

theorem globalColumnBases_eq : globalColumnBases = [6, 21, 36, 44, 59, 73] := by rfl

theorem tableWidths_eq : tableWidths = [15, 15, 8, 15, 14, 137] := by rfl

theorem keccakBase_eq : keccakBase = 73 := by rfl

theorem keccakIn_eq : keccakIn = 18 := by rfl

theorem keccakOut_eq : keccakOut = 43 := by rfl

theorem keccakInw_eq : keccakInw = 79 := by rfl

theorem keccakCnt_eq : keccakCnt = 106 := by rfl

theorem keccakOutputWords_eq : keccakOutputWords = 36 := by rfl

theorem keccakInputWords_eq : keccakInputWords = 27 := by rfl

theorem qkeccakSlots_eq : qkeccakSlots = 50 := by rfl

theorem qkeccakSpare_eq : qkeccakSpare = 14 := by rfl

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by rfl

theorem keccakDepth_eq : keccakDepth = 12 := by rfl

theorem keccakMinStepsLog_eq : keccakMinStepsLog = 9 := by rfl

theorem tables_shape : tables.map (fun t ↦ (t.opcode, t.width)) =
    [(0, 15), (1, 15), (2, 8), (3, 15), (4, 14), (5, 137)] := by rfl

/-- **The columns `q_keccak` carries**: `pc` through `o_x0` (global `73 … 86`) at the spare slots
`50 … 63`, the input lanes (global `91 … 115`) at the slots `0 … 24`. -/
theorem keccakSlot_eq (c : Nat) : keccakSlot c =
    if 73 ≤ c ∧ c < 87 then some (c - 23) else if 91 ≤ c ∧ c < 116 then some (c - 91) else none := by
  unfold keccakSlot keccakSlotOf
  rw [show globalColumnBases.getD opKeccak 0 = 73 from rfl, qkeccakSpare_eq, qkeccakSlots_eq,
    keccakIn_eq]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- `qkeccak_slot`, as the Rust finds it, is the specification's slot. -/
theorem qkeccakSlotOf_eq (c : Nat) : qkeccakSlotOf c = keccakSlot c := by
  rw [keccakSlot_eq]
  unfold qkeccakSlotOf
  rw [keccakBase_eq, qkeccakSpare_eq, qkeccakSlots_eq, keccakIn_eq, keccakOut_eq]
  by_cases h : 73 ≤ c
  · simp only [h, ↓reduceIte, true_and]
    by_cases h' : c < 87
    · have : (List.range 14).find? (spareLocal · = c - 73) = some (c - 73) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp [spareLocal, keccakIn_eq]; omega, c - 73, by simp; omega, by simp, ?_⟩
        intro j hj
        have : j < 18 := by omega
        simp [spareLocal, keccakIn_eq, this]; omega
      simp [this, h']; omega
    · have : (List.range 14).find? (spareLocal · = c - 73) = none := by
        rw [List.find?_eq_none]
        intro k hk
        simp only [List.mem_range] at hk
        simp [spareLocal, keccakIn_eq, show k < 18 by omega]; omega
      simp only [this, h', ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · simp [h]; omega

theorem mem_keccakVirtualColumns (c : Nat) : c ∈ keccakVirtualColumns ↔ 116 ≤ c ∧ c < 179 := by
  unfold keccakVirtualColumns
  rw [show globalColumnBases.getD opKeccak 0 = 73 from rfl, keccakCnt_eq, keccakOut_eq]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨c - 116, by omega, by omega⟩

/-- A column's log-size: the memory's, the bytecode's, `q_keccak`'s slots of the `KECCAK` table's
height, a table's height. -/
def kappaAt (κ lb : Nat) (hs : List Nat) (c : Nat) : Nat :=
  if c < 4 then κ else if c = 4 then lb else if c = 5 then hs.getD opKeccak 0 + 6
  else hs.getD (tableIndexOf c) 0

private theorem getD_replicate_append (w x : Nat) (l : List Nat) (c : Nat) :
    (List.replicate w x ++ l).getD c 0 = if c < w then x else l.getD (c - w) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate]
  split_ifs <;> simp

private theorem getD_replicate' (w x c : Nat) :
    (List.replicate w x).getD c 0 = if c < w then x else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

theorem columnKappas_length (κ lb : Nat) (hs : List Nat) : (columnKappas κ lb hs).length = 210 := by
  unfold columnKappas
  rw [List.length_append, List.length_flatMap]
  have : (tables.map fun t ↦ (List.replicate t.width (hs.getD t.opcode 0)).length) =
      (tables.map fun t ↦ (t.opcode, t.width)).map (·.2) := by simp [Function.comp_def]
  rw [this, tables_shape]; rfl

theorem columnKappas_eq (κ lb : Nat) (hs : List Nat) : columnKappas κ lb hs =
    κ :: κ :: κ :: κ :: lb :: (hs.getD 5 0 + 6) :: (List.replicate 15 (hs.getD 0 0) ++
      (List.replicate 15 (hs.getD 1 0) ++ (List.replicate 8 (hs.getD 2 0) ++
        (List.replicate 15 (hs.getD 3 0) ++ (List.replicate 14 (hs.getD 4 0) ++
          List.replicate 137 (hs.getD 5 0)))))) := by
  have hflat : tables.flatMap (fun t ↦ List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.opcode, t.width)).flatMap fun (o, w) ↦ List.replicate w (hs.getD o 0) := by
    simp [List.flatMap_map]
  unfold columnKappas
  rw [hflat, tables_shape, qkeccakSlotBits_eq]
  rfl

/-- **Each column's log-size.** -/
theorem columnKappas_getD (κ lb : Nat) (hs : List Nat) (c : Nat) (hc : c < 210) :
    (columnKappas κ lb hs).getD c 0 = kappaAt κ lb hs c := by
  rw [columnKappas_eq]
  by_cases h6 : c < 6
  · interval_cases c <;> rfl
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 6 := ⟨c - 6, by omega⟩
    rw [show d + 6 = d + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ, List.getD_cons_succ, getD_replicate_append, getD_replicate_append, getD_replicate_append, getD_replicate_append,
      getD_replicate_append, getD_replicate']
    unfold kappaAt tableIndexOf
    have h4 : ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 4 := by omega
    have h5 : ¬ d + 1 + 1 + 1 + 1 + 1 + 1 = 4 := by omega
    have h5' : ¬ d + 1 + 1 + 1 + 1 + 1 + 1 = 5 := by omega
    simp only [h4, h5, h5', ↓reduceIte]
    rcases (show d < 15 ∨ (15 ≤ d ∧ d < 30) ∨ (30 ≤ d ∧ d < 38) ∨ (38 ≤ d ∧ d < 53) ∨
        (53 ≤ d ∧ d < 67) ∨ 67 ≤ d by omega) with h | h | h | h | h | h
    · simp only [h, show d + 1 + 1 + 1 + 1 + 1 + 1 < 21 by omega, ↓reduceIte]
    · simp only [show ¬ d < 15 by omega, show d - 15 < 15 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 21 by omega, show d + 1 + 1 + 1 + 1 + 1 + 1 < 36 by omega,
        ↓reduceIte]
    · simp only [show ¬ d < 15 by omega, show ¬ d - 15 < 15 by omega, show d - 15 - 15 < 8 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 21 by omega, show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 36 by omega,
        show d + 1 + 1 + 1 + 1 + 1 + 1 < 44 by omega, ↓reduceIte]
    · simp only [show ¬ d < 15 by omega, show ¬ d - 15 < 15 by omega, show ¬ d - 15 - 15 < 8 by omega,
        show d - 15 - 15 - 8 < 15 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 21 by omega, show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 36 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 44 by omega, show d + 1 + 1 + 1 + 1 + 1 + 1 < 59 by omega,
        ↓reduceIte]
    · simp only [show ¬ d < 15 by omega, show ¬ d - 15 < 15 by omega, show ¬ d - 15 - 15 < 8 by omega,
        show ¬ d - 15 - 15 - 8 < 15 by omega, show d - 15 - 15 - 8 - 15 < 14 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 21 by omega, show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 36 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 44 by omega, show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 59 by omega,
        show d + 1 + 1 + 1 + 1 + 1 + 1 < 73 by omega, ↓reduceIte]
    · simp only [show ¬ d < 15 by omega, show ¬ d - 15 < 15 by omega, show ¬ d - 15 - 15 < 8 by omega,
        show ¬ d - 15 - 15 - 8 < 15 by omega, show ¬ d - 15 - 15 - 8 - 15 < 14 by omega,
        show d - 15 - 15 - 8 - 15 - 14 < 137 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 21 by omega, show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 36 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 44 by omega, show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 59 by omega,
        show ¬ d + 1 + 1 + 1 + 1 + 1 + 1 < 73 by omega, ↓reduceIte]

theorem mem_blockColsOf_kappas (κ lb : Nat) (hs : List Nat) (c : Nat) :
    c ∈ blockColsOf (columnKappas κ lb hs) ↔ c < 210 ∧ ¬ (73 ≤ c ∧ c < 87) ∧ ¬ (91 ≤ c ∧ c < 179) := by
  rw [mem_blockColsOf, columnKappas_length, keccakSlot_eq, mem_keccakVirtualColumns]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h ↦ by simp [h] at h2, fun h ↦ ?_⟩
    by_cases h' : c < 116
    · have : ¬ (73 ≤ c ∧ c < 87) := by omega
      simp [this, show 91 ≤ c ∧ c < 116 from ⟨h.1, h'⟩] at h2
    · exact h3 ⟨by omega, h.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    simp only [h2, ↓reduceIte, show ¬ (91 ≤ c ∧ c < 116) by omega]

end ProverAsm.Model.Witness.Columns

end
