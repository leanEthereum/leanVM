/-
  LeanVM.Guest.B1.KeccakGkr.VkPlainK

  `verify_keccak`'s loads by their pointers, checked by the kernel.
-/

module

public import LeanVM.Guest.B1.Exact.VkExact
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Guest.Bridge.PairDefs
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_keccak`'s loads, by pointer

Each load of `verify_keccak` but its token loads goes through a pointer of `vkBaseB` at a bounded offset (its
parameters, its buffers, the opening's records' data words, the slot rounds' cursor, the segment's and the
opening's point), through a pointer to a layer's out buffer read from the claims' records (`vkRecLds`: layer `k`'s
word `w`, within `vkOutB w`), or at offset `0` through a layer's point times `g^(τ - 4)` (`vkRecMuls`); it has no
heap hint and no `frameAddr` run (`vk_ldsOk`). The atoms the tables name are on its spine (`vk_recLds_mem`,
`vk_recMuls_mem`), and those of the segment's point (`vk_ld152`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- Pointers loaded from the claims' records: `(x, k, w)`, `x` loaded from record `k + 1`'s word `w`, layer `k`'s
local point (`3`), lanes (`4`) or flips (`5`). -/
def vkRecLds : List (ℕ × ℕ × ℕ) :=
  [(254, 0, 5), (256, 0, 5), (258, 0, 5), (260, 0, 5), (285, 1, 5), (287, 1, 5), (289, 1, 5), (291, 1, 5),
    (315, 2, 5), (317, 2, 5), (319, 2, 5), (321, 2, 5), (323, 2, 5), (325, 2, 5), (327, 2, 5),
    (354, 3, 5), (356, 3, 5), (358, 3, 5), (360, 3, 5), (362, 3, 5), (364, 3, 5),
    (391, 4, 5), (393, 4, 5), (395, 4, 5), (397, 4, 5), (399, 4, 5), (401, 4, 5), (403, 4, 5),
    (430, 5, 5), (432, 5, 5), (434, 5, 5), (436, 5, 5),
    (459, 6, 5), (461, 6, 5), (463, 6, 5), (465, 6, 5), (467, 6, 5), (469, 6, 5),
    (496, 7, 5), (498, 7, 5), (500, 7, 5), (502, 7, 5), (504, 7, 5),
    (530, 8, 5), (532, 8, 5), (534, 8, 5), (536, 8, 5), (538, 8, 5), (540, 8, 5),
    (569, 9, 5), (571, 9, 5), (573, 9, 5), (575, 9, 5), (577, 9, 5), (579, 9, 5),
    (606, 10, 5), (608, 10, 5), (610, 10, 5), (612, 10, 5), (614, 10, 5), (616, 10, 5),
    (1168, 11, 4), (2421, 11, 3)]

/-- Points read past `g^(τ - 4)`: `(y, x, k)`, `y = x·g^(τ - 4)`, `x` loaded from record `k + 1`'s word `2`, layer
`k`'s point. -/
def vkRecMuls : List (ℕ × ℕ × ℕ) :=
  [(249, 248, 0), (280, 279, 1), (310, 309, 2), (349, 348, 3), (386, 385, 4), (425, 424, 5), (454, 453, 6),
    (491, 490, 7), (525, 524, 8), (564, 563, 9), (601, 600, 10), (1063, 670, 11)]

/-- The words past a layer's out pointer `w` that are its data off its token stores. -/
def vkOutB (w : ℕ) : ℕ := if w = 3 then 32 else if w = 4 then 11 else if w = 5 then 7 else 0

/-- **The loads through `verify_keccak`'s own pointers**: the stream, the instance, the weights, the opening's point,
the slices, the opening's records' data words, the segment, the claims' records, the equality tables, the slot
rounds' cursor, the segment's point. -/
def vkBaseB (p : V) (off : ℕ) : Bool :=
  (p == .n 1 && off == 0) || (p == .n 3 && Nat.blt off 4) || (p == .n 4 && Nat.blt off 74) ||
    (p == .n 7 && Nat.blt off 4) || (p == .n 8 && Nat.blt off 64) ||
    (p == .n 54 && Nat.ble 1 off && Nat.ble off 4) || (p == .n 59 && off == 0) || (p == .n 69 && Nat.blt off 286) ||
    (p == .n 73 && Nat.blt off 30) || (p == .n 144 && Nat.blt off 2) ||
    (p == .n 682 && Nat.ble 1 off && Nat.ble off 4) || (p == .n 683 && Nat.blt off 6) ||
    (p == .n 688 && Nat.blt off 64) || (p == .n 152 && off == 0)

/-- An atom of `verify_keccak`: a load but a token load through a pointer of `vkBaseB` or of the tables; no heap
hint, no `frameAddr`. -/
noncomputable def vkLdOk (a : Atom) : Bool :=
  match a with
  | .load d p off => EndExec.guestTk fn_idx% «verify_keccak» d || vkBaseB p off ||
      vkRecLds.any (fun q => p == .n q.1 && Nat.blt off (vkOutB q.2.2)) ||
      vkRecMuls.any (fun q => p == .n q.1 && off == 0)
  | .hint h => ((hintDest? h).bind destHeap?).isNone
  | .frameAddr .. => false
  | _ => true

theorem vk_ldsOk : vkPre.all (fun s => match s with | .atom a => vkLdOk a | _ => true) = true := by
  decide +kernel

theorem vk_recLds_mem : vkRecLds.all (fun q => (Bridge.spine vkT).contains
    (.load (.n q.1) (.n 69) (22 * (q.2.1 + 1) + q.2.2))) = true := by decide +kernel

theorem vk_recMuls_mem : vkRecMuls.all (fun q => (Bridge.spine vkT).contains (.mul (.n q.1) (.n q.2.1) (.n 12)) &&
    (Bridge.spine vkT).contains (.load (.n q.2.1) (.n 69) (22 * (q.2.2 + 1) + 2))) = true := by decide +kernel

theorem vk_ld152 : ((Bridge.spine vkT).contains (.mul (.n 152) (.n 151) (.n 12)) &&
    (Bridge.spine vkT).contains (.load (.n 151) (.n 69) 2)) = true := by decide +kernel

theorem vk_ld670 : (Bridge.spine vkT).contains (.load (.n 670) (.n 69) 266) = true := by decide +kernel

theorem vk_ld152_mem : Atom.mul (.n 152) (.n 151) (.n 12) ∈ Bridge.spine vkT ∧
    Atom.load (.n 151) (.n 69) 2 ∈ Bridge.spine vkT := by
  have := vk_ld152
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact this

theorem vk_ld670_mem : Atom.load (.n 670) (.n 69) 266 ∈ Bridge.spine vkT := List.contains_iff_mem.mp vk_ld670

theorem vk_recLds_mem' : ∀ q ∈ vkRecLds, Atom.load (.n q.1) (.n 69) (22 * (q.2.1 + 1) + q.2.2) ∈ Bridge.spine vkT :=
  fun q hq => List.contains_iff_mem.mp (List.all_eq_true.mp vk_recLds_mem q hq)

theorem vk_recMuls_mem' : ∀ q ∈ vkRecMuls, Atom.mul (.n q.1) (.n q.2.1) (.n 12) ∈ Bridge.spine vkT ∧
    Atom.load (.n q.2.1) (.n 69) (22 * (q.2.2 + 1) + 2) ∈ Bridge.spine vkT := fun q hq => by
  have := List.all_eq_true.mp vk_recMuls_mem q hq
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact this

theorem vk_recLds_k : ∀ q ∈ vkRecLds, q.2.1 < 12 ∧ 3 ≤ q.2.2 ∧ q.2.2 ≤ 5 := by decide

theorem vk_recMuls_k : ∀ q ∈ vkRecMuls, q.2.2 < 12 := by decide

end
end LeanVM.Guest.B1.VerifySub
