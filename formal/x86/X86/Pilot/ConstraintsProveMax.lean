module

public import X86.Pilot.ConstraintsProveKit
public import X86.Pilot.ConstraintsProveWalksA
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: `n`'s loop (`MaxOk`)

Walk `w36`: the next air's `tau` loaded through RCX (region 1, a word of the airs), the maximum kept in R12 by a
`cmova`, RCX past the air, the count in RAX decremented; to 36 while it is nonzero, else to 44. Nothing is written.
-/

namespace X86.Pilot.ConstraintsProveMax

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts
open X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveWalksA
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The maximum's step: one more air. -/
theorem maxTau_take_succ (l : List Air) {i : Nat} (hi : i < l.length) :
    maxTau (l.take (i + 1)) = max (maxTau (l.take i)) (l.getD i ⟨0, [], ⟨0, [], []⟩⟩).tau := by
  unfold maxTau
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.foldl_append]
  simp [List.getElem?_eq_getElem hi]

/-- `cmova`'s maximum of two numbers below `2 ^ 64`. -/
theorem cmovaMax {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))) = true then BitVec.ofNat 64 a
      else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp [h, Nat.max_eq_right (Nat.le_of_lt h)]
  · by_cases h' : a = b
    · subst h'; simp
    · have : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact h' this
      simp [h, this, Nat.max_eq_left (by omega : b ≤ a)]

/-- `x - b` without borrow. -/
theorem subN {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

/-- An equality test of two numbers below `2 ^ 64`. -/
theorem eqN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A pointer moved on by `c`. -/
theorem addN (a : BitVec 64) (c o : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 c) (a + BitVec.ofNat 64 o) = a + BitVec.ofNat 64 (o + c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem foldl_max_le {xs : List Nat} {acc B : Nat} (h0 : acc ≤ B) (h : ∀ x ∈ xs, x ≤ B) : xs.foldl max acc ≤ B := by
  induction xs generalizing acc with
  | nil => exact h0
  | cons x xs ih => exact ih (Nat.max_le.mpr ⟨h0, h x (by simp)⟩) fun y hy => h y (by simp [hy])

theorem maxTau_le {l : List Air} {B : Nat} (h : ∀ a ∈ l, a.tau ≤ B) : maxTau l ≤ B :=
  foldl_max_le (Nat.zero_le _) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Air `j`'s `tau`, as the entry's word. -/
theorem tau_word (m : MachineData) {j : Nat} (hj : j < nA m) :
    ((airsOf m).getD j ⟨0, [], ⟨0, [], []⟩⟩).tau = (word m.dmem (airP m + BitVec.ofNat 64 (88 * j + 80))).toNat := by
  simp only [airsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, airAt, airA, at', BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.ConstraintsProveMax
