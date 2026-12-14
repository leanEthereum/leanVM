module

public import NativeVm.Equiv.LayoutBuild
public import NativeVm.Math.Layout
public import NativeVm.Equiv.Transcript
public import Statement.Verifier.Lib

/-!
# Phase 1: the announced sizes and the layout

`Sim.readAnnouncedSizes`: the model's `readAnnouncedSizes` simulates the statement's on the
bytecode's lanes read as `K`, its layout the statement's through `LayoutW.toSpec`
(`buildLayout_toSpec`, `NativeVm/Equiv/LayoutBuild.lean`) and its rate exponent the statement's. An
announced size is the integer of a scalar's low limb (`getD_c0_toNat`), both high limbs checked zero.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

/-- A lane's integer value. -/
theorem kToNat_ofLane (w : UInt64) : Verifier.kToNat (K.ofLane w) = w.toNat := rfl

/-- An announced size: an entry's low limb as an integer, a missing one `0`. -/
theorem getD_c0_toNat (a : Array EW) (l : List E) (h : a.toList.map EW.toE = l) (i : ℕ) :
    (a.getD i 0).c0.toNat = Verifier.kToNat ((l.getD i 0).limb 0) := by
  subst h
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  rcases a[i]? with _ | x <;> simp [kToNat_ofLane]
  rfl

/-- A positive `n` with no bit in common with `n - 1` is `2 ^ log₂ n`: otherwise bit `log₂ n` is
set in both. -/
theorem two_pow_log2_of_and_pred {n : ℕ} (hn : 0 < n) (h : n &&& (n - 1) = 0) :
    2 ^ Nat.log2 n = n := by
  have hle := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hn)
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hlt
  generalize Nat.log2 n = k at hle hlt ⊢
  by_contra hne
  have bit : ∀ m, 2 ^ k ≤ m → m < 2 ^ k * 2 → m.testBit k = true := fun m h1 h2 ↦ by
    rw [show m = 2 ^ k + (m - 2 ^ k) by omega, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (show m - 2 ^ k < 2 ^ k by omega)]
    rfl
  have t : (n &&& (n - 1)).testBit k = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_and, bit n hle hlt, bit (n - 1) (by omega) (by omega)] at t
  cases t

/-- A layout `buildLayout` builds encodes at most `2^initialFold` lanes of the stack, and its
bytecode of `n` words is `2^(logBytecode + busBits)` words, at most `2^(30 + busBits)`. -/
theorem buildLayout_shape {n lm : ℕ} {rows : Array ℕ} {lw : LayoutW}
    (h : buildLayout n lm rows = some lw) :
    lw.stackLanes ≤ 2 ^ Whir.initialFold ∧ 2 ^ (lw.logBytecode + Verifier.busBits) = n ∧
      lw.logBytecode ≤ 30 ∧
      (∀ c, isVirtualColumn c = true → (lw.placements[c]?).getD none = none) := by
  have hvirtual := buildLayout_virtual h
  rw [Math.Layout.buildLayout_eq] at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    refine ⟨Math.Layout.placementsOf_lanes_le _, ?_, hc.2.2.2.2.2.1, hvirtual⟩
    have hb : LeanVM.bitLength n - 1 = Nat.log2 n := by
      unfold LeanVM.bitLength
      split <;> omega
    show 2 ^ (LeanVM.bitLength n - 1 - Verifier.busBits + Verifier.busBits) = n
    rw [Nat.sub_add_cancel hc.2.1, hb]
    exact two_pow_log2_of_and_pred hc.1.1 hc.1.2
  · cases h

/-- **Phase 1** (`readAnnouncedSizes`): the layout read as the statement's, its stack's lanes
within a leaf, and the rate. -/
theorem Sim.readAnnouncedSizes (bytecode : List K) :
    Sim (Model.readAnnouncedSizes bytecode.length) (Verifier.readAnnouncedSizes bytecode)
      (fun a b ↦ a.1.toSpec bytecode = b.1 ∧ a.2 = b.2 ∧
        a.1.stackLanes ≤ 2 ^ Whir.initialFold ∧
        2 ^ (a.1.logBytecode + Verifier.busBits) = bytecode.length ∧ a.1.logBytecode ≤ 30 ∧
        (∀ c, isVirtualColumn c = true → (a.1.placements[c]?).getD none = none)) := by
  unfold Model.readAnnouncedSizes Verifier.readAnnouncedSizes
  rw [show 2 + nTables = 2 + Verifier.tables.length from congrArg (2 + ·) nTables_eq]
  refine Sim.bind (Sim.readScalars _) fun a l ⟨hal, hlen⟩ ↦ ?_
  refine Sim.bind (Sim.require ?_) fun _ _ _ ↦ ?_
  · subst hal
    simp [Array.all_toList, K_ofLane_injective.eq_iff' K_ofLane_zero]
  have hm : (a.getD 0 0).c0.toNat = Verifier.kToNat ((l.headD 0).limb 0) := by
    rw [getD_c0_toNat a l hal 0]; cases l <;> rfl
  have hi : (a.back?.getD 0).c0.toNat = Verifier.kToNat ((l.getLastD 0).limb 0) := by
    subst hal
    rw [Array.back?_eq_getElem?, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp only [List.length_map, Array.length_toList, List.getElem?_map, Array.getElem?_toList]
    rcases a[a.size - 1]? with _ | x <;> simp [kToNat_ofLane]
    rfl
  have hr : (Array.map (fun x ↦ x.c0.toNat) (a.extract 1 (1 + nTables))).toList =
      List.map (fun value ↦ Verifier.kToNat (value.limb 0))
        (List.take Verifier.tables.length (List.drop 1 l)) := by
    subst hal
    simp [Array.toList_extract, List.take_drop, nTables_eq, kToNat_ofLane, Function.comp_def]
    rw [Nat.add_comm]
    cases List.map (fun x ↦ x.c0.toNat) a.toList <;> simp
  simp only []
  rw [hm, hi, ← hr]
  refine Sim.bind (Sim.require (by simp [minLogInvRate, maxLogInvRate])) fun _ _ _ ↦ ?_
  refine Sim.bind (Sim.liftOpt (R := fun lw L ↦ lw.toSpec bytecode = L ∧
    (lw.stackLanes ≤ 2 ^ Whir.initialFold ∧
      2 ^ (lw.logBytecode + Verifier.busBits) = bytecode.length ∧ lw.logBytecode ≤ 30 ∧
      (∀ c, isVirtualColumn c = true → (lw.placements[c]?).getD none = none))) ?_)
    fun lw L hL ↦ ?_
  · rw [← buildLayout_toSpec]
    rcases hb : buildLayout bytecode.length _ _ with _ | lw
    · exact .none
    · exact .some ⟨rfl, buildLayout_shape hb⟩
  obtain ⟨rfl, hshape⟩ := hL
  exact Sim.bind (Sim.require (by simp [LayoutW.toSpec])) fun _ _ _ ↦ Sim.pure ⟨rfl, rfl, hshape⟩

end NativeVm.Equiv
