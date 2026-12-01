module

public import Rv64mc.Model.Walk

/-!
# Completeness of `walk`'s mirror: first steps

`Comp m P` (`Model.Transcript`): from a transcript keeping `TState.Inv`, wherever the statement's
program `P` runs, the mirror `m` returns. `ModelComplete` (`Final/Complete.lean`) asks it of
`main`'s verdict on programs' bytecodes; this file holds the steps proved so far, in `walkBodyRust`'s
order.

* `mainVerdictRust_bytecodeWords`: on a program's bytecode `Bytecode::new` succeeds
  (`newRust_bytecodeWords`, the encoding check), so `main`'s verdict is `verify_execution`'s
  `isSome`, on a bytecode `BytecodeOk` with the words and of fewer than `2^64` words.
* `Comp.announced`: step 1, the announced sizes and `build_layout`, returns wherever
  `readAnnouncedSizes` does. Every check of the Rust's there is the statement's
  (`buildLayoutRust_spec` is an equality), so no side condition is needed beyond the bytecode's
  length fitting a `u64`.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `Bytecode::new` on a program's bytecode -/

/-- **`main`'s verdict on a program's bytecode is `verify_execution`'s**: `Bytecode::new` prepares its
bytecode, which is `BytecodeOk` with the statement's words, of fewer than `2^64` words. -/
theorem mainVerdictRust_bytecodeWords (program : LeanIsaProgram) (publicInput : List (BitVec 8))
    (proof : Proof) :
    ∃ bc, newRust ((bytecodeWords program).map BF64.toBitVec) = some bc ∧
      BytecodeOk (bytecodeWords program) bc ∧ (bytecodeWords program).length < 2 ^ 64 ∧
      mainVerdictRust ((bytecodeWords program).map BF64.toBitVec) publicInput proof =
        (verifyExecutionRust bc publicInput proof).isSome := by
  obtain ⟨bc, hbc⟩ := newRust_bytecodeWords program
  have hlen := newRust_length hbc
  rw [List.length_map] at hlen
  exact ⟨bc, hbc, newRust_ok hbc, by omega, by rw [mainVerdictRust, hbc]⟩

/-! ## Failures on the statement's side -/

/-- A statement step that fails: any mirror is complete for it. -/
theorem Comp.fail_left {α β : Type} (m : TM α) : Comp m (VerifierProgram.fail : VerifierProgram β) := by
  intro t b σ' _ h
  cases h

/-- A pure `Option` step on both sides (`?` in the Rust, `liftOption` in the statement): the rest
is complete wherever the statement's succeeds with a value the Rust's matches. -/
theorem Comp.ofOption_liftOption_bind {α β γ δ : Type} {o : Option α} {o' : Option β} {k : α → TM γ}
    {Q : β → VerifierProgram δ} (h : ∀ b, o' = some b → ∃ a, o = some a ∧ Comp (k a) (Q b)) :
    Comp (TM.ofOption o >>= k) (liftOption o' >>= Q) := by
  cases o' with
  | none => exact Comp.fail_left _
  | some b =>
    obtain ⟨a, rfl, hc⟩ := h b rfl
    exact Comp.ofOption_bind rfl hc

/-! ## Step 1 -/

/-- **Step 1 is complete**: wherever the statement reads the announced sizes and builds its
layout, `announcedRust` returns. -/
theorem Comp.announced (words : List K) (bc : BytecodeRust) (hbc : BytecodeOk words bc)
    (hlen : words.length < 2 ^ 64) :
    Comp (announcedRust bc) (readAnnouncedSizes words) := by
  unfold announcedRust readAnnouncedSizes
  rw [show tables.length = 6 from rfl]
  refine Comp.bindPost (Comp.nextScalars _) (Sim.nextScalars _) (Returns.nextScalars _)
    fun announced h8 ↦ ?_
  have hlimbs : (announced.all fun value ↦ (limbs value).2 = 0#64) = true ↔
      (announced.all fun value ↦ value.limb 1 = 0) = true := by
    simp [limb1_eq_zero_iff]
  refine Comp.bindEq (Comp.require_iff hlimbs) (Sim.require_iff hlimbs) fun _ ↦ ?_
  have hlast : announced.getLastD 0 = announced.getD (1 + 6) 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h8, List.getD_eq_getElem?_getD]
  have hhead : announced.headD 0 = announced.getD 0 0 := by cases announced <;> rfl
  have hiff : (1#64 ≤ (limbs (announced.getD (1 + 6) 0)).1 ∧
      (limbs (announced.getD (1 + 6) 0)).1 ≤ 4#64) ↔
      1 ≤ kToNat ((announced.getLastD 0).limb 0) ∧ kToNat ((announced.getLastD 0).limb 0) ≤ 4 := by
    rw [hlast, BitVec.le_def, BitVec.le_def, kToNat_limb0]
    simp
  refine Comp.bindEq (Comp.require_iff hiff) (Sim.require_iff hiff) fun _ ↦ ?_
  have hrows : (((announced.drop 1).take 6).map fun value ↦ (limbs value).1).length = 6 := by
    simp [h8]
  have hspec := buildLayoutRust_spec words ((limbs (announced.getD 0 0)).1)
    (((announced.drop 1).take 6).map fun value ↦ (limbs value).1) hlen hrows
  rw [← hbc.len] at hspec
  have hstmt : buildLayout words (kToNat ((announced.headD 0).limb 0))
      (((announced.drop 1).take 6).map fun value ↦ kToNat (value.limb 0)) =
      buildLayout words (limbs (announced.getD 0 0)).1.toNat
        ((((announced.drop 1).take 6).map fun value ↦ (limbs value).1).map BitVec.toNat) := by
    rw [hhead, List.map_map]
    rfl
  rw [hstmt]
  refine Comp.ofOption_liftOption_bind fun L hL ↦ ?_
  rw [hL] at hspec
  obtain ⟨l, hl, hrel⟩ := hspec
  have hs : (16 ≤ l.stackLog ∧ l.stackLog ≤ 30) ↔
      (Whir.minLogStack ≤ L.stackLog ∧ L.stackLog ≤ Whir.maxLogStack) := by
    rw [← hrel.stackLog]
    rfl
  exact ⟨l, hl, Comp.bindEq (Comp.require_iff hs) (Sim.require_iff hs) fun _ ↦ Comp.pure _ _⟩

end

/--
info: 'Rv64mc.Model.mainVerdictRust_bytecodeWords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mainVerdictRust_bytecodeWords

/-- info: 'Rv64mc.Model.Comp.announced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Comp.announced

end Rv64mc.Model
