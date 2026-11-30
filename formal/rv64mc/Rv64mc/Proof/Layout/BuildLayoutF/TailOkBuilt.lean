/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailOkBuilt

  **`build_layout`'s result is the Model's layout** (`builtAtF`): from the state after the outer loop (`SF`, `XF` at
  its exit `M0`) and the words the end stores at `sret` (the tables' and the three sides' headers copied from the
  frame, the heights' header, the bytecode, `log_memory`, `log_bytecode`, `stack_log`, Keccak's two words), at a
  memory agreeing with `M0` below its `NEXT`, `Spec.Layout.BuildLayout.BuiltLayoutAt` of `layOf`, with the
  placements and the bytecode given. One row at least is announced, so that every vector holds an element and its
  buffer is live.

  ## Main results

  * `builtAtF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (Kb SF hP hQ hC)
open Rv64mc.Spec.Transcript (LiveVecAt ArrayAt)
open Rv64mc.Spec.Layout (OptPlacementAt)

variable {env : Env}

theorem add_ofNat (s : Word) (a b : Nat) :
    s + BitVec.ofNat 64 a + BitVec.ofNat 64 b = s + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- **The result is the Model's `Layout`.** -/
theorem builtAtF {X M0 MT : MachineState} {ret top s B hc hp hl : Word} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word} {ps : List (Option PlacementRust)}
    (hSF : SF env top ret regs m MT B hc hp hl M0)
    (hXF : XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows)) (hrows : rows ≠ [])
    (hn : (env.next M0).toNat ≤ (env.next X).toNat) (hk : Kb (env.next M0).toNat M0 X)
    (hX : ∀ w, w < 12 → X.getMem (s + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + 18446744073709551136#64 + BitVec.ofNat 64 (8 * w)))
    (hhc : X.getMem (s + 120#64) = hc) (hhp : X.getMem (s + 128#64) = hp) (hhl : X.getMem (s + 136#64) = hl)
    (h144 : X.getMem (s + 144#64) = regs .x11) (h152 : X.getMem (s + 152#64) = regs .x12)
    (h160 : X.getMem (s + 160#64) = BitVec.ofNat 64 (lbOf bc.len))
    (h168 : X.getMem (s + 168#64) = BitVec.ofNat 64 (stackRust (ksOf bc.len (regs .x12) rows)).2)
    (h176 : X.getMem (s + 176#64) = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps)
    (h184 : X.getMem (s + 184#64) = 12#64)
    (hpl : LiveVecAt env 24 (ArrayAt 24 OptPlacementAt) X (s + 96#64) ps)
    (hbc : Spec.Walk.BytecodeAt env X (regs .x11) bc) :
    Spec.Layout.BuildLayout.BuiltLayoutAt env X s (layOf bc.len (regs .x12) rows ps) bc := by
  obtain ⟨-, -, hFW, ⟨-, -, hle, hc63⟩, ⟨hT, -, -, hTn, hTm, hTk⟩, ⟨vP, vQ, vC, -⟩⟩ := hSF
  obtain ⟨hg, hll, hHV, hbuf, hTV, -, fP, fQ, fC⟩ := hXF
  obtain ⟨gP, gQ, gC⟩ := blocks_good hg
  obtain ⟨pP, pQ, pC⟩ := blocks_pos hrows
  have hkT : Kb (env.next MT).toNat MT X := hTk.trans hk hTm
  have hnT : (env.next MT).toNat ≤ (env.next X).toNat := by omega
  have xw : ∀ w, w < 12 → X.getMem (s + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + BitVec.ofNat 64 (18446744073709551136 + 8 * w)) := fun w hw => by
    rw [hX w hw, add_ofNat]
  have x0 := xw 0 (by decide)
  have x1 := xw 1 (by decide)
  have x2 := xw 2 (by decide)
  have x3 := xw 3 (by decide)
  have x4 := xw 4 (by decide)
  have x5 := xw 5 (by decide)
  have x6 := xw 6 (by decide)
  have x7 := xw 7 (by decide)
  have x8 := xw 8 (by decide)
  have x9 := xw 9 (by decide)
  have x10 := xw 10 (by decide)
  have x11 := xw 11 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  have hpos : 0 < (hsOf rows).length := by
    rw [hsOf_length]; have := List.length_pos_of_ne_nil hrows; omega
  have hb3 : ∀ {h : Word} {c : Nat}, X.getMem (s + BitVec.ofNat 64 c) = M0.getMem h →
      X.getMem (s + BitVec.ofNat 64 (c + 8)) = M0.getMem (h + 8#64) →
      X.getMem (s + BitVec.ofNat 64 (c + 16)) = M0.getMem (h + 16#64) →
      X.getMem (s + BitVec.ofNat 64 c) = M0.getMem h ∧
        X.getMem (s + BitVec.ofNat 64 c + 8#64) = M0.getMem (h + 8#64) ∧
        X.getMem (s + BitVec.ofNat 64 c + 16#64) = M0.getMem (h + 16#64) := fun a b c =>
    ⟨a, by rw [add_ofNat]; exact b, by rw [add_ofNat]; exact c⟩
  refine ⟨⟨?_, by simp only [layOf]; exact (regs .x12).isLt, h160, by have := lbOf_le hg; simp only [layOf]; omega,
    ?_, ?_, ?_, ?_, ?_⟩,
    hpl, h168, ?_, h176, h184⟩
  · show X.getMem (s + 152#64) = BitVec.ofNat 64 (regs .x12).toNat
    rw [h152]; exact ofNat_toNat' _
  · rw [hFW.2.2.2.2.1] at x0
    rw [hFW.2.2.2.2.2.1] at x1
    rw [hFW.2.2.2.2.2.2] at x2
    exact tablesAtF hT hTV hTn hnT hkT x0 x1 x2
  · obtain ⟨a, b, c⟩ := hb3 (h := hP top) (c := 24) x3 (by rw [BitVec.add_assoc]; exact x4)
      (by rw [BitVec.add_assoc]; exact x5)
    exact blocksAtF vP rfl fP gP pP hn hk a b c
  · obtain ⟨a, b, c⟩ := hb3 (h := hQ top) (c := 48) x6 (by rw [BitVec.add_assoc]; exact x7)
      (by rw [BitVec.add_assoc]; exact x8)
    exact blocksAtF vQ rfl fQ gQ pQ hn hk a b c
  · obtain ⟨a, b, c⟩ := hb3 (h := hC top) (c := 72) x9 (by rw [BitVec.add_assoc]; exact x10)
      (by rw [BitVec.add_assoc]; exact x11)
    exact blocksAtF vC rfl fC gC pC hn hk a b c
  · show Spec.Walk.BytecodeAt env X (X.getMem (s + 144#64)) bc
    rw [h144]; exact hbc
  · exact heightsAtF hHV hll hpos hle hc63 hbuf hnT hkT hhc (by rw [add_ofNat]; exact hhp)
      (by rw [add_ofNat]; exact hhl)

/-- **The bytecode at the end**, as at the entry: its header owned by the caller and apart from `sret`, the run
    writing only its stack, fresh heap and `sret`. -/
theorem bytecode_end {ret top : Word} {regs : Reg → Word} {m X : MachineState} {bc : BytecodeRust}
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hpre : BuildLayoutT.PreT env regs m)
    (hM : BuildLayoutT.Mem env ret top regs m X) (hb : Spec.Walk.BytecodeAt env m (regs .x11) bc)
    (hown : (regs .x11).toNat + 64 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat)
    (ha : (regs .x11).toNat + 64 < 2 ^ 64)
    (hap : (regs .x10).toNat + 192 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 64 ≤ (regs .x10).toNat) :
    Spec.Walk.BytecodeAt env X (regs .x11) bc := by
  obtain ⟨⟨hs1, -⟩, -, -, hal, -⟩ := hpre
  rw [h2] at hs1
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hnm := hM.next_le
  refine bytecodeAt_keep hb hal ha hnm fun x hx => hM.1.2.2 x fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · rcases hx with hx | hx <;> rcases hown with ho | ho <;> omega
  · rcases hx with hx | hx <;> rcases hown with ho | ho <;> omega
  · subst hw; rcases hx with hx | hx <;> rcases hown with ho | ho <;> omega
  · unfold BuildLayoutT.OutT InRange at hw
    rcases hx with hx | hx <;> rcases hown with ho | ho <;> rcases hap with hq | hq <;> omega

end Rv64mc.Proof.Layout.BuildLayoutF
