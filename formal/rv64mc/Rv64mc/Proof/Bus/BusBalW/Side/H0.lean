/-
  Rv64mc.Proof.Bus.BusBalW.Side.H0

  The placements' variable counts below `2^64` (batch 7's open note): a bus layout's placements take their
  variable counts from the framework's log sizes and the blocks' `logRows` (`busLayout_vc`), which `LayoutAt` bounds
  (`logMemory_lt`, `logBytecode_lt`, each block's `BusBlockAt`), so every side's placements, as the code reads them
  back from their words, are the mirror's (`sidePs_vc`, with `HeadAlg.place_words`).

  ## Main results

  * `busLayout_vc`, `blocks_lt`, `sidePs_vc`
-/

import Rv64mc.Proof.Bus.BusBalW.Run
import Rv64mc.Spec.Bus.Repr

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Rv64mc.Spec.Bus LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **A bus layout's placements' variable counts** are its sizes', so below `2^64` when those are. -/
theorem busLayout_vc {fl : List Nat} {bs : List BusBlock} (hf : ∀ x ∈ fl, x < 2 ^ 64)
    (hb : ∀ b ∈ bs, b.logRows < 2 ^ 64) {x : Model.PlacementRust}
    (hx : x ∈ (Model.busLayoutRust fl bs).framework ∨ x ∈ (Model.busLayoutRust fl bs).tables) :
    x.variableCount < 2 ^ 64 := by
  have hm : x ∈ ((fl ++ bs.map (·.logRows)).zip (Model.stackOffsetsRust (fl ++ bs.map (·.logRows))).1).map
      fun (p : ℕ × BitVec 64) ↦ (⟨p.1, p.2⟩ : Model.PlacementRust) := by
    simp only [Model.busLayoutRust] at hx
    rcases hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hm
  rcases List.mem_append.1 (List.of_mem_zip hab).1 with h | h
  · exact hf a h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact hb c hc

/-- **The blocks' `logRows` below `2^64`** where they lie in memory. -/
theorem blocks_lt {env : Env} {m : MachineState} {a : Word} {bs : List BusBlock} (h : BlocksAt env m a bs) :
    ∀ b ∈ bs, b.logRows < 2 ^ 64 := by
  intro b hb
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨ptr, cap, hv, -⟩ := h
  exact (hv.elems n hn).2.2.1

/-- **Every side's placements' variable counts below `2^64`**, from the layout in memory. -/
theorem sidePs_vc {env : Env} {m : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : LayoutAt env m a l bc) (w : List E) (b : E) (pf qf : List E) (j : Nat) (hj : j < 3)
    {x : Model.PlacementRust}
    (hx : x ∈ ((sidePs l w b pf qf).getD j default).layout.framework ∨
      x ∈ ((sidePs l w b pf qf).getD j default).layout.tables) :
    x.variableCount < 2 ^ 64 := by
  have hf : ∀ y ∈ fwLog l, y < 2 ^ 64 := by
    intro y hy
    simp only [fwLog, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Nat.two_pow_pos 64
    · exact h.logMemory_lt
    · exact h.logBytecode_lt
  match j, hj with
  | 0, _ => exact busLayout_vc hf (blocks_lt h.push) hx
  | 1, _ => exact busLayout_vc hf (blocks_lt h.pull) hx
  | 2, _ => exact busLayout_vc (fun _ hy => by cases hy) (blocks_lt h.count) hx

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.sidePs_vc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.sidePs_vc
