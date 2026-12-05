/-
  Rv64mcFaithful.ProofF.Main.Ret

  **`main`'s epilogue** (labels 100 to 114, `ret_ok`): the callee-saved registers restored from the frame
  (`Cut.Saved`), the frame popped, the return to `Rets` with `a0` the verdict. Both returns reach it: `REJECT` from
  `Bytecode::new`'s `Err` (99) and the verdict (577, 578).

  ## Main results

  * `ret_ok`
-/

import Rv64mcFaithful.ProofF.Main.Parts
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **The epilogue** (labels 100 to 114): from the frame `Fr` with `a0` the verdict (`0` or `1`, `0` exactly where
`main` accepts), the return to `Rets`. -/
theorem ret_ok (hO : Ok V L need) {r : Reg → Word} {M : MachineState}
    (hF : Fr V.env V.words V.R0 V.m0 r M) (h01 : r .x10 = 0#64 ∨ r .x10 = 1#64)
    (hacc : r .x10 = 0#64 ↔ MainAcc V.words) : At V 200 r M := by
  have hp := hO.fx.hp
  have hsp := hO.fx.spN
  have hr0 := hO.fx.r0sp
  have hret : V.R0 .x1 = V.ret := hO.pre.1.1.1
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hF.code
  have hfr := hF.frame
  have hst := hF.static
  have hcd := hF.code
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := hF.saved
  have h2 : r .x2 = V.sp := hF.sp
  have htop : V.sp + 0x1a0#64 = V.top := by
    show V.R0 .x2 - 0x1a0#64 + 0x1a0#64 = V.top
    rw [hr0]; bv_omega
  simp only [sl, Ent.sp] at s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 htop h2
  unfold At
  rv_introT h2
  rv_symTH hp stop [] with []
  refine hO.hk _ _ ⟨⟨⟨by rw [Tactic.rf_get_x2]; exact htop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hfr, hst, ?_⟩, hcd⟩
  · exact (Tactic.rf_get_x8 ..).trans s8
  · exact (Tactic.rf_get_x9 ..).trans s9
  · exact (Tactic.rf_get_x18 ..).trans s18
  · exact (Tactic.rf_get_x19 ..).trans s19
  · exact (Tactic.rf_get_x20 ..).trans s20
  · exact (Tactic.rf_get_x21 ..).trans s21
  · exact (Tactic.rf_get_x22 ..).trans s22
  · exact (Tactic.rf_get_x23 ..).trans s23
  · exact (Tactic.rf_get_x24 ..).trans s24
  · exact (Tactic.rf_get_x25 ..).trans s25
  · exact (Tactic.rf_get_x26 ..).trans s26
  · exact (Tactic.rf_get_x27 ..).trans s27
  · rw [MainPostC, MainPostH, Tactic.rf_get_x10]
    exact ⟨h01, hacc⟩

/-- info: 'Rv64mc.ProofF.Main.ret_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ret_ok

end Rv64mc.ProofF.Main
