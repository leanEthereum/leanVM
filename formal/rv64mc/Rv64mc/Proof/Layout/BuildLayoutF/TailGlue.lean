/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailGlue

  `build_layout`'s tail (`TailF`) from group C's `TailF'` (`c_ok`), for announced rows that are not empty: then the
  outer loop's exit has a height, and `XF` places the heights' buffer below `NEXT` (`msf_x19`).

  ## Main results

  * `msf_x19`, `tail_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailC

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model

variable {env : Env}

/-- **The heights' pointer below `NEXT` past the outer loop**, for rows that are not empty. -/
theorem msf_x19 {bc : BytecodeRust} {rows : List (BitVec 64)} (hr : rows ≠ []) {top ret : Word} {regs : Reg → Word}
    {m : MachineState} {R : Reg → Word} {M : MachineState} (h : MSF env top ret regs m bc rows R M) :
    (R .x19).toNat ≤ (env.next M).toNat := by
  obtain ⟨MT, B, hc, hp, hl, -, r19, hS, -, hl', -, hhp, -⟩ := h
  have hTF := hS.2.2.2.2.1
  have hnx : (env.next MT).toNat ≤ (env.next M).toNat := hTF.2.2.2.2.1
  have hlen := hsOf_length rows
  have hpos : 0 < rows.length := List.length_pos_of_ne_nil hr
  rw [r19]
  rcases hhp with h0 | h1
  · omega
  · omega

/-- **`build_layout`'s tail** for rows that are not empty, from `c_ok`. -/
theorem tail_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Gen.Verifier.Layout.BuildLayout.Link}
    (hp : p[i]? = some (Gen.Verifier.Layout.BuildLayout.tmpl L)) (hL : L.WF p)
    {need needK needC needS needN needA needH needD : Nat} (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need)
    (hnS : 544 + needS ≤ need) (hnN : 544 + needN ≤ need) (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (hnD : 544 + needD ≤ need)
    (hks : KeccakShapeT.specT env p L.keccakShape.idx needK)
    (hck : ColumnKappasW.SpecF env p L.columnKappas.idx needC) (hsk : StackF.SpecF env p L.stack.idx needS)
    (hnx : NextR env p L.next.idx needN)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD) :
    ∀ bc rows, rows ≠ [] → TailF env p i need bc rows := fun bc rows hr =>
  tailF_of (c_ok hp hL hnK hnC hnS hnN hnA hnH hnD hks hck hsk hnx halloc hhe hdr bc rows)
    fun _ _ _ _ _ _ h => msf_x19 hr h

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.tail_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_okF

end Rv64mc.Proof.Layout.BuildLayoutF
