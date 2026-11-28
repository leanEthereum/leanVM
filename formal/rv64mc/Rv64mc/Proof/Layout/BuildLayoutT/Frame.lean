/-
  Rv64mc.Proof.Layout.BuildLayoutT.Frame

  Stores into and reads from `build_layout`'s frame (`top - 544` to `top - 104`, below the saved words) with literal
  offsets, their side conditions by `decide`: `Mem` kept (`ms`, macro `bmf`), `NEXT` kept (`next_slot`, macro `nxf`),
  reads through stores at other offsets (macro `rdf`), and `Mem` across a call writing nothing of the caller's
  (`Mem.callF`).

  ## Main results

  * `ms`, `next_slot`, `Mem.callF`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Entry
import Rv64mc.Proof.Transcript.Common

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **`Mem` across a store into the frame** at `top + c`, below the saved words. -/
theorem ms (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word} (hc1 : 18446744073709551072 ≤ c.toNat)
    (hc2 : c.toNat ≤ 18446744073709551504) (h : Mem env ret top regs m M) :
    Mem env ret top regs m (M.setMem (top + c) v) := by
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact (h.slot (K := 104) (F := 544) Runtime.SavedT.slots_le hlim (by omega) (by omega)).1

/-- `NEXT` across a store into the frame. -/
theorem next_slot (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word}
    (hc1 : 18446744073709551072 ≤ c.toNat) : env.next (X.setMem (top + c) v) = env.next X := by
  have := c.isLt
  have := env.layout
  refine Tactic.next_setMem (Tactic.ne_of_toNat ?_)
  rw [BitVec.toNat_add]
  omega

/-- **`Mem` across a call writing nothing of the caller's** from `sp = top - 544`, every word at or above `sp` kept. -/
theorem Mem.callF (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h : Mem env ret top regs m M)
    (hf : env.Frame (top + 18446744073709551072#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hst : env.Static X) :
    Mem env ret top regs m X ∧ ∀ a : Word, top.toNat - 544 ≤ a.toNat → X.getMem a = M.getMem a := by
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 :=
    StateDerivedT.top_sub rfl (by omega)
  exact h.call_below (K := 104) (F := 544) Runtime.SavedT.slots_le (by omega) hlim hsp hf
    (fun a ha => hf.getMem_above (by omega) (BitVec.le_def.1 ha) id) hc hst

set_option hygiene false in
/-- `Mem` across a chain of stores into the frame below the saved words (`hlim`). -/
macro "bmf" : tactic => `(tactic| repeat (refine ms hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- Reads through stores into the frame, each apart by `decide` on the offsets. -/
macro "rdf" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]))

set_option hygiene false in
/-- `NEXT` through stores into the frame (`hlim`). -/
macro "nxf" : tactic => `(tactic| simp (disch := decide) only [next_slot hlim])

end Rv64mc.Proof.Layout.BuildLayoutT
