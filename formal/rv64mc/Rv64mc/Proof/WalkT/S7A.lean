/-
  Rv64mc.Proof.WalkT.S7A

  The first pieces of `S7a` (template labels 541 to 585): the keccak result's tag (an `Err` stored into the result,
  then `X192`), its words stored into the frame (`J559`); the outputs' claim's branch, `grow_one` (62) on the column
  claims when full (`J569` or `J585`); the push (`J585`).

  ## Main results

  * `pa0`, `pa1`, `pa2`
-/

import Rv64mc.Proof.WalkT.S7Defs
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk vecOk_of)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **Labels 541 to 559**: the keccak result's tag; an `Err` into the result and `X192`, else its words into the
    frame, `J559`. -/
theorem pa0 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : Part env p i need 1082 I541a [(1118, J559), (384, X192)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g559 : Goes env p i Q ret top rest regs m 1118 J559 := houts (1118, J559) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hres, h70⟩, h0⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hLS (And.intro hW3 (And.intro hCl hres)))))
  clear hB hO hLS hW3 hCl hres
  rv_introT hR'
  rv_symT hp stop [1118, 384] with [hlim]
  · obtain ⟨hB, -, hL, h3, -⟩ := hX.down
    exact g192 _ _ (x192_out hB hL h3 hC hlim rfl)
  · obtain ⟨hB, hO, hL, h3, hCl, hres⟩ := hX.down
    obtain ⟨v0, v24, v48⟩ := hres hc
    have hR : R7 env top regs M (R .x22) := by rw [h22]; exact ⟨hL, h3, hCl⟩
    obtain ⟨hB, hO, hR, n1⟩ := st7m (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551112#64))
    obtain ⟨hB, hO, hR, n2⟩ := st7m (top + 18446744073709551432#64) (M.getMem (top + 18446744073709551120#64))
    obtain ⟨hB, hO, hR, n3⟩ := st7m (top + 18446744073709551440#64) (M.getMem (top + 18446744073709551056#64))
    obtain ⟨hB, hO, hR, n4⟩ := st7m (top + 18446744073709551448#64) (M.getMem (top + 18446744073709551064#64))
    obtain ⟨hB, hO, hR, n5⟩ := st7m (top + 18446744073709551456#64) (M.getMem (top + 18446744073709551072#64))
    have hn5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551112#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (top + 18446744073709551120#64))).setMem (top + 18446744073709551440#64)
        (M.getMem (top + 18446744073709551056#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (top + 18446744073709551064#64))).setMem (top + 18446744073709551456#64)
        (M.getMem (top + 18446744073709551072#64)))).toNat := by rw [n5, n4, n3, n2, n1]
    have o0 := (vecOk_of v0).mono hn5
    have o24 := (vecOk_of v24).mono hn5
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o0 o24
    refine g559 _ _ ⟨⟨rfl, rfl, hB, hO⟩, hR, by rw [h22]; exact h0, ?_, rfl, ?_, ⟨_, o24⟩, fun h25 => ?_⟩
    · refine (h22.trans h70).trans ?_
      simp (disch := decide) only [rd_ne]
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o0
    · simp only [BitVec.add_assoc, BitVec.reduceAdd] at v48
      have o48 := (vecOk_of (v48 h25)).mono hn5
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at o48
      simp (disch := decide) only [rd_ne, rd_eq]
      exact o48

end Rv64mc.Proof.WalkT
