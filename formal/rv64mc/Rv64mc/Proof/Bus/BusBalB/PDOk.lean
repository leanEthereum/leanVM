/-
  Rv64mc.Proof.Bus.BusBalB.PDOk

  Part D of `verify_bus_balance`'s no-abort proof, the result's stores (instructions 843 to 885): `okB`, from
  `OInvB` at the side loop's exit to `FInvB` at the epilogue, `BusBalT.ok_ok`'s run with `PostX` besides: the
  transcript's ground tag lies above the frame and apart from the result, so the stores keep it (`ok_x12`); the
  result's forms header (`+ 72`) is the frame's (`sp + 0x298`) copied, and the forms' heap below `NEXT` is kept
  (`formsAt_keep`, `ok_forms`).

  ## Main results

  * `formsAt_keep`, `ok_x12`, `ok_forms`, `okB`
-/

import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Layout.FormInKeep

namespace Rv64mc.Proof.Bus.BusBalB.PD

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.BusBalT (Ctx OkMem BusFormsT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A `Vec<Form>` kept** by a memory agreeing below `NEXT`, `NEXT` unchanged, its header below `NEXT`. -/
theorem formsAt_keep {Y : MachineState} {a : Word} {fs : List LeanVM.Protocol.Verifier.Form}
    (h : Spec.Bus.FormsAt env M a fs) (hk : ∀ b : Word, b.toNat < (env.next M).toNat → Y.getMem b = M.getMem b)
    (hn : env.next Y = env.next M) (ha : a.toNat + 24 ≤ (env.next M).toNat) : Spec.Bus.FormsAt env Y a fs := by
  have hK : HeapKept env M Y := ⟨by rw [hn], hk⟩
  refine LiveVecAt.keep hK h (by unfold Env.Live; simp only [Layouts.Vec.byteSize]; omega)
    fun ptr hl he k hk' => ?_
  have hle := ArrayAt.live_elem hl hk'
  simp only [Layouts.Form.byteSize] at hle ⊢
  show Spec.Layout.FormIn 0#64 (env.next Y) Y _ _
  rw [hn]
  refine Layout.FormInKeep.formIn_keep (he k hk') (fun j hj => hk _ ?_) fun b _ hb => hk b hb
  unfold Env.Live at hle
  rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]
  omega

/-- A read at `t` above the stack top through a store into the frame. -/
theorem rd_fhi {X : MachineState} {t c v : Word} (ht : 1152 ≤ top.toNat) (htt : top.toNat ≤ t.toNat)
    (hc : 18446744073709550464 ≤ c.toNat) : (X.setMem (top + c) v).getMem t = X.getMem t := by
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  have := c.isLt
  rw [BitVec.toNat_add]
  omega

/-- A read at `t` apart from the result at `x` through a store into the result at `x + c`. -/
theorem rd_rhi {X : MachineState} {x t c v : Word} (hl : x.toNat + 120 ≤ 0xc0000000)
    (hap : x.toNat + 120 ≤ t.toNat ∨ t.toNat + 360 ≤ x.toNat) (hc : c.toNat < 120) :
    (X.setMem (x + c) v).getMem t = X.getMem t := by
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [BitVec.toNat_add]
  omega

/-- **The transcript's first word kept** by the result's stores: it lies above the frame, apart from the
    result. -/
theorem ok_x12 (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    (OkMem top (regs .x10) M).getMem (regs .x12) = M.getMem (regs .x12) := by
  have hT := hC.hT
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  have hap := hC.apST
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have h0 : ∀ {X : MachineState} {v : Word}, (X.setMem (regs .x10) v).getMem (regs .x12) = X.getMem (regs .x12) :=
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  unfold OkMem
  simp (disch := decide) only [h0, rd_fhi ht hT, rd_rhi hl hap]

set_option hygiene false in
/-- Reads in the result through the stores into the frame and the result. -/
local macro "rdr" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, BusBalT.rd_r0,
    BusBalT.rd_0r, BusBalT.rd_rf hS hl ht, BusBalT.rd_rf0 hS ht]))

/-- **The result's forms `FormsOut`** after the result's stores, from the frame's. -/
theorem ok_forms (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hBF : BusFormsT env M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat)
    (hF : FormsOut env M (top + 18446744073709551128#64)) :
    FormsOut env (OkMem top (regs .x10) M) (regs .x10 + 72#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  have hlay := env.layout
  have hlo := BusBalT.ok_lo (M := M) hC hlim
  have hn : env.next (OkMem top (regs .x10) M) = env.next M := by
    unfold Env.next; rw [hlo _ (by omega)]
  have efp : vecPtr (OkMem top (regs .x10) M) (regs .x10 + 72#64) = vecPtr M (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; unfold OkMem; rdr
  have efl : vecLen (OkMem top (regs .x10) M) (regs .x10 + 72#64) = vecLen M (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr
  obtain ⟨h6, hfo⟩ := hF
  refine ⟨by rw [efl]; exact h6, fun o ho => ?_⟩
  obtain ⟨fs, hfa, hl3, hix⟩ := hfo o ho
  refine ⟨fs, ?_, hl3, hix⟩
  rw [efp]
  have hnx := (env.next M).isLt
  rcases hBF.1 with h0 | ⟨-, -, hq⟩
  · omega
  exact formsAt_keep hfa (fun b hb => hlo b (by omega)) hn (by rw [toNat_add_ofNat (by omega)]; omega)

set_option rv_sym.heap true in
/-- **The result's stores with no abort**: from `OInvB` (instruction 843) to `FInvB` at the epilogue (69). -/
theorem okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : OkStmt env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC _ hfin R M ⟨⟨h2, h8, hB, hCl, hV, hPt, hF, hBF, hT, hCs⟩, hX0, hFo⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCl (And.intro hV (And.intro hPt (And.intro hF (And.intro hBF
    (And.intro hT (And.intro hCs (And.intro hX0.1 hFo)))))))))
  clear hB hCl hV hPt hF hBF hT hCs hX0 hFo
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  obtain ⟨hB, hCl, hV, hPt, hF, hBF, hT, hCs, hG, hFo⟩ := hX.down
  obtain ⟨b, r⟩ := BusBalT.ok_fin hC hlim hB hCl hV hPt hF hBF hT
  refine hfin _ _ ⟨⟨rfl, b, r, BusBalT.ok_cf hC hlim hB.1.1.2.1 hBF hCs⟩,
    fun _ => ⟨(ok_x12 hC hlim).trans hG, ok_forms hC hlim hB.1.1.2.1 hBF hFo⟩⟩

end Rv64mc.Proof.Bus.BusBalB.PD
