/-
  Rv64mc.Proof.WalkT.S5R

  The column claims' reserve in `walk` (template labels 372 to 381): `do_reserve_and_handle` on the claims' header at
  `sp + 0x3c8` for the row's values, then the header reloaded, to label 338 with room for them (`St5.grow` carries the
  state across the grow).

  ## Main results

  * `growOut_at`, `rs`
-/

import Rv64mc.Proof.WalkT.S5L
import Rv64mc.Proof.WalkT.S5Call
import Rv64mc.Proof.Runtime.DoReserveT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- What a grow of the header at `b` writes: its two words. -/
theorem growOut_at {r : Reg → Word} {M : MachineState} {a b : Word} (h : GrowOut r M a) (hb : r .x10 = b) :
    a = b ∨ a = b + 8#64 := by
  unfold GrowOut rvCapAt rvPtrAt at h
  rw [hb] at h
  simpa [Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr] using h

/-- **The column claims' reserve** (labels 372 to 381): `do_reserve_and_handle` for the row's values, to label 338
    with room for them. -/
theorem rs (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0) {k : Nat}
    (gP : Goes env p i Q ret top rest regs m 676 (RowI Ms c0 q0 rq rn k fun c l v => l.toNat + v.toNat ≤ c.toNat)) :
    Goes env p i Q ret top rest regs m 744 (RowI Ms c0 q0 rq rn k fun _ _ _ => True) := by
  intro R M ⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, h24, h26, hv, c, q, l, hS, h18, h25, hc8, hd0, hd8, _⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hst : env.Static M := hS.base.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have rc : rvCapAt (top + 18446744073709551320#64) = top + 18446744073709551320#64 := by
    rw [Runtime.GrowOne.rvCapAt_eq]
  have rp : rvPtrAt (top + 18446744073709551320#64) = top + 18446744073709551328#64 := by
    simp only [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd]
  have h48 : (48#64).toNat = 48 := rfl
  have h8' : (8#64).toNat = 8 := rfl
  have hcb := hS.cl.1
  have hc63 := hS.cl.2.2.1
  have hcl := hS.cl.2.1
  have hX := PLift.up hS
  clear hS
  rv_introT hR'
  rv_symT hp stop [676] with [hL, hlim] using [hdr]
  all_goals try simp only [rc, rp, hc8, hd0, h48, h8', Layouts.RawVecInner.byteSize]
  all_goals try (first
      | decide
      | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (right; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | exact hc63)
  · rcases hcb with h | h
    · exact .inl h
    · exact .inr h.2.1
  · exact hcb
  simp only [rc, rp, hc8, hd0, h48] at hret1_16 hret1_17 hret1_18 hret1_21 hret1_22
  have e320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have e328 : (top + 18446744073709551320#64 + 8#64).toNat = top.toNat - 288 := by
    rw [BitVec.toNat_add, e320, BitVec.toNat_ofNat]; omega
  have ho : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s19.hi (top + 18446744073709550352#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551320#64) (R .x18) (R .x24) 8#64 48#64 (R .x15)
      (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27)
      (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 1516#64)) M a →
      a.toNat = top.toNat - 296 ∨ a.toNat = top.toNat - 288 := fun a ha => by
    rcases growOut_at (b := top + 18446744073709551320#64) ha rfl with e | e <;> rw [e]
    · exact .inl e320
    · exact .inr e328
  obtain ⟨hS', rd⟩ := hX.down.grow hC hH hlim htop hret1_14 hret1_23 hret1_15 ho
    (by rw [← h18]; omega) hret1_17 hret1_18 hret1_21 hret1_22
  have nw : ∀ a : Word, top.toNat - 1264 ≤ a.toNat → a.toNat ≠ top.toNat - 296 → a.toNat ≠ top.toNat - 288 →
      m1.getMem a = M.getMem a := fun a h1 h2 h3 => rd a h1 fun h => by rcases ho a h with e | e <;> omega
  refine gP _ _ ⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, h24, h26, hv, _, _, l, hS', ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h88
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h28
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h30
  · rw [nw _ (by tn) (by tn) (by tn)]; exact hd8
  · rw [nw _ (by tn) (by tn) (by tn)]; exact hd8
  · rw [← h18]; exact hret1_16

end Rv64mc.Proof.WalkT
