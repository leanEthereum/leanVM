/-
  Rv64mc.Proof.WalkT.KeepG

  What carries `G` (the memory part of `K`, `LayS` and `W3`) from a memory `M0` to a memory that changes only the
  stack claims' header (`Hdr`), the stack below `sp`, what was allocated since and `NEXT` (`G.keep`): `I665`'s
  memory `M0` and its frame, which `S8` establishes and `S9` carries across `grow_one` and the claim's stores.

  ## Main results

  * `busForms_keep`, `G.keep`
-/

import Rv64mc.Proof.WalkT.Keep
import Rv64mc.Proof.Whir.VerifyWhirT.Defs

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf vecT_keep FormsT.keep_below)
open Rv64mc.Proof.Bus.TableSumcheckT (BusFormsT)

variable {env : Env}

/-- **The bus forms kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem busForms_keep {M X : MachineState} {q : Word} {n : Nat} (h : BusFormsT env M q n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : BusFormsT env X q n := by
  obtain ⟨h0, hi⟩ := h
  refine ⟨h0.imp id fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩, fun i hi' => ?_⟩
  obtain ⟨hv, hf⟩ := hi i hi'
  have hnl := (env.next M).isLt
  have hq : (q + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ (env.next M).toNat := by
    rcases h0 with h0 | ⟨-, -, hle⟩
    · omega
    · rw [toNat_add_ofNat (by omega)]; omega
  set a := q + BitVec.ofNat 64 (24 * i)
  have hlt := vecT_lt hv
  have ep : vecPtr X a = vecPtr M a := hk _ (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
  have el : vecLen X a = vecLen M a := hk _ (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
  refine ⟨vecT_keep hv hn fun b _ h2 => hk b (by omega), ?_⟩
  rw [ep, el]
  refine FormsT.keep_below hf ?_ hn hk
  rcases (vecT_buf hv).1 with h | ⟨-, hL, -⟩
  · exact .inl h
  · unfold Env.Live at hL; exact .inr (by omega)

/-- **`G` kept** by a memory that changes from `M0` only the stack claims' header, the stack below `sp`, what was
    allocated since and `NEXT`, with the code kept and the static data in place. -/
theorem G.keep {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hG : G env ret top regs m M0)
    (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code) (hst : env.Static X) :
    G env ret top regs m X := by
  have hlay := env.layout
  obtain ⟨⟨hM, hT, hO, h328⟩, hP, ⟨⟨lm, hLay⟩, hs1, hs2⟩, hW1, hW2, hW3, hW4, hW5⟩ := hG
  have hnx : (env.next M0).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M0).toNat := hM.1.1
  have hnX : (env.next M0).toNat ≤ (env.next X).toNat := hf.1
  have esp : (sp top).toNat = top.toNat - 1264 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have etr : (tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have nH : ∀ b : Word, Hdr top b → top.toNat - 152 ≤ b.toNat ∧ b.toNat < top.toNat - 128 := fun b h => by
    unfold Hdr InRange at h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega
  have kb : ∀ b : Word, b.toNat < (env.next M0).toNat → X.getMem b = M0.getMem b := fun b hb =>
    hf.getMem_below_next hnx hb fun h => by have := nH b h; omega
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M0.getMem b := fun b h1 h2 =>
    hf.getMem_above (by omega) (by omega) h2
  have kw : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → b.toNat < top.toNat - 152 → X.getMem b = M0.getMem b :=
    fun b h1 h2 => ka b h1 fun h => by have := nH b h; omega
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  have hpO2 := hpO.2
  have nq : ∀ k, k + 8 ≤ 48 → ¬ Hdr top (regs .x13 + BitVec.ofNat 64 k) := fun k hk h => by
    have := nH _ h
    rw [toNat_add_ofNat (by omega)] at this
    rcases hpO.1 with h1 | h1 <;> omega
  have hq : ∀ k, k + 8 ≤ 48 →
      X.getMem (regs .x13 + BitVec.ofNat 64 k) = M0.getMem (regs .x13 + BitVec.ofNat 64 k) := fun k hk => by
    have e := toNat_add_ofNat (a := regs .x13) (k := k) (by omega)
    rcases hpO.1 with h | h
    · exact kb _ (by omega)
    · exact ka _ (by omega) (nq k hk)
  obtain ⟨hT', hO', h328'⟩ := hT.frame hO hf hnx (by omega)
    (fun k hk h => by
      have := nH _ h
      rw [toNat_add_ofNat (by omega), etr] at this
      omega)
    (fun k hk => by rw [h328]; exact nq k (by omega))
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2a8 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e68 : (top + 18446744073709550456#64).toNat = top.toNat - 1160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e58 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e78 : (top + 18446744073709550472#64).toNat = top.toNat - 1144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e80 : (top + 18446744073709550480#64).toNat = top.toNat - 1136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have k2a8 := kw _ (by rw [e2a8]; omega) (by rw [e2a8]; omega)
  have k68 := kw _ (by rw [e68]; omega) (by rw [e68]; omega)
  have k50 := kw _ (by rw [e50]; omega) (by rw [e50]; omega)
  have k58 := kw _ (by rw [e58]; omega) (by rw [e58]; omega)
  have k60 := kw _ (by rw [e60]; omega) (by rw [e60]; omega)
  have k78 := kw _ (by rw [e78]; omega) (by rw [e78]; omega)
  have k80 := kw _ (by rw [e80]; omega) (by rw [e80]; omega)
  refine ⟨⟨(hM.call_at (K := 104) (F := 1264) slots (by omega) hlim esp hf
      (fun a ha => by have := nH a ha; omega)
      (fun a ha hna => ka a (by have := BitVec.le_def.1 ha; omega) hna) hc hst).1, hT', hO', h328'.trans h328⟩,
    Whir.VerifyWhirT.openings_keep hP kb (hq 32 (by omega)) (hq 40 (by omega)) hnX,
    ⟨⟨lm, hLay.keep hnX kb (fun b h1 h2 => kw b (by omega) (by omega)) (by omega)⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k2a8]; exact hs1
  · rw [k2a8]; exact hs2
  · rw [k68]; exact hW1
  · rw [k68]; exact hW2
  · rw [k50, k58, k60]; exact hW3.mono hnX
  · rw [k78, k80]; exact busForms_keep hW4 hnX kb
  · rw [k78, k80]; exact hW5.mono hnX

end Rv64mc.Proof.WalkT
