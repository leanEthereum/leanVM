/-
  Rv64mc.Proof.WalkC.S9Fin

  `F691C` after `S9`'s six stores of the out-of-domain claim (`f691_stores`, template labels 678 to 688): from the
  memory `X` before them (the stack claims at the buffer, `n` of them, with room for one more) and a memory `N0` at
  which the transcript and the ghosts are known, `X` agreeing with `N0` on the heap below `N0`'s `NEXT`, at or above
  `top`, and on `walk`'s frame but the stack claims' header. The stores land at `d = ptr + 80 n`, above `N0`'s `NEXT`
  and apart from every weight's buffer (`ClaimsR`), so the transcript (`trAt_keep`), the ghosts (`frF_keepE`) and the
  earlier claims (`claimsAt_move`) are kept; the new claim is the out-of-domain one (`oodAt`, its point's header from
  `sp + 0x50`, `0x58`, `0x60` and their bounds, its value from `sp + 0x48`, `0x40`), and the two runs join
  (`ExtendDesugaredF.claimsAt_append`) into `stackClaims`.

  ## Main results

  * `owned_mono`, `f691_stores`
-/

import Rv64mc.Proof.WalkC.S9Defs
import Rv64mc.Proof.WalkB.S9
import Rv64mc.Proof.Runtime.ExtendDesugaredF.Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr fw Hdr G Agree gne)
open Rv64mc.Proof.WalkW (InvW Gh GhOk FrF RunEq Rest kOpen stackClaims lay rootA)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0)

variable {env : Env}

/-- `Owned` with `NEXT` no lower. -/
theorem owned_mono {m M : MachineState} {top a : Word} {n : Nat} (h : env.Owned m top a n)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : env.Owned M top a n := by
  unfold Env.Owned at h ⊢; omega

/-- **`F691C` after the six stores** at `d = ptr + 80 n`, from the stack claims `P` at `X` and the transcript and
    the ghosts at `N0`. -/
theorem f691_stores {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {ret top n d v0 v1 v2 v3 v4 v5 : Word}
    {regs R' : Reg → Word} {m N0 X : MachineState} {g : Gh} {q : Model.PlacementRust} {rw : Model.RingWeightRust}
    {rt : E} {cl : List LeanVM.Protocol.Verifier.ColumnClaim} {s : Model.SummaryRust} {tk : Model.TState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hC : Ctx env top regs m)
    (hRun : RunEq bc pi pf
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk)
    (hGh : GhOk bc g) (hT0 : TranscriptAt env N0 (tr top) tk) (hF0 : FrF env bc top N0 g)
    (hG0 : G env ret top regs m N0) (hAg : Agree env top N0 X)
    (hFK : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = N0.getMem b)
    (hlc : (X.getMem (top + 18446744073709550448#64)).toNat ≤ (X.getMem (top + 18446744073709550432#64)).toNat)
    (hcc : (X.getMem (top + 18446744073709550432#64)).toNat * 16 < 2 ^ 63)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hCl : ClaimsAt env X (vecPtr X (sclE top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)))
    (hlen : n.toNat = 1 + (cl.filterMap (Model.onStackRust g.layout)).length)
    (hR : ClaimsR X (vecPtr X (sclE top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout))
      fun s l => s + l ≤ d.toNat ∨ d.toNat + 80 ≤ s)
    (hd : d.toNat = (vecPtr X (sclE top)).toNat + 80 * n.toNat) (hdN : (env.next N0).toNat ≤ d.toNat)
    (hdX : d.toNat + 80 ≤ (env.next X).toNat) (hd' : d = vecPtr X (sclE top) + BitVec.ofNat 64 (80 * n.toNat))
    (hv0 : v0 = 0x8000000000000000#64) (hv1 : v1 = (X.setMem d v0).getMem (top + 18446744073709550432#64))
    (hv2 : v2 = ((X.setMem d v0).setMem (d + 8#64) v1).getMem (top + 18446744073709550440#64))
    (hv3 : v3 = (((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).getMem
      (top + 18446744073709550448#64))
    (hv4 : v4 = ((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem (d + 24#64) v3).getMem
      (top + 18446744073709550424#64))
    (hv5 : v5 = (((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem (d + 24#64) v3).setMem
      (d + 64#64) v4).getMem (top + 18446744073709550416#64))
    (hR21 : R' .x21 = vecPtr X (sclE top)) (hR22 : R' .x22 = n + 1#64) :
    F691C env bc pi pf top R' ((((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem
      (d + 24#64) v3).setMem (d + 64#64) v4).setMem (d + 72#64) v5) := by
  have hlay := env.layout
  have h12 : 1264 ≤ top.toNat := by omega
  have hdl : d.toNat + 80 < 2 ^ 64 := by have := (env.next X).isLt; omega
  have dk : ∀ k : Nat, k < 80 → (d + BitVec.ofNat 64 k).toNat = d.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have d8 := dk 8 (by omega)
  have d16 := dk 16 (by omega)
  have d24 := dk 24 (by omega)
  have d64 := dk 64 (by omega)
  have d72 := dk 72 (by omega)
  have hhe : env.heapEnd.toNat + 1264 ≤ top.toNat := by omega
  have e40 : (top + 18446744073709550416#64).toNat = top.toNat - 1200 := fw (by omega) rfl
  have e48 : (top + 18446744073709550424#64).toNat = top.toNat - 1192 := fw (by omega) rfl
  have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := fw (by omega) rfl
  have e58 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := fw (by omega) rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  set X' := (((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem
    (d + 24#64) v3).setMem (d + 64#64) v4).setMem (d + 72#64) v5 with hX'
  have hk : ∀ b : Word, (b.toNat < d.toNat ∨ d.toNat + 80 ≤ b.toNat) → X'.getMem b = X.getMem b := fun b h => by
    rw [hX', gne (by rw [d72]; omega), gne (by rw [d64]; omega), gne (by rw [d24]; omega), gne (by rw [d16]; omega),
      gne (by rw [d8]; omega), gne (by omega)]
  have g1 : v1 = X.getMem (top + 18446744073709550432#64) := by rw [hv1, gne (by omega)]
  have g2 : v2 = X.getMem (top + 18446744073709550440#64) := by
    rw [hv2, gne (by rw [d8]; omega), gne (by omega)]
  have g3 : v3 = X.getMem (top + 18446744073709550448#64) := by
    rw [hv3, gne (by rw [d16]; omega), gne (by rw [d8]; omega), gne (by omega)]
  have g4 : v4 = X.getMem (top + 18446744073709550424#64) := by
    rw [hv4, gne (by rw [d24]; omega), gne (by rw [d16]; omega), gne (by rw [d8]; omega), gne (by omega)]
  have g5 : v5 = X.getMem (top + 18446744073709550416#64) := by
    rw [hv5, gne (by rw [d64]; omega), gne (by rw [d24]; omega), gne (by rw [d16]; omega), gne (by rw [d8]; omega),
      gne (by omega)]
  have hnX' : env.next X' = env.next X := hk env.nextAddr (.inr (by omega))
  -- `X'` agrees with `N0`
  have hAg' : Agree env top N0 X' :=
    ⟨by rw [hnX']; exact hAg.next, fun b hb => (hk b (.inl (by omega))).trans (hAg.below b hb),
      fun b hb => (hk b (.inr (by omega))).trans (hAg.above b hb)⟩
  have hFK' : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X'.getMem b = N0.getMem b :=
    fun b h1 h2 => (hk b (.inr (by omega))).trans (hFK b h1 h2)
  have notH : ∀ b : Word, b.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ b.toNat → ¬ Hdr top b := fun b hb h => by
    unfold Hdr InRange at h; rw [fw (k := 152) (by omega) rfl] at h; omega
  have hB0 := hG0.1
  have hnm0 : (env.next m).toNat ≤ (env.next N0).toNat := hB0.1.1.1
  -- the ghosts
  obtain ⟨lm, hLW⟩ := hG0.2.2.1.1
  have hbc : N0.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hb := hC.bc
  have hF' : FrF env bc top X' g :=
    frF_keepE hF0 hAg' (fun b hb => hFK' b (by unfold FrWE at hb; omega) (notH b (by unfold FrWE at hb; omega)))
      h12 (by omega) hbc hb.2.1 (owned_mono hb.2.2.1 hnm0)
  -- the transcript
  have hT' : TranscriptAt env X' (tr top) tk :=
    WalkW.S2P.trAt_keep hT0 hAg' (fun b h1 h2 => hFK' b (by omega) (notH b (.inl (by omega)))) h12 hB0.2.2.2
      (owned_mono hC.pO hnm0)
  -- the earlier claims kept, the new one
  have hPl := hCl.1
  unfold Env.Live at hPl
  simp only [Layouts.StackClaim.byteSize, List.length_cons] at hPl
  have hC1 : ClaimsAt env X' (vecPtr X (sclE top))
      ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) := by
    refine claimsAt_move hCl (fun c hc _ => hk _ (.inl ?_)) ?_ (by rw [hnX']) ?_
    · have hc' : c < 80 * n.toNat := by simp only [List.length_cons] at hc; omega
      rw [toNat_add_ofNat (by omega)]; omega
    · refine claimsR_imp hR (claimsR_of_at hCl) fun s l h1 h2 b hb1 hb2 => hk b ?_
      omega
    · unfold Env.Live; rw [hnX']; simp only [Layouts.StackClaim.byteSize, List.length_cons]; omega
  have hS := hF'.2.2.2.1
  have k58 : X'.getMem (top + 18446744073709550440#64) = X.getMem (top + 18446744073709550440#64) :=
    hk _ (.inr (by omega))
  have k60 : X'.getMem (top + 18446744073709550448#64) = X.getMem (top + 18446744073709550448#64) :=
    hk _ (.inr (by omega))
  rw [k58, k60] at hS
  have hO : ClaimsAt env X' d [(.eq g.oodPoint, g.oodValue)] := by
    refine oodAt (c := X.getMem (top + 18446744073709550432#64)) (by rw [hnX']; omega) ?_ ?_ ?_ ?_ ?_ ?_ hlc hcc hS
    · rw [hX', gne (by rw [d72]; omega), gne (by rw [d64]; omega), gne (by rw [d24]; omega),
        gne (by rw [d16]; omega), gne (by rw [d8]; omega), MachineState.getMem_setMem_eq, hv0]
    · rw [hX', gne (by rw [d72, d8]; omega), gne (by rw [d64, d8]; omega), gne (by rw [d24, d8]; omega),
        gne (by rw [d16, d8]; omega), MachineState.getMem_setMem_eq, g1]
    · rw [hX', gne (by rw [d72, d16]; omega), gne (by rw [d64, d16]; omega), gne (by rw [d24, d16]; omega),
        MachineState.getMem_setMem_eq, g2]
    · rw [hX', gne (by rw [d72, d24]; omega), gne (by rw [d64, d24]; omega), MachineState.getMem_setMem_eq, g3]
    · rw [hX', gne (by rw [d72, d64]; omega), MachineState.getMem_setMem_eq, g4,
        hFK _ (by rw [e48]; omega) (notH _ (.inl (by rw [e48]; omega)))]
      exact hF0.2.2.2.2.1
    · rw [hX', MachineState.getMem_setMem_eq, g5,
        hFK _ (by rw [e40]; omega) (notH _ (.inl (by rw [e40]; omega)))]
      exact hF0.2.2.2.2.2
  have hn1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hcs : ClaimsAt env X' (vecPtr X (sclE top)) (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) := by
    have h := Runtime.ExtendDesugaredF.claimsAt_append hC1 (P := [(.eq g.oodPoint, g.oodValue)]) (by
      rw [hd'] at hO
      simp only [List.length_cons] at hO ⊢
      rw [show (cl.filterMap (Model.onStackRust g.layout)).length + 1 = n.toNat by omega]
      exact hO)
    exact h
  refine ⟨g, _, s, tk, ⟨hRun, hT'⟩, hGh, hF', ⟨q, rw, rt, cl, rfl⟩, by rw [hR21]; exact hcs, ?_⟩
  rw [hR22, hn1, hlen]
  simp [stackClaims]
  omega

end Rv64mc.Proof.WalkC
