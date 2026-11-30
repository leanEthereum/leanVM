/-
  Rv64mc.Proof.Bus.GkrBV.Tail

  The layer's tail of `verify_gkr_grand_products` (`GkrB.tl_okB`) with the values' length: from the values collected
  with `x23 = 3` (`GkrBV.TInvB`) to the loop's head or the `Ok` with `x23 = 3` (`GkrBV.OInvB`); `x23` is kept by
  `concat` (a saved register).

  ## Main results

  * `tl_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Tail
import Rv64mc.Proof.Bus.GkrBV.Fin

namespace Rv64mc.Proof.Bus.GkrBV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM VecOk FKeep TInv HInv SlOk CcPre CcPost frs vecT_of vecOk_of base_frame
  fkeep_of bs_slot next_slot tr_low)
open Rv64mc.Proof.Bus.GkrB
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option rv_sym.heap true in
/-- **The layer's tail** (instruction 378) with no abort: the new point, then the loop's head with `layer` less the
    step, or the `Ok`. -/
theorem tl_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 416 + needC ≤ need)
    (hcc : CcW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat)
    (hH : ∀ R M, HInvB env ret top regs m (layer - (2#64 - (layer &&& 1#64))) R M →
      Runtime.WinB.Placed env M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h9, hl0, h18, h19, hB, h30, h68, hVc, hVy, hVv⟩, hLX, hxl, hyl⟩, h23n⟩
  have h23 : R .x23 = 3#64 := BitVec.eq_of_toNat_eq h23n
  rw [h23] at hVv
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hcc' := cc_sealedB (ret := ret) hcc hC.tO hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = 3#64 := ⟨h2, h8, h9, h18, h19, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hfit := lx_fit hLX hl0
  have hsub := sub_step hl0
  have hst := step_mem (layer := layer)
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hVy (And.intro hVv
    (And.intro hLX (And.intro hxl hyl))))))))
  clear hB h2 h8 h9 h18 h19 h30 h68 hVc hVy hVv hLX hxl hyl h23 h23n
  rv_introT hR
  rv_symT hp stop [162, 814] with [hL, hlim] using [hcc']
  · obtain ⟨hB, -, -, hVc, hVy, -, hLX, hxl, hyl⟩ := hX.down
    unfold CcPreB CcPre
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_, by bmf; exact hB⟩, ?_⟩
    · rdf; exact hVy.mono (by nxf; exact le_refl _)
    · rdf; exact hVc.mono (by nxf; exact le_refl _)
    · nxf; rdf
      exact fit_cc hLX.1 hfit (by rw [hyl]; omega) (by omega)
  all_goals
    unfold CcPostB CcPost at hret1_16
    obtain ⟨⟨b1, f1, hP⟩, hnb, hlen, htg⟩ := hret1_16
    obtain ⟨hB, h30, h68, -, -, hVv, hLX, hxl, hyl⟩ := hX.down
    have hn1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hn1 hnb
    simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at hlen hnb
    simp (disch := decide) only [tag_slot hC.tO hB hlim] at htg
    rw [hyl] at hlen hnb
    have hyb : (2#64 - (layer &&& 1#64)).toNat ≤ 2 := by omega
  · rw [h68] at hc
    refine hH _ _ ⟨⟨rfl, rfl, by show layer - M.getMem _ = _; rw [h68], rfl, rfl, rfl, hc, b1, ?_,
      ⟨_, hVv.mono hn1⟩, ⟨_, hP⟩⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact h30
    · exact hLX.2.2.1
    · rw [htg]; exact hLX.2.1
    · rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact hLX.2.2.1
    · show (MachineState.getMem m1 (top + 18446744073709551400#64)).toNat + _ = _
      rw [hlen]; omega
    · exact lx_next hLX.2.2.2 (cc_next hLX.1 hnb hyb (by omega)) (by omega)
    · show Runtime.WinB.Placed env m1 (MachineState.getMem m1 (top + 18446744073709551392#64))
        (16 * (MachineState.getMem m1 (top + 18446744073709551400#64)).toNat)
      obtain ⟨hb, hl, -⟩ := hP
      rcases hb with h0 | ⟨-, hlv, -⟩
      · omega
      · unfold Env.Live at hlv
        exact .inl (by omega)
  · rw [h68] at hc
    rw [hc] at hsub
    have ht : MachineState.getMem m1 (regs .x12) = 0#64 := by rw [htg]; exact hLX.2.1
    have hl : (MachineState.getMem m1 (top + 18446744073709551400#64)).toNat = dN regs := by
      rw [hlen]; simp only [BitVec.toNat_ofNat] at hsub; omega
    exact okr_okB env p i L hp hstk (by omega) hW hC hfin _ _ ⟨⟨⟨rfl, rfl, b1, hP, hVv.mono hn1⟩, ht, hl⟩, rfl⟩

end Rv64mc.Proof.Bus.GkrBV

/-- info: 'Rv64mc.Proof.Bus.GkrBV.tl_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.tl_okB
