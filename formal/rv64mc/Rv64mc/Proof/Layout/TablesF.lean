/-
  Rv64mc.Proof.Layout.TablesF

  `verify::layout::tables` (function 175) returns `Model.tablesRust` (`totalF`, `PostF` in `TablesCopyF`): `TablesT`'s
  run with values. The entry runs `flushes_keccak` by its functional contract, `from_elem` by its own (92 pairs
  `(0, 0)`), `memset` by its total and partial contracts together (the state's 200 bytes zero), `keccak_f` by its
  total and partial contracts together at the zero state (`outW`), `memcpy` of the state to `top - 616`, to the loop
  (`TablesLoopF.loopF`, from `padW 0`), whose exit enters the rounds (`TablesRoundsF`) and the copies
  (`TablesTailF`). The builders are taken by their robust functional contracts (`FlushesRobust.SpecR`), which
  `tables` needs: `FlushesIn` alone is not kept by the copies into the block allocated before the builders run.

  ## Main results

  * `totalF`
-/

import Rv64mc.Proof.Layout.TablesT
import Rv64mc.Proof.Layout.TablesHeadF
import Rv64mc.Proof.Layout.TablesTailF
import Rv64mc.Proof.Layout.FlushesArithF
import Rv64mc.Proof.Layout.FlushesSetF
import Rv64mc.Proof.Layout.FlushesDerefF
import Rv64mc.Proof.Layout.FlushesJumpF

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.FlushesRobust (SpecR)
open Rv64mc.Proof.Layout.TablesVals (outW)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **`tables` returns `Model.tablesRust`**, given its builders' robust functional contracts. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needK needF needS needC needM needI needA needB needT needD needJ needP : Nat}
    (hnK : 928 + needK ≤ need) (hnF : 928 + needF ≤ need) (hnS : 928 + needS ≤ need) (hnC : 928 + needC ≤ need)
    (hnM : 928 + needM ≤ need) (hnI : 928 + needI ≤ need) (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnT : 928 + needT ≤ need) (hnD : 928 + needD ≤ need) (hnJ : 928 + needJ ≤ need) (hnP : 928 + needP ≤ need)
    (hfk : FlushesKeccakF.SpecF env p L.flushesKeccak.idx needK)
    (hfe : Runtime.FromElemEW.FnT env p L.fromElemGlobal.idx needF)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    (hmsO : MemsetSpecO env p L.memset.idx needS)
    (hkf : Hash.KeccakFT.KeccakFSafeT env p L.keccakF.idx needC)
    (hkfS : Spec.Hash.KeccakF.spec env p L.keccakF.idx needC)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hsif : Runtime.Aborts env p L.sliceIndexFail.idx needI)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hfa : SpecR env (FlushesArithPartsT.PreT env) (FlushesArithF.PostF env) FlushesArithPartsT.OutT flA p
      L.flushesArith.idx needB)
    (hfs : SpecR env (FlushesSetT.PreT env) (FlushesSetF.PostF env) FlushesSetT.OutT (flC Model.flushesSetRust) p
      L.flushesSet.idx needT)
    (hfd : SpecR env (FlushesDerefBaseT.PreT env) (FlushesDerefF.PostF env) FlushesDerefBaseT.OutT
      (flC Model.flushesDerefRust) p L.flushesDeref.idx needD)
    (hfj : SpecR env (FlushesSetT.PreT env) (FlushesJumpF.PostF env) FlushesSetT.OutT (flC Model.flushesJumpRust) p
      L.flushesJump.idx needJ)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) : SpecF env p i need := by
  have hfk' : HoldsT env p L.flushesKeccak.idx needK (FlushesSetT.PreT env) (KPostF env) FlushesSetT.OutT
      AbortStop := by unfold KPostF; exact hfk
  have hfe' : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPostV env) SretVecOut
      AbortStop := Isa.TContract.mono hfe (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold EPostV EPost EVal; exact hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst
  have hms' : HoldsT env p L.memset.idx needS
      (fun regs m => Runtime.MemsetT.MemsetPreT env regs m ∧
        (SetPre regs m ∧ ((regs .x12).toNat = 0 ∨ env.Owned m (regs .x2) (regs .x10) (regs .x12).toNat)))
      MPostV CopyOut AbortStop := by
    unfold MPostV; exact (hms.of_holds hmsO).mono_stop fun _ _ _ _ _ h => h.elim
  have hkf' : HoldsT env p L.keccakF.idx needC
      (fun regs m => Hash.KeccakFT.KeccakPreT env regs m ∧ Spec.Hash.KeccakF.Pre env (List.replicate 25 0#64) regs m)
      CPostV Spec.Hash.KeccakF.Out AbortStop := by
    unfold CPostV; exact (hkf.of_holds (hkfS _)).mono_stop fun _ _ _ _ _ h => h.elim
  have hmc' := hmc.mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hfa' : HoldsT env p L.flushesArith.idx needB (FlushesArithPartsT.PreT env) (BPostR env flA)
      FlushesArithPartsT.OutT AbortStop := Isa.TContract.mono hfa (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold BPostR BPost; exact ⟨hq.1.1, hq.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst
  have hfs' : HoldsT env p L.flushesSet.idx needT (FlushesSetT.PreT env) (BPostR env (flC Model.flushesSetRust))
      FlushesSetT.OutT AbortStop := Isa.TContract.mono hfs (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold BPostR BPost; exact ⟨hq.1.1, hq.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst
  have hfd' : HoldsT env p L.flushesDeref.idx needD (FlushesDerefBaseT.PreT env)
      (BPostR env (flC Model.flushesDerefRust)) FlushesDerefBaseT.OutT AbortStop :=
    Isa.TContract.mono hfd (fun _ _ _ _ hp => hp)
      (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold BPostR BPost; exact ⟨hq.1.1, hq.2⟩⟩, hc⟩)
      fun _ _ _ _ _ _ _ hst => hst
  have hfj' : HoldsT env p L.flushesJump.idx needJ (FlushesSetT.PreT env) (BPostR env (flC Model.flushesJumpRust))
      FlushesSetT.OutT AbortStop := Isa.TContract.mono hfj (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold BPostR BPost; exact ⟨hq.1.1, hq.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst
  rv_autoT hp stop [94, 111] with [hL, hnK, hnF, hnS, hnC, hnM, hnI] using [hfk', hfe', hms', hkf', hmc', hsif]
  all_goals
    have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
    have htl := hpre_10.top_le
    have hlay := env.layout
  · exact zero_state (by omega) htl hpre_9 rfl rfl rfl hret3_16
  · have hna := hpre_10.nextAddr_ge
    have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
    have q848 := top_sub (top := top) (c := 18446744073709550768#64) (k := 848) rfl (by omega)
    have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
    rw [show (200#64 : Word).toNat = 200 from rfl]
    exact .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega), inWindow_iff.2 (.inr ⟨by omega, by omega⟩),
      .inr (by omega)⟩
  all_goals
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨H4, V2, l2, P2, n24⟩ := h29_of hpre_10 hlim hpre_9 hpre_4 hpre_5 hret1_14 rfl hret1_17 hret1_15
      (kpost_of hret1_16) hret2_14 rfl rfl hret2_17 hret2_15 (epostV hret2_16).1 hret3_14 rfl rfl hret3_17 hret3_15
      hret4_14 rfl hret4_17 hret4_15
    have e48 : m2.getMem (top + 18446744073709551568#64) = 92#64 := by
      rw [← l2, vecLen_eq, BitVec.add_assoc]; rfl
  · exfalso
    rw [e48] at hc
    exact absurd hc (by decide)
  · obtain ⟨H6, n46⟩ := pre94 hpre_10 hlim hpre_9 H4 hret6_14 rfl rfl hret6_19 hret6_15
    have h55 := p55F (N0 := (env.next m1).toNat) hp hL hnA hnB hnF hnP hal' hfa' hfe' hpanic hstop hpre_3 hpre_10
      hpre_9 <|
      p82F hp hL hnB hnF hfa' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p105F hp hL hnT hnF hfs' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p125F hp hL hnD hnF hfd' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p145F hp hL hnJ hnF hfj' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p165F hp hL hnM hmc' hstop hpre_3 hpre_10 hpre_9 <| p184F hp hL hnM hmc' hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
    have hHi : ∀ (a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a28 a29 a30 a31 : Word),
        Hi regs (Tactic.rf a0 a1 (top + 18446744073709550688#64) a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
          a17 a18 a19 (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26)
          (regs .x27) a28 a29 a30 a31) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 ..,
        Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    have kc := kept_cp htl hlim hpre_9 hret2_14.2.1 hret3_14 rfl rfl hret4_14 rfl hret6_14 rfl rfl
    have hKV := head_valsF hpre_10 hlim hret2_14 rfl hret1_16 rfl rfl rfl hret2_16 kc
    have hWs := state_copy (by omega) htl hpre_9 hret6_17 (kf_state rfl hret4_16)
    have hp64 := ptr64_kept (by omega) kc
    obtain ⟨b1, b2, b3⟩ := buf92 V2 l2
    have e56 : vecPtr m2 (top + 18446744073709551552#64) = m2.getMem (top + 18446744073709551560#64) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    rw [e56] at b1 b2 b3 P2 hp64
    have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
    refine loopF hp hpre_10 hlim hpre_9 h55 25 _ _ ⟨⟨(env.next m1).toNat, m2.getMem (top + 18446744073709551560#64),
      ?_, ?_, hHi .., H6, by omega, ?_, ?_, ?_, ?_, P2, by omega, b3⟩, hWs, hKV, ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x10, e48]; rfl
    · rw [Tactic.rf_get_x11, toNat_add_ofNat (by omega)]
    · rw [Tactic.rf_get_x9, q616]; omega
    · rw [Tactic.rf_get_x10, e48, hp64]; rfl

end Rv64mc.Proof.Layout.TablesT

/-- info: 'Rv64mc.Proof.Layout.TablesT.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TablesT.totalF
