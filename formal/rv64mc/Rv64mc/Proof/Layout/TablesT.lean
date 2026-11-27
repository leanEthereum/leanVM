/-
  Rv64mc.Proof.Layout.TablesT

  `verify::layout::tables` (function 175) is total: it returns the `Vec<Table>` of the six tables, whose buffer was
  allocated by the call, each `Table` a `Vec<E>`, a `Flushes` of `Form`s and its tag (`TablesBaseT.PostT`), writing
  besides its stack and fresh memory only `sret`'s 24 bytes. Safety only (class D).

  The entry run goes from the prologue through `flushes_keccak`, `from_elem`, `memset`, `keccak_f` and `memcpy` to the
  loop's head (`TablesT.Head.h29_of`, `pre94`); the rest is the loop (`TablesT.Loop`), the five builder rounds
  (`TablesT.Rounds`) and the copies into the buffer with the return (`TablesT.Tail`), each a part whose continuation
  is the next.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Layout.TablesT.Loop
import Rv64mc.Proof.Layout.TablesT.Rounds
import Rv64mc.Proof.Layout.TablesT.Tail
import Rv64mc.Proof.Layout.FlushesJumpT

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

set_option rv_sym.heap true in
/-- **`tables` is total**, with 928 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needF needS needC needM needI needA needB needT needD needJ needP : Nat}
    (hnK : 928 + needK ≤ need) (hnF : 928 + needF ≤ need) (hnS : 928 + needS ≤ need) (hnC : 928 + needC ≤ need)
    (hnM : 928 + needM ≤ need) (hnI : 928 + needI ≤ need) (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnT : 928 + needT ≤ need) (hnD : 928 + needD ≤ need) (hnJ : 928 + needJ ≤ need) (hnP : 928 + needP ≤ need)
    (hfk : FlushesKeccakBaseT.SpecT env p L.flushesKeccak.idx needK)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx needF)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    (hkf : Hash.KeccakFT.KeccakFSafeT env p L.keccakF.idx needC)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hsif : Runtime.Aborts env p L.sliceIndexFail.idx needI)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hfa : FlushesArithPartsT.SpecT env p L.flushesArith.idx needB)
    (hfs : FlushesSetT.SpecT env p L.flushesSet.idx needT)
    (hfd : FlushesDerefBaseT.SpecT env p L.flushesDeref.idx needD)
    (hfj : FlushesJumpT.SpecT env p L.flushesJump.idx needJ)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) : SpecT env p i need := by
  have hfk' : HoldsT env p L.flushesKeccak.idx needK (FlushesSetT.PreT env) (KPost env) FlushesSetT.OutT
      AbortStop := by unfold KPost; exact hfk
  have hfe' : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPost env) SretVecOut
      AbortStop := by unfold EPost; exact hfe
  have hms' := hms.mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim
  have hkf' := hkf.mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim
  have hmc' := hmc.mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hfa' : HoldsT env p L.flushesArith.idx needB (FlushesArithPartsT.PreT env) (BPost env)
      FlushesArithPartsT.OutT AbortStop := by unfold BPost; exact hfa
  have hfs' : HoldsT env p L.flushesSet.idx needT (FlushesSetT.PreT env) (BPost env) FlushesSetT.OutT AbortStop := by
    unfold BPost; exact hfs
  have hfd' : HoldsT env p L.flushesDeref.idx needD (FlushesDerefBaseT.PreT env) (BPost env)
      FlushesDerefBaseT.OutT AbortStop := by unfold BPost; exact hfd
  have hfj' : HoldsT env p L.flushesJump.idx needJ (FlushesSetT.PreT env) (BPost env) FlushesSetT.OutT AbortStop := by
    unfold BPost; exact hfj
  rv_autoT hp stop [94, 111] with [hL, hnK, hnF, hnS, hnC, hnM, hnI] using [hfk', hfe', hms', hkf', hmc', hsif]
  all_goals
    have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
    have htl := hpre_10.top_le
    have hlay := env.layout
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
      hret1_16 hret2_14 rfl rfl hret2_17 hret2_15 hret2_16 hret3_14 rfl rfl hret3_17 hret3_15 hret4_14 rfl hret4_16
      hret4_15
    obtain ⟨H6, n46⟩ := pre94 hpre_10 hlim hpre_9 H4 hret6_14 rfl rfl hret6_19 hret6_15
    have h55 := p55 hp hL hnA hnB hnF hnP hal' hfa' hfe' hpanic hstop hpre_3 hpre_10 hpre_9 <|
      p82 hp hL hnB hnF hfa' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p105 hp hL hnT hnF hfs' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p125 hp hL hnD hnF hfd' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p145 hp hL hnJ hnF hfj' hfe' hstop hpre_3 hpre_10 hpre_9 <|
      p165 hp hL hnM hmc' hstop hpre_3 hpre_10 hpre_9 <| p184 hp hL hnM hmc' hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
    have hHi : ∀ (a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a28 a29 a30 a31 : Word),
        Hi regs (Tactic.rf a0 a1 (top + 18446744073709550688#64) a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
          a17 a18 a19 (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26)
          (regs .x27) a28 a29 a30 a31) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 ..,
        Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
  · refine h55 _ _ _ ?_ ?_ (hHi ..) H6
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
  · obtain ⟨b1, b2, b3⟩ := buf92 V2 l2
    have e56 : vecPtr m2 (top + 18446744073709551552#64) = m2.getMem (top + 18446744073709551560#64) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    have e48 : m2.getMem (top + 18446744073709551568#64) = 92#64 := by
      rw [← l2, vecLen_eq, BitVec.add_assoc]; rfl
    rw [e56] at b1 b2 b3 P2
    have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
    refine loop hp hpre_10 hlim hpre_9 h55 25 _ _ ⟨(env.next m1).toNat, m2.getMem (top + 18446744073709551560#64),
      ?_, ?_, hHi .., H6, by omega, ?_, ?_, ?_, ?_, P2, by omega, b3⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x10, e48]; rfl
    · rw [Tactic.rf_get_x11, toNat_add_ofNat (by omega)]
    · rw [Tactic.rf_get_x9, q616]; omega

end Rv64mc.Proof.Layout.TablesT

/-- info: 'Rv64mc.Proof.Layout.TablesT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TablesT.total
