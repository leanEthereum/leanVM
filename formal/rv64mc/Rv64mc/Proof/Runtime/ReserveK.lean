/-
  Rv64mc.Proof.Runtime.ReserveK

  `Vec<T>::reserve` meets `ReserveSpecK` (`Spec/Runtime/VecReserveKeep.lean`): `Reserve.ok`'s proof, with the memory
  unchanged on the return without a grow (no store before it). Instance for `Vec<u8>`, the one `hash_leaf` calls.

  ## Main results

  * `ok`, `u8_ok`
-/

import Rv64mc.Proof.Runtime.Reserve
import Rv64mc.Spec.Runtime.VecReserveKeep

namespace Rv64mc.Proof.Runtime.ReserveK

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.ReserveT (reserveBody getMem_owned vecCap_eq vecLen_eq)

set_option rv_sym.heap true in
/-- **`reserve` meets `ReserveSpecK`**, with no stack beyond `do_reserve_and_handle`'s. -/
theorem ok {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {fd : Lfundef (Op Reg) Reg} (hp : p[i]? = some fd)
    {s0 : Site} {dr : Callee} {align size : Nat} (hb : fd.body = reserveBody s0 dr align size) (hdr : dr.WF p)
    (hs0 : s0.WF dr) (halign : align < 2 ^ 63) (hsize : size < 2 ^ 63) {need : Nat}
    (hDr : DoReserveSpec env p dr.idx need) : ReserveSpecK env align size p i need := by
  obtain ⟨name, addr, depth, body⟩ := fd
  simp only at hb
  subst hb
  simp only [Callee.WF] at hdr
  simp only [Site.WF] at hs0
  rv_auto hp with [Lprog.Isa.addrAt, hdr, hs0, reserveBody] using [hDr]
  all_goals
    have hlay := env.layout
    have hsz' : (BitVec.ofNat 64 size).toNat = size := by rw [BitVec.toNat_ofNat]; omega
    have hal' : (BitVec.ofNat 64 align).toNat = align := by rw [BitVec.toNat_ofNat]; omega
    have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hw : (regs .x10).toNat + 24 < 2 ^ 64 := hown.2
    have hle := hpre_15
    rw [vecCap_eq, vecLen_eq] at hle
    have hsub : (m.getMem (regs .x10) - m.getMem (regs .x10 + 16#64)).toNat =
        (m.getMem (regs .x10)).toNat - (m.getMem (regs .x10 + 16#64)).toNat := by
      rw [BitVec.toNat_sub]; omega
  -- `do_reserve_and_handle(self, len, additional, align, size)`'s precondition
  · rw [hsz']; exact hpre_10
  · rw [hal']; exact hpre_11
  · rw [hal']; exact hpre_12
  · rw [hsz']; exact hpre_13
  · rw [hsz']; exact hpre_14
  -- after the grow: the length kept, the buffer grown
  · have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    rw [vecLen_eq, vecLen_eq]
    exact getMem_owned hret1_14 hown hpre_5 (by omega) ⟨by omega, by omega⟩ fun h => by
      rcases h with h | h
      · have := congrArg BitVec.toNat h
        rw [h16, Tactic.rf, GrowOne.rvCapAt_eq] at this
        omega
      · have := congrArg BitVec.toNat h
        rw [h16, Tactic.rf, GrowOne.rvPtrAt_eq, toNat_add_ofNat (by omega)] at this
        omega
  · intro h
    rw [BitVec.lt_def, hsub] at hc
    omega
  · intro _
    rw [hsz'] at hret1_17 hret1_18
    exact ⟨hret1_16, hret1_17, hret1_18⟩
  · intro h
    rw [BitVec.lt_def, hsub] at hc
    omega
  -- no grow
  · intro h
    rw [BitVec.le_def, hsub] at hc
    omega

theorem u8_ok (L : Rv64mc.Gen.Alloc.Vec.VecU8.Reserve.Link) {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (hp : p[i]? = some (Rv64mc.Gen.Alloc.Vec.VecU8.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecK env 1 1 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

end Rv64mc.Proof.Runtime.ReserveK

/-- info: 'Rv64mc.Proof.Runtime.ReserveK.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ReserveK.ok
