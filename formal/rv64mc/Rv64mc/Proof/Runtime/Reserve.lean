/-
  Rv64mc.Proof.Runtime.Reserve

  `Vec<T>::reserve(&mut self, additional)` meets `ReserveSpec` (`Spec/Runtime/VecReserve.lean`) for every `T` the
  image keeps, from `do_reserve_and_handle`'s partial contract (`DoReserveSpec`): it reads the capacity and the length,
  returns when the spare capacity holds `additional`, and otherwise tail-calls
  `do_reserve_and_handle(self, len, additional, align, size)`. One proof over the body with `T`'s alignment and size
  as parameters (`ReserveT.reserveBody`, which the total proof shares); each instance is its template's equation by
  `rfl`.

  ## Main results

  * `ok`; `e_ok`, `form_ok`, `optionE_ok`, `busBlock_ok`, `k_ok`, `u8_ok`, `usize_ok`
-/

import Rv64mc.Proof.Runtime.ReserveT

namespace Rv64mc.Proof.Runtime.Reserve

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.ReserveT (reserveBody getMem_owned vecCap_eq vecLen_eq)

set_option rv_sym.heap true in
/-- **`reserve` meets `ReserveSpec`**, with no stack beyond `do_reserve_and_handle`'s. -/
theorem ok {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {fd : Lfundef (Op Reg) Reg} (hp : p[i]? = some fd)
    {s0 : Site} {dr : Callee} {align size : Nat} (hb : fd.body = reserveBody s0 dr align size) (hdr : dr.WF p)
    (hs0 : s0.WF dr) (halign : align < 2 ^ 63) (hsize : size < 2 ^ 63) {need : Nat}
    (hDr : DoReserveSpec env p dr.idx need) : ReserveSpec env align size p i need := by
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
  -- no grow
  · intro h
    rw [BitVec.le_def, hsub] at hc
    omega


/-! ## The instances -/

section Instances

open Rv64mc.Gen.Alloc.Vec

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

theorem e_ok (L : VecE.Reserve.Link) (hp : p[i]? = some (VecE.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 8 16 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

theorem form_ok (L : VecForm.Reserve.Link) (hp : p[i]? = some (VecForm.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 8 24 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

theorem optionE_ok (L : VecOptionE.Reserve.Link) (hp : p[i]? = some (VecOptionE.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 8 24 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

theorem busBlock_ok (L : VecBusBlock.Reserve.Link) (hp : p[i]? = some (VecBusBlock.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 8 48 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

theorem k_ok (L : VecK.Reserve.Link) (hp : p[i]? = some (VecK.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 8 8 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

theorem u8_ok (L : VecU8.Reserve.Link) (hp : p[i]? = some (VecU8.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 1 1 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

theorem usize_ok (L : VecUsize.Reserve.Link) (hp : p[i]? = some (VecUsize.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpec env p L.doReserveAndHandleGlobal.idx need) : ReserveSpec env 8 8 p i need :=
  ok hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) hDr

end Instances

end Rv64mc.Proof.Runtime.Reserve

/-- info: 'Rv64mc.Proof.Runtime.Reserve.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.Reserve.ok
