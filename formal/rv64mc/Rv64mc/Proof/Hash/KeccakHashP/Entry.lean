/-
  Rv64mc.Proof.Hash.KeccakHashP.Entry

  **`keccak_hash` against its corrected contract** (`ok : Spec.Hash.KeccakHash.specS`), over `memcpy`'s and
  `memset`'s partial contracts and the `NEXT`-keeping contracts of `xor_block` and `keccak_f`, `NEXT`'s address a
  multiple of 8: the prologue, the state zeroed by `memset` (`St bs 0`), the full blocks' bytes computed, then the
  block loop (`loop_ok`) or, with fewer than 136 bytes, the last block (`tail_ok`). The data is read only when
  nonempty, so the proof gives the contract that asks its placement only then (`okE : KeccakHash.specE`).

  ## Main results

  * `okE`, `ok`
-/

import Rv64mc.Proof.Hash.KeccakHashP.Loop
import Rv64mc.Spec.Hash.DigestEmpty
import Rv64mc.Proof.Transcript.SpongeNewT

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves full full_toNat state_out')
open Rv64mc.Proof.Runtime.KeepsNext (memcpy_keepsNext memset_keepsNext)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

set_option rv_sym.heap true in
/-- **`keccak_hash` keeps its corrected contract, empty data anywhere**, with its `0x180`-byte frame and its
    callees' stack. -/
theorem okE (hn : env.nextAddr.toNat % 8 = 0) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needC : Nat}
    (hcpy : MemcpySpec env p L.memcpy.idx needC) (hset : MemsetSpecO env p L.memset.idx needC)
    (hxb : XorBlock.specRN env p L.xorBlock.idx needC) (hkf : KeccakF.specN env p L.keccakF.idx needC) :
    KeccakHash.specE env p i (0x180 + needC) := by
  intro bs
  have hcpy' := memcpy_keepsNext hn hcpy
  have hset' := memset_keepsNext hn hset
  rv_auto hp stop [58, 78] with [hL] using [hset']
  all_goals
    have F : FxK env needC bs top regs m := ⟨hpre_2, by omega, hpre_11, ⟨hpre_2 ▸ hpre_6, hpre_7⟩, hpre_8, hpre_9,
      hpre_10.imp List.length_eq_zero_iff.2 (hpre_2 ▸ ·), hpre_4, hpre_5, hn⟩
    have C : CtxK env p i L needC G n Q bs ret top rest regs m := ⟨hp, hL, hcpy', hset', hxb, hkf, F, hk⟩
    have hns : env.next (saves m top ret regs) = env.next m := by
      unfold saves
      repeat refine Env.next_setMem_stack_trans ?_ ?_
      · rfl
      all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hM : MemInvK env ret top regs m m1 := MemInvK.call (by omega) (by omega)
      (MemInvK.prologue (ret := ret) hpre_4 hpre_5 (by omega) (by omega)) hret1_14
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (fun a ha => state_out' hpre_11 hpre_3 rfl rfl ha)
      hret1_15 (hret1_19.trans hns.symm)
    have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hz : WordsAt m1 (top + 18446744073709551232#64) (St bs 0) := by
      refine ⟨by rw [length_St, hsp]; omega, fun k hk => ?_⟩
      rw [length_St] at hk
      show _ = (List.replicate 25 (0 : Word))[k]
      rw [List.getElem_replicate]
      have hA : (top + 18446744073709551232#64 + BitVec.ofNat 64 (8 * k)).toNat = top.toNat - 384 + 8 * k := by
        rw [toNat_add_lt (by omega), hsp]
      refine Transcript.SpongeNewT.getMem_zero_of_bytes (by rw [hA]; omega) fun t ht => ?_
      have e : top + 18446744073709551232#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t =
          top + 18446744073709551232#64 + BitVec.ofNat 64 (8 * k + t) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_lt (by rw [hA]; omega), hA, toNat_add_lt (by omega), hsp]; omega
      rw [e, hret1_17 _ (by simp only [BitVec.toNat_ofNat]; omega)]
      rfl
    have hbl := hpre_9.1
    have hlenN : (regs .x12).toNat = bs.length := by rw [hpre_8, BitVec.toNat_ofNat]; omega
    have hfull : (full (BitVec.ofNat 64 bs.length)).toNat = 136 * (bs.length / 136) := by
      have := full_toNat (BitVec.ofNat 64 bs.length)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  · have hq := BitVec.lt_def.1 hc
    rw [show (136#64 : Word).toNat = 136 from rfl, BitVec.toNat_ofNat] at hq
    refine tail_ok C ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM, ?wds⟩
    case wds => rw [show bs.length / 136 = 0 by omega]; exact hz
    all_goals first | (rw [hpre_8]; rfl) | rv_close
  · have hq := BitVec.le_def.1 hc
    rw [show (136#64 : Word).toNat = 136 from rfl, BitVec.toNat_ofNat] at hq
    refine loop_ok C (bs.length / 136) _ _
      ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM, ?wds, ?h20, by omega, le_rfl, ?h11⟩
    case wds => rw [Nat.sub_self]; exact hz
    case h20 => rw [Tactic.rf_get_x20]; exact hfull
    case h11 => rw [Tactic.rf_get_x11]; omega
    all_goals first | (rw [hpre_8]; rfl) | rv_close

/-- **`keccak_hash` keeps its corrected contract**, with its `0x180`-byte frame and its callees' stack. -/
theorem ok (hn : env.nextAddr.toNat % 8 = 0) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needC : Nat}
    (hcpy : MemcpySpec env p L.memcpy.idx needC) (hset : MemsetSpecO env p L.memset.idx needC)
    (hxb : XorBlock.specRN env p L.xorBlock.idx needC) (hkf : KeccakF.specN env p L.keccakF.idx needC) :
    KeccakHash.specS env p i (0x180 + needC) :=
  KeccakHash.specS_of_specE (okE hn hp hL hcpy hset hxb hkf)

end Rv64mc.Proof.Hash.KeccakHashP

/-- info: 'Rv64mc.Proof.Hash.KeccakHashP.okE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Hash.KeccakHashP.okE

/-- info: 'Rv64mc.Proof.Hash.KeccakHashP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Hash.KeccakHashP.ok
