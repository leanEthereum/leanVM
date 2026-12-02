/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights

  **`try_from_fn` with `verify_layer`'s closure 4 meets `LaneWeightsC`** over any program holding its template, from
  `clmul`'s `ClmulC` and `memcpy`'s `MemcpyGH`, and the division's constant `⌈2^64 / 5⌉` in `env.data`.

  The prologue saves thirteen registers and spills the arguments (`slots`), then the loop over the 25 lanes runs from
  its head (`Hd`, label 29) by `Total.loop` with the lanes left as the measure, each lane through parts A, B and C
  (`PartA.lean` to `PartC.lean`), and past the last lane the tail (`Tail.lean`) copies the weights to the slot and
  returns.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartB
import Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartC
import Rv64mcFaithful.ProofF.Keccak.LaneWeights.Tail

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field LeanVM.Parameters
open Rv64mc.ProofF.Keccak.Callees (ClmulC)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)
open Rv64mc.GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl)

set_option rv_sym.heap true in
/-- **`try_from_fn` with `verify_layer`'s closure 4 meets `LaneWeightsC`**, with its 592 bytes of frame above
`clmul`'s and `memcpy`'s needs. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC needM : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC)
    (hM : MemcpyGH env p L.memcpy.idx needM) (hd : (L.d_c8_e5d50e4a.addr, magic) ∈ env.data)
    (hn : 592 + needC ≤ need) (hnM : 592 + needM ≤ need) : LaneWeightsC env p i need := by
  intro eqLane beta
  rw [← hL.d_c8_e5d50e4a] at hd
  have hC' := keepAbove hC
  rv_autoTH hp stop [40] with [hL] using [hC', hM]
  · exact (hpre_15.data_ok _ hd).1
  · exact (hpre_15.data_ok _ hd).2
  refine total_upd .x17 (v := magic) ?_ ?_
  · rv_mem
    rw [getMem_data hd]
    rv_staticTH
  rv_symTH hp with [hL] using [hC', hM]
  have F : Fx env p i L need needC needM top m regs eqLane beta := ⟨hp, hL, hC', hM, hn, hnM, hpre_3, hpre_14,
    hpre_15, hpre_5, hpre_2 ▸ hpre_6, ⟨⟨hpre_7, hpre_8⟩, hpre_9, hpre_2 ▸ hpre_10⟩, hpre_11⟩
  obtain ⟨hq, -⟩ := slice_facts F
  have hlen := F.len
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = 25 - j ∧ Hd env m top ret regs eqLane beta j R M)
    (fun k R M ⟨j, hkj, hH⟩ ih => partA F hH fun _ _ h1 => partB F h1 fun _ _ h2 =>
      partC F h2 (fun _ _ h3 => ih _ _ _ (by have := h3.1; omega) ⟨j + 1, rfl, h3⟩)
        (fun _ _ h3 => tail F hpre_2 hk h3)) 25 _ _ ⟨0, rfl, by decide, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show BitVec.ofNat 64 (List.map Model.limbs eqLane).length = _
    simp
  · show (regs .x11 + 8#64).toNat = _
    rw [toNat_add_ofNat (by omega)]
  · show (top + 18446744073709551120#64).toNat = _
    rw [Heap.toNat_neg (k := 496) rfl (by omega)]; omega
  refine ⟨fun q hq => ?_, fun k hk => absurd hk (Nat.not_lt_zero k), ?_, ?_, by simp⟩
  · simp only [slots, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      dsimp only <;> rv_mem <;> simp
  · rv_frameTH
  · rv_staticTH

end Rv64mc.ProofF.Keccak.LaneWeights

/-- info: 'Rv64mc.ProofF.Keccak.LaneWeights.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.LaneWeights.total
