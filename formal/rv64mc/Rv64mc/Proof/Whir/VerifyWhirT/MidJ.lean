/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidJ

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6c's first lemma: the glued claims across
  `RawVec<GluedClaim>::grow_one` (template steps 535 and 572), which moves the buffer: every element's words in the
  new block are the old block's (`Grown`'s bytes), so each element stays `GElemT` and the vector `GluedT`.

  ## Main results

  * `gElem_moved`, `gluedT_grown`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidI
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

/-- **A glued claim moved**: at `g'` in `M'`, its words those at `g` in `M`, `NEXT` no lower, in a window and
    aligned: `GElemT`. -/
theorem gElem_moved {env : Env} {M M' : MachineState} {top g g' : Word} (h : GElemT env M top g)
    (hw : InWin env g' 80) (ha : g'.toNat % 8 = 0) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Nat, c ≤ 40 → c % 8 = 0 → M'.getMem (g' + BitVec.ofNat 64 c) = M.getMem (g + BitVec.ofNat 64 c)) :
    GElemT env M' top g' := by
  obtain ⟨-, -, h1, h2⟩ := h
  have k0 : M'.getMem g' = M.getMem g := by simpa using hk 0 (by omega) (by omega)
  refine ⟨hw, ha, fun e => ?_, fun e => ?_⟩
  · rw [k0] at e
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
      hk 16 (by omega) (by omega), hk 24 (by omega) (by omega)]
    exact ownSlice_mono (h1 e) hn
  · rw [k0] at e
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl,
      hk 8 (by omega) (by omega), hk 16 (by omega) (by omega), hk 32 (by omega) (by omega), hk 40 (by omega) (by omega)]
    exact h2 e

/-- **The glued claims across a grow** of their buffer (the header at `h`), the length word kept: `GluedT`. -/
theorem gluedT_grown {env : Env} {M M' : MachineState} {top h : Word} {need : Nat} (hg : GluedT env M top h)
    (hG : Grown env M M' h need 80) (hR : RawVecT env M' h 80)
    (hl : M'.getMem (h + 16#64) = M.getMem (h + 16#64)) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hnx : (env.next M').toNat ≤ env.heapEnd.toNat) (hcap : (vecCap M h).toNat ≤ (vecCap M' h).toNat) :
    GluedT env M' top h := by
  obtain ⟨⟨hw, ⟨-, -, hb, -⟩, hlc⟩, he⟩ := hg
  obtain ⟨-, -, hb', hc'⟩ := id hR
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb hb'
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc'
  obtain ⟨-, -, hby⟩ := hG
  change ∀ k, k < (vecCap M h).toNat * 80 →
    M'.getByte (vecPtr M' h + BitVec.ofNat 64 k) = M.getByte (vecPtr M h + BitVec.ofNat 64 k) at hby
  have kL : vecLen M' h = vecLen M h := hl
  refine ⟨⟨hw, hR, by rw [kL]; omega⟩, fun k hk => ?_⟩
  rw [kL] at hk
  have hlay := env.layout
  have hkc : k < (vecCap M h).toNat := by omega
  rcases hb with hb | ⟨-, hb, ha⟩
  · omega
  rcases hb' with hb' | ⟨h0', hb', ha'⟩
  · omega
  unfold Env.Live at hb hb'
  have hw' := (BufT.inWin (.inr ⟨h0', hb', ha'⟩) hnx).resolve_left (by
    intro h0; rcases Nat.mul_eq_zero.1 h0 with h0 | h0 <;> omega)
  unfold InWin at hw'
  have e : (vecPtr M' h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M' h).toNat + 80 * k :=
    toNat_add_ofNat (by omega)
  have eo : (vecPtr M h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M h).toNat + 80 * k :=
    toNat_add_ofNat (by omega)
  refine gElem_moved (he k hk) ?_ (by rw [e]; omega) hn fun c hc hc8 => ?_
  · unfold InWin; rw [e]; omega
  · have e1 : (vecPtr M' h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c).toNat =
        (vecPtr M' h).toNat + 80 * k + c := by rw [toNat_add_ofNat (by omega), e]
    have e2 : (vecPtr M h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c).toNat =
        (vecPtr M h).toNat + 80 * k + c := by rw [toNat_add_ofNat (by omega), eo]
    refine Transcript.getMem_of_bytes (by rw [e1]; omega) (by rw [e2]; omega) fun b hb8 => ?_
    have := hby (80 * k + c + b) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
      ← BitVec.add_assoc] at this

end Rv64mc.Proof.Whir.VerifyWhirT
