/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Keep

  `MidV` kept by `Kv` (`midV_keep`): every header it reads is a value word of the frame (`VW`), every buffer
  none or below `NEXT`.

  ## Main results

  * `plW_keep`, `elist_keep`, `slice_keep`, `blv_keep`, `midV_keep`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Defs
import Rv64mc.Proof.Bus.BusBalW.Tail.Res

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BLA)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Spec.Bus

variable {env : Env} {top : Word} {M X : MachineState}

/-- Placements kept with their buffer. -/
theorem plW_keep {q : Word} {ps : List Model.PlacementRust} (h : PlW M q ps) (hl : LiveE env M q (16 * ps.length))
    (hk : Kv env top M X) : PlW X q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have kq := liveE_keeps hl hk
  have h0 := h.1
  obtain ⟨h1, h2⟩ := h.2 j hj
  have e1 : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  exact ⟨by rw [kq _ ⟨by omega, by omega⟩]; exact h1, by rw [kq _ ⟨by omega, by omega⟩]; exact h2⟩

/-- `E`s kept with their buffer. -/
theorem elist_keep {q : Word} {xs : List E} (h : EListAt M q (xs.map Model.limbs))
    (hl : LiveE env M q (16 * xs.length)) (hk : Kv env top M X) : EListAt X q (xs.map Model.limbs) :=
  h.keep (by simpa only [List.length_map, Layouts.E.byteSize] using liveE_keeps hl hk)

/-- A slice of `E`s by its two words, the words kept. -/
theorem slice_keep {p l p' l' : Word} {xs : List E} (h : SliceArgs EListAt M p l (xs.map Model.limbs))
    (hl : LiveE env M p (16 * xs.length)) (hk : Kv env top M X) (ep : p' = p) (el : l' = l) :
    SliceArgs EListAt X p' l' (xs.map Model.limbs) := by
  subst ep el; exact ⟨h.1, elist_keep h.2 hl hk⟩

set_option hygiene false in
/-- A frame value word kept: normalized to `top + c`, then `kv_get`. -/
local macro "kvw" : tactic => `(tactic| (
  (try simp only [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq,
    BitVec.add_assoc, BitVec.reduceAdd]) <;> exact kv_get hk ht (by decide)))

/-- Side `j`'s bus layout kept. -/
theorem blv_keep {j : Nat} (hj : j < 3) {lay : Model.BusLayoutRust} (h : BLV M top j lay)
    (h1 : LiveE env M (vecPtr M (BLA top j)) (16 * lay.framework.length))
    (h2 : LiveE env M (vecPtr M (BLA top j + 24#64)) (16 * lay.tables.length))
    (hk : Kv env top M X) (ht : 1152 ≤ top.toNat) :
    BLV X top j lay ∧ LiveE env X (vecPtr X (BLA top j)) (16 * lay.framework.length) ∧
      LiveE env X (vecPtr X (BLA top j + 24#64)) (16 * lay.tables.length) := by
  have ep : vecPtr X (BLA top j) = vecPtr M (BLA top j) := by
    match j, hj with
    | 0, _ => kvw
    | 1, _ => kvw
    | 2, _ => kvw
  have eq : vecPtr X (BLA top j + 24#64) = vecPtr M (BLA top j + 24#64) := by
    match j, hj with
    | 0, _ => kvw
    | 1, _ => kvw
    | 2, _ => kvw
  have el : vecLen X (BLA top j) = vecLen M (BLA top j) := by
    match j, hj with
    | 0, _ => kvw
    | 1, _ => kvw
    | 2, _ => kvw
  have e40 : X.getMem (BLA top j + 40#64) = M.getMem (BLA top j + 40#64) := by
    match j, hj with
    | 0, _ => kvw
    | 1, _ => kvw
    | 2, _ => kvw
  obtain ⟨p1, p2, l1, l2⟩ := h
  exact ⟨⟨by rw [ep]; exact plW_keep p1 h1 hk, by rw [eq]; exact plW_keep p2 h2 hk, by rw [el]; exact l1,
    by rw [e40]; exact l2⟩, by rw [ep]; exact liveE_mono h1 hk, by rw [eq]; exact liveE_mono h2 hk⟩

/-- **`MidV` kept** by `Kv`. -/
theorem midV_keep {a : Arg} {v : V1} (h : MidV env a top M v) (hk : Kv env top M X) (ht : 1152 ≤ top.toNat) :
    MidV env a top X v := by
  obtain ⟨⟨hw, hb1, hb2, ⟨hp, hpl, htv⟩, hm, hf1, hf2, hc1, hc2⟩, hcl, i1, i2, i3, i4, hbl, lw, ltv, lm, lbl⟩ :=
    h
  have hK : HeapKept env M X := ⟨hk.1, fun b hb => hk.2 b (.inl hb)⟩
  have ew : vecPtr X (top + 18446744073709550920#64) = vecPtr M (top + 18446744073709550920#64) := by kvw
  have em : vecPtr X (top + 18446744073709550944#64) = vecPtr M (top + 18446744073709550944#64) := by kvw
  have etv : X.getMem (top + 18446744073709550688#64) = M.getMem (top + 18446744073709550688#64) := by kvw
  have ept : X.getMem (top + 18446744073709550704#64) = M.getMem (top + 18446744073709550704#64) := by kvw
  refine ⟨⟨slice_keep hw lw hk ew (by kvw), by rw [← hb1]; kvw, by rw [← hb2]; kvw,
      ⟨slice_keep hp (.inr (by simpa only [Layouts.E.byteSize] using hpl)) hk ept (by kvw), by
        rw [ept]; exact hK.live hpl, slice_keep htv ltv hk etv (by kvw)⟩,
      slice_keep hm lm hk em (by kvw), by rw [← hf1]; kvw, by rw [← hf2]; kvw, by rw [← hc1]; kvw,
      by rw [← hc2]; kvw⟩,
    Tail.lvec_mv hK hcl (by kvw) (by kvw) (by kvw) fun _ hlp hA k hk' =>
      Tail.claim_keep hK (hA k hk') (ArrayAt.live_elem hlp hk'),
    by rw [← i1]; kvw, by rw [← i2]; kvw, by rw [← i3]; kvw, by rw [← i4]; kvw,
    fun j hj => (blv_keep hj (hbl j hj) (lbl j hj).1 (lbl j hj).2 hk ht).1,
    by rw [ew]; exact liveE_mono lw hk, by rw [etv]; exact liveE_mono ltv hk,
    by rw [em]; exact liveE_mono lm hk,
    fun j hj => (blv_keep hj (hbl j hj) (lbl j hj).1 (lbl j hj).2 hk ht).2⟩

end Rv64mc.Proof.Bus.BusBalW.Mid
