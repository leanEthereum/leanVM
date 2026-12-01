/-
  Rv64mc.Proof.Bus.BusBalT.Keep

  What `verify_bus_balance`'s parts from the second claims part on keep across calls and stores: a call's keep fact
  as `FR` over a frame range or over the heap below `NEXT` (`fr_kp`, `hp_kp`), the claims (`claimsT_keep`,
  `claimsC_keep`, and after `grow_one`, `claims_grown`), and the frame-only facts every invariant from
  instruction 182 to 364 states (`CMem`: `BL3`, the weights, `PtOk`, the values, `memory`), kept by `FR` over the
  words they read (`cmem_keep`).

  ## Main definitions

  * `CMem`

  ## Main results

  * `fr_kp`, `hp_kp`, `vecT_len`, `claimsT_keep`, `claimsC_keep`, `cmem_keep`, `claims_grown`
-/

import Rv64mc.Proof.Bus.BusBalT.Cuts
import Rv64mc.Proof.Runtime.GrowAmortized

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {top : Word} {m X Y : MachineState}

/-- **A call's keep fact as `FR`** over a frame range at or above `s` where it writes nothing. -/
theorem fr_kp {P : Word → Prop} {s : Word} {a b : Nat}
    (keep : ∀ x : Word, x.toNat < (env.next X).toNat ∨ s.toNat ≤ x.toNat → ¬ P x → Y.getMem x = X.getMem x)
    (hs : s.toNat ≤ a) (hP : ∀ x : Word, a ≤ x.toNat → x.toNat < b → ¬ P x) : FR a b X Y :=
  fun x h1 h2 => keep x (.inr (by omega)) (hP x h1 h2)

/-- **A call's keep fact over the heap below `NEXT`**, where it writes nothing. -/
theorem hp_kp {P : Word → Prop} {s : Word}
    (keep : ∀ x : Word, x.toNat < (env.next X).toNat ∨ s.toNat ≤ x.toNat → ¬ P x → Y.getMem x = X.getMem x)
    (hP : ∀ x : Word, x.toNat < (env.next X).toNat → ¬ P x) :
    ∀ x : Word, x.toNat < (env.next X).toNat → Y.getMem x = X.getMem x :=
  fun x h => keep x (.inl h) (hP x h)

/-- **A vector with a new length** at most its capacity, its capacity and pointer words kept, `NEXT` no lower. -/
theorem vecT_len {a : Word} {s : Nat} (h : VecT env X a s) (h0 : Y.getMem a = X.getMem a)
    (h8 : Y.getMem (a + 8#64) = X.getMem (a + 8#64)) (hl : (Y.getMem (a + 16#64)).toNat ≤ (X.getMem a).toNat)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : VecT env Y a s := by
  obtain ⟨hw, ⟨hw', ha, hb, hc⟩, -⟩ := h
  rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.GrowAmortized.rvPtrAt_eq] at hb
  rw [Runtime.GrowAmortized.rvCapAt_eq] at hc
  refine ⟨hw, ⟨hw', ha, ?_, ?_⟩, ?_⟩
  · rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.GrowAmortized.rvPtrAt_eq, h0, h8]; exact hb.mono hn
  · rw [Runtime.GrowAmortized.rvCapAt_eq, h0]; exact hc
  · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, h0]; exact hl

/-- **The claims kept** where their header's words and the heap below `NEXT` are, `NEXT` no lower. -/
theorem claimsT_keep {C : Word} (h : ClaimsT env X C) (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (hhd : ∀ b : Word, C.toNat ≤ b.toNat → b.toNat < C.toNat + 24 → Y.getMem b = X.getMem b)
    (hhp : ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b) : ClaimsT env Y C := by
  obtain ⟨hV, hP⟩ := h
  have hlt := Layout.FormReprT.vecT_lt hV
  have eL : vecLen Y C = vecLen X C := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hhd _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have eP : vecPtr Y C = vecPtr X C := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hhd _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  refine ⟨Layout.FormReprT.vecT_keep hV hn hhd, fun j hj => ?_⟩
  rw [eL] at hj
  rw [eP]
  have hb := Layout.FormReprT.vecT_buf hV
  have hlc := hV.2.2
  rcases hb.1 with h0 | ⟨-, hl, -⟩
  · omega
  · unfold Env.Live at hl
    have e : (vecPtr X C + BitVec.ofNat 64 (48 * j)).toNat = (vecPtr X C).toNat + 48 * j :=
      toNat_add_ofNat (by have := (env.next X).isLt; omega)
    refine Layout.FormReprT.vecT_keep (hP j hj) hn fun b h3 h4 => hhp b ?_
    rw [e] at h3 h4
    omega

/-- **`ClaimsC` kept** where the claims' header's words and the heap below `NEXT` are, `NEXT` no lower. -/
theorem claimsC_keep {C : Word} (h : ClaimsC env m X C) (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (hhd : ∀ b : Word, C.toNat ≤ b.toNat → b.toNat < C.toNat + 24 → Y.getMem b = X.getMem b)
    (hhp : ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b) : ClaimsC env m Y C := by
  have hlt := Layout.FormReprT.vecT_lt h.1.1
  have eP : vecPtr Y C = vecPtr X C := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hhd _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  exact ⟨claimsT_keep h.1 hn hhd hhp, by rw [eP]; exact h.2⟩

/-- The frame-only facts of the invariants from instruction 182 to 364: `BL3`, the weights at `sp + 0x1c8` a vector
    of sixteen `E`s, `PtOk`, the values `SlOk`, `memory` at `sp + 0x1e0`. -/
def CMem (env : Env) (top : Word) (m M : MachineState) (a : Word) : Prop :=
  BL3 env top m M a ∧ VecT env M (top + 18446744073709550920#64) 16 ∧
    vecLen M (top + 18446744073709550920#64) = 16#64 ∧ PtOk env top m M a ∧
    SlOk env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) ∧
    VecT env M (top + 18446744073709550944#64) 16

/-- **`CMem` kept** by `FR` over the words it reads (`sp + 0xa0`, `[sp + 0xd8, sp + 0xf8)`,
    `[sp + 0x120, sp + 0x1f8)`), `NEXT` no lower. -/
theorem cmem_keep {a : Word} (h : CMem env top m X a) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h1 : FR (top.toNat - 992) (top.toNat - 984) X Y) (h2 : FR (top.toNat - 936) (top.toNat - 904) X Y)
    (h3 : FR (top.toNat - 864) (top.toNat - 648) X Y) (hn : (env.next X).toNat ≤ (env.next Y).toNat) :
    CMem env top m Y a := by
  obtain ⟨hL, hW, hWl, ⟨hv, hm, hb⟩, ⟨c, hs⟩, hM⟩ := h
  have r2 : ∀ c : Word, top.toNat - 936 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 904 →
      Y.getMem (top + c) = X.getMem (top + c) := fun c ha hb => h2 _ ha hb
  have p0 := r2 18446744073709550680#64 (by tn) (by tn)
  have p1 := r2 18446744073709550704#64 (by tn) (by tn)
  have p2 := r2 18446744073709550696#64 (by tn) (by tn)
  have p3 := r2 18446744073709550688#64 (by tn) (by tn)
  have p4 := h1 (top + 18446744073709550624#64) (by tn) (by tn)
  refine ⟨bl3_keep hL (fun x ha hb => h3 x (by omega) (by omega)) hn hlim, h3.vecT hW hn (by tn) (by tn),
    by rw [h3.len (Layout.FormReprT.vecT_lt hW) (by tn) (by tn)]; exact hWl,
    ⟨by rw [p0, p1, p2]; exact hv.mono hn, by rw [p2]; exact hm, by rw [p2]; exact hb⟩,
    ⟨c, by rw [p3, p4]; exact hs.mono hn⟩, h3.vecT hM hn (by tn) (by tn)⟩

/-- **The claims after `grow_one` on a full buffer**: the claims `ClaimsT` again (each claim's point moved with the
    buffer's bytes), more capacity, the buffer allocated since. -/
theorem claims_grown {C : Word} (hCl : ClaimsT env X C)
    (hG : Grown env X Y C ((X.getMem (rvCapAt C)).toNat + 1) 48) (hR : RawVecT env Y C 48)
    (hlen : vecLen Y C = vecLen X C) (hfull : vecLen X C = vecCap X C)
    (hnx : (env.next Y).toNat ≤ env.heapEnd.toNat) :
    ClaimsT env Y C ∧ (vecCap X C).toNat + 1 ≤ (vecCap Y C).toNat ∧ (env.next X).toNat ≤ (vecPtr Y C).toNat := by
  obtain ⟨hcap, ⟨hf1, hf2⟩, hby⟩ := hG
  rw [Runtime.GrowAmortized.rvCapAt_eq] at hcap hf2 hby
  rw [Runtime.GrowAmortized.rvPtrAt_eq] at hf1 hf2 hby
  have he := env.heapEnd.isLt
  have ec : ∀ Z : MachineState, vecCap Z C = Z.getMem C := fun Z => Runtime.VecHdrT.vecCap_eq Z C
  have hlt := Layout.FormReprT.vecT_lt hCl.1
  refine ⟨⟨⟨hCl.1.1, hR, ?_⟩, fun j hj => ?_⟩, by rw [ec, ec]; exact hcap, hf1⟩
  · rw [hlen, hfull, ec, ec]; omega
  · rw [hlen] at hj
    have hb := Layout.FormReprT.vecT_buf hCl.1
    rcases hb.1 with h0 | ⟨h1, hl, ha⟩
    · omega
    unfold Env.Live at hl
    have hlc := hb.2.1
    rw [hfull, ec] at hlc hj hl
    have hd : (Y.getMem (C + 8#64)).toNat % 8 = 0 := by
      have h := hR.2.2.1
      rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.GrowAmortized.rvPtrAt_eq] at h
      rcases h with h | ⟨-, -, h⟩
      · omega
      · exact h
    have ew : (Y.getMem (C + 8#64) + BitVec.ofNat 64 (48 * j)).toNat = (Y.getMem (C + 8#64)).toNat + 48 * j :=
      toNat_add_ofNat (by omega)
    rw [Runtime.VecHdrT.vecPtr_eq Y C]
    rw [Runtime.VecHdrT.vecPtr_eq] at ha hl h1
    exact copy_vecT (n := (X.getMem C).toNat * 48) (o := 48 * j) (fun k hk => hby k hk) hd ha (by omega)
      (by omega) (by omega) (by omega) (hCl.2 j (by rw [hfull, ec]; omega))
      (.inl ⟨by rw [ew]; omega, by rw [ew]; omega⟩) (by omega)

end Rv64mc.Proof.Bus.BusBalT
