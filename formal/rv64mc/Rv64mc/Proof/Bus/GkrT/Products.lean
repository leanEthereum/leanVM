/-
  Rv64mc.Proof.Bus.GkrT.Products

  The children's products in `verify_gkr_grand_products` (instructions 202 to 287): the residual's and the
  collection's niche checks, then, unless the transcript replays (`checked`, the byte at `transcript + 0x160`),
  `alloc(16 k)` and its header at `sp + 0x88`, `reserve(k)` (no growth: the capacity is `k`), the products' loop,
  `poly_eval` and the comparison with the claim. This module holds the sealed contract of `reserve` (`rs_sealed`)
  and the state after the products (`GInv`); the part itself is unfinished (`campaign/wip/GkrProducts.lean`).

  ## Main definitions

  * `RsPre`, `RsPost`, `GInv`

  ## Main results

  * `rs_sealed`
-/

import Rv64mc.Proof.Bus.GkrT.Children
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Field.EMulT

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `reserve`'s arguments, sealed: the stack pointer, the header `sp + 0x88` holding `(k, buffer, 0)` with the
    buffer `BufT`, the additional `k`; `BaseM`. -/
@[irreducible] def RsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = top + 18446744073709551336#64 ∧ r .x11 = BitVec.ofNat 64 k ∧
    M'.getMem (top + 18446744073709551336#64) = BitVec.ofNat 64 k ∧ M'.getMem (top + 18446744073709551352#64) = 0#64 ∧
    BufT env M' (BitVec.ofNat 64 k) (M'.getMem (top + 18446744073709551344#64)) 16 ∧ k ≤ 3 ∧
    BaseM env ret top regs m M'

/-- After `reserve`, sealed: `BaseM`, the frame but the header's capacity and pointer kept, the function's heap
    kept, the header's three words kept. -/
@[irreducible] def RsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 280) (top.toNat - 264) M' m' ∧ HKeep env m M' m' ∧
    m'.getMem (top + 18446744073709551336#64) = M'.getMem (top + 18446744073709551336#64) ∧
    m'.getMem (top + 18446744073709551344#64) = M'.getMem (top + 18446744073709551344#64)

/-- **`reserve`'s contract at its call**, from `RsPre` to `RsPost`. -/
theorem rs_sealed {p : Lprog (Op Reg) Reg} {j needR : Nat} (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p j needR)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (k : Nat) :
    HoldsT env p j needR (RsPre env ret top regs m k) (RsPost env ret top regs m) GrowOut (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have ec : rvCapAt (top + 18446744073709551336#64) = top + 18446744073709551336#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709551336#64) = top + 18446744073709551344#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709551336#64 + 16#64 = top + 18446744073709551352#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709551336#64 + 8#64 = top + 18446744073709551344#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, hb, hk, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 24) (by omega)
      (by omega)
    have hc3 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    unfold ReservePre GrowPre
    rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have hk64 : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
    have own16 : env.Owned M' (top + 18446744073709551200#64) (top + 18446744073709551336#64) 16 :=
      ⟨ho.1.imp (fun h => by omega) id, by have := ho.2; omega⟩
    have hvt := vecT_of hw (by rw [hsl]; omega) h0 (by rw [ep8]) (by rw [el, h16])
      (⟨hb, by simp, by rw [hc3]; omega⟩ : VecOk env M' _ _ _)
    rw [h24, h16']
    simp only [BitVec.toNat_ofNat, hk64]
    refine ⟨⟨ho, ⟨own16, by decide, by decide, by decide, ?_, by omega⟩, by simp⟩, hvt⟩
    rcases hb with hb | hb
    · exact .inl (by rw [← hc3]; exact hb)
    · exact .inr (by rw [← hk64]; exact hb.2.1)
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, -, hk, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RsPost
    obtain ⟨⟨-, hkp, -⟩, -⟩ := hP
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    have hc3 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    obtain ⟨k1, k2⟩ := hkp (by rw [hc3]; simp)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have ho : ∀ a, GrowOut r M' a → top.toNat - 280 ≤ a.toNat ∧ a.toNat < top.toNat - 264 := fun a h => by
      unfold GrowOut at h
      rw [e10, ec, ep] at h
      rcases h with h | h <;> rw [h]
      · rw [hsl]; omega
      · have : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
        rw [this]; omega
    refine ⟨base_post hB hlim hf hc hst (fun a h => .inl ⟨(ho a h).1.trans' (by omega), by have := ho a h; omega⟩)
      (sponge_keep hB hlim (fun a h1 h2 => ?_) fun a h => ⟨(ho a h).1.trans' (by omega), by have := ho a h; omega⟩),
      fkeep_of (lo := top.toNat - 280) (hi := top.toNat - 264) hO hB hlim hf (fun a h => .inl (ho a h)),
      hkeep_of hO hB hlim hf (fun a h => .inl ((ho a h).1.trans' (by omega))), ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · rw [k1, h0]
    · exact k2

/-- After the products' check (instruction 287): the registers (the children `(x20, x23 = k)`, `x24 = k << 4`, the
    challenges' length `x25`), `BaseM`, the allocation bound, the step, the challenges a vector's words (pointer at
    `sp + 0x58`), at most three children, their buffer `Blk` unless none, `ChOk`. -/
def GInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = BitVec.ofNat 64 k <<< 4 ∧ k ≤ 3 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) ∧
    VecOk env M (M.getMem (top + 18446744073709551296#64)) (M.getMem (top + 18446744073709551288#64)) (R .x25) ∧
    (k = 0 ∨ Blk env m M (R .x20) 96) ∧ ChOk env M (R .x20) k


end Rv64mc.Proof.Bus.GkrT
