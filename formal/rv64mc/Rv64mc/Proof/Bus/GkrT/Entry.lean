/-
  Rv64mc.Proof.Bus.GkrT.Entry

  From the prologue (instruction 14) of `verify_gkr_grand_products` to the layer loop's head (instruction 81): the two
  roots (`next_scalar` twice, through `ns_sealed`), `alloc(48)` and the values `[shared, shared, count]`, then the
  depth `0`'s `Ok` (instruction 402) or `grinding_bits(2)` and the loop's head (`HInv`).

  ## Main definitions

  * `SlOk`, `HInv`, `NsPre`, `NsPost`, `Vals6`, `EInv`

  ## Main results

  * `frs`, `ns_sealed`, `vals6`, `slOk_empty`, `ent_ok`
-/

import Rv64mc.Proof.Bus.GkrT.Fin
import Rv64mc.Proof.Transcript.NextScalarT
import Rv64mc.Proof.Transcript.GrindingBitsT
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Runtime.HaltT

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- A slice of `l` elements at `q` with some capacity's `VecOk`. -/
def SlOk (env : Env) (M : MachineState) (q l : Word) : Prop := ∃ c, VecOk env M c q l

/-- The layer loop's head (instruction 81), `layer` left: the stack pointer, the result `x8`, `layer` in `x9`, the
    transcript `x18`, the niche `-1` in `x19`, the constant `2` in `x22`; `BaseM`; the allocation bound at
    `sp + 0x30`; the values `(x24, x23)` and the point `(x25, x20)` slices. -/
def HInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x22 = 2#64 ∧ layer ≠ 0#64 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧ SlOk env M (R .x24) (R .x23) ∧
    SlOk env M (R .x25) (R .x20)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A range of the frame**: in a window, owned at the frame's stack pointer, apart from the transcript and its
    proof. -/
theorem frs (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) {a : Word} {n : Nat}
    (hlo : top.toNat - 416 ≤ a.toNat) (hhi : a.toNat + n ≤ top.toNat) :
    InWin env a n ∧ env.Owned M (top + 18446744073709551200#64) a n ∧
      Apart a n (regs .x12) Layouts.Transcript.byteSize ∧
      Apart a n (M.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize := by
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hap := fr_apart hO hB (a := a) (n := n) (by omega) hhi
  exact ⟨.inr ⟨by omega, by omega⟩, ⟨.inr (by omega), by omega⟩, hap⟩

/-- `next_scalar`'s arguments at both calls, sealed: the stack pointer, the slot `sp + 0x88`, the transcript,
    `BaseM` of the memory. -/
@[irreducible] def NsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = top + 18446744073709551336#64 ∧ r .x11 = regs .x12 ∧
    BaseM env ret top regs m M'

/-- After `next_scalar`, sealed: `BaseM` of the memory it returns. -/
@[irreducible] def NsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (_M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m'

/-- **`next_scalar`'s contract at both calls**, from `NsPre` to `NsPost`. -/
theorem ns_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needS (NsPre env ret top regs m) (NsPost env ret top regs m)
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 24)
      (by omega) (by omega)
    unfold Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NsPost
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hP
    rw [e11] at hP
    exact base_post hB hlim hf hc hst (fun a h => ns_out (k := 136) hlim (by rw [e10]; tn)
      (by simp [Layouts.ResultE.byteSize]) e11 h) hP.1.1

/-- The six stores of `[shared, shared, count]` into the block at `q`. -/
abbrev Vals6 (M : MachineState) (q v0 v1 v2 v3 v4 v5 : Word) : MachineState :=
  (((((M.setMem q v0).setMem (q + 8#64) v1).setMem (q + 16#64) v2).setMem (q + 24#64) v3).setMem (q + 32#64)
    v4).setMem (q + 40#64) v5

/-- **The values stored into `alloc(48)`'s block**: `BaseM` kept, the block three `E`s' `VecOk`. -/
theorem vals6 (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) {q : Word} (hq : (env.next m).toNat ≤ q.toNat)
    (hq2 : q.toNat + 48 = (env.next M).toNat) (hal : q.toNat % 8 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    (v0 v1 v2 v3 v4 v5 : Word) :
    BaseM env ret top regs m (Vals6 M q v0 v1 v2 v3 v4 v5) ∧ VecOk env (Vals6 M q v0 v1 v2 v3 v4 v5) 3#64 q 3#64 := by
  have hnx := hB.1.1.2.1
  have hlay := env.layout
  have e : ∀ k : Nat, k < 48 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk =>
    toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  obtain ⟨b1, n1⟩ := base_fresh (a := q) (v := v0) hO hB hlim hq (by omega)
  obtain ⟨b2, n2⟩ := base_fresh (a := q + 8#64) (v := v1) hO b1 hlim (by rw [e 8 (by omega)]; omega)
    (by rw [n1, e 8 (by omega)]; omega)
  obtain ⟨b3, n3⟩ := base_fresh (a := q + 16#64) (v := v2) hO b2 hlim (by rw [e 16 (by omega)]; omega)
    (by rw [n2, n1, e 16 (by omega)]; omega)
  obtain ⟨b4, n4⟩ := base_fresh (a := q + 24#64) (v := v3) hO b3 hlim (by rw [e 24 (by omega)]; omega)
    (by rw [n3, n2, n1, e 24 (by omega)]; omega)
  obtain ⟨b5, n5⟩ := base_fresh (a := q + 32#64) (v := v4) hO b4 hlim (by rw [e 32 (by omega)]; omega)
    (by rw [n4, n3, n2, n1, e 32 (by omega)]; omega)
  obtain ⟨b6, n6⟩ := base_fresh (a := q + 40#64) (v := v5) hO b5 hlim (by rw [e 40 (by omega)]; omega)
    (by rw [n5, n4, n3, n2, n1, e 40 (by omega)]; omega)
  refine ⟨b6, .inr ⟨by omega, ?_, hal⟩, by decide, by decide⟩
  unfold Env.Live
  rw [n6, n5, n4, n3, n2, n1]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The empty point `(0, 8, 0)`. -/
theorem slOk_empty {q : Word} : SlOk env M q 0#64 := ⟨0#64, .inl rfl, by decide, by decide⟩

/-- After the prologue (instruction 14): the stack pointer, the arguments, `BaseM`. -/
def EInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **From the prologue to the loop's head**: the roots, the values, the depth `0`'s `Ok`, or the head. -/
theorem ent_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needA needG needP : Nat} (hnS : 416 + needS ≤ need) (hnA : 416 + needA ≤ need)
    (hnG : 416 + needG ≤ need) (hnP : 416 + needP ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hpn : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hhead : ∀ R M, HInv env ret top regs m (regs .x11) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, h11, h12, hB⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hns' := ns_sealed (ret := ret) hns hC.tO hlim hW.top_le h16
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hX := PLift.up hB
  clear hB h2 h10 h11 h12
  rv_introT hR
  rv_symT hp stop [70, 162, 814] with [hL, hlim] using [hns', hac, hgb, hpn]
  · unfold NsPre; exact ⟨rfl, rfl, rfl, hX.down⟩
  · unfold NsPost at hret1_16
    exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 70 (by omega) _ _ ⟨rfl, rfl, hret1_16⟩
  · unfold NsPost at hret1_16; unfold NsPre; exact ⟨rfl, rfl, rfl, hret1_16⟩
  · unfold NsPost at hret2_16
    obtain ⟨b3, -⟩ := base_none hret2_16 hlim hret3_14 hret3_19 hret3_15 keep3_1
    have hn2 := hret2_16.1.1.1
    have hge0 := hW.next_ge
    simp only [BitVec.toNat_ofNat] at hret3_18
    obtain ⟨b, hv⟩ := vals6 hC.tO b3 hlim (q := r3 .x10) (by omega) (by omega) hret3_17 (by omega) _ _ _ _ _ _
    exact okr_ok env p i L hp hstk (by omega) hW hC hfin _ _ ⟨rfl, rfl, b,
      ⟨.inl rfl, Nat.le_refl _, show (0#64).toNat * 16 < 2 ^ 63 by decide⟩, hv⟩
  · unfold NsPost at hret2_16
    obtain ⟨b3, -⟩ := base_none hret2_16 hlim hret3_14 hret3_19 hret3_15 keep3_1
    have hn2 := hret2_16.1.1.1
    have hge0 := hW.next_ge
    simp only [BitVec.toNat_ofNat] at hret3_18
    obtain ⟨b, hv⟩ := vals6 hC.tO b3 hlim (q := r3 .x10) (by omega) (by omega) hret3_17 (by omega) _ _ _ _ _ _
    obtain ⟨b5, -⟩ := base_none b hlim hret5_14 hret5_17 hret5_15 keep5_1
    obtain ⟨b6, n6⟩ := base_slot (a := top + 18446744073709551248#64) (v := 9223372036854775800#64) hC.tO b5 hlim
      (by tn) (by tn)
    obtain ⟨b7, n7⟩ := base_slot (a := top + 18446744073709551256#64)
      (v := BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64)) <<< 32 >>> 32) hC.tO b6 hlim (by tn) (by tn)
    refine hhead _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc, b7, ?_, ⟨3#64, hv.mono ?_⟩, slOk_empty⟩
    · rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
    · rw [n7, n6]; exact hret5_14.1
  · unfold NsPost at hret2_16
    exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 70 (by omega) _ _ ⟨rfl, rfl, hret2_16⟩

end Rv64mc.Proof.Bus.GkrT
