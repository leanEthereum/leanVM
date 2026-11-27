/-
  Rv64mc.Proof.Bus.GkrT.Tail

  The layer's tail in `verify_gkr_grand_products` (instructions 378 to 81 or 407) and the layer loop: the new point
  `concat(samples, challenges)` into `sp + 0xb8` (`cc_sealed`), `layer` less the step `2 - layer % 2`, back to the
  loop's head (`HInv`) or `Ok` (`okr_ok`) (`tl_ok`); the loop (`lp_loop`, measure `layer`, decreasing by
  `step_lt`) chains the parts `hd_ok`, `c1_ok`, `ch_loop`, `prod_ok`, `val_ok`, `tl_ok`.

  ## Main definitions

  * `CcPre`, `CcPost`

  ## Main results

  * `cc_sealed`, `tl_ok`, `step_lt`, `lp_loop`
-/

import Rv64mc.Proof.Bus.GkrT.ValuesLoop
import Rv64mc.Proof.Runtime.ConcatVecET

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `concat`'s arguments, sealed: the stack pointer, the result `sp + 0xb8`, the two headers at `sp + 0x88` and
    `sp + 0xa0` with their words `VecOk`; `BaseM`. -/
@[irreducible] def CcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = top + 18446744073709551384#64 ∧
    r .x11 = top + 18446744073709551336#64 ∧
    VecOk env M' (M'.getMem (top + 18446744073709551336#64)) (M'.getMem (top + 18446744073709551344#64))
      (M'.getMem (top + 18446744073709551352#64)) ∧
    VecOk env M' (M'.getMem (top + 18446744073709551360#64)) (M'.getMem (top + 18446744073709551368#64))
      (M'.getMem (top + 18446744073709551376#64)) ∧ BaseM env ret top regs m M'

/-- After `concat`, sealed: `BaseM`, the frame but the result kept, the result's words `VecOk`. -/
@[irreducible] def CcPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 232) (top.toNat - 208) M' m' ∧
    VecOk env m' (m'.getMem (top + 18446744073709551384#64)) (m'.getMem (top + 18446744073709551392#64))
      (m'.getMem (top + 18446744073709551400#64))

/-- **`concat`'s contract at its call**, from `CcPre` to `CcPost`. -/
theorem cc_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatVecET.SpecT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CcPre env ret top regs m) (CcPost env ret top regs m) SretVecOut (Stop := AbortStop) := by
  have hsr : (top + 18446744073709551384#64).toNat = top.toNat - 232 := by tn
  have hsa : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hsb : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPre at hcp
    obtain ⟨e2, e10, e11, hv1, hv2, hB⟩ := hcp
    obtain ⟨hwR, hoR, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551384#64) (n := 24) (by omega)
      (by omega)
    obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 48) (by omega)
      (by omega)
    obtain ⟨hwB, -, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551360#64) (n := 24) (by omega)
      (by omega)
    obtain ⟨hwA', -, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 24) (by omega)
      (by omega)
    have eb : top + 18446744073709551336#64 + 24#64 = top + 18446744073709551360#64 := by
      rw [BitVec.add_assoc]; rfl
    unfold Runtime.ConcatVecET.PreT SretPre
    rw [e2, e10, e11, h24, eb]
    refine ⟨hoR, hwR, by rw [hsr]; omega, hoA, by rw [hsa]; omega, vecT_of hwA' (by rw [hsa]; omega) rfl
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hv1,
      vecT_of hwB (by rw [hsb]; omega) rfl (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hv2⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPre at hcp
    obtain ⟨e2, e10, e11, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPost
    rw [Runtime.ConcatVecET.PostT, e10] at hP
    have ho : ∀ a, SretVecOut r M' a → top.toNat - 232 ≤ a.toNat ∧ a.toNat < top.toNat - 208 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, hsr, h24] at h; omega
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    refine ⟨(base_frame hB hlim hf hc hst (fun a h => ⟨by have := ho a h; omega, by have := ho a h; omega⟩)
      fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho).1,
      fkeep_of hO hB hlim hf fun a h => .inl (ho a h), ?_⟩
    have := vecOk_of hP.1
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this

set_option rv_sym.heap true in
/-- **The layer's tail** (instruction 378): the new point `concat(samples, challenges)` at `sp + 0xb8`, `layer` less
    the step, then the loop's head (81) with the values and the point, or after the last layer `Ok` (407). -/
theorem tl_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 416 + needC ≤ need)
    (hcc : Runtime.ConcatVecET.SpecT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hH : ∀ R M, HInv env ret top regs m (layer - (2#64 - (layer &&& 1#64))) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TInv env ret top regs m layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, hB, h30, h68, hVc, hVy, hVv⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hcc' := cc_sealed (ret := ret) hcc hC.tO hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 := ⟨h2, h8, h9, h18, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hVy hVv)))))
  clear hB h2 h8 h9 h18 h19 h30 h68 hVc hVy hVv
  rv_introT hR
  rv_symT hp stop [162, 814] with [hL, hlim] using [hcc']
  · obtain ⟨hB, -, -, hVc, hVy, -⟩ := hX.down
    unfold CcPre
    refine ⟨rfl, rfl, rfl, ?_, ?_, by bmf; exact hB⟩
    · rdf; exact hVy.mono (by nxf; exact le_refl _)
    · rdf; exact hVc.mono (by nxf; exact le_refl _)
  all_goals
    unfold CcPost at hret1_16
    obtain ⟨b1, f1, hP⟩ := hret1_16
    obtain ⟨-, h30, h68, -, -, hVv⟩ := hX.down
    have hn1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hn1
  · rw [h68] at hc
    refine hH _ _ ⟨rfl, rfl, by show layer - M.getMem _ = _; rw [h68], rfl, rfl, rfl, hc, b1, ?_, ⟨_, hVv.mono hn1⟩,
      ⟨_, hP⟩⟩
    rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact h30
  · exact okr_ok env p i L hp hstk (by omega) hW hC hfin _ _ ⟨rfl, rfl, b1, hP, hVv.mono hn1⟩

/-- **The layer decreases**: `layer - (2 - layer % 2)` below `layer` for a nonzero `layer` (the step is `1` for an
    odd layer, `2` for an even one, at least `2`). -/
theorem step_lt {layer : Word} (h : layer ≠ 0#64) : (layer - (2#64 - (layer &&& 1#64))).toNat < layer.toNat := by
  have h0 : layer.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
  have ha : (layer &&& 1#64).toNat = layer.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]
  have hs : (2#64 - (layer &&& 1#64)).toNat = 2 - layer.toNat % 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; simp only [BitVec.toNat_ofNat]; omega), ha]; rfl
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
  omega

/-- **The layer loop** (instruction 81), `layer` left: the combiner and `sumcheck` (`hd_ok`), the children
    (`c1_ok`, `ch_loop`), the products (`prod_ok`), the values (`val_ok`), the tail (`tl_ok`) back to the head with
    a smaller `layer` or to `Ok`. The measure is `layer`. -/
theorem lp_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC needN needA needH needR needM needB needS' needE needK : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnB : 416 + needB ≤ need) (hnS' : 416 + needS' ≤ need)
    (hnE : 416 + needE ≤ need) (hnK : 416 + needK ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptT.FromIterSpecT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    (hss : ShuntScalarsT.specT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hsm : Transcript.SamplesT.specT env p L.samples.idx needS')
    (hse : Multilinear.ShuntEvalT.specT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hcc : Runtime.ConcatVecET.SpecT env p L.concat.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ layer, layer.toNat = n ∧ HInv env ret top regs m layer R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun n R M ⟨layer, hln, hI⟩ ih => ?_
  have hT := tl_ok env p i L hp hL hnK hcc hstop hstk h16 hW hC hfin layer fun R M h =>
    ih _ R M (hln ▸ step_lt hI.2.2.2.2.2.2.1) ⟨_, rfl, h⟩
  have hG := val_ok env p i L hp hL hnB hnG hnS' hnE hnA hnH hgb hgc hsm hse hal hhe hstop hstk h16 hW hC hfin layer
  have hD := fun k => prod_ok env p i L hp hL hnA hnH hnR hnM hnP hal hhe hrs hem hpe hstop hstk h16 hW hC hfin layer
    k (hG k hT)
  have hCl := ch_loop env p i L hp hL hnN hss hstop hstk h16 hW hC layer hD
  exact hd_ok env p i L hp hL hnG hnS hnP hnF hnC hgc hsa hpe hfi hsc hstop hstk h16 hW hC hfin layer
    (c1_ok env p i L hp hL hnN hnA hnH hss hal hhe hstop hstk h16 hW hC layer (hD 0)
      fun R M h => hCl 2 R M ⟨by omega, h⟩) R M hI

end Rv64mc.Proof.Bus.GkrT
