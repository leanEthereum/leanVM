/-
  Rv64mc.Proof.WalkC.S7ED1

  The fourth sub-part of `walk`'s combined part `S7E` (template labels 585 to 606, `pb1E`): `WalkB.pb1X`'s run from
  `J585E`, `ring_switch` (61) called through one contract with both postconditions (`rsSealedE`): `WalkB.rsSealedX`'s
  no-abort contract and `RingSwitchW.FnT` (the mirror's ring switch), by `HoldsT.and_both`, with the frame words
  kept but for the slot and the transcript. Its point argument (the header copied to `sp + 0x440`) and slice are
  the openings' inputs (`Cp559`, `evec_inputs`, `eslice_inputs`). On `Err`, the run fails (`runNone_ring`) and the
  `Err` is stored; on `Ok`, the weight's words are moved into the frame and `F606` holds (`f606_fin`).

  ## Main definitions

  * `RsPreE`, `RsRes`, `RsPostE`

  ## Main results

  * `agree_set`, `evec_inputs`, `eslice_inputs`, `rsSealedE`, `f606_fin`, `pb1E`
-/

import Rv64mc.Proof.WalkC.S7EDDefs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J585 J606 R7 K st7 rd_ne rd_eq x192_out X192 RsPre RsPost
  base_call_b)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Rest FrF CCs kRing kOpen stackClaims outClaims summary slot lay sclA)
open Rv64mc.Proof.WalkB (J585X J606X RsPreX RsPostX rsSealedX HRsPt FK claims_below tb_ground kB_k7 fit7 cR7
  lay_toNat)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Spec.Whir.RingSwitch (SwitchPreR SwitchPre SwitchPost ResultAt)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **A store into `walk`'s frame keeps `Agree`.** -/
theorem agree_set {top a v : Word} {M : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (ha1 : top.toNat - 1264 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ top.toNat) :
    WalkT.Agree env top M (M.setMem a v) := by
  have hl := env.layout
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  exact ⟨by rw [Env.next_setMem_stack (by omega)], fun b hb => ne b (by omega), fun b hb => ne b (by omega)⟩

/-! ## The arguments: the openings' inputs -/

/-- **The inputs' point at `sp + 0x440`**, its header the copy `Cp559` states of the openings'. -/
theorem evec_inputs {top : Word} {R : Reg → Word} {M : MachineState} {xs : List E}
    (h : LiveVecAt env Layouts.E.byteSize EListAt M (slot top + BitVec.ofNat 64 Layouts.KeccakOpenings.inputs)
      (xs.map Model.limbs)) (hc : Cp559 top R M) : EVecAt env M (top + 18446744073709551440#64) xs := by
  obtain ⟨ptr, cap, hV, hl⟩ := h
  rw [List.length_map] at hl
  have hW := wv_of_evec (env := env) ⟨ptr, cap, hV, hl⟩
  obtain ⟨c1, c2, c3, -, -⟩ := hc
  simp only [vecCap, vecPtr, vecLen, slot, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len,
    Layouts.KeccakOpenings.inputs, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hW
  refine evec_of_wv hW ?_ ?_ ?_ <;>
    simp only [vecCap, vecPtr, vecLen, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.add_zero]
  · exact c1
  · exact c2
  · exact c3

/-- **The inputs' slice in `a2`, `a3`**, the openings' second vector's pointer and length (`Cp559`). -/
theorem eslice_inputs {top : Word} {R : Reg → Word} {M : MachineState} {xs : List E}
    (h : LiveVecAt env Layouts.E.byteSize EListAt M
      (slot top + BitVec.ofNat 64 (Layouts.KeccakOpenings.inputs + 24)) (xs.map Model.limbs))
    (hc : Cp559 top R M) : Spec.Whir.RingWeight.ESlice env M (R .x12) (R .x13) xs := by
  obtain ⟨ptr, cap, hV, hl⟩ := h
  obtain ⟨-, -, -, c4, c5⟩ := hc
  have e1 := hV.ptr_eq
  have e2 := hV.len_eq
  simp only [vecPtr, vecLen, slot, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.KeccakOpenings.inputs, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at e1 e2
  rw [List.length_map] at hl
  refine ⟨⟨by rw [c5, e2], by rw [c4, e1]; exact hV.elems⟩, by rw [c4, e1]; exact hl⟩

/-! ## `ring_switch` -/

/-- `ring_switch`'s arguments at its call (label 589), sealed: `RsPreX`, the transcript `t`, the point `pt` at
    `sp + 0x440`, the slice `s`. -/
@[irreducible] def RsPreE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (pt s : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  RsPreX env ret top regs m r M' ∧ TranscriptAt env M' (tr top) t ∧ EVecAt env M' (top + 18446744073709551440#64) pt ∧
    Spec.Whir.RingWeight.ESlice env M' (r .x12) (r .x13) s

/-- **The mirror's ring switch at the return**: the target and weight at `slot` and the transcript at `tr top`, or
    the `Err`. -/
def RsRes (env : Env) (top : Word) (t : Model.TState) (pt s : List E) (m' : MachineState) : Prop :=
  match (Model.ringSwitchRust pt s).run t with
  | some (r, t') => ResultAt env m' (slot top) (some r) ∧ TranscriptAt env m' (tr top) t'
  | none => ResultAt env m' (slot top) none

/-- After `ring_switch`, sealed: `RsPostX`, the frame kept but for the slot and the transcript, `Agree`, `RsRes`. -/
@[irreducible] def RsPostE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (pt s : List E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  RsPostX env ret top regs m r M' r' m' ∧
    (∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 1112 ∨
      (top.toNat - 776 < b.toNat ∧ b.toNat < top.toNat - 560) ∨ top.toNat - 496 ≤ b.toNat) →
      m'.getMem b = M'.getMem b) ∧
    WalkT.Agree env top M' m' ∧ RsRes env top t pt s m'

/-- **`ring_switch`'s combined contract at its call** (label 589), from `RsPreE` to `RsPostE`. -/
theorem rsSealedE {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hrs : HoldsT env p j needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p j needR) (hrF : Whir.RingSwitchW.FnT env p j needR)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (t : Model.TState) (pt s : List E) :
    HoldsT env p j needR (RsPreE env ret top regs m t pt s) (RsPostE env ret top regs m t pt s)
      Whir.RingSwitchT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ep : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have hP1 := hC.pO.1
  simp only [Layouts.Proof.byteSize] at hP1
  have hF : HoldsT env p j needR (RsPreE env ret top regs m t pt s) (Whir.RingSwitchW.PostW env t pt s)
      Whir.RingSwitchT.Out AbortStop := by
    refine Isa.TContract.mono (hrF t pt s) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    unfold RsPreE at hcp
    obtain ⟨hX, hT, hE, hS⟩ := hcp
    unfold RsPreX at hX
    obtain ⟨hv, -, -, -, -⟩ := hX
    unfold RsPre at hv
    obtain ⟨e2, e10, e11, e14, ⟨c, hs⟩, hpt', hB, -, -⟩ := hv
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    refine ⟨?_, ?_⟩
    · unfold Whir.RingSwitchT.PreT
      rw [e2, e10, e11, e14]
      refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
        by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
                      rw [es, etr']; omega,
        by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
           rcases hP1 with h | h <;> omega,
        Bus.GkrT.vecT_of (.inr ⟨by omega, by omega⟩) (by rw [ep]; omega) rfl
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
          hpt',
        ⟨.inr (by rw [ep, hsp]; omega), by omega⟩,
        by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]; rw [ep, etr']; omega,
        by unfold Rv64mc.Spec.Transcript.Apart; rw [ep, es]; omega, ?_⟩
      obtain ⟨hb, hle, hc16⟩ := hs
      rcases Nat.eq_zero_or_pos (r .x13).toNat with h0 | h0
      · exact .inl h0
      · rcases hb with hb | ⟨hb1, hb2, hb3⟩
        · omega
        · unfold Env.Live at hb2
          exact .inr ⟨.inl ⟨hb1, by omega⟩, hb3⟩
    · unfold SwitchPreR SwitchPre
      rw [e10, e11, e14, e2]
      refine ⟨⟨hT, ?_, ?_, ?_, ?_, hE, hS⟩, ?_, ?_, ?_⟩
      · unfold InFrame; simp only [Layouts.Transcript.byteSize]; rw [hsp, etr']; omega
      · unfold InFrame; simp only [Layouts.ResultERingWeight.byteSize]; rw [hsp, es]; omega
      · unfold Rv64mc.Spec.Transcript.Apart
        simp only [Layouts.ResultERingWeight.byteSize, Layouts.Transcript.byteSize]; rw [es, etr']; omega
      · unfold Env.Owned; simp only [Layouts.Vec.byteSize]; rw [ep, hsp]; omega
      · unfold ProofSafe proofAddr Env.Live
        rw [show tr top + BitVec.ofNat 64 Layouts.Transcript.proof = tr top + 328#64 from rfl, hB.2.2.2, hsp]
        simp only [Layouts.Proof.byteSize]
        rcases hP1 with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · unfold Rv64mc.Spec.Transcript.Apart proofAddr
        rw [show tr top + BitVec.ofNat 64 Layouts.Transcript.proof = tr top + 328#64 from rfl, hB.2.2.2]
        simp only [Layouts.Proof.byteSize, Layouts.ResultERingWeight.byteSize]
        rw [es]
        rcases hP1 with h | h <;> omega
      · unfold Rv64mc.Spec.Transcript.Apart
        simp only [Layouts.Vec.byteSize, Layouts.Transcript.byteSize]; rw [ep, etr']; omega
  refine Isa.TContract.mono ((rsSealedX (ret := ret) hrs hpt hC hlim htop hal).and_both hF)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ⟨by unfold RsPreE at hcp; exact hcp.1, hcp⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hPX, hPF⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold RsPreE at hcp
  obtain ⟨hX, -, -, -⟩ := hcp
  unfold RsPreX at hX
  obtain ⟨hv, -⟩ := hX
  unfold RsPre at hv
  obtain ⟨e2, e10, -, e14, -, -, hB, -⟩ := hv
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
    simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
  have hO' : ∀ a, Whir.RingSwitchT.Out r M' a → (top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 496) ∨
      (top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784) ∨ a.toNat = top.toNat - 776 := fun a h => by
    unfold Whir.RingSwitchT.Out InRange at h; rw [e10, e14] at h
    simp only [Layouts.Sponge.byteSize] at h
    rcases h with h | h | h
    · rw [es] at h; omega
    · rw [etr'] at h; omega
    · rw [h, e336]; omega
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Whir.RingSwitchT.Out r M' b → m'.getMem b = M'.getMem b :=
    fun b h1 h2 => hf.getMem_above (by omega) (by rw [hsp]; exact h1) h2
  have hA : WalkT.Agree env top M' m' :=
    ⟨hf.1, fun b hb => hf.getMem_below_next hnM hb fun ho => by have := hO' b ho; omega,
      fun b hb => ka b (by omega) fun ho => by have := hO' b ho; omega⟩
  unfold RsPostE
  refine ⟨hPX, fun b h1 h2 => ka b h1 fun ho => by have := hO' b ho; omega, hA, ?_⟩
  have hPost := hPF.2
  unfold SwitchPost at hPost
  unfold RsRes
  rw [e10, e14] at hPost
  exact hPost

/-! ## `F606` after the weight's words are moved -/

/-- The memory after labels 590 to 605: the weight's point's and coefficients' pointer and length words moved into
    the frame. -/
abbrev mv4 (Y : MachineState) (top : Word) : MachineState :=
  (((Y.setMem (top + 18446744073709551408#64) (Y.getMem (top + 18446744073709551080#64))).setMem
    (top + 18446744073709551416#64) (Y.getMem (top + 18446744073709551088#64))).setMem
    (top + 18446744073709551392#64) (Y.getMem (top + 18446744073709551104#64))).setMem
    (top + 18446744073709551400#64) (Y.getMem (top + 18446744073709551112#64))

/-- **`F606`** after the weight's words are moved, from `St7` and the result at the slot after `ring_switch`. -/
theorem f606_fin {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top n : Word}
    {regs R' : Reg → Word} {m Y : MachineState} {g : Gh} {cl : List ColumnClaim} {s : Model.SummaryRust}
    {t : Model.TState} {rt : E} {rw : Model.RingWeightRust} (hC : Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hB : BaseM env ret top regs m Y)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0)
    (hq : Y.getMem (lay top + 144#64) = regs .x11)
    (hRn : RunEq bc pi pf (Model.TM.ofOption (g.layout.committed 4) >>= fun q =>
      kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) t)
    (hS : St7 env bc top Y g cl t n) (hRes : ResultAt env Y (slot top) (some (rt, rw)))
    (h22 : R' .x22 = n) (h23 : R' .x23 = Y.getMem (top + 18446744073709551056#64))
    (h21 : R' .x21 = Y.getMem (top + 18446744073709551064#64))
    (h24 : R' .x24 = Y.getMem (top + 18446744073709551072#64))
    (h25 : R' .x25 = Y.getMem (top + 18446744073709551096#64)) :
    F606 env bc pi pf top R' (mv4 Y top) := by
  have hl := env.layout
  have hnx : (env.next Y).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hk : ∀ b : Word, (b.toNat < top.toNat - 224 ∨ top.toNat - 192 ≤ b.toNat) →
      (mv4 Y top).getMem b = Y.getMem b := fun b hb => by
    simp only [mv4]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have hA : WalkT.Agree env top Y (mv4 Y top) :=
    ⟨by simp only [mv4]; rw [Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn),
      Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn)],
      fun b hb => hk b (.inl (by omega)), fun b hb => hk b (.inr (by omega))⟩
  obtain ⟨-, ⟨r0, r8⟩, hp, hc⟩ := hRes
  have wp := wv_of_evec hp
  have wc := wv_of_evec hc
  simp only [vecCap, vecPtr, vecLen, slot, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len,
    Layouts.ResultERingWeight.Ok.f0, Layouts.ERingWeight.f1, Layouts.RingWeight.point,
    Layouts.RingWeight.coefficients, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at wp wc
  simp only [slot, Layouts.ResultERingWeight.Ok.f0, Layouts.ERingWeight.f0, Layouts.E.c0, Layouts.E.c1,
    BitVec.add_assoc, BitVec.add_zero] at r0 r8
  refine ⟨g, cl, s, t, rt, rw, hRn, ?_, ⟨by rw [h23]; exact r0, by rw [h21]; exact r8, ?_, ?_⟩⟩
  · rw [h22]
    exact hS.keep hC hAl hB hlim hal hq hA fun b hb => hk b (by unfold KW7 FrW at hb; omega)
  · simp (disch := decide) only [mv4, rd_ne, rd_eq]
    rw [h24]
    exact wp.keep ⟨hA.next, hA.below⟩
  · simp (disch := decide) only [mv4, rd_ne, rd_eq]
    rw [h25]
    exact wc.keep ⟨hA.next, hA.below⟩

/-- **`St7` after `ring_switch`**: its transcript, `FrF` and the claims kept from the call (`Agree`, the frame but
    the slot and the transcript). -/
theorem st7_rs {bc : Model.BytecodeRust} {ret top n : Word} {regs : Reg → Word} {m M Y : MachineState} {g : Gh}
    {cl : List ColumnClaim} {t : Model.TState} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0)
    (hq : M.getMem (lay top + 144#64) = regs .x11) (hG : GhOk bc g) (hFr : FrF env bc top M g)
    (hCC : CCs env M (M.getMem (top + 18446744073709551328#64)) n cl) (hA : WalkT.Agree env top M Y)
    (hk : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 1112 ∨
      (top.toNat - 776 < b.toNat ∧ b.toNat < top.toNat - 560) ∨ top.toNat - 496 ≤ b.toNat) →
      Y.getMem b = M.getMem b) (hT : TranscriptAt env Y (tr top) t) : St7 env bc top Y g cl t n := by
  have hl := env.layout
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  refine ⟨hT, hG, frF_keep hFr hA (fun b hb => hk b (by unfold FrW at hb; omega) (by unfold FrW at hb; omega))
    (by omega) hal hq hC.bc.2.1 ⟨hC.bc.2.2.1.1.imp_left fun h => le_trans h hnm, hC.bc.2.2.1.2⟩, ?_⟩
  rw [hk _ (by tn) (.inr (.inr (by tn)))]
  exact WalkW.cCs_keep ⟨hA.next, hA.below⟩ hCC

/-- **Labels 585 to 606**, combined: `ring_switch`; its `Err` into the result and `X192C` (the run fails), else the
    ring weight's words into the frame, `J606E`. -/
theorem pb1E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need)
    (hrs : HoldsT env p L.ringSwitch.idx needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p L.ringSwitch.idx needR) (hrF : Whir.RingSwitchW.FnT env p L.ringSwitch.idx needR) :
    PartC env p i need 1170 J585E [(1212, J606E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g606 : Goes env p i Q ret top rest regs m 1212 (J606E bc pi pf) := houts (1212, J606E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  clear houts hF
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hpt', hs⟩, h13, hb7⟩, hFk, hCp⟩ := hI
  obtain ⟨g, bus, claims, o, ks, tk, ⟨hRn, hT⟩, hG, hFr, hCC, hOp⟩ := hFk
  have hE := evec_inputs hOp.1 hCp
  have hSl := eslice_inputs hOp.2.1 hCp
  obtain ⟨lmw, hLW⟩ := hR7.1.1
  have hq : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  clear hOp hCp hLW
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hfit : (env.next M).toNat + cR7 ≤ env.heapEnd.toNat := fit7 hb7.1.2.2 hCB.fit kB_k7
  have hrs' := rsSealedE (ret := ret) hrs hpt hrF hC hlim htop hal tk o.inputs.1 o.inputs.2
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt' (And.intro hs
    (And.intro hb7 hfit))))))
  have hY := PLift.up (And.intro hRn (And.intro hT (And.intro hG (And.intro hFr (And.intro hCC (And.intro hE
    (And.intro hSl hq)))))))
  replace hC := fun (_ : True) => hC
  replace hAl := fun (_ : True) => hAl
  clear hB hO hR7 hpt' hs hb7 hfit hCB hRn hT hG hFr hCC hE hSl hq
  rv_introT hR'
  rv_symT hp stop [1212, 384] with [hL, hlim] using [hrs']
  · obtain ⟨hB, hO, hR7, hpt, hs, hb7, hfit⟩ := hX.down
    obtain ⟨-, hT, -, -, -, hE, hSl, -⟩ := hY.down
    unfold RsPreE RsPreX RsPre
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, hs, hpt, hB, hO, hR7⟩, hb7.1.1, hb7.1.2.1, h13, hfit⟩, hT, hE, hSl⟩
  · unfold RsPostE at hret1_16
    obtain ⟨hrp, -, -, hres⟩ := hret1_16
    unfold RsPostX at hrp
    obtain ⟨hrp, -⟩ := hrp
    unfold RsPost at hrp
    obtain ⟨bB, -, ⟨bL, b3, -⟩, -⟩ := hrp
    refine g192 _ _ ⟨x192_out bB bL b3 (hC trivial) hlim rfl, retW_err3 ?_⟩
    obtain ⟨hRn, -⟩ := hY.down
    unfold RsRes at hres
    revert hres
    cases hx : (Model.ringSwitchRust o.inputs.1 o.inputs.2).run tk with
    | none => intro _; exact runNone_ring (runEq_pos hRn) hx
    | some r =>
      intro hres
      exfalso
      obtain ⟨⟨ht, -⟩, -⟩ := hres
      exact ht (by simp only [slot, Layouts.ResultERingWeight.tagOffset, Layouts.ResultERingWeight.Err.tag,
        BitVec.add_assoc, BitVec.reduceAdd]; exact hc)
  · obtain ⟨hB0, -, hR70, -, -, hb7, -⟩ := hX.down
    obtain ⟨hRn, -, hG, hFr, hCC, -, -, hq⟩ := hY.down
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB0.2.2.2
    unfold RsPostE at hret1_16
    obtain ⟨hret1_16, hk1, hA1, hres⟩ := hret1_16
    have hfun : ∃ rt rw t', (Model.ringSwitchRust o.inputs.1 o.inputs.2).run tk = some ((rt, rw), t') ∧
        ResultAt env m1 (slot top) (some (rt, rw)) ∧ TranscriptAt env m1 (tr top) t' := by
      unfold RsRes at hres
      revert hres
      cases hx : (Model.ringSwitchRust o.inputs.1 o.inputs.2).run tk with
      | none =>
        intro h
        exact absurd (by simpa only [ResultAt, slot, Layouts.ResultERingWeight.tagOffset,
          Layouts.ResultERingWeight.Err.tag, BitVec.add_assoc, BitVec.reduceAdd] using h) hc
      | some r =>
        obtain ⟨⟨rt, rw⟩, t'⟩ := r
        intro h
        exact ⟨rt, rw, t', rfl, h⟩
    obtain ⟨rt, rw, t', hx, hRes, hT1⟩ := hfun
    unfold RsPostX at hret1_16
    obtain ⟨hrp, hnx1, hK1, kt1, k3281, kood1, klay1, k3c81, k3d01, hok1⟩ := hret1_16
    unfold RsPost at hrp
    obtain ⟨hB, hO, bR, bok⟩ := hrp
    have hB1 := hB
    obtain ⟨lm1, hLW1⟩ := bR.1.1
    have hq1 : m1.getMem (lay top + 144#64) = regs .x11 := hLW1.2.2.2.2.2.2.1
    have hS1 := st7_rs (hC trivial) hB0 hlim (by omega) hq hG hFr hCC hA1 hk1 hT1
    have hR : R7 env top regs m1 (R .x22) := bR
    obtain ⟨o1, o2⟩ := bok hc
    obtain ⟨hG1, hpt1⟩ := hok1 hc
    have hnx1' : (env.next m1).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have cm := WalkT.cm_of_lay hR.1 hnx1'
    have hT1' : WalkB.TB env top m WalkB.kB m1 := tb_ground (hC trivial) h328 hb7.1 hK1.1
      (fun b hb' => hK1.2 b (by omega)) kt1 hG1 k3281 (by have := hb7.1.2.2; unfold WalkB.kB; omega)
    have h3281 : m1.getMem (tr top + 328#64) = regs .x13 := k3281.trans h328
    have f1 := FK.set (FK.refl (env := env) (top := top) (M := m1)) hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551408#64) (v := m1.getMem (top + 18446744073709551080#64))
    have f2 := FK.set f1 hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551416#64) (v := m1.getMem (top + 18446744073709551088#64))
    have f3 := FK.set f2 hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551392#64) (v := m1.getMem (top + 18446744073709551104#64))
    have f4 := FK.set f3 hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551400#64) (v := m1.getMem (top + 18446744073709551112#64))
    have hbl := claims_below hR70.2.2
    have hC := hC trivial
    have hF606 := f606_fin (R' := Tactic.rf (r1 Reg.x0) (r1 Reg.x1) (top + 18446744073709550352#64) (r1 Reg.x3)
      (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x10) (R Reg.x9)
      (MachineState.getMem m1 (top + 18446744073709551080#64)) (MachineState.getMem m1 (top + 18446744073709550968#64))
      (MachineState.getMem m1 (top + 18446744073709550976#64))
      (MachineState.getMem m1 (top + 18446744073709551088#64))
      (MachineState.getMem m1 (top + 18446744073709551104#64))
      (MachineState.getMem m1 (top + 18446744073709551112#64)) (r1 Reg.x16) (r1 Reg.x17) (R Reg.x18) (R Reg.x19)
      (R Reg.x20) (MachineState.getMem m1 (top + 18446744073709551064#64)) (R Reg.x22)
      (MachineState.getMem m1 (top + 18446744073709551056#64))
      (MachineState.getMem m1 (top + 18446744073709551072#64))
      (MachineState.getMem m1 (top + 18446744073709551096#64)) (R Reg.x26) (R Reg.x27) (r1 Reg.x28) (r1 Reg.x29)
      (r1 Reg.x30) (r1 Reg.x31)) hC (hAl trivial) hB1 hlim (by omega) hq1 (runEq_ring (runEq_pos hRn) hx) hS1 hRes
      (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x21]) (by rw [Tactic.rf_get_x24])
      (by rw [Tactic.rf_get_x25])
    obtain ⟨hB, hO, hR, n1⟩ := st7m (top + 18446744073709551408#64) (m1.getMem (top + 18446744073709551080#64))
    obtain ⟨hB, hO, hR, n2⟩ := st7m (top + 18446744073709551416#64) (m1.getMem (top + 18446744073709551088#64))
    obtain ⟨hB, hO, hR, n3⟩ := st7m (top + 18446744073709551392#64) (m1.getMem (top + 18446744073709551104#64))
    obtain ⟨hB, hO, hR, n4⟩ := st7m (top + 18446744073709551400#64) (m1.getMem (top + 18446744073709551112#64))
    have hfk := f4.1
    have hn4 := f4.2
    have hr : WalkB.RelB env top M m1 (M.getMem (top + 18446744073709551320#64))
        (M.getMem (top + 18446744073709551328#64)) := ⟨hK1.1, fun b hb' _ => hK1.2 b hb', kt1, klay1⟩
    refine g606 _ _ ⟨⟨⟨⟨rfl, rfl, hB, hO⟩, hR, h0, cm, ?_, ?_⟩, ?_, ?_, ?_⟩, hF606⟩
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o1.mono (by rw [n4, n3, n2, n1])
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o2.mono (by rw [n4, n3, n2, n1])
    · simp (disch := decide) only [rd_ne, Tactic.rf_get_x11]
    · simp (disch := decide) only [rd_ne, Tactic.rf_get_x12]
    · simp (disch := decide) only [rd_ne]
      rw [k3c81, k3d01]
      refine hb7.keep (hr.trans (hfk.relB _ _)) (hfk.tb hC (by have := hK1.1; omega) h3281 hT1'
        (by rw [hn4]; exact hT1'.2.2)) (hfk.2.2.2.2.1.trans kood1) fun l bc _ _ ⟨⟨h160, hcm⟩, h450⟩ =>
          ⟨⟨h160, ?_⟩, ?_⟩
      · simp (disch := decide) only [rd_ne]
        rw [k3d01]
        exact hcm.keep hbl fun b hb' => (hfk.1.2 b (by have := hK1.1; omega)).trans (hK1.2 b hb')
      · simp (disch := decide) only [rd_eq]
        rw [hpt1]
        exact h450

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.rsSealedE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.rsSealedE

/-- info: 'Rv64mc.Proof.WalkC.pb1E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pb1E
