/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Iota

  The checked branch of `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`), `VerifyLayerT/Iota.lean`'s
  parts re-run with values: the claim read through the entry's frame (`claimAt_keep`: its words in the caller's
  frame apart from the result and the transcript, its vectors allocated before the entry), the projected sum
  (`p68W`: `E::sum` over the outer range through its functional contract, `projected_eq` turning its value into
  `Model.projectedRust`), stored in the frame (`p86W`), and the segments' weights (`p98W`: `eq_kernel` of the point
  from `pack_bits` on, through `EqKernelW.FnT`, the slot in this frame so `EqKernel.PreR` holds).

  ## Main definitions

  * `SegW`

  ## Main results

  * `limbs_sumRust`, `getD_limbs`, `projected_eq`, `claimAt_keep`, `tr_keep`, `prv_live`, `prv_keep`
  * `p68W`, `p86W`, `p98W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.Head
import Rv64mc.Proof.Field.ESumRangeW
import Rv64mc.Model.Extra.Transcript
import Rv64mc.Proof.Multilinear.EqKernelW
import Rv64mc.Proof.Multilinear.OwnSliceT

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

theorem limbs_sumRust (L : List E) : Model.limbs (Model.sumRust L) = Model.eSum (L.map Model.limbs) := by
  rw [Model.sumRust]; exact Model.limbs_ofLimbsW _

theorem getD_limbs (l : List E) (i : Nat) :
    (l.map Model.limbs).getD i Model.eZero = Model.limbs (l.getD i 0) := by
  rw [← Model.limbs_zero, List.getD_map]

/-- **The projected sum `E::sum` computes is `Model.projectedRust`.** -/
theorem projected_eq (mu pr : List E) :
    Field.ESumRangeW.rsum (mu.map Model.limbs) (pr.map Model.limbs) 0 47 =
      Model.limbs (Model.projectedRust mu pr) := by
  simp only [Field.ESumRangeW.rsum, Field.ESumProjectW.psum, Field.ESumFilterW.fsum, Model.projectedRust,
    limbs_sumRust, List.map_map, List.filter_true, Nat.sub_zero, List.range'_eq_map_range, Nat.zero_add,
    List.map_id']
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, ← Model.eMul_eq, limbs_sumRust, List.map_map, getD_limbs]
  rfl

/-- **The claim is kept** from the entry: its words by `claim_rd`, its vectors' buffers, allocated before the entry,
    by the frame (the result and the transcript in the caller's frame). -/
theorem claimAt_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c : KeccakClaim}
    (hCA : ClaimAt env m (regs .x15) c) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) : ClaimAt env M (regs .x15) c := by
  have hlC := hC.cC.1.lt
  have hf := hB.1.1
  have hn := hf.1
  have hlay := env.layout
  have hbuf : ∀ {ptr : Word} {n : Nat}, env.Live m ptr n → Keeps m M ptr n := fun {ptr n} hl b hb => hf.2.2 b
    fun hw => by
      unfold Env.Live at hl; unfold InRange at hb
      have := hf.2.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hb; omega
      · simp only [Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize] at hw
        rcases hw with hw | hw | hw
        · omega
        · omega
        · rw [hw] at hb
          have : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat =
            (regs .x11).toNat + 336 := toNat_add_ofNat (by
              have := hC.tO.1.2; simp only [Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at this ⊢
              omega)
          omega
  have rd : ∀ (x : Word) (j : Nat), x.toNat + j + 8 ≤ (regs .x15).toNat + 88 → (regs .x15).toNat ≤ x.toNat →
      M.getMem (x + BitVec.ofNat 64 j) = m.getMem (x + BitVec.ofNat 64 j) := fun x j h1 h2 =>
    claim_rd hB hC hlim (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hvec : ∀ {k : Nat} {xs : List E}, k + 24 ≤ 88 →
      LiveVecAt env Layouts.E.byteSize EListAt m (regs .x15 + BitVec.ofNat 64 k) (xs.map Model.limbs) →
      LiveVecAt env Layouts.E.byteSize EListAt M (regs .x15 + BitVec.ofNat 64 k) (xs.map Model.limbs) :=
    fun {k xs} hk ⟨ptr, cap, hv, hl⟩ => by
      have ek : (regs .x15 + BitVec.ofNat 64 k).toNat = (regs .x15).toNat + k := toNat_add_ofNat (by omega)
      refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep (hbuf hl)⟩, by unfold Env.Live at hl ⊢; omega⟩
      · rw [vecPtr, rd _ _ (by simp only [Layouts.Vec.ptr]; omega) (by omega)]; exact hv.ptr_eq
      · rw [vecCap, rd _ _ (by simp only [Layouts.Vec.cap]; omega) (by omega)]; exact hv.cap_eq
      · rw [vecLen, rd _ _ (by simp only [Layouts.Vec.len]; omega) (by omega)]; exact hv.len_eq
  obtain ⟨h0, h24, h48, ⟨e0, e1⟩⟩ := hCA
  have e72 : (regs .x15 + BitVec.ofNat 64 Layouts.KeccakClaim.value).toNat = (regs .x15).toNat + 72 :=
    toNat_add_ofNat (by simp only [Layouts.KeccakClaim.value]; omega)
  refine ⟨hvec (by simp only [Layouts.KeccakClaim.mu]; omega) h0,
    hvec (by simp only [Layouts.KeccakClaim.point]; omega) h24,
    hvec (by simp only [Layouts.KeccakClaim.weights]; omega) h48, ?_, ?_⟩
  · rw [rd _ _ (by simp only [Layouts.E.c0]; omega) (by omega)]; exact e0
  · rw [rd _ _ (by simp only [Layouts.E.c1]; omega) (by omega)]; exact e1

/-- **A transcript kept** by a memory agreeing below `NEXT` and from `top` on, its proof safe from `top`. -/
theorem tr_keep {env : Env} {M M' : MachineState} {a top : Word} {t : Model.TState}
    (ht : TranscriptAt env M a t) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hta : top.toNat ≤ a.toNat) (hq : ProofSafe env M top a) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → M'.getMem b = M.getMem b) :
    TranscriptAt env M' a t := by
  refine ht.keep ha (fun b hb => hk b (.inr (by unfold InRange at hb; omega))) (fun b hb => ?_)
    ⟨hn, fun b hb => hk b (.inl hb)⟩
  unfold ProofSafe proofAddr at hq
  rcases hq with hl | hf
  · unfold Env.Live at hl; unfold InRange at hb; exact hk b (.inl (by omega))
  · unfold InRange at hb; exact hk b (.inr (by omega))

-- The executor through the iterator's stores and `E::sum`, then ten value goals read through the stores: above the
-- default budget.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **The projected sum with values** (instructions 34 to 42): `E::sum` over the outer range, its value
    `Model.projectedRust claim.mu pr` in `a0`, `a1`. -/
theorem p68W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hsr : Field.ESumRangeW.SumFnT env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr ∧ R .x10 = (Model.limbs (Model.projectedRust c.mu pr)).1 ∧
        R .x11 = (Model.limbs (Model.projectedRust c.mu pr)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, pr, t1, hrest, hck, hPr⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hCl := claim_keep hB hC (by omega)
  have hmu := tabW_of_vec hCl.2.2.1 hnM
  have hpr := tabW_of_vec hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpr
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hCA' := claimAt_keep hCA hB hC (by omega) hS hT
  have hs := hsr (c.mu.map Model.limbs) (pr.map Model.limbs) 0 47
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hCl (And.intro hmu hpr))))
  clear hB hV hCl hmu hpr
  obtain ⟨⟨qm, cm, hvm, hlm⟩, -, -, -⟩ := hCA'
  have hqm : M.getMem (regs .x15 + 8#64) = qm := by
    have := hvm.ptr_eq; rw [Runtime.VecHdrT.vecPtr_eq] at this; simpa using this
  have hlmu : M.getMem (regs .x15 + 16#64) = BitVec.ofNat 64 (c.mu.map Model.limbs).length := by
    have := hvm.len_eq; rw [Runtime.VecHdrT.vecLen_eq] at this; simpa using this
  have hEm := hvm.elems
  unfold Env.Live at hlm
  simp only [Layouts.E.byteSize] at hlm
  have hbm := hEm.1
  simp only [Layouts.E.byteSize] at hbm
  obtain ⟨hEp, hlp, h47⟩ := hPr
  have hvP := hX.down.2.1
  obtain ⟨hbP, -, -⟩ := Layout.FormReprT.vecT_buf hvP
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hbP
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbP
  rw [hlp] at hbP
  have hbp := hEp.1
  simp only [Layouts.E.byteSize, List.length_map] at hbp
  have hprLive : (M.getMem (top + 18446744073709550944#64)).toNat + 16 * pr.length ≤ (env.next M).toNat := by
    rcases hbP with h0 | ⟨-, hl, -⟩
    · rw [BitVec.toNat_ofNat] at h0; omega
    · unfold Env.Live at hl; rw [BitVec.toNat_ofNat] at hl; omega
  have hSlow : ∀ b : Word, b.toNat < env.stackLimit.toNat →
      ((((M.setMem (top + 18446744073709551056#64) (regs .x15)).setMem (top + 18446744073709551064#64)
        (top + 18446744073709550936#64)).setMem (top + 18446744073709551072#64) 0#64).setMem
        (top + 18446744073709551080#64) 47#64).getMem b = M.getMem b := fun b hb => by
    have e1 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
    have e2 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := by tn
    have e3 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := by tn
    have e4 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := by tn
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hVals : True → EListAt M qm (c.mu.map Model.limbs) ∧
      EListAt M (M.getMem (top + 18446744073709550944#64)) (pr.map Model.limbs) := fun _ => ⟨hEm, hEp⟩
  have hAr := fun (_ : True) => And.intro hqm (And.intro hlmu (And.intro hlm (And.intro hbm (And.intro hlp
    (And.intro h47 (And.intro hbp hprLive))))))
  clear hEm hEp hvm hCA hqm hlmu hlm hbm hlp h47 hbp hprLive hbP
  have hlay := env.layout
  rv_symT hp stop [86] with [hL, hlim] using [hs]
  iterate 10
    on_goal 1 =>
      simp (disch := first | decide | omega | (apply claim_out hC hlim hnx; decide)) only [Lprog.updReg_apply,
        Tactic.rf, reduceCtorEq, ↓reduceIte, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq,
        getMem_setMem_frame, BitVec.add_assoc, BitVec.reduceAdd]
    rotate_left
  rotate_left
  all_goals obtain ⟨hB, hV, -, hmu, hpr⟩ := hX.down
  all_goals obtain ⟨hqm, hlmu, hlm, hbm, hlp, h47, hbp, hprLive⟩ := hAr trivial
  · exact hmu
  · exact hpr
  · rw [hqm]
    exact (hVals trivial).1.keep fun b hb => hSlow b (by
      unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb hlm; omega)
  · exact hlmu
  · left; rw [hqm]; exact hlm
  · rw [hqm]; simpa only [List.length_map] using hbm
  · exact (hVals trivial).2.keep fun b hb => hSlow b (by
      unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega)
  · rw [List.length_map]; exact hlp
  · left; simpa only [List.length_map] using hprLive
  · simpa only [List.length_map] using hbp
  have hB4 := base_slot' (v := 47#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709550936#64)
    (base_slot' (v := regs .x15) hB hC.tO hlim hnx (a := top + 18446744073709551056#64) (by tn) (by tn))
    hC.tO hlim hnx (a := top + 18446744073709551064#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551072#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551080#64)
    (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_none hB4 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  have hnS : env.next ((((M.setMem (top + 18446744073709551056#64) (regs .x15)).setMem
      (top + 18446744073709551064#64) (top + 18446744073709550936#64)).setMem (top + 18446744073709551072#64)
      0#64).setMem (top + 18446744073709551080#64) 47#64) = env.next M := hSlow _ (by omega)
  have e488 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hk1 : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → m1.getMem b = M.getMem b := by
    intro b hb
    rw [keep1_2 b (by rw [hnS, e488]; omega)]
    rcases hb with hb | hb
    · exact hSlow b (by omega)
    · have e1 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      have e2 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := by tn
      have e3 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := by tn
      have e4 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := by tn
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hT1 := tr_keep hrest.2 hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hn4 hk1
  have h944 : m1.getMem (top + 18446744073709550944#64) = M.getMem (top + 18446744073709550944#64) := by kept rd
  have h952 : m1.getMem (top + 18446744073709550952#64) = M.getMem (top + 18446744073709550952#64) := by kept rd
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hn4
    (by kept rd) (by kept rd) (by kept rd)⟩, pr, t1, ⟨hrest.1, hT1⟩, hck, ⟨?_, by rw [h952]; exact hlp, h47⟩, ?_, ?_⟩
  · rw [h944]
    exact (hVals trivial).2.keep fun b hb => hk1 b (.inl (by
      unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega))
  · simp only [Tactic.rf]; rw [← projected_eq]
  · simp only [Tactic.rf]; rw [← projected_eq]

/-- **The product's buffer below `NEXT`**: `ProdV`'s buffer, of `47` elements. -/
theorem prv_live {env : Env} {top : Word} {M : MachineState} {pr : List E} (h : PrV top M pr)
    (hV : ProdV env top M) :
    (M.getMem (top + 18446744073709550944#64)).toNat + 16 * pr.length ≤ (env.next M).toNat := by
  obtain ⟨hE, hl, h47⟩ := h
  obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb
  rw [hl] at hb
  rcases hb with h0 | ⟨-, hlv, -⟩
  · rw [BitVec.toNat_ofNat] at h0; omega
  · unfold Env.Live at hlv; rw [BitVec.toNat_ofNat] at hlv; omega

/-- **`PrV` kept** by a memory agreeing below `NEXT` and on the header's pointer and length words. -/
theorem prv_keep {env : Env} {top : Word} {M M' : MachineState} {pr : List E} (h : PrV top M pr)
    (hl : (M.getMem (top + 18446744073709550944#64)).toNat + 16 * pr.length ≤ (env.next M).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (h944 : M'.getMem (top + 18446744073709550944#64) = M.getMem (top + 18446744073709550944#64))
    (h952 : M'.getMem (top + 18446744073709550952#64) = M.getMem (top + 18446744073709550952#64)) :
    PrV top M' pr := by
  obtain ⟨hE, hlen, h47⟩ := h
  refine ⟨?_, by rw [h952]; exact hlen, h47⟩
  rw [h944]
  exact hE.keep fun b hb => hk b (by
    unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega)

set_option rv_sym.heap true in
/-- **The point's length against `pack_bits`, with values** (instructions 43 to 48): the projected value into the
    frame (`sp + 0x18`, `sp + 0x10`). -/
theorem p86W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S98 env ret top regs m R M ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr ∧ M.getMem (top + 18446744073709550920#64) = (Model.limbs (Model.projectedRust c.mu pr)).1 ∧
        M.getMem (top + 18446744073709550912#64) = (Model.limbs (Model.projectedRust c.mu pr)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr ∧ R .x10 = (Model.limbs (Model.projectedRust c.mu pr)).1 ∧
        R .x11 = (Model.limbs (Model.projectedRust c.mu pr)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, pr, t1, hrest, hck, hPr, hP0, hP1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h40 := claim_rdc hB hC (by omega) (c := 40#64) (by decide)
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  have hPl := prv_live hPr hV
  have hOw := proofSafe_of_owned hB.2.2.1
  rv_introT hR
  have hX := PLift.up (And.intro hB hV)
  clear hB hV
  have hVals : True → Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
      (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ PrV top M pr ∧
      (M.getMem (top + 18446744073709550944#64)).toNat + 16 * pr.length ≤ (env.next M).toNat ∧
      ProofSafe env M top (regs .x11) := fun _ => ⟨hrest, hPr, hPl, hOw⟩
  clear hrest hPr hPl hOw
  rv_symT hp stop [98] with [hL, hlim] using [hsf]
  obtain ⟨hB, hV⟩ := hX.down
  obtain ⟨hrest, hPr, hPl, hOw⟩ := hVals trivial
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e920 : (top + 18446744073709550920#64).toNat = top.toNat - 696 := by tn
  have hk : ∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat →
      ((M.setMem (top + 18446744073709550920#64) (R .x10)).setMem (top + 18446744073709550912#64)
        (R .x11)).getMem b = M.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hlay := env.layout
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h40, rfl, hc,
    base_slot' (base_slot' hB hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn),
    vec_keep3 hV (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])⟩,
    pr, t1, ⟨hrest.1, hrest.2.stack hC.tO.1.2 hT hOw hnM hk⟩, hck,
    prv_keep hPr hPl (fun b hb => hk b (.inl (by omega)))
      (by simp (disch := decide) only [Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off]), ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hP0]
  · rw [MachineState.getMem_setMem_eq, hP1]

/-- The segments' weights at `sp + 0x248`: `eq_kernel` of the point from `k` on, in a buffer allocated since the
    entry. -/
def SegW (env : Env) (top : Word) (m M : MachineState) (c : KeccakClaim) (k : Nat) : Prop :=
  Spec.Multilinear.FreshVecE env m M (top + 18446744073709551480#64) (Model.eqKernelRust (c.point.drop k))

-- The executor through `eq_kernel`'s functional contract, then the values carried across it: above the default
-- budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The segments' `eq_kernel` with values** (instructions 49 to 55): through `eq_kernel`'s functional contract
    (`EqKernelW.FnT`), on the point from `pack_bits` on. -/
theorem p98W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ SegV env top M) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr ∧ M.getMem (top + 18446744073709550920#64) = (Model.limbs (Model.projectedRust c.mu pr)).1 ∧
        M.getMem (top + 18446744073709550912#64) = (Model.limbs (Model.projectedRust c.mu pr)).2 ∧
        SegW env top m M c ((regs .x12).toNat - 4)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S98 env ret top regs m R M ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr ∧ M.getMem (top + 18446744073709550920#64) = (Model.limbs (Model.projectedRust c.mu pr)).1 ∧
        M.getMem (top + 18446744073709550912#64) = (Model.limbs (Model.projectedRust c.mu pr)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h12, h10, hle, hB, hV⟩, pr, t1, hrest, hck, hPr, hP0, hP1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h32 := claim_rdc hB hC (by omega) (c := 32#64) (by decide)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpt := vec_slice hC.cC.2.2.2.1 hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
  have hsl := suffix_slice (q := m.getMem (regs .x15 + 32#64)) (l := m.getMem (regs .x15 + 40#64)) (k := R .x10)
    (hpt.imp_right fun h => h.2) (by rw [← h12]; exact BitVec.le_def.1 hle)
  rw [← h32, ← h12] at hsl
  have hek' := hek (c.point.drop (R .x10).toNat)
  have hPl := prv_live hPr hV
  have hlay := env.layout
  obtain ⟨-, ⟨qp, cp, hvp, hlp⟩, -, -⟩ := claimAt_keep hCA hB hC (by omega) hS hT
  have hqp : M.getMem (regs .x15 + 32#64) = qp := by
    have := hvp.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    simp only [Layouts.KeccakClaim.point, BitVec.reduceAdd] at this
    exact this
  have hl40 : R .x12 = BitVec.ofNat 64 c.point.length := by
    have := hvp.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    simp only [Layouts.KeccakClaim.point, BitVec.reduceAdd, List.length_map] at this
    rw [h12, ← claim_rdc hB hC (by omega) (c := 40#64) (by decide)]; exact this
  have hbp := hvp.elems.1
  simp only [Layouts.E.byteSize, List.length_map] at hbp
  unfold Env.Live at hlp
  simp only [Layouts.E.byteSize, List.length_map] at hlp
  have hk : (R .x10).toNat ≤ c.point.length := by
    have := BitVec.le_def.1 hle; rw [hl40, BitVec.toNat_ofNat] at this; omega
  have hk4 : (R .x10).toNat = (regs .x12).toNat - 4 := by
    rw [h10, BitVec.toNat_add, BitVec.toNat_ofNat]; rw [h10] at hk; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hk
    omega
  have hsh : R .x10 <<< 4 = BitVec.ofNat 64 (16 * (R .x10).toNat) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hD := Multilinear.OwnSliceT.EListAt.drop hvp.elems (R .x10).toNat
  rw [← List.map_drop, ← hsh] at hD
  have hAr : True → M.getMem (regs .x15 + 32#64) = qp ∧ R .x12 - R .x10 =
      BitVec.ofNat 64 (List.map Model.limbs (List.drop (R .x10).toNat c.point)).length ∧
      env.Live M (qp + R .x10 <<< 4) (Layouts.E.byteSize * (List.drop (R .x10).toNat c.point).length) := fun _ => by
    refine ⟨hqp, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [hl40, BitVec.toNat_sub_of_le (by rw [← hl40]; exact hle), List.length_map, List.length_drop,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · unfold Env.Live; rw [hsh, toNat_add_ofNat (by omega)]
      simp only [Layouts.E.byteSize, List.length_drop]; omega
  have hDv : True → EListAt M (qp + R .x10 <<< 4) ((List.drop (R .x10).toNat c.point).map Model.limbs) :=
    fun _ => hD
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hsl))
  clear hB hV hpt hsl h12 h10 hle h32 hqp hl40 hbp hlp hk hsh hD hvp
  rv_symT hp stop [112] with [hL, hlim] using [hek']
  all_goals obtain ⟨hB, hV, hsl⟩ := hX.down
  · exact hsl
  · exact (hAr trivial).2.1
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [(hAr trivial).1]; exact hDv trivial
  · rw [(hAr trivial).1]; exact (hAr trivial).2.2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      rw [e] at ha
      exact .inl ⟨by omega, by omega⟩) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      rw [e] at ha
      exact .inl ⟨by omega, by omega⟩)
  have e488 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hk1 : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat - 720 ≤ b.toNat →
      b.toNat < top.toNat - 136 ∨ top.toNat - 112 ≤ b.toNat → m1.getMem b = M.getMem b := fun b h1 h2 =>
    keep1_2 b (by rw [e488]; omega) fun ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      rw [e] at ha
      have := hlay; omega
  have hn1 := hret1_14.1
  obtain ⟨ptr, cap, hvS, hfS⟩ := hret1_24
  have e920 : (top + 18446744073709550920#64).toNat = top.toNat - 696 := by tn
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e944 : (top + 18446744073709550944#64).toNat = top.toNat - 672 := by tn
  have e952 : (top + 18446744073709550952#64).toNat = top.toNat - 664 := by tn
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hret1_14.1
    (by keptS rd) (by keptS rd) (by keptS rd),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, pr, t1,
    ⟨hrest.1, tr_keep hrest.2 hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hn1 fun b hb => hk1 b
      (by omega) (by omega)⟩, hck,
    prv_keep hPr hPl (fun b hb => hk1 b (.inl hb) (by have := hlay; omega))
      (hk1 _ (by omega) (by omega)) (hk1 _ (by omega) (by omega)),
    by rw [hk1 _ (by omega) (by omega)]; exact hP0, by rw [hk1 _ (by omega) (by omega)]; exact hP1, ?_⟩
  rw [← hk4]
  refine ⟨ptr, cap, hvS, hfS.imp_right fun h => ⟨le_trans hn0 h.1, h.2⟩⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.projected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.projected_eq

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.claimAt_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.claimAt_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p68W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p68W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p86W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p86W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p98W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p98W
