/-
  Rv64mc.Proof.Bus.GkrB.Tail

  The layer's tail of `verify_gkr_grand_products` with no abort (`GkrT.Tail`'s `tl_ok`): the new point
  `concat(samples, challenges)` through `concat`'s second contract (`cc_sealedB`: within `bCc depth`, the result of
  the step plus the challenges' length, the tag kept), then the loop's head with `layer` less the step (`HInvB`: the
  point of `depth - layer` elements, the room for the remaining layers by `lx_next`; and the point's buffer `Placed`,
  for the next layer's `from_iter`) or the `Ok` (`OInvB`).

  ## Main definitions

  * `CcPreB`, `CcPostB`

  ## Main results

  * `cc_sealedB`, `tl_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Fin

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM VecOk FKeep TInv HInv SlOk CcPre CcPost frs vecT_of vecOk_of base_frame
  fkeep_of bs_slot next_slot tr_low)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `concat`'s arguments with no abort, sealed: `CcPre`, the heap holding `concat`'s budget at the two headers'
    lengths (at `sp + 0x98` and `sp + 0xb0`). -/
@[irreducible] def CcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  CcPre env ret top regs m r M' ∧
    (env.next M').toNat + (144 * ((M'.getMem (top + 18446744073709551352#64)).toNat +
      (M'.getMem (top + 18446744073709551376#64)).toNat) + 544) ≤ env.heapEnd.toNat

/-- After `concat` with no abort, sealed: `CcPost`, its heap use, the result's length the sum of the headers', the
    tag kept. -/
@[irreducible] def CcPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CcPost env ret top regs m r M' r' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + (144 * ((M'.getMem (top + 18446744073709551352#64)).toNat +
      (M'.getMem (top + 18446744073709551376#64)).toNat) + 544) ∧
    (m'.getMem (top + 18446744073709551400#64)).toNat = (M'.getMem (top + 18446744073709551352#64)).toNat +
      (M'.getMem (top + 18446744073709551376#64)).toNat ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- **`concat`'s second contract at its call**, from `CcPreB` to `CcPostB`. -/
theorem cc_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : CcW env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CcPreB env ret top regs m) (CcPostB env ret top regs m) SretVecOut := by
  have hsr : (top + 18446744073709551384#64).toNat = top.toNat - 232 := by tn
  have hsa : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hsb : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  have l1 : top + 18446744073709551336#64 + 16#64 = top + 18446744073709551352#64 := by
    rw [BitVec.add_assoc]; rfl
  have l2 : top + 18446744073709551336#64 + 24#64 + 16#64 = top + 18446744073709551376#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreB CcPre at hcp
    obtain ⟨⟨e2, e10, e11, hv1, hv2, hB⟩, hfit⟩ := hcp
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
    unfold Runtime.ConcatVecEB.PreB Runtime.ConcatVecET.PreT SretPre Fits Runtime.ConcatVecEB.cvBudget
    rw [e2, e10, e11, h24, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, l1, l2]
    rw [eb]
    refine ⟨⟨hoR, hwR, by rw [hsr]; omega, hoA, by rw [hsa]; omega, vecT_of hwA' (by rw [hsa]; omega) rfl
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hv1,
      vecT_of hwB (by rw [hsb]; omega) rfl (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hv2⟩, hfit⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreB CcPre at hcp
    obtain ⟨⟨e2, e10, e11, -, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPostB CcPost
    obtain ⟨⟨hV, hlen, -⟩, hn⟩ := hP
    unfold Runtime.ConcatVecEB.cvBudget at hn
    rw [e10] at hV hlen
    rw [e11] at hn hlen
    simp only [Runtime.VecHdrT.vecLen_eq] at hn hlen
    rw [l1, l2] at hn hlen
    have ho : ∀ a, SretVecOut r M' a → top.toNat - 232 ≤ a.toNat ∧ a.toNat < top.toNat - 208 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, hsr, h24] at h; omega
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have hbf := base_frame hB hlim hf hc hst (fun a h => ⟨by have := ho a h; omega, by have := ho a h; omega⟩)
      fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho
    have hlay := env.layout
    have hnm := hB.1.1.1
    have hnx := hB.1.1.2.1
    have hw := (tr_low hO hB).1
    refine ⟨⟨hbf.1, fkeep_of hO hB hlim hf fun a h => .inl (ho a h), ?_⟩, hn, ?_, ?_⟩
    · have := vecOk_of hV
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this
    · have e : top + 18446744073709551384#64 + 16#64 = top + 18446744073709551400#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [← e]; exact hlen
    · refine hbf.2 _ ?_ fun h => ?_
      · rcases hw with h | h <;> omega
      · have := ho _ h; rcases hw with h | h <;> omega

/-- The step taken off a nonzero layer leaves its difference. -/
theorem sub_step {layer : Word} (h : layer ≠ 0#64) :
    (layer - (2#64 - (layer &&& 1#64))).toNat + (2#64 - (layer &&& 1#64)).toNat = layer.toNat := by
  have h0 : layer.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
  have hs := stepN (layer := layer)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
  omega

/-- `concat`'s `Fits` from the running bound `c6`. -/
theorem fit_cc {N N0 d hE y x : Nat} (hN : N ≤ N0 + c6 d) (hf : N0 + pL d ≤ hE) (hy : y ≤ 2) (hx : x ≤ d) :
    N + (144 * (y + x) + 544) ≤ hE := by
  have := c_vals d
  omega

/-- After `concat`, within the layer's budget. -/
theorem cc_next {N N1 N0 d y x : Nat} (hN : N ≤ N0 + c6 d) (h1 : N1 ≤ N + (144 * (y + x) + 544)) (hy : y ≤ 2)
    (hx : x ≤ d) : N1 ≤ N0 + pL d := by
  have := c_vals d
  omega

set_option rv_sym.heap true in
/-- **The layer's tail** (instruction 378) with no abort: the new point, then the loop's head with `layer` less the
    step, or the `Ok`. -/
theorem tl_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 416 + needC ≤ need)
    (hcc : CcW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat)
    (hH : ∀ R M, HInvB env ret top regs m (layer - (2#64 - (layer &&& 1#64))) R M →
      Runtime.WinB.Placed env M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, hB, h30, h68, hVc, hVy, hVv⟩, hLX, hxl, hyl⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hcc' := cc_sealedB (ret := ret) hcc hC.tO hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 := ⟨h2, h8, h9, h18, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hfit := lx_fit hLX hl0
  have hsub := sub_step hl0
  have hst := step_mem (layer := layer)
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hVy (And.intro hVv
    (And.intro hLX (And.intro hxl hyl))))))))
  clear hB h2 h8 h9 h18 h19 h30 h68 hVc hVy hVv hLX hxl hyl
  rv_introT hR
  rv_symT hp stop [162, 814] with [hL, hlim] using [hcc']
  · obtain ⟨hB, -, -, hVc, hVy, -, hLX, hxl, hyl⟩ := hX.down
    unfold CcPreB CcPre
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_, by bmf; exact hB⟩, ?_⟩
    · rdf; exact hVy.mono (by nxf; exact le_refl _)
    · rdf; exact hVc.mono (by nxf; exact le_refl _)
    · nxf; rdf
      exact fit_cc hLX.1 hfit (by rw [hyl]; omega) (by omega)
  all_goals
    unfold CcPostB CcPost at hret1_16
    obtain ⟨⟨b1, f1, hP⟩, hnb, hlen, htg⟩ := hret1_16
    obtain ⟨hB, h30, h68, -, -, hVv, hLX, hxl, hyl⟩ := hX.down
    have hn1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hn1 hnb
    simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at hlen hnb
    simp (disch := decide) only [tag_slot hC.tO hB hlim] at htg
    rw [hyl] at hlen hnb
    have hyb : (2#64 - (layer &&& 1#64)).toNat ≤ 2 := by omega
  · rw [h68] at hc
    refine hH _ _ ⟨⟨rfl, rfl, by show layer - M.getMem _ = _; rw [h68], rfl, rfl, rfl, hc, b1, ?_,
      ⟨_, hVv.mono hn1⟩, ⟨_, hP⟩⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact h30
    · exact hLX.2.2.1
    · rw [htg]; exact hLX.2.1
    · rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact hLX.2.2.1
    · show (MachineState.getMem m1 (top + 18446744073709551400#64)).toNat + _ = _
      rw [hlen]; omega
    · exact lx_next hLX.2.2.2 (cc_next hLX.1 hnb hyb (by omega)) (by omega)
    · show Runtime.WinB.Placed env m1 (MachineState.getMem m1 (top + 18446744073709551392#64))
        (16 * (MachineState.getMem m1 (top + 18446744073709551400#64)).toNat)
      obtain ⟨hb, hl, -⟩ := hP
      rcases hb with h0 | ⟨-, hlv, -⟩
      · omega
      · unfold Env.Live at hlv
        exact .inl (by omega)
  · rw [h68] at hc
    rw [hc] at hsub
    have ht : MachineState.getMem m1 (regs .x12) = 0#64 := by rw [htg]; exact hLX.2.1
    have hl : (MachineState.getMem m1 (top + 18446744073709551400#64)).toNat = dN regs := by
      rw [hlen]; simp only [BitVec.toNat_ofNat] at hsub; omega
    exact okr_okB env p i L hp hstk (by omega) hW hC hfin _ _ ⟨⟨rfl, rfl, b1, hP, hVv.mono hn1⟩, ht, hl⟩

end Rv64mc.Proof.Bus.GkrB
