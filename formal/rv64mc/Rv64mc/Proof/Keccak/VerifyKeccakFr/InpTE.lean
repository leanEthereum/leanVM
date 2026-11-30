/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTE

  The rest of `verify_keccak`'s `Ok` with the openings' freshness (label 558 to the epilogue, `p558F`):
  `VerifyKeccakW.Inp.p558W` re-run from `T558F` to `FInvS`. The eight stores put the slices' capacity and pointer
  (`s3`, `s4`) and the committed outputs' (`sp + 0x38`, `sp + 0x150`) after the inputs' point, whose two words they
  keep: `FreshPost` from `T558F`'s three `FrV` facts, the outputs' capacity not the niche where the run has
  committed outputs (`OutsAt2`, `muW_ne`).

  ## Main results

  * `p558F`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyKeccakW.Inp
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- **The rest of the `Ok` with the openings' freshness** (label 558): `p558W`, and `FreshPost` at the epilogue. -/
theorem p558F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvS env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T558F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2', h8, hB, hpt, hsc, hout⟩, claim, outs, low, slot, slices, t3, hrun, hmu, hVT⟩, hxo, hxs, hxi⟩
  have hT := hT_of hP h2
  have hS : top.toNat ≤ (regs .x10).toNat := h2 ▸ hP.2.1.2.1.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨h2', h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up (And.intro hB (And.intro hpt (And.intro hsc (And.intro hout (And.intro hmu (And.intro hVT
    (And.intro hxo (And.intro hxs hxi))))))))
  clear hB hpt hsc hout h2' h8 hmu hVT hxo hxs hxi
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  obtain ⟨hB, hpt, hsc, hout, hmu, hVT, hxo, hxs, hxi⟩ := hX.down
  have hlay := env.layout
  have hr88 : (regs .x10).toNat + 88 < 2 ^ 64 := by
    have := hC.oS.2; simpa using this
  have hhX := st8_heap (M := M) hr88 (by omega) hB.1.1.2.1 (R .x19) (R .x20)
    (M.getMem (top + 18446744073709549120#64)) (M.getMem (top + 18446744073709549128#64))
    (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)) (R .x25)
    (M.getMem (top + 18446744073709549144#64))
  have hat := st8_at (M := M) hr88 (R .x19) (R .x20)
    (M.getMem (top + 18446744073709549120#64)) (M.getMem (top + 18446744073709549128#64))
    (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)) (R .x25)
    (M.getMem (top + 18446744073709549144#64))
  have hout' := fun (x : Word) (hx : x.toNat < (regs .x10).toNat + 24 ∨ (regs .x10).toNat + 88 ≤ x.toNat) =>
    st8_out (M := M) hr88 hx (R .x19) (R .x20)
    (M.getMem (top + 18446744073709549120#64)) (M.getMem (top + 18446744073709549128#64))
    (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)) (R .x25)
    (M.getMem (top + 18446744073709549144#64))
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hn := hhX.1
  refine hfin _ _ ⟨⟨⟨rfl, ok_fin hB hC hlim hpt hsc hout⟩, ?_⟩, ?_⟩
  · unfold Spec.Keccak.VerifyKeccak.Post
    rw [hrun]
    simp only [Spec.Keccak.VerifyKeccak.OpeningsAt, Layouts.KeccakOpenings.inputs,
      Layouts.KeccakOpenings.outputs, Nat.reduceAdd]
    refine ⟨⟨?_, ?_, ?_⟩, trK hB hC hT hVT.1 hhX fun b h1 hno => hout' b (by unfold InRange at hno; omega)⟩
    · rw [show regs .x10 + BitVec.ofNat 64 0 = regs .x10 from BitVec.add_zero _]
      exact muW_k3 hmu hhX (hout' _ (.inl (by omega))) (hout' _ (.inl (by omega))) (hout' _ (.inl (by omega)))
    · refine muW_of_slc (hVT.2.2.2.2.2.1.keep hhX) hat.1 ?_ ?_
      · rw [BitVec.add_assoc]; exact hat.2.1
      · rw [BitVec.add_assoc]; exact hat.2.2.1
    · have ho := hVT.2.2.1
      unfold OutsAt2 at ho
      rcases outs with _ | ⟨pt, w⟩
      · exact hat.2.2.2.1.trans ho
      · obtain ⟨hm, hc, hw1, hw2⟩ := ho
        have hs := (slc_of_muW hm).keep hhX
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
        refine ⟨muW_of_slc hs (hat.2.2.2.1.trans hc) ?_ ?_, ?_⟩
        · rw [BitVec.add_assoc]; exact hat.2.2.2.2.1
        · rw [BitVec.add_assoc]; exact hat.2.2.2.2.2.1
        · unfold EAt
          simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
          exact ⟨hat.2.2.2.2.2.2.1.trans hw1, hat.2.2.2.2.2.2.2.trans hw2⟩
  · unfold FreshPost
    rw [hrun]
    simp only [FreshAt, vecCap, vecPtr, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.KeccakOpenings.inputs,
      Layouts.KeccakOpenings.outputs, Nat.reduceAdd, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨?_, ?_, fun pw hpw => ?_⟩
    · rw [hout' _ (.inl (by omega)), hout' _ (.inl (by omega))]
      exact hxi.mono hn
    · rw [hat.1, hat.2.1]
      exact hxs.mono hn
    · rw [hat.2.2.2.1, hat.2.2.2.2.1]
      have ho := hVT.2.2.1
      obtain ⟨pt, w⟩ := pw
      have hpw' : outs = some (pt, w) := hpw
      subst hpw'
      obtain ⟨hm, hc, -, -⟩ := ho
      exact (hxo.resolve_left (by rw [hc]; exact muW_ne hm)).mono hn

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.p558F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.p558F
