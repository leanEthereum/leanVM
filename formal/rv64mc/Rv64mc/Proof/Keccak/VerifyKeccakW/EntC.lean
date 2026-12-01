/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.EntC

  `VerifyKeccakT.p103` with values (labels 103 to 114, `p103W`): `samples(5)` into `sp + 0x560` through `Ent.saW`
  (the model's `samples 5`, `Model.samples_some`), `eq_kernel` of it into `sp + 0x80` through `Ent.ekW` (the slice
  its header names, `slice_mu`); to `I114W`, what is left `afterLanes segment (eqKernelRust lanePt)`, the segment and
  the point kept.

  ## Main results

  * `p103W`, `slice_mu`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.EntB

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env}

/-- **A vector's elements are the slice its header names**, allocated. -/
theorem slice_mu {M : MachineState} {a : Word} {xs : List E} (hm : MuW env M a xs) :
    SliceArgs EListAt M (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) (xs.map Model.limbs) ∧
      env.Live M (M.getMem (a + 8#64)) (Layouts.E.byteSize * xs.length) := by
  obtain ⟨ptr, cap, hv, hl⟩ := hm
  have ep : M.getMem (a + 8#64) = ptr := hv.ptr_eq
  rw [ep]
  exact ⟨⟨hv.len_eq, hv.elems⟩, by simpa only [List.length_map] using hl⟩

/-- `HeapKept` composes. -/
theorem HeapKept.trans' {M X Y : MachineState} (h1 : HeapKept env M X) (h2 : HeapKept env X Y) :
    HeapKept env M Y :=
  ⟨le_trans h1.1 h2.1, fun b hb => (h2.2 b (by have := h1.1; omega)).trans (h1.2 b hb)⟩

set_option rv_sym.heap true in
/-- **The lanes' challenges and kernel with values** (labels 103 to 114): from `J103W` to `I114W`. -/
theorem p103W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needK : Nat} (hnS : 2544 + needS ≤ need) (hnK : 2544 + needK ≤ need)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, I114W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J103W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h18, h19, h20, h4, w48, w40, w20, w10, v50, h8, h9, v68, hB⟩, segment, tk, ⟨hrun, hT⟩, hsl,
    hM50, hM68⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hT0 : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  obtain ⟨lanePt, t3, hsr, hl5⟩ := Model.samples_some 5 tk
  have hsa2 := saW (ret := ret) hsa hsP hC.tO hlim htop h16 hT0 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide) hsr (by decide) (by decide)
  have hek' := ekW (ret := ret) hek hC.tO hlim htop h16 hT0 (s := 18446744073709549200#64) (by decide)
    (by decide) (by decide) t3 lanePt
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x18 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2', h18, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro w48 (And.intro w40 (And.intro w20 (And.intro w10
    (And.intro v50 (And.intro h8 (And.intro h9 v68))))))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hT (And.intro hsl (And.intro hM50 (And.intro hM68
    (And.intro hsr hl5)))))
  clear hB h2' h18 h19 h20 w48 w40 w20 w10 v50 h8 h9 v68 hrun hT hsl hM50 hM68 hsr hl5
  rv_introT hR
  rv_symT hp stop [228] with [hL, hlim] using [hsa2, hek']
  · obtain ⟨-, hT, -⟩ := hV trivial
    have hB := hX.down.1
    unfold SaPreW TrPre
    exact ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hB⟩,
      keepHA_tr hB hT0 hT (keepHA_slot hB hlim (by decide)), rfl⟩
  · unfold SaPostW SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hH1, hM1, hT1⟩ := hret1_16
    have ok1 := vecOk_of v1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ok1
    have hs := slice_mu hM1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    unfold EkPreW EkPre
    exact ⟨⟨rfl, rfl, e_ekSlice ok1 b1.1.1.2.1, b1⟩, hT1, hs⟩
  · unfold SaPostW SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hH1, hM1, hT1⟩ := hret1_16
    unfold VPostW VPost at hret2_16
    obtain ⟨⟨b2, f2, v2⟩, hK2, hT2, hM2⟩ := hret2_16
    obtain ⟨hrun, -, hsl, hM50, hM68, hsr, hl5⟩ := hV trivial
    obtain ⟨hB, w48, w40, w20, w10, v50, h8, h9, v68⟩ := hX.down
    have rd2 := fun c h1 h2 => fk_rd (c := c) f2 hlim (by decide) h1 h2
    have rd1 := fun c h1 h2 => fk_rd (c := c) f1 hlim (by decide) h1 h2
    have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := le_trans hret1_14.1 hret2_14.1
      rw [next_slot hlim (by decide)] at this
      exact this
    have rd : ∀ c : Word, 18446744073709549072 ≤ c.toNat →
        (c.toNat + 8 ≤ 18446744073709549200 ∨ 18446744073709549224 ≤ c.toNat) →
        (c.toNat + 8 ≤ 18446744073709550448 ∨ 18446744073709550472 ≤ c.toNat) →
        c ≠ 18446744073709549128#64 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 h4 => by
      rw [rd2 _ h1 h2, rd1 _ h1 h3, Transcript.getMem_setMem_off h4]
    have hH : HeapKept env M m2 :=
      HeapKept.trans' (HeapKept.trans' (KeepHA.heap (keepHA_slot (c := 18446744073709549128#64)
        (v := regs .x11) hB hlim (by decide))) hH1) (KeepHA.heap hK2)
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, h4, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, v2, b2⟩, segment, lanePt, t3,
      ⟨hrun.trans (run_bind_some hsr), hT2⟩, hsl, hl5, ?_, ?_, hM2⟩
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w40
    · rw [rd2 _ (by decide) (by decide), rd1 _ (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w20
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w10
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w48
    · refine VerifyLayerT.vec_keep3 v50 hn2 ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))
    · show R .x8 = _
      rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact h8
    · show R .x9 = _
      rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact h9
    · refine VerifyLayerT.vec_keep3 v68 hn2 ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))
    · refine muW_hdr hM50 hH ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))
    · refine muW_hdr hM68 hH ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))

end Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.slice_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.slice_mu

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.HeapKept.trans'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.HeapKept.trans'

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.p103W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.p103W
