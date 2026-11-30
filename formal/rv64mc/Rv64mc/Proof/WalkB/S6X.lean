/-
  Rv64mc.Proof.WalkB.S6X

  `walk`'s part `S6X` (template labels 524 to 541) with no abort accepted: `S6B`'s run (`WalkB.S6`) from `I524X` to
  `I541X`, carrying the column claims' count word (not `0`), `H5` and `H5B` of their buffer (capacity `sp + 0x3c8`,
  pointer `sp + 0x3d0`) across `verify_keccak` as `WalkT.vk_sealedS` carries `H5`: the call writes only its result,
  the sponge and the stream offset, all in `walk`'s frame below `sp + 0x3c8` and apart from the words `W5`, so the
  memory after it is `Rl` to the one before, hence `RelB` (`RelB.of_rl`).

  ## Main definitions

  * `VkPreX`, `VkPostX`

  ## Main results

  * `vkSealedX`, `s6X`
-/

import Rv64mc.Proof.WalkB.S6
import Rv64mc.Proof.WalkB.DefsX

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr VkPre VkPost B6 row5 row5_w I524 I541 X192 H5 Rl W5)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `VkPreB` with the column claims' count word not `0`, `H5` and `H5B` of their buffer, sealed. -/
@[irreducible] def VkPreX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  VkPreB env ret top regs m r M' ∧ M'.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M' (M'.getMem (top + 18446744073709551320#64)) (M'.getMem (top + 18446744073709551328#64)) ∧
    H5B env top M' (M'.getMem (top + 18446744073709551320#64)) (M'.getMem (top + 18446744073709551328#64))

/-- `VkPostB` with the column claims' count word not `0`, `H5` and `H5B` of their buffer after the call, sealed. -/
@[irreducible] def VkPostX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VkPostB env ret top regs m r M' r' m' ∧ m'.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m m' (m'.getMem (top + 18446744073709551320#64)) (m'.getMem (top + 18446744073709551328#64)) ∧
    H5B env top m' (m'.getMem (top + 18446744073709551320#64)) (m'.getMem (top + 18446744073709551328#64))

/-- A word below `NEXT` lies below `walk`'s frame. -/
private theorem below_sp {M : MachineState} {top b : Word} (hn : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hb : b.toNat < (env.next M).toNat) :
    b.toNat < top.toNat - 1264 := by
  have := env.layout; omega

/-- A word `W5` reads lies in `walk`'s frame. -/
private theorem w5_sp {top b : Word} (hb : W5 top b) : top.toNat - 1264 ≤ b.toNat := by
  rcases hb with h | h | h
  · exact (Nat.sub_le_sub_left (by decide) _).trans h.1
  · exact (Nat.sub_le_sub_left (by decide) _).trans h.1
  · exact (Nat.sub_le_sub_left (by decide) _).trans h.1

/-- The words `verify_keccak` writes, against `walk`'s frame (`top = t`), the words `W5` among them. -/
private theorem out_nat {t a : Nat} (ht : 1264 ≤ t)
    (h : (t - 560 ≤ a ∧ a < t - 560 + 88) ∨ (t - 1112 ≤ a ∧ a < t - 1112 + 328) ∨ a = t - 776) :
    t - 1264 ≤ a ∧ a < t - 472 ∧ ¬ ((t - 1184 ≤ a ∧ a < t - 1152) ∨ (t - 1144 ≤ a ∧ a < t - 1128) ∨
      (t - 752 ≤ a ∧ a < t - 560)) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1264 := ⟨t - 1264, by omega⟩
  simp only [show u + 1264 - 560 = u + 704 by omega, show u + 1264 - 1112 = u + 152 by omega,
    show u + 1264 - 776 = u + 488 by omega, show u + 1264 - 1264 = u by omega, show u + 1264 - 472 = u + 792 by omega,
    show u + 1264 - 1184 = u + 80 by omega, show u + 1264 - 1152 = u + 112 by omega,
    show u + 1264 - 1144 = u + 120 by omega, show u + 1264 - 1128 = u + 136 by omega,
    show u + 1264 - 752 = u + 512 by omega] at h ⊢
  omega

/-- **`verify_keccak`'s no-abort contract at its call** (label 540), from `VkPreX` to `VkPostX`. -/
theorem vkSealedX {p : Lprog (Op Reg) Reg} {j needK : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hvk : HoldsT env p j needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needK (VkPreX env ret top regs m) (VkPostX env ret top regs m) Keccak.VerifyKeccakT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono (vkSealedB (ret := ret) hvk hC hlim htop hal)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', by unfold VkPreX at hcp; exact hcp.1, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold VkPreX at hcp
  obtain ⟨hv, h0, hH, hHB⟩ := hcp
  unfold VkPreB at hv
  obtain ⟨hv, -⟩ := hv
  unfold VkPre at hv
  obtain ⟨e2, e10, e11, -, -, hB, -⟩ := hv
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
    simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
  have hO' : ∀ a, Keccak.VerifyKeccakT.Out r M' a →
      top.toNat - 1264 ≤ a.toNat ∧ a.toNat < top.toNat - 472 ∧ ¬ W5 top a := fun a h => by
    unfold Keccak.VerifyKeccakT.Out at h
    rw [e10, e11] at h
    refine out_nat (by omega) ?_
    rcases h with h | h | h
    · unfold InRange at h; rw [es] at h; exact .inl h
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; exact .inr (.inl h)
    · rw [h, e336]; exact .inr (.inr rfl)
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Keccak.VerifyKeccakT.Out r M' b → m'.getMem b = M'.getMem b :=
    fun b h1 h2 => hf.getMem_above (by omega) (by rw [hsp]; exact h1) h2
  have kt : ∀ b : Word, top.toNat - 472 ≤ b.toNat → m'.getMem b = M'.getMem b :=
    fun b hb => ka b ((Nat.sub_le_sub_left (by decide) _).trans hb) fun ho => by have := (hO' b ho).2.1; omega
  have hr : Rl env top M' m' (M'.getMem (top + 18446744073709551328#64)).toNat
      ((M'.getMem (top + 18446744073709551328#64)).toNat + 48 * (M'.getMem (top + 18446744073709551320#64)).toNat) :=
    ⟨hf.1, fun b hb _ => hf.getMem_below_next hnM hb fun ho =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (below_sp hnM hlim hb) (hO' b ho).1),
      fun b hb => kt b (by omega),
      fun b hb => ka b (w5_sp hb) fun ho => (hO' b ho).2.2 hb⟩
  unfold VkPostX
  rw [kt _ (by tn), kt _ (by tn), kt _ (by tn)]
  exact ⟨hP, h0, hH.keep hr, hHB.keep (RelB.of_rl (by omega) hr)⟩

/-- **`S6X`**: from `I524X`, `verify_keccak` with no abort, to `I541X`. -/
theorem s6X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hvk : HoldsT env p L.verifyKeccak.idx needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out) :
    S6X env p i need := by
  intro Q ret top rest regs m hstk hal hW hx2 hC hCB houts R M hI
  have g541 : Goes env p i Q ret top rest regs m 1082 I541X := houts (1082, I541X) (by simp)
  clear houts
  obtain ⟨hI, h0, hH, hHB⟩ := hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hIB := hI
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hRows, h13, h70⟩, hTB, hLM⟩ := hI
  have hfit : (env.next M).toNat + cS6 ≤ env.heapEnd.toNat := by
    have f1 := hTB.2.2
    have f2 := hCB.fit
    have ew : wB = k5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f2
    linarith
  obtain ⟨l, bc, hBL, hOk, -, -, -, hRW⟩ := hLM
  have hn6 : (M.getMem (top + 18446744073709550392#64)).toNat = 6 := hRW.1
  have h92 : (M.getMem (M.getMem (top + 18446744073709550400#64) + 280#64)).toNat = 92 := by
    have := (hRW.2 5 (by decide)).2.1
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  obtain ⟨hls, h30⟩ := logSteps_word hBL hOk
  have hd := depth_word hBL hOk
  have hvk' := vkSealedX (ret := ret) hvk hC hlim htop hal
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB6 : B6 env ret top regs m M := ⟨hB, hO, hLS, hW3, hCl, h70⟩
  have h5 := PLift.up fun hc => row5_w hRows h13 hc hW'
  have hX := PLift.up (And.intro hB6 (And.intro hRows (And.intro hTB (And.intro hfit (And.intro hls
    (And.intro hd (And.intro h0 (And.intro hH hHB))))))))
  replace hC := fun (_ : True) => hC
  replace hIB := fun (_ : True) => hIB
  clear hB hO hLS hW3 hCl h70 hB6 hRows hTB hfit hls hd hBL hOk hRW hCB h0 hH hHB
  rv_introT hR'
  rv_symT hp stop [1082, 1496, 1518] with [hL, hlim] using [hvk']
  -- `evaluations[OP_KECCAK]`: six rows
  · exfalso; have := BitVec.le_def.1 hc; rw [h13] at this; simp only [BitVec.toNat_ofNat] at this; omega
  · exact (h5.down (by assumption)).2.2.2.1
  · exact (h5.down (by assumption)).2.2.2.2
  -- `values[40..65]`: `92` values
  · exfalso; have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega
  · exact (h5.down (by assumption)).1.1
  · exact (h5.down (by assumption)).1.2
  · exact (h5.down (by assumption)).2.1.1
  · exact (h5.down (by assumption)).2.1.2
  · exact (h5.down (by assumption)).2.2.1.1
  · exact (h5.down (by assumption)).2.2.1.2
  · obtain ⟨hB6, hRows, hTB, hfit, hls, hd, h0, hH, hHB⟩ := hX.down
    rw [h13] at hc_1
    obtain ⟨v1, v2⟩ := row5 hRows (BitVec.lt_def.1 hc_1)
    have o1 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v1
    have o2 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
    have hl := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hl
    unfold VkPreX
    refine ⟨?_, h0, hH, hHB⟩
    unfold VkPreB
    refine ⟨?_, hTB.1, hTB.2.1, rfl, ?_, ?_, ?_, hfit⟩
    rotate_left
    · show (M.getMem (top + 18446744073709551040#64)).toNat ≤ 30
      rw [hls]; exact h30
    · show 8 < (M.getMem (top + 18446744073709551048#64)).toNat
      rw [hd]; decide
    · show (M.getMem (top + 18446744073709551048#64)).toNat ≤ 12
      rw [hd]
    unfold VkPre
    refine ⟨rfl, rfl, rfl, Multilinear.OwnSliceT.OwnSlice.of_bufT o1.1 o1.2.1 hnx, ?_, hB6⟩
    have s2 := ((Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550352#64) o2.1 o2.2.1
      hnx).drop (k := 40) (by omega)).take (k := 25) (by omega)
    rw [show (640#64 : Word) = BitVec.ofNat 64 (16 * 40) from rfl]
    exact s2
  · unfold VkPostX at hret1_16
    obtain ⟨hP, b0, bH, bHB⟩ := hret1_16
    have hfin := fin541B hlim (hC trivial) (hIB trivial) hP
    unfold VkPostB at hP
    obtain ⟨hv, -⟩ := hP
    unfold VkPost at hv
    obtain ⟨⟨bB, bO, bL, b3, bC, b70⟩, k3d8, bres⟩ := hv
    exact g541 _ _ ⟨⟨⟨⟨rfl, hR8, bB, bO⟩, bL, b3, bC, h22.trans k3d8.symm, bres, b70⟩, hfin⟩, b0, bH, bHB⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s6X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s6X
