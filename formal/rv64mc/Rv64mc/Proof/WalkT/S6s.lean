/-
  Rv64mc.Proof.WalkT.S6s

  The part `S6` of `walk` (template labels 524 to 541) from `I524a` to `I541s`: `s6`'s run with `verify_keccak`'s
  sealed contract strengthened to carry the column claims' count word (`≠ 0`) and `H5` of their buffer across the
  call (`vk_sealedS`). The call writes only its result at `sp + 0x2c0`, the sponge and the stream offset, all in
  `walk`'s frame below `sp + 0x3c8` and apart from the words `W5`, so the memory after it is `Rl` to the one before
  (`H5.keep`).

  ## Main definitions

  * `VkPreS`, `VkPostS`

  ## Main results

  * `vk_sealedS`, `s6s`
-/

import Rv64mc.Proof.WalkT.CutsB
import Rv64mc.Proof.WalkT.S6

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `VkPre` with the claims' count word not `0` and `H5` of their buffer, sealed. -/
@[irreducible] def VkPreS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  VkPre env ret top regs m r M' ∧ M'.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M' (M'.getMem (top + 18446744073709551320#64)) (M'.getMem (top + 18446744073709551328#64))

/-- `VkPost` with the claims' count word not `0` and `H5` of their buffer after the call, sealed. -/
@[irreducible] def VkPostS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VkPost env ret top regs m r M' r' m' ∧ m'.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m m' (m'.getMem (top + 18446744073709551320#64)) (m'.getMem (top + 18446744073709551328#64))

/-- A word below `NEXT` lies below `walk`'s frame. -/
private theorem below_sp {M : MachineState} {b : Word} (hn : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hb : b.toNat < (env.next M).toNat) :
    b.toNat < top.toNat - 1264 := by
  have := env.layout; omega

/-- A word `W5` reads lies in `walk`'s frame. -/
private theorem w5_sp {b : Word} (hb : W5 top b) : top.toNat - 1264 ≤ b.toNat := by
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

/-- **`verify_keccak`'s contract at its call** (label 540), from `VkPreS` to `VkPostS`. -/
theorem vk_sealedS {p : Lprog (Op Reg) Reg} {j needK : Nat} (hvk : Keccak.VerifyKeccakT.specT env p j needK)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needK (VkPreS env ret top regs m) (VkPostS env ret top regs m) Keccak.VerifyKeccakT.Out
      (Stop := AbortStop) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono (vk_sealed (ret := ret) hvk hC hlim htop hal)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', by unfold VkPreS at hcp; exact hcp.1, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold VkPreS at hcp
  obtain ⟨hv, h0, hH⟩ := hcp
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
  unfold VkPostS
  rw [kt _ (by tn), kt _ (by tn), kt _ (by tn)]
  exact ⟨hP, h0, hH.keep hr⟩

/-- **`S6` from `I524a`**: through `verify_keccak`, to `I541s`, or the run ends. -/
theorem s6s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needK : Nat} (hnB : 1264 + needB ≤ need) (hnS : 1264 + needS ≤ need)
    (hnK : 1264 + needK ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hsi : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hvk : Keccak.VerifyKeccakT.specT env p L.verifyKeccak.idx needK) :
    Part env p i need 1048 I524a [(1082, I541s), (384, X192)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g541 : Goes env p i Q ret top rest regs m 1082 I541s := houts (1082, I541s) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hRows, h13, h70⟩, h0, hH⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB6 : B6 env ret top regs m M := ⟨hB, hO, hLS, hW3, hCl, h70⟩
  have hvk' := vk_sealedS (ret := ret) hvk hC hlim htop hal
  have h5 := PLift.up fun hc => row5_w hRows h13 hc hW'
  have hX := PLift.up (And.intro hB6 (And.intro hRows (And.intro h0 hH)))
  clear hB hO hLS hW3 hCl h70 hB6 hRows h0 hH
  rv_introT hR'
  rv_symT hp stop [1082] with [hL, hlim] using [hpb, hsi, hvk']
  · exact (h5.down (by assumption)).2.2.2.1
  · exact (h5.down (by assumption)).2.2.2.2
  · exact (h5.down (by assumption)).1.1
  · exact (h5.down (by assumption)).1.2
  · exact (h5.down (by assumption)).2.1.1
  · exact (h5.down (by assumption)).2.1.2
  · exact (h5.down (by assumption)).2.2.1.1
  · exact (h5.down (by assumption)).2.2.1.2
  · obtain ⟨hB6, hRows, h0, hH⟩ := hX.down
    rw [h13] at hc_1
    obtain ⟨v1, v2⟩ := row5 hRows (BitVec.lt_def.1 hc_1)
    have o1 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v1
    have o2 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
    have hl := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hl
    unfold VkPreS
    refine ⟨?_, h0, hH⟩
    unfold VkPre
    refine ⟨rfl, rfl, rfl, Multilinear.OwnSliceT.OwnSlice.of_bufT o1.1 o1.2.1 hnx, ?_, hB6⟩
    have s2 := ((Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550352#64) o2.1 o2.2.1
      hnx).drop (k := 40) (by omega)).take (k := 25) (by omega)
    rw [show (640#64 : Word) = BitVec.ofNat 64 (16 * 40) from rfl]
    exact s2
  · unfold VkPostS at hret3_16
    obtain ⟨hv, b0, bH⟩ := hret3_16
    unfold VkPost at hv
    obtain ⟨⟨bB, bO, bL, b3, bC, b70⟩, k3d8, bres⟩ := hv
    exact g541 _ _ ⟨⟨⟨rfl, hR8, bB, bO⟩, bL, b3, bC, h22.trans k3d8.symm, bres, b70⟩, b0, bH⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s6s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s6s
