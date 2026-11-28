/-
  Rv64mc.Proof.WalkT.S4s

  `walk`'s part `S4` from `I252s` to `I285s` (`s4s`): `S4`'s run again, with `table_sumcheck` through `tsH`, which
  adds to `ts_sealed`'s pre and post the separation `H5` of the column claims (`I252s`'s, `S5Defs`): `dot` writes
  nothing of `walk`'s, the four stack arguments lie below `H5`'s frame words, and `table_sumcheck` writes only its
  slot's first 24 bytes and the transcript, so the memory after it agrees with the one before `dot` below `NEXT`, at
  and above `top`, on the words `W5` and on the claims' pointer (`H5.keepW`).

  ## Main definitions

  * `TsPreH`, `TsPostH`

  ## Main results

  * `tsH`, `s4s`
-/

import Rv64mc.Proof.WalkT.S4
import Rv64mc.Proof.WalkT.CutsA

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `TsPre` and `H5` of the column claims (capacity `c23`, pointer `sp + 0x90`) at the memory `M` before `dot`. -/
@[irreducible] def TsPreH (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c18 c23 n : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TsPre env ret top regs m M c18 c23 n r M' ∧ H5 env top regs m M c23 (M.getMem (top + 18446744073709550496#64))

/-- `TsPost` and `H5` of the column claims at the return's memory. -/
@[irreducible] def TsPostH (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c23 : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TsPost env ret top regs m c23 r M' r' m' ∧ H5 env top regs m m' c23 (m'.getMem (top + 18446744073709550496#64))

/-- **`table_sumcheck`'s contract at its call with `H5`**: `TsPreH` to `TsPostH`. -/
theorem tsH {p : Lprog (Op Reg) Reg} {j needT : Nat} {c18 c23 n : Word}
    (hts : Bus.TableSumcheckT.specT env p j needT) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needT (TsPreH env ret top regs m M c18 c23 n) (TsPostH env ret top regs m c23)
      Bus.TableSumcheckT.Out (Stop := AbortStop) := by
  have hs := ts_sealed (ret := ret) (M := M) (c18 := c18) (c23 := c23) (n := n) hts hC hlim htop hal
  refine Isa.TContract.mono hs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', by unfold TsPreH at hcp; exact hcp.1, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold TsPreH at hcp
  obtain ⟨hcp, hH⟩ := hcp
  have hB4 := (ts_mid hC hlim hcp).1
  unfold TsPre at hcp
  obtain ⟨e2, e10, -, -, -, -, -, -, -, -, -, -, -, -, -, e24, hf0, hk0, -, -, hB⟩ := hcp
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  unfold TsPostH
  refine ⟨hP, ?_⟩
  have hl := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.1.2.1
  have hnM' : (env.next M').toNat ≤ env.heapEnd.toNat := hB4.1.1.1.2.1
  have hsp : (sp top).toNat + 1264 = top.toNat := by tn
  have es : (top + 18446744073709551056#64).toNat + 560 = top.toNat := by tn
  have etr' : (tr top).toNat + 1112 = top.toNat := by tn
  have htl := top.isLt
  have et : sp top + 24#64 = top + 18446744073709550376#64 := by simp only [sp, BitVec.add_assoc]; rfl
  have etr : Bus.TableSumcheckT.tr M' (r .x2) = tr top := by
    unfold Bus.TableSumcheckT.tr; rw [e2, et, e24]
  have ho : ∀ a, Bus.TableSumcheckT.Out r M' a → top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 104 < top.toNat ∧
      (top.toNat ≤ a.toNat + 560 ∨ a.toNat + 1120 < top.toNat ∨ top.toNat ≤ a.toNat + 1112 ∧
        a.toNat + 752 < top.toNat) := fun a h => by
    unfold Bus.TableSumcheckT.Out InRange at h
    rw [etr, e10] at h
    simp only [Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at h
    rcases h with h | h | h
    · omega
    · omega
    · rw [h, toNat_add_ofNat (a := tr top) (k := 336) (by omega)]; omega
  have hA1 : Agree env top M M' := Agree.of_frame hf0 (by omega) (by omega) hnM fun a ha => by
    unfold InRange at ha; omega
  have hA2 : Agree env top M' m' := Agree.of_frame hf (by omega) (by omega) hnM' fun a ha => by
    have := ho a ha; omega
  have kw : ∀ b : Word, top.toNat ≤ b.toNat + 1232 → (top.toNat ≤ b.toNat + 1120 → b.toNat + 1112 < top.toNat ∨
      top.toNat ≤ b.toNat + 752 ∧ b.toNat + 560 < top.toNat) → m'.getMem b = M.getMem b := fun b h1 h2 => by
    have hspl : env.stackLimit.toNat ≤ (sp top).toNat := by omega
    have hsb' : (sp top).toNat ≤ b.toNat := by omega
    have hsb : sp top ≤ b := Tactic.le_of_toNat hsb'
    exact (hf.getMem_above hspl hsb' fun h => by have := ho b h; omega).trans
      (hk0 b hsb fun h => by unfold InRange at h; omega)
  rw [kw _ (by tn) fun h => .inl (by tn)]
  exact hH.keepW (hA1.trans hA2) fun b hb => kw b (by unfold W5 at hb; omega) fun _ => by unfold W5 at hb; omega

/-- **`S4s`**: from `I252s`, through `dot` and `table_sumcheck`, to `I285s`, or the run ends. -/
theorem s4s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needD needT : Nat} (hnP : 1264 + needP ≤ need) (hnD : 1264 + needD ≤ need)
    (hnT : 1264 + needT ≤ need) (hpf : Runtime.Aborts env p L.panicFmt.idx needP)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx needD)
    (hts : Bus.TableSumcheckT.specT env p L.tableSumcheck.idx needT) : S4s env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g285 : Goes env p i Q ret top rest regs m 570 I285s := houts (570, I285s) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, h22, h21, hLS, hW3, hCl, hbp, ⟨ct, htot⟩, hpw, hlen⟩, hH⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB4 : B4 env ret top regs m (R .x18) (R .x23) (R .x24) M := ⟨hB, hO, hLS, hW3, hCl, hbp, hpw, hlen⟩
  have hdt := dot_sealed hdot hne
  have hts' := tsH (ret := ret) (M := M) (c18 := R .x18) (c23 := R .x23) (n := R .x24) hts hC hlim htop hal
  have hX := PLift.up (And.intro hB4 (And.intro htot hH))
  clear hB hO hLS hW3 hCl hbp hB4 htot hH
  rv_introT hR'
  rv_symT hp stop [570] with [hL, hlim] using [hpf, hdt, hts']
  · obtain ⟨hB4, htot, -⟩ := hX.down
    exact dot_pre hB4.2.2.2.2.2.2.1 hB4.2.2.2.2.2.2.2 hc htot hnx rfl rfl rfl rfl
  · obtain ⟨hB4, -, hH⟩ := hX.down
    obtain ⟨s0, s24, sf, sk, sc, ss⟩ := st4 (v0 := M.getMem (top + 18446744073709550488#64)) (v1 := r2 .x10)
      (v2 := r2 .x11) (v3 := R .x21) hlim hret2_14 keep2_1 hret2_16 hret2_15
    unfold TsPreH TsPre
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, s0, s24.trans h21, sf, sk, sc, ss,
      hB4⟩, hH⟩
  · unfold TsPostH TsPost at hret3_16
    obtain ⟨⟨bB, bO, bL, b3, bC, bR⟩, hH'⟩ := hret3_16
    exact g285 _ _ ⟨⟨⟨rfl, hR8, bB, bO⟩, h22, bL, b3, bC, bR⟩, hH'⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s4s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s4s
