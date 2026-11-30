/-
  Rv64mc.Proof.WalkB.S4X

  `walk`'s part `S4X` (template labels 252 to 285) with no abort accepted: from `I252X`, the powers' `split_at`, `dot`
  of the powers from `n_constraints` on with the totals, the four stack arguments stored, `table_sumcheck` (54), to
  `I285X`. `WalkT.s4s`'s run with no panic:

  * the `split_at`'s check (label 253, `len < n_constraints`, `panic_fmt` at label 734) never fails: the powers'
    length is `n_constraints + 3` (`I252`) and `n_constraints` is the Model's (`I252B`), so no wrap;
  * `dot` goes through its no-abort contract on slices of one length (`BoolB1b.dotSafeW`'s statement): the powers'
    last three and the three totals (`I252B`'s `s10 = 3`), `NEXT` kept;
  * `table_sumcheck` goes through `tsSealedX` (`S4XB`) over `H54Pt` (`BoolB3e.tableSumcheckPW`'s statement).

  ## Main results

  * `DotPreS4`, `dot_preB`, `s4X`
-/

import Rv64mc.Proof.WalkB.S4XB
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM B4 H5 I252 I285 X192)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`dot`'s no-abort precondition at its call** (label 263): the powers from `n` on and the totals, both three
    long. -/
theorem dot_preB {top n c t l : Word} {r : Reg → Word} {M : MachineState}
    (hp : VecT env M (top + 18446744073709551296#64) 16) (hlen : M.getMem (top + 18446744073709551312#64) = n + 3#64)
    (hc : n ≤ M.getMem (top + 18446744073709551312#64)) (ht : Bus.GkrT.VecOk env M c t l)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hl3 : l.toNat = 3)
    (e10 : r .x10 = M.getMem (top + 18446744073709551304#64) + n <<< 4)
    (e11 : r .x11 = M.getMem (top + 18446744073709551312#64) - n) (e12 : r .x12 = t) (e13 : r .x13 = l) :
    Multilinear.DotSafeT.PreS env r M := by
  have h := WalkT.dot_pre hp hlen hc ht hnx e10 e11 e12 e13
  have e3 := (pw_bufX hp hlen hc).2.2.2.2
  have e : r .x13 = r .x11 := BitVec.eq_of_toNat_eq (by rw [e13, e11, hl3, e3])
  unfold WalkT.DotPre at h
  rcases h with h | h
  · obtain ⟨ho1, ho2, hw1, hw2⟩ := h
    have h3 : (r .x11).toNat = 3 := by rw [e11, e3]
    rw [e] at ho2 hw2
    refine ⟨e, ho1, ho2, .inr ?_⟩
    rcases hw1 with h1 | h1
    · omega
    rcases hw2 with h2 | h2
    · omega
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · exact absurd e h

/-- `dot`'s no-abort precondition, sealed for the run. -/
@[irreducible] def DotPreS4 (env : Env) (r : Reg → Word) (M : MachineState) : Prop :=
  Multilinear.DotSafeT.PreS env r M

private theorem nc_sumS4 : Model.nConstraintsRust.sum = 2 := by decide

/-- **`S4X`**: from `I252X`, through `dot` and `table_sumcheck` with no abort, to `I285X`. -/
theorem s4X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD n54 : Nat} (hnD : 1264 + needD ≤ need) (hn54 : 1264 + n54 ≤ need)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSafeT.PreS env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (h54 : H54Pt env p L.tableSumcheck.idx n54) : S4X env p i need := by
  intro Q ret top rest regs m hstk hal hW hx2 hC hCB houts R M hI
  have g285 : Goes env p i Q ret top rest regs m 570 I285X := houts (570, I285X) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, h22, h21, hLS, hW3, hCl, hbp, ⟨ct, htot⟩, hpw, hlen⟩, hTB, hLM⟩, hH, hHB⟩ := hI
  obtain ⟨l, bc, hBL, hOk, hRk, hO6, hCF, hpd, hFQ, h26, h24⟩ := hLM
  have hLM' : LayM env M (lay top) (fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709550496#64)) (lay top)
        (M.getMem (top + 18446744073709550464#64)).toNat 4 M ∧
      (M.getMem (top + 18446744073709550488#64)).toNat = pDepth l ∧
      FormsQ env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat) :=
    ⟨l, bc, hBL, hOk, hRk, hO6, hCF, hpd, hFQ⟩
  have hfit : (env.next M).toNat + cS4 ≤ env.heapEnd.toNat := by
    have f1 := hTB.2.2
    have f2 := hCB.fit
    have ew : wB = k3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f2
    linarith
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB4 : B4 env ret top regs m (R .x18) (R .x23) (R .x24) M := ⟨hB, hO, hLS, hW3, hCl, hbp, hpw, hlen⟩
  have hdt : HoldsT env p L.dot.idx needD (DotPreS4 env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) := by
    unfold DotPreS4; exact hdot
  have hts' := tsSealedX (ret := ret) (M := M) (c18 := R .x18) (c23 := R .x23) (n := R .x24) h54 hC hlim htop hal
  have hX := PLift.up (And.intro hB4 (And.intro htot (And.intro hH (And.intro hHB (And.intro hLM'
    (And.intro hTB (And.intro hfit (And.intro h26 h24))))))))
  clear hB hO hLS hW3 hCl hbp hB4 htot hH hHB hLM' hTB hfit h26 h24 hBL hOk hRk hO6 hCF hpd hFQ hCB hdot
  rv_introT hR'
  rv_symT hp stop [570, 1468] with [hL, hlim] using [hdt, hts']
  -- `split_at(n_constraints)`: the powers are `n_constraints + 3` long
  · exfalso
    obtain ⟨hB4, -, -, -, -, -, -, -, h24⟩ := hX.down
    have h := BitVec.lt_def.1 hc
    rw [hB4.2.2.2.2.2.2.2, BitVec.toNat_add, h24, nc_sumS4] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  · obtain ⟨hB4, htot, -, -, -, -, -, h26, -⟩ := hX.down
    unfold DotPreS4
    exact dot_preB hB4.2.2.2.2.2.2.1 hB4.2.2.2.2.2.2.2 hc htot hnx h26 rfl rfl rfl rfl
  · obtain ⟨hB4, -, hH, hHB, hLM', hTB, hfit, -, h24⟩ := hX.down
    obtain ⟨s0, s24, sf, sk, sc, ss⟩ := WalkT.st4 (v0 := M.getMem (top + 18446744073709550488#64)) (v1 := r1 .x10)
      (v2 := r1 .x11) (v3 := R .x21) hlim hret1_14 keep1_1 hret1_17 hret1_15
    unfold TsPreX WalkT.TsPreH WalkT.TsPre
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, s0, s24.trans h21, sf, sk, sc, ss,
      hB4⟩, hH⟩, ?_, hfit, hTB.1, hTB.2.1, h24, hLM', hHB⟩
    rw [st4_next hlim]
    omega
  · unfold TsPostX WalkT.TsPostH WalkT.TsPost at hret2_16
    obtain ⟨⟨⟨bB, bO, bL, b3, bC, bR⟩, hH'⟩, hSP, hn4, hLM2, hHB'⟩ := hret2_16
    obtain ⟨-, -, -, -, -, hTB, -, -, -⟩ := hX.down
    refine g285 _ _ ⟨⟨⟨⟨rfl, hR8, bB, bO⟩, h22, bL, b3, bC, bR⟩, hSP, ?_, hLM2⟩, hH', hHB'⟩
    have e4 : k4 = k3 + cS4 := rfl
    have h3 := hTB.2.2
    rw [e4]
    linarith

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s4X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s4X
