/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Outer

  **`Bytecode::evaluate`'s outer head** (labels 160 to 182, 94, 95): the accumulator and `k` stored, block `k`'s
  header and its weight `high[k]` read; to the member head (label 649) with nothing summed, or for an empty block to
  the weight (label 96).

  ## Main results

  * `outer_step`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

set_option linter.unusedSimpArgs false in -- one read list for both branches
set_option linter.unusedTactic false in -- the window closers' fallthrough
set_option maxHeartbeats 420000 in -- the executor over the outer head and its two exits
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
theorem outer_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dt env top M1 bc pt c) {k : Nat} {r : Reg → Word} {M : MachineState}
    (hH : HO env top M1 bc pt c k r M)
    (hm : ∀ (hk : k < nZ bc pt) r' M', HMb env top M1 bc pt c k 0 hk r' M' → At p i Q ret top rest 1298 r' M')
    (hx : ∀ (hk : k < nZ bc pt) r' M', HW env top M1 bc pt c k hk r' M' → At p i Q ret top rest 192 r' M') :
    At p i Q ret top rest 320 r M := by
  obtain ⟨h2, h15, h14, h13, hk, hg, hC, hfr⟩ := hH
  have hst := hfr.2.1
  have hWM : WindowsH env top M := hW.after hfr.2.2
  obtain ⟨-, -, -, -, -, c6, c7, -⟩ := id hC
  have hkb : k < 2 ^ 58 := Nat.lt_trans hk hD.nzb
  obtain ⟨⟨r16, e16⟩, r8, hbl, -⟩ := hD.blks k hk
  obtain ⟨⟨t0, f0⟩, ⟨t1, f1⟩⟩ := hD.high k (lt_hw hk)
  have e16' := (hfr.1 _ r16.2.2).trans e16
  have e8' := hfr.1 _ r8.2.2
  have f0' := (hfr.1 _ t0.2.2).trans f0
  have f1' := (hfr.1 _ t1.2.2).trans f1
  have hR := And.intro h2 (And.intro h15 (And.intro h14 h13))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1298, 192]
  all_goals try simp only [c7, shl43_ofNat hkb] at hc
  all_goals try simp only [shl4_ofNat hkb] at hc
  all_goals simp only [c6, c7, shl43_ofNat hkb]
  all_goals try simp only [shl4_ofNat hkb]
  all_goals try simp (disch := decide) only [getMem_setMem_rd r16 hroom, getMem_setMem_rd r8 hroom,
    getMem_setMem_rd t0 hroom, getMem_setMem_rd t1 hroom, e16', e8', f0', f1'] at hc
  all_goals try simp (disch := decide) only [getMem_setMem_rd r16 hroom, getMem_setMem_rd r8 hroom,
    getMem_setMem_rd t0 hroom, getMem_setMem_rd t1 hroom, e16', e8', f0', f1']
  all_goals first
    | exact r16.1 | exact r16.2.1 | exact t0.1 | exact t0.2.1 | exact t1.1 | exact t1.2.1
    | exact r8.1 | exact r8.2.1 | skip
  · rv_symTH hp stop [192]
    have hz : (bc.blocks[k]'(lt_blocks hk)).length = 0 := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega)] at this
    refine hx hk _ _ ⟨rfl, ?_, ?_, ?_, good_succ (lt_blocks hk) hg (by rw [hz]; exact goodJ_zero _ _), ?_, ?_⟩
    rotate_left 2
    · rw [← bvJ_len, hz, bvJ_zero]
      simp (disch := decide) only [Bv, Model.limbs_zero, getMem_setMem_off, MachineState.getMem_setMem_eq,
        Model.eZero, and_self]
    · iterate 8 refine Cst.set ?_ (by decide)
      exact hC
    · refine Fr.trans hfr ⟨?_, ?_, ?_⟩
      · rv_frameTH
      · rv_staticTH
      · simp only [MachineState.code_setMem]
    all_goals simp (disch := decide) only [Acc, Wt, getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]
  · have hlen : 0 < (bc.blocks[k]'(lt_blocks hk)).length := by
      rcases Nat.eq_zero_or_pos (bc.blocks[k]'(lt_blocks hk)).length with h | h
      · exact absurd (by rw [h]) hc
      · exact h
    refine hm hk _ _ ⟨rfl, rfl, hlen, ?_, ?_, ?_, ?_, ?_, hg, goodJ_zero _ _, ?_, ?_⟩
    rotate_left 4
    · rw [bvJ_zero]
      simp (disch := decide) only [Bv, Model.limbs_zero, getMem_setMem_off, MachineState.getMem_setMem_eq,
        Model.eZero, and_self]
    · iterate 9 refine Cst.set ?_ (by decide)
      exact hC
    · refine Fr.trans hfr ⟨?_, ?_, ?_⟩
      · rv_frameTH
      · rv_staticTH
      · simp only [MachineState.code_setMem]
    all_goals simp (disch := decide) only [Acc, Wt, getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]

end Rv64mc.ProofF.Bytecode.Evaluate
