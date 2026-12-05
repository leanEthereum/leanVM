/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartBase

  **Part B26 of `verify_bus_balance`, the Model's side** (wave B2): `finRun` taken apart; the Model's `none` and the
  absence of a panic where `bytecode_share`, the bytecode sumcheck or `bytecode_value` is `none` (labels 2309, 2328,
  2344); `bvRun` assembled where all three succeed.

  ## Main results

  * `fin_dec`: `finRun`'s steps
  * `vbb_share`, `vbb_sc`, `vbb_bv`: the Model's `none` and no panic at each of the three `Err` exits
  * `bv_run`: `bvRun`'s value
  * `clOwn_err`, `e57_mk`: the cut's blocks in the `Err` cuts' order, `E57` from them
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailR
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartClaims
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrDrop57

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}

/-- **`finRun`'s steps**: `memRun`, `next_scalars(2)`, `next_scalar` twice. -/
theorem fin_dec {M : Mid} {tf : Model.TState} (h : (finRun l).run t = some (M, tf)) :
    ∃ tm t1 t2, (memRun l).run t = some ((M.w, M.b, M.ct, M.pt, M.tv), tm) ∧
      (Model.TM.nextScalars 2).run tm = some (M.mem, t1) ∧ Model.TM.nextScalar.run t1 = some (M.mf, t2) ∧
      Model.TM.nextScalar.run t2 = some (M.bf, tf) := by
  unfold finRun at h
  obtain ⟨⟨w, b, ct, pt, tv⟩, t1, h1, h⟩ := bind_some_inv h
  obtain ⟨mem, t2, h2, h⟩ := bind_some_inv h
  obtain ⟨mf, t3, h3, h⟩ := bind_some_inv h
  obtain ⟨bf, t4, h4, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨t1, t2, t3, h1, h2, h3, h4⟩

/-- **A panic passes `bytecode_value`**: the grounded transcript excludes every panic up to it, so where the Model
panics, the share, the bytecode sumcheck and `bytecode_value` all succeed. -/
theorem tail_bv {M : Mid} {tf : Model.TState} (h : (finRun l).run t = some (M, tf))
    (hpm : ¬ M.pt.length < l.logMemory) (hpb : ¬ M.pt.length < l.logBytecode) (hF : VerifyBusBalanceFail l bc t) :
    ∃ sh ts, Model.TM.nextScalar.run tf = some (sh, ts) ∧ ∃ sc tc,
      (Model.TM.sumcheck sh 3 (List.replicate 4 none)).run ts = some (sc, tc) ∧
      ∃ v tb, Model.TM.nextScalar.run tc = some (v, tb) := by
  obtain ⟨tm, t1, t2, h0, h1, h2, h3⟩ := fin_dec h
  have hml := fin_mem_len h
  have hT := vbb_tail (bc := bc) h0 hF
  have hg := mem_ground0 h0
  have g1 := nextScalars_ground0 hg h1
  have g2 := nextScalar_ground0 h2
  have g3 := nextScalar_ground0 h3
  dsimp only [vbbTail] at hT
  rcases hT with hT | hT | hT | ⟨mem', u1, h4, h5⟩
  · omega
  · omega
  · exact absurd hT (not_nextScalarsFail hg)
  rw [h1] at h4
  obtain ⟨rfl, rfl⟩ : M.mem = mem' ∧ t1 = u1 := by simpa using h4
  rcases h5 with h5 | ⟨mf', u2, h6, h7⟩
  · exact absurd h5 (not_nextScalarFail g1)
  rw [h2] at h6
  obtain ⟨rfl, rfl⟩ : M.mf = mf' ∧ t2 = u2 := by simpa using h6
  rcases h7 with h7 | ⟨bf', u3, h8, h9⟩
  · exact absurd h7 (not_nextScalarFail g2)
  rw [h3] at h8
  obtain ⟨rfl, rfl⟩ : M.bf = bf' ∧ tf = u3 := by simpa using h8
  rcases h9 with h9 | h9 | ⟨sh, ts, h10, h11⟩
  · omega
  · exact absurd h9 (not_nextScalarFail g3)
  have g4 := nextScalar_ground0 h10
  rcases h11 with h11 | ⟨sc, tc, h12, h13⟩
  · exact absurd h11 (not_sumcheckFail g4)
  have g5 := sumcheck_ground0 g4 h12
  rcases h13 with h13 | ⟨v, tb, h14, -⟩
  · exact absurd h13 (not_nextScalarFail g5)
  exact ⟨sh, ts, h10, sc, tc, h12, v, tb, h14⟩

/-- **`bytecode_share`'s `none`**: the Model's `none`, and no panic. -/
theorem vbb_share {M : Mid} {tf : Model.TState} (h : (finRun l).run t = some (M, tf))
    (hpm : ¬ M.pt.length < l.logMemory) (hpb : ¬ M.pt.length < l.logBytecode)
    (hn : Model.TM.nextScalar.run tf = none) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  obtain ⟨tm, t1, t2, h0, h1, h2, h3⟩ := fin_dec h
  refine ⟨rest_none h0 ?_, fun hF => ?_⟩
  · dsimp only [vbbRest]
    exact bind_some h1 (bind_some h2 (bind_some h3 (bind_none hn)))
  · obtain ⟨_, _, h4, -⟩ := tail_bv h hpm hpb hF
    rw [hn] at h4; cases h4

/-- **The bytecode sumcheck's `none`**: the Model's `none`, and no panic. -/
theorem vbb_sc {M : Mid} {tf ts : Model.TState} {sh : E} (h : (finRun l).run t = some (M, tf))
    (hpm : ¬ M.pt.length < l.logMemory) (hpb : ¬ M.pt.length < l.logBytecode)
    (hs : Model.TM.nextScalar.run tf = some (sh, ts))
    (hn : (Model.TM.sumcheck sh 3 (List.replicate 4 none)).run ts = none) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  obtain ⟨tm, t1, t2, h0, h1, h2, h3⟩ := fin_dec h
  refine ⟨rest_none h0 ?_, fun hF => ?_⟩
  · dsimp only [vbbRest]
    exact bind_some h1 (bind_some h2 (bind_some h3 (bind_some hs (bind_none hn))))
  · obtain ⟨sh', ts', h4, _, _, h5, -⟩ := tail_bv h hpm hpb hF
    rw [hs] at h4
    obtain ⟨rfl, rfl⟩ : sh = sh' ∧ ts = ts' := by simpa using h4
    rw [hn] at h5; cases h5

/-- **`bytecode_value`'s `none`**: the Model's `none`, and no panic. -/
theorem vbb_bv {M : Mid} {tf ts tc : Model.TState} {sh c : E} {pt : List E} (h : (finRun l).run t = some (M, tf))
    (hpm : ¬ M.pt.length < l.logMemory) (hpb : ¬ M.pt.length < l.logBytecode)
    (hs : Model.TM.nextScalar.run tf = some (sh, ts))
    (hc : (Model.TM.sumcheck sh 3 (List.replicate 4 none)).run ts = some ((pt, c), tc))
    (hn : Model.TM.nextScalar.run tc = none) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  obtain ⟨tm, t1, t2, h0, h1, h2, h3⟩ := fin_dec h
  refine ⟨rest_none h0 ?_, fun hF => ?_⟩
  · dsimp only [vbbRest]
    exact bind_some h1 (bind_some h2 (bind_some h3 (bind_some hs (bind_some hc (bind_none hn)))))
  · obtain ⟨sh', ts', h4, sc, tc', h5, _, _, h6⟩ := tail_bv h hpm hpb hF
    rw [hs] at h4
    obtain ⟨rfl, rfl⟩ : sh = sh' ∧ ts = ts' := by simpa using h4
    rw [hc] at h5
    obtain ⟨-, rfl⟩ : (pt, c) = sc ∧ tc = tc' := by simpa using h5
    rw [hn] at h6; cases h6

/-- **`bvRun`'s value** where the share, the sumcheck and `bytecode_value` succeed. -/
theorem bv_run {M : Mid} {tf ts tc tb : Model.TState} {sh c v : E} {pt : List E}
    (h : (finRun l).run t = some (M, tf)) (hs : Model.TM.nextScalar.run tf = some (sh, ts))
    (hc : (Model.TM.sumcheck sh 3 (List.replicate 4 none)).run ts = some ((pt, c), tc))
    (hv : Model.TM.nextScalar.run tc = some (v, tb)) :
    (bvRun l).run t = some (⟨M, sh, pt, c, v⟩, tb) := by
  simp only [List.replicate] at hc
  simp [bvRun, shareRun, StateT.run_bind, h, hs, hc, hv]

/-- **`clOwn` in the `Err` cuts' order**: the claims' blocks as `claimsB`, `memory`'s, the tree values' and the
point's buffers from their headers. -/
theorem clOwn_err {env : EnvH} {live0 live : List Hole} {τ0 s : Nat} {R0 : Reg → Word} {m : MachineState}
    {bL wb bp bm bk : List Hole} {w pt tv mem : List E} {cs : List ColumnClaim}
    (hK : Kept R0 live m wb bp w pt tv (vcapOf R0 m)) (hM : MemAt R0 m mem bm) (hC : ClaimsAt R0 live m cs bk)
    (h : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m) s) :
    HeapAt env live0 τ0 live m (bL ++ wb ++ (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat ++
      (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x140#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat))) s := by
  have ep := evec_eq hK.point.1
  have em := evec_eq hM.1
  rw [show spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + 0x2e0#64 by rw [BitVec.add_assoc]; rfl] at ep
  rw [show spOf R0 + 0x2f0#64 + 8#64 = spOf R0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl] at em
  obtain ⟨hP, -, -⟩ := claimsB_of hC
  refine h.perm_own (List.perm_iff_count.2 fun a => ?_)
  simp only [clOwn, vcapOf, ep, em, List.count_append]
  rw [hP.count_eq a]
  omega

/-- **`E57` from the facts the post-`Cl` cuts keep**, at an `Err`: the tag in `x10`, the discriminant in `x11`, the
slot in `x25`. -/
theorem e57_mk {env : EnvH} {live0 live : List Hole} {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState}
    {regs : Reg → Word} {m : MachineState} {bL wb bp bm bk : List Hole} {w pt tv mem : List E}
    {cs : List ColumnClaim} {s : Nat} (F : FrE env live0 R0 m0 regs m)
    (hmod : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t)
    (r25 : regs .x25 = R0 .x10) (r26 : regs .x26 = allocW env)
    (r10 : regs .x10 = BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag) (r11 : (regs .x11).toNat < errVariants)
    (hlay : LayoutsAt l (spOf R0) m bL) (h150 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64)
    (hK : Kept R0 live m wb bp w pt tv (vcapOf R0 m)) (hM : MemAt R0 m mem bm) (hC : ClaimsAt R0 live m cs bk)
    (h : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m) s) (hs : s ≤ vbbP l bc) :
    E57 env l t live0 R0 m0 τ0 live regs m bc bL wb w := by
  have h' := clOwn_err hK hM hC h
  obtain ⟨τ, hτa, hτ⟩ := h'.budget
  exact ⟨⟨F, hmod, r26, hlay⟩, r25, r10, r11, h150, hK.weights, (claimsB_of hC).2.1,
    ⟨h'.perm, h'.allocator, ⟨τ, hτa, by omega⟩⟩⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e57_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e57_mk

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.clOwn_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.clOwn_err

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.bv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.bv_run

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_bv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_bv

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_sc

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_share
