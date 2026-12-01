/-
  Rv64mc.Proof.WalkC.S4Pre

  The functional preconditions of `walk`'s two calls in `S4C` (template labels 252 to 285), from `I252C`'s facts:

  * `dot` (`dotPreW`): `DotOwnT.PreT` of the powers past `n_constraints = 2` (the powers' vector at `sp + 0x3b0`, five
    long) and the bus totals (`s9`, `s10`, three long), the ownership and windows from the no-abort `DotSafeT.PreS`;
  * `table_sumcheck` (`tsPreW`): `TableSumcheckW.PreB` at the Model's arguments, the `Layout`'s tables and heights, the
    bus forms and point, the powers split at `n_constraints`, `dot`'s value on the stack, the transcript `tk`: each
    read in the memory before `dot` (`I252C`'s) and kept by `dot` and the four stack stores (`WalkT.TsPre`'s frame
    facts, `G3.keep`); `Bounds` by `bounds_of_built` and `heights_lt`.

  ## Main results

  * `lens_of`, `dotPreW`, `tsPreW`
-/

import Rv64mc.Proof.WalkC.S4Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.WalkT (Ctx sp tr BaseM B4 Agree)
open Rv64mc.Proof.WalkW (G3 CCs Gh GhOk FrF BusOk)
open Rv64mc.Spec.Bus.TableSumcheck (ESlice)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The powers five long and the totals three long**, from their vector and slice and `I252`'s lengths. -/
theorem lens_of {M : MachineState} {top c t n : Word} {xp ys : List E}
    (hEV : Spec.Bus.EVecAt env M (top + 18446744073709551296#64) xp)
    (hlen : M.getMem (top + 18446744073709551312#64) = n + 3#64) (hn : n = 2#64) (hT : ESlice env M c t ys)
    (ht : t.toNat = 3) : xp.length = 5 ∧ ys.length = 3 := by
  obtain ⟨ptr, cap, hv, -⟩ := hEV
  have e := hv.len_eq
  have hl := hv.len_le
  have hc := hv.cap_lt
  simp only [vecLen, Layouts.Vec.len, BitVec.add_assoc, BitVec.reduceAdd, List.length_map] at e hl
  rw [hlen, hn] at e
  have e' := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, BitVec.reduceAdd] at e'
  obtain ⟨⟨hy, hyl, -⟩, -⟩ := hT
  rw [hy, BitVec.toNat_ofNat, List.length_map] at ht
  simp only [List.length_map, Layouts.E.byteSize] at hyl
  refine ⟨by omega, by omega⟩

/-- **`dot`'s functional precondition at its call**: the powers from `2` on and the totals. -/
theorem dotPreW {M : MachineState} {top c t n : Word} {xp ys : List E} {r : Reg → Word}
    (hEV : Spec.Bus.EVecAt env M (top + 18446744073709551296#64) xp)
    (hlen : M.getMem (top + 18446744073709551312#64) = n + 3#64) (hn : n = 2#64) (hT : ESlice env M c t ys)
    (ht : t.toNat = 3) (hPS : Multilinear.DotSafeT.PreS env r M)
    (e10 : r .x10 = M.getMem (top + 18446744073709551304#64) + n <<< 4)
    (e11 : r .x11 = M.getMem (top + 18446744073709551312#64) - n) (e12 : r .x12 = c) (e13 : r .x13 = t) :
    WalkW.DotPreW env (xp.drop 2) ys r M := by
  obtain ⟨l5, l3⟩ := lens_of hEV hlen hn hT ht
  unfold WalkW.DotPreW
  refine .inr ?_
  obtain ⟨e1311, hO10, hO12, hw⟩ := hPS
  obtain ⟨ptr, cap, hv, -⟩ := hEV
  have ep := hv.ptr_eq
  simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd] at ep
  have h11 : (r .x11).toNat = 3 := by rw [e11, hlen, hn]; rfl
  have ex : (xp.drop 2).length = 3 := by rw [List.length_drop, l5]
  refine ⟨⟨?_, ?_⟩, ⟨by rw [e13]; exact hT.1.1, by rw [e12]; exact hT.1.2⟩, ?_, ?_, ?_, ?_⟩
  · rw [e11, hlen, hn, List.length_map, ex]; rfl
  · rw [e10, ep, hn, show (2#64 : Word) <<< 4 = BitVec.ofNat 64 (16 * 2) from by decide, List.map_drop]
    exact Multilinear.OwnSliceT.EListAt.drop hv.elems 2
  · rw [ex]; simp only [Layouts.E.byteSize]; rw [h11] at hO10; exact hO10
  · rw [l3]; simp only [Layouts.E.byteSize]; rw [h11] at hO12; exact hO12
  · rw [ex]; rw [h11] at hw; rcases hw with h | h
    · omega
    · exact .inr ⟨h.1, h.2.1⟩
  · rw [l3]; rw [h11] at hw; rcases hw with h | h
    · omega
    · exact .inr ⟨h.2.2.1, h.2.2.2⟩

/-- **`table_sumcheck`'s functional precondition at its call**, at the Model's arguments: the memory `M'` at the call
    is `M`'s but for `sp` to `sp + 0x20` (`WalkT.TsPre`), where `dot`'s value is stored at `sp + 8`, `sp + 0x10`. -/
theorem tsPreW {ret top : Word} {regs R : Reg → Word} {m M : MachineState} {c18 c23 n : Word} {r : Reg → Word}
    {M' : MachineState} {bc : Model.BytecodeRust} {g : Gh} {bus : Model.BusResultRust} {xp : List E}
    {tk : Model.TState} {target : E} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hTs : WalkT.TsPre env ret top regs m M c18 c23 n r M')
    (h8 : M'.getMem (top + 18446744073709550360#64) = (Model.limbs target).1)
    (h16 : M'.getMem (top + 18446744073709550368#64) = (Model.limbs target).2) (hn : n = 2#64)
    (hGh : GhOk bc g) (hBus : BusOk g.layout bc bus) (hG : G3 env bc top M g bus c18 (R .x25) (R .x26))
    (hEV : Spec.Bus.EVecAt env M (top + 18446744073709551296#64) xp) (hl5 : xp.length = 5)
    (hT : TranscriptAt env M (tr top) tk) :
    Bus.TableSumcheckW.PreB env g.layout.tables g.layout.tableLogHeights bus.forms
      (xp.take (g.layout.tables.map Model.TableRust.nConstraints).sum)
      (xp.drop (g.layout.tables.map Model.TableRust.nConstraints).sum) bus.point target tk r M' := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hPT := WalkB.preT_of hC hlim htop hal hTs
  obtain ⟨-, kw0⟩ := WalkT.ts_mid hC hlim hTs
  unfold WalkT.TsPre at hTs
  obtain ⟨e2, e10, e11, e12, e13, e14, e15, e16, e17, e28, e29, e30, e31, -, e0, e24, hf0, -, -, -, hB4⟩ := hTs
  obtain ⟨hB, -, hLS, -, -, -, -, hlen⟩ := hB4
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hA : Agree env top M M' := WalkT.Agree.of_frame hf0 (by omega) (by omega) hnM fun a ha => by
    unfold InRange at ha; omega
  have hH : HeapKept env M M' := ⟨hA.next, hA.below⟩
  obtain ⟨lm, hLW⟩ := hLS.1
  have hq : M.getMem (WalkW.lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hG' := hG.keep hA (by omega) hal (fun b hb => kw0 b (by unfold WalkT.FrameW at hb; omega))
    (fun b h1 h2 => kw0 b (by omega)) hq hC.bc.2.1 (WalkW.bcOwned hC hB)
  obtain ⟨hFrF, -, hPt, -, hFm, hFl⟩ := hG'
  have ht := WalkW.s3_tables hGh.1.choose_spec
  have hnc : (g.layout.tables.map Model.TableRust.nConstraints).sum = 2 := by rw [ht]; exact WalkW.tablesRust_nc
  rw [hnc]
  have k : ∀ d : Nat, d ≤ 1232 → 104 ≤ d →
      M'.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) = M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) :=
    fun d h1 h2 => kw0 _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have k872 := k 744 (by omega) (by omega)
  have k880 := k 736 (by omega) (by omega)
  have k992 := k 624 (by omega) (by omega)
  have k1000 := k 616 (by omega) (by omega)
  have k472 := k 1144 (by omega) (by omega)
  have k480 := k 1136 (by omega) (by omega)
  have k488 := k 1128 (by omega) (by omega)
  simp only [Nat.reducePow, Nat.reduceSub] at k872 k880 k992 k1000 k472 k480 k488
  have hspt : r .x2 + BitVec.ofNat 64 (8 * 0) = sp top := by
    rw [e2]; simp only [Nat.mul_zero, BitVec.add_zero]
  have hsp8 : r .x2 + BitVec.ofNat 64 (8 * 1) = top + 18446744073709550360#64 := by
    rw [e2]; simp only [sp, BitVec.add_assoc]; rfl
  have hsp16 : r .x2 + BitVec.ofNat 64 (8 * 2) = top + 18446744073709550368#64 := by
    rw [e2]; simp only [sp, BitVec.add_assoc]; rfl
  have htr : Spec.Bus.TableSumcheck.transcript r M' = tr top := by
    unfold Spec.Bus.TableSumcheck.transcript Spec.Bus.TableSumcheck.arg
    have e3 : r .x2 + BitVec.ofNat 64 (8 * 3) = top + 18446744073709550376#64 := by
      rw [e2]; simp only [sp, BitVec.add_assoc]; rfl
    rw [e3, e24]
  -- the `Layout`'s tables and heights
  obtain ⟨tp, tc, htv, htl⟩ := hFrF.1.bus.tables
  obtain ⟨hp, hc, hhv, hhl⟩ := hFrF.1.heights
  have etp := htv.ptr_eq
  have etn := htv.len_eq
  have ehp := hhv.ptr_eq
  have ehn := hhv.len_eq
  simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.Layout.tables, Layouts.Layout.table_log_heights,
    WalkW.lay, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at etp etn ehp ehn
  rw [k872] at etp
  rw [k880] at etn
  rw [k992] at ehp
  rw [k1000] at ehn
  -- the powers
  obtain ⟨pp, pc, hpv, hpl⟩ := hEV
  have epp := hpv.ptr_eq
  simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd] at epp
  have hPE : EListAt M' pp (xp.map Model.limbs) := hpv.elems.keep (hH.keeps hpl)
  have hpl' := hH.live hpl
  unfold Env.Live at hpl'
  simp only [Layouts.E.byteSize, List.length_map, hl5] at hpl'
  have hO := WalkW.pfOwned hC hB
  have hx13 : M'.getMem (tr top + BitVec.ofNat 64 328) = regs .x13 := by
    rw [kw0 _ (by rw [toNat_add_ofNat (by omega)]; omega)]; exact hB.2.2.2
  obtain ⟨t0, t1, hb⟩ := hBus
  unfold Bus.TableSumcheckW.PreB Bus.TableSumcheckW.PreF Spec.Bus.TableSumcheck.PreR Spec.Bus.TableSumcheck.Pre
  rw [htr]
  refine ⟨⟨hPT, ⟨⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩,
    Bus.BusBalW.bounds_of_built hGh.1.choose_spec hb (WalkW.heights_lt hGh.1.choose_spec)⟩
  · rw [e12]; exact etn
  · rw [e11, etp]; exact htv.elems
  · rw [e11, etp]; exact htl
  · rw [e14]; exact ehn
  · rw [e13, ehp]; exact hhv.elems
  · rw [e13, ehp]; exact hhl
  · rw [e15, e16, ← k472, ← k480]; exact hFm
  · rw [e15, ← k472]; exact hFl
  · refine ⟨⟨by rw [e28, hn, List.length_map, List.length_take, hl5]; rfl, ?_⟩, ?_⟩
    · rw [e17, epp, List.map_take]; exact Whir.EListAt.take hPE 2
    · rw [e17, epp, List.length_take, hl5]; unfold Env.Live; simp only [Layouts.E.byteSize]; omega
  · have e32 : (2#64 : Word) <<< 4 = BitVec.ofNat 64 (16 * 2) := by decide
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e30, hlen, hn, List.length_map, List.length_drop, hl5]; rfl
    · rw [e29, epp, hn, e32, List.map_drop]; exact Multilinear.OwnSliceT.EListAt.drop hPE 2
    · rw [e29, epp, hn, e32, List.length_drop, hl5]; unfold Env.Live
      rw [toNat_add_ofNat (by omega)]; simp only [Layouts.E.byteSize]; omega
  · unfold Spec.Bus.TableSumcheck.arg; rw [e31, hspt, e0, ← k488]; exact hPt
  · unfold Spec.Bus.TableSumcheck.arg; rw [hsp8]; exact h8
  · unfold Spec.Bus.TableSumcheck.arg; rw [hsp16]; exact h16
  · exact WalkW.trK hC hB hA (by omega) (fun b h1 h2 => kw0 b (by omega)) hT
  · unfold InFrame; rw [e2, hsp, etr]; simp only [Layouts.Transcript.byteSize]; omega
  · unfold InFrame; rw [e2, e10, hsp, es]; simp only [Layouts.ResultTableEvaluations.byteSize]; omega
  · rw [e10, es]; omega
  · unfold Apart; rw [e10, es, etr]; simp only [Layouts.ResultTableEvaluations.byteSize, Layouts.Transcript.byteSize]
    omega
  · unfold ProofSafe proofAddr Env.Live
    simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize]
    rw [hx13, e2, hsp]
    have := hA.next
    rcases hO.1 with h | h
    · exact .inl (by simp only [Layouts.Proof.byteSize] at h; omega)
    · exact .inr (by omega)
  · unfold Apart proofAddr
    simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize, Layouts.ResultTableEvaluations.byteSize]
    rw [hx13, e10, es]
    rcases hO.1 with h | h
    · simp only [Layouts.Proof.byteSize] at h; exact .inr (by omega)
    · exact .inl (by omega)
  · rw [e2, hsp, etr]; omega
  · rw [e2, e10, hsp, es]; omega

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.tsPreW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.tsPreW
