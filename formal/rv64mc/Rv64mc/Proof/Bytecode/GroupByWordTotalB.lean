/-
  Rv64mc.Proof.Bytecode.GroupByWordTotalB

  `group_by_word(block)` never aborts (`total`, `GroupByWordB.SpecB`): the scans and sorts of `GroupByWordPartsB`, the
  grouping loop of `GroupByWordLoopB` and the return of `GroupByWordB`, chained from the entry as
  `GroupByWordT.total` chains its parts, under `PreB` (`Fits` of `gbBudget`, the block at most `2^14` words). Its
  precondition at a lower heap end (`preB_lower`) gives the heap use (`HoldsT.within`).

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.GroupByWordLoopB

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB growOneBudget)
open Rv64mc.Proof.Bytecode.GroupByWordGrowB (GrowOnePostD DoReservePostD)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB gaBudget)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

set_option rv_sym.heap true in
/-- **`group_by_word` never aborts**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needU needK needF needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnR : 112 + needR ≤ need) (hnS : 112 + needS ≤ need) (hnU : 112 + needU ≤ need) (hnK : 112 + needK ≤ need)
    (hnF : 112 + needF ≤ need) (hnH : 112 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (GrowPreB env)
      (fun regs m r' m' => DoReservePostD env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut)
    (hcs : HoldsT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS (CountingSortPairsB.PreB env)
      (fun r m r' m' => CountingSortPairsB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortPairsB.csBudget r m) SretVecOut)
    (hgu : HoldsT env p L.rawVecU16_GrowOne.idx needU (GrowOnePreB env 2 2)
      (fun regs m r' m' => GrowOnePostD env 2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget 2 regs m) GrowOut)
    (hgk : HoldsT env p L.rawVecTKVecU16E_GrowOne.idx needK
      (GrowOnePreB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize)
      (fun regs m r' m' => GrowOnePostD env Layouts.KVecU16.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.KVecU16.byteSize regs m) GrowOut)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF) (hhe : Aborts env p L.handleError.idx needH) :
    SpecB env p i need := by
  rv_autoT hp stop [34] with [hL]
  have hlay := env.layout
  have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  have hB : Blk env m regs := by
    rcases hpre_10 with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩
  have h71 : (env.next m).toNat + 71 ≤ env.heapEnd.toNat := by
    have := hpre_12; unfold gbBudget at this; omega
  have h336 := retPart hp hL hn hk hpre_3 hpre_14 hpre_13 hown hpre_8 hpre_9
  have h266 : ∀ M0 P0 np k R M, LInvCB env m top ret regs M0 P0 np k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := fun M0 P0 np =>
    loopC (M0 := M0) (P0 := P0) (np := np) hp hL hn hnA hnU hnK hnF hal hgu hgk hpf hpre_3 hpre_5 hpre_14 hpre_13
      hpre_12 hown h336
  have hAS := afterSorts hp hL hn hpre_3 hpre_5 hpre_14 hpre_13 h266 h336
  have hS2 := sorts2 hp hL hn hnS hcs hpre_3 hpre_5 hpre_14 hpre_13 hpre_12 hAS
  have hS1 := sorts1 hp hL hn hnS hcs hpre_3 hpre_5 hpre_14 hpre_13 hpre_12 hS2
  have hLB := loopB hp hL hn hnR hdr hpre_3 hpre_5 hpre_14 hpre_13 hB hpre_11 hpre_12 hS1
  have hLA := loopA hp hL hn hnA hnH hal hhe hpre_3 hpre_5 hpre_14 hpre_13 hB hpre_11 h71 hS1 hLB
  obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (top := top) (ret := ret) (regs := regs)
    (by omega) hpre_5 hpre_4
  simp only [saved] at hF0 hS0 hn0 hsl0 hc0
  have h8 : regs .x12 <<< 3 = BitVec.ofNat 64 (8 * (regs .x12).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rcases hB with h | ⟨-, h2, -⟩ <;> omega
  refine hLA (regs .x12).toNat _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, rfl, rfl, h8, rfl, le_rfl⟩, ?_, ?_⟩
  · exact hsl0
  · exact hF0
  · exact hS0
  · exact hc0
  · simp only [Tactic.rf, Nat.sub_self]
  · rw [hn0]

/-- `PreB` at the heap end `hE = NEXT + gbBudget`: the result's slot a caller's (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + gbBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hb⟩, hN, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hpl : Runtime.WinB.Placed env m (regs .x10) 24 := by
    rcases hp.1 with h1 | h1
    · exact .inl (by simpa [Layouts.Vec.byteSize] using h1)
    · exact .inr (by rw [ht] at h1; omega)
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw hpl hn (by omega), ha, hb⟩, hN, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bytecode.GroupByWordB

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordB.total
