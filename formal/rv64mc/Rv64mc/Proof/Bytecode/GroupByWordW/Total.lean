/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Total

  `group_by_word(block)` returns the model's groups (`total`, contract `FnT`): `GroupByWordT.total`'s chain of parts
  with the values carried, the scans (`loopAF`, `loopBF`: the block's pairs, `scan`), the eight sorts (`sorts1F`,
  `sorts2F`: `passes`), the grouping loop (`loopCF`: `grp`) and the return (`retPartF`), the model's stages composed
  by `groupByWord_eq`; and so its windowed partial contract (`ofT`).

  ## Main results

  * `total`, `ofT`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.After
import Rv64mc.Proof.Bytecode.GroupByWordW.Loop

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.DoReserveT (DoReserveSpecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

set_option rv_sym.heap true in
/-- **`group_by_word` returns the model's groups**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needU needK needF needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnR : 112 + needR ≤ need) (hnS : 112 + needS ≤ need) (hnU : 112 + needU ≤ need) (hnK : 112 + needK ≤ need)
    (hnF : 112 + needF ≤ need) (hnH : 112 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hdr : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hcs : CountingSortPairsW.FnT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS)
    (hgu : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needU)
    (hgk : GrowOneSpecT env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p L.rawVecTKVecU16E_GrowOne.idx needK)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF) (hhe : Aborts env p L.handleError.idx needH) :
    FnT env p i need := by
  intro block
  rv_autoT hp stop [34] with [hL]
  have hlay := env.layout
  have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_11
  have hB : Blk env m regs := by
    rcases hpre_10 with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩
  have h336 := retPartF (block := block) hp hL hn hk hpre_3 hpre_15 hpre_14 hown hpre_8 hpre_9 hx2
  have e := groupByWord_eq block
  rw [← hpre_12] at e
  rw [e] at h336
  have h266 := fun M0 P0 => loopCF (M0 := M0) (P0 := P0) hp hL hn hnA hnU hnK hnF hal hgu hgk hpf hstop hpre_3
    hpre_5 hpre_15 hpre_14 hown hx2 h336
  have hAS := afterSortsF hp hL hn hpre_3 hpre_5 hpre_15 hpre_14 h266 h336
  have hS2 := sorts2F hp hL hn hnS hcs hstop hpre_3 hpre_5 hpre_15 hpre_14 hAS
  have hS1 := sorts1F hp hL hn hnS hcs hstop hpre_3 hpre_5 hpre_15 hpre_14 hS2
  have hLB := loopBF hp hL hn hnR hdr hstop hpre_3 hpre_5 hpre_15 hpre_14 hB hx2 hpre_10 hpre_12 hpre_13 hS1
  have hLA := loopAF hp hL hn hnA hnH hal hhe hstop hpre_3 hpre_5 hpre_15 hpre_14 hB hx2 hpre_10 hpre_12 hpre_13
    hS1 hLB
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
  · rw [Nat.sub_self]; exact scan_zero block

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun block => (h block).holds_abort_code

end Rv64mc.Proof.Bytecode.GroupByWordW

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordW.total
