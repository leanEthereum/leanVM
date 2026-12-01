/-
  Rv64mc.Proof.Bytecode.GroupByWordFreshB

  `group_by_word(block)` never aborts and returns fresh, nonempty groups (`totalF`, `SpecF`): `total`'s chain with the
  return `retPartF`, which concludes `PostF` (`BlockMembersCalleesB`) from the return's invariant `InvRetB`. There
  `GrpD ... N N` bounds the groups' count by `N` and gives every group a position, and the groups' `Grp` (fresh since
  the grouping loop's entry `M0`, so since the entry by `grp_older`) gives every group's positions' buffer fresh and
  apart from the groups' buffer (`InnerT`); the result's three stores keep both (`slot_fresh`).

  ## Main results

  * `PostF.postB`, `slot_fresh`, `retPartF`, `totalF`
-/

import Rv64mc.Proof.Bytecode.GroupByWordLoopB
import Rv64mc.Proof.Bytecode.BlockMembersCalleesB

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

/-- `PostF` gives `PostB`. -/
theorem PostF.postB {env : Env} {regs r' : Reg → Word} {m m' : MachineState} (h : PostF env regs m r' m') :
    PostB env regs m r' m' :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The result's three stores keep the groups fresh and nonempty**: at most `N` groups, each with a position and
    its positions' buffer fresh since the entry `m` and apart from the groups' buffer. -/
theorem slot_fresh {env : Env} {m M0 M : MachineState} {top s B C n : Word} {N : Nat}
    (hG : Grp env M0 M B C n) (hD : GrpD M B n.toNat N N) (hm : (env.next m).toNat ≤ (env.next M0).toNat)
    (hown : env.Owned m top s 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hnF : env.next (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) = env.next M) :
    let F := ((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n
    n.toNat ≤ N ∧ ∀ e, e < n.toNat → 0 < (F.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ∧
      InnerT env m F B C (B + BitVec.ofNat 64 (32 * e)) := by
  intro F
  have hlay := env.layout
  have s24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hF : ∀ a : Word, (env.next m).toNat ≤ a.toNat → a.toNat < env.heapEnd.toNat → F.getMem a = M.getMem a :=
    fun a h1 h2 => by
      have hsep : s.toNat + 24 ≤ a.toNat ∨ a.toNat + 8 ≤ s.toNat := by rcases hown.1 with h | h <;> omega
      show MachineState.getMem (MachineState.setMem _ _ _) a = _
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  obtain ⟨g1, -, g3, g4, -, g6⟩ := grp_older hG hm
  obtain ⟨-, -, -, d4, d5⟩ := hD
  refine ⟨d4, fun e he => ?_⟩
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  obtain ⟨hf1, hf2⟩ := g4.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * e + o := fun o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ o, o < 32 → F.getMem (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o) =
      M.getMem (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o) := fun o ho =>
    hF _ (by rw [ea o ho]; omega) (by rw [ea o ho]; omega)
  have h8 := hw 8 (by omega)
  have h16 := hw 16 (by omega)
  have h24 := hw 24 (by omega)
  change F.getMem (B + BitVec.ofNat 64 (32 * e) + 8#64) = _ at h8
  change F.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) = _ at h16
  change F.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64) = _ at h24
  refine ⟨by rw [h24]; exact d5 e he, ?_⟩
  have hI := g6 e he
  unfold InnerT at hI ⊢
  rw [h8, h16, hnF]
  exact hI

-- The result's three stores and the groups' facts read through them exceed the default budget, as in `retPart`.
set_option maxHeartbeats 400000 in
attribute [local irreducible] PostT PostF GrpD Grp InnerT in
set_option rv_sym.heap true in
/-- **The return**, from instruction 336, concluding `PostF`. -/
theorem retPartF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0) :
    ∀ R M, InvRetB env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, M0, B, n, ⟨C, hC0, hC8, hC16, hG⟩, hm0, hD⟩ := id hI
  obtain ⟨hcom, -⟩ := hI
  have hG' := grp_older hG hm0
  unfold Grp at hG'
  obtain ⟨hnC, hC63, hBC, hfr, hmem, -⟩ := hG'
  rv_introT hcom
  rv_symT hp stop [372] with [_hL]
  subst hC0 hC8 hC16
  have hP := fun r' => ret_post (r' := r') rfl hown hwin hal (by omega) hF.2.1 hF.1 hW.next_ge hnC hC63 hBC hfr hmem
  rv_symT hp with [_hL]
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF ?_ (hne _ (by omega) (by omega))) ?_
      (hne _ (by omega) (by omega))) ?_ (hne _ (by omega) (by omega)) <;>
      exact ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩
  · unfold PostF
    have hS := slot_keep (top := top) (s := regs .x10)
      (C := MachineState.getMem M (top + 18446744073709551504#64)) hG hD hm0 hown (by omega) hF.2.1 hal
    have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    have hnF : env.next (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) = env.next M := by
      rw [Tactic.next_setMem (hne _ (by omega) (by omega)), Tactic.next_setMem (hne _ (by omega) (by omega)),
        Tactic.next_setMem (hne _ (by omega) (by omega))]
    have hX := slot_fresh (top := top) (s := regs .x10)
      (C := MachineState.getMem M (top + 18446744073709551504#64)) hG hD hm0 hown (by omega) hF.2.1 hnF
    have hrd : vecPtr (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
        MachineState.getMem M (top + 18446744073709551512#64) ∧
        vecLen (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
        MachineState.getMem M (top + 18446744073709551520#64) ∧
        vecCap (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
        MachineState.getMem M (top + 18446744073709551504#64) := by
      refine ⟨?_, MachineState.getMem_setMem_eq, ?_⟩
      · show MachineState.getMem _ (regs .x10 + 8#64) = _
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      · show MachineState.getMem _ (regs .x10 + 0#64) = _
        rw [BitVec.add_zero, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    rw [hrd.1, hrd.2.1, hrd.2.2]
    exact ⟨hP _, hS.1, hS.2, hX.1, hX.2⟩

set_option rv_sym.heap true in
/-- **`group_by_word` never aborts and returns fresh, nonempty groups**, with 112 bytes of stack beyond its
    callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needS needU needK needF needH : Nat} (hn : 112 ≤ need)
    (hnA : 112 + needA ≤ need) (hnR : 112 + needR ≤ need) (hnS : 112 + needS ≤ need) (hnU : 112 + needU ≤ need)
    (hnK : 112 + needK ≤ need) (hnF : 112 + needF ≤ need) (hnH : 112 + needH ≤ need)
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
    SpecF env p i need := by
  rv_autoT hp stop [34] with [hL]
  have hlay := env.layout
  have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  have hB : Blk env m regs := by
    rcases hpre_10 with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩
  have h71 : (env.next m).toNat + 71 ≤ env.heapEnd.toNat := by
    have := hpre_12; unfold gbBudget at this; omega
  have h336 := retPartF hp hL hn hk hpre_3 hpre_14 hpre_13 hown hpre_8 hpre_9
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

end Rv64mc.Proof.Bytecode.GroupByWordB

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordB.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordB.totalF
