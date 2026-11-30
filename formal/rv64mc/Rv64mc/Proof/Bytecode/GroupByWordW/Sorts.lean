/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Sorts

  `group_by_word`'s eight sorts with the pairs carried (`sorts1F`, `sorts2F`, four calls each): `GroupByWordT`'s
  `sorts1`, `sorts2` with the pairs' `counting_sort` taken by its functional contract. That contract is quantified
  over the items, which the executor cannot instantiate per call; `csRead` restates it with the items read from
  memory at the call (`readPairs`), one contract for all four calls. Each call's result then holds the sort of the
  previous one's (`readPairs_eq`), so after four the pairs are `passes` of the scan's four or eight times.

  ## Main definitions

  * `readPairs`, `CsPre`, `CsPost`

  ## Main results

  * `readPairs_eq`, `arrayAt_readPairs`, `csRead`, `sorts1F`, `sorts2F`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Base

set_option hygiene false in
/-- The slots after four sorts. -/
local macro "slots4" : tactic => `(tactic| (
  refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
  have hle : top + 18446744073709551504#64 ≤ a := BitVec.le_def.2 (by omega)
  have hns : ∀ (R' : Reg → Word) (X : MachineState), R' .x10 = top + 18446744073709551504#64 →
      ¬SretVecOut R' X a := fun R' X hx hs => absurd (sret_hdr (by omega) hx hs) (by omega)
  rw [keep4_1 a hle (hns _ _ rfl), keep3_1 a hle (hns _ _ rfl), keep2_1 a hle (hns _ _ rfl),
    keep1_1 a hle (hns _ _ rfl)]))

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- The `n` pairs from `a` in `m`. -/
def readPairs (m : MachineState) (a : Word) (n : Nat) : List (Word × BitVec 16) :=
  (List.range n).map fun c =>
    (m.getMem (a + BitVec.ofNat 64 (16 * c)), m.getHalfword (a + BitVec.ofNat 64 (16 * c) + 8#64))

theorem readPairs_length (m : MachineState) (a : Word) (n : Nat) : (readPairs m a n).length = n := by
  simp [readPairs]

/-- Pairs held at `a` are those read there. -/
theorem readPairs_eq {m : MachineState} {a : Word} {ps : List (Word × BitVec 16)} (h : ArrayAt 16 PairAt m a ps) :
    readPairs m a ps.length = ps := by
  apply List.ext_getElem (readPairs_length m a _)
  intro c h1 h2
  obtain ⟨e1, e2⟩ := h c h2
  simp only [readPairs, List.getElem_map, List.getElem_range]
  rw [e1, e2]

theorem arrayAt_readPairs (m : MachineState) (a : Word) (n : Nat) : ArrayAt 16 PairAt m a (readPairs m a n) :=
  fun c hc => by
    simp only [readPairs, List.getElem_map, List.getElem_range]
    exact ⟨rfl, rfl⟩

/-- The sort's precondition without its items: `PreT`, the result's slot at or above the stack pointer. -/
def CsPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  CountingSortPairsT.PreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat

/-- The sort's postcondition on the items read at the call. -/
def CsPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountingSortPairsW.PostF env (readPairs m (regs .x11) (regs .x12).toNat) regs m r' m'

/-- **The sort's functional contract on the items read at the call.** -/
theorem csRead {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat} (h : CountingSortPairsW.FnT env p f need) :
    HoldsT env p f need (CsPre env) (CsPost env) SretVecOut (Stop := AbortStop) :=
  fun Q ret top rest regs m hpre hstop hk => by
    obtain ⟨⟨h1, h2, h3, h4, ⟨hP, hx⟩, h6⟩, hw⟩ := hpre
    exact h (readPairs m (regs .x11) (regs .x12).toNat) Q ret top rest regs m
      ⟨⟨h1, h2, h3, h4, ⟨hP, hx, (readPairs_length _ _ _).symm, arrayAt_readPairs _ _ _⟩, h6⟩, hw⟩ hstop hk

/-- **One sort's result**: the header at `sp + 0` holding the sort on byte `b` of the items `ps` at the call. -/
theorem sort_res {M M' : MachineState} {rg : Reg → Word} {top x11 x12 : Word} {ps : List (Word × BitVec 16)}
    {b : Nat} (hx13 : (rg .x13).toNat = b) (hA : ArrayAt 16 PairAt M x11 ps) (hl : x12.toNat = ps.length)
    (hlen : vecLen M' (top + 18446744073709551504#64) = x12)
    (hA' : ArrayAt 16 PairAt M' (vecPtr M' (top + 18446744073709551504#64))
      (CountingSortPairsW.sorted (readPairs M x11 x12.toNat) rg)) :
    (M'.getMem (top + 18446744073709551520#64)).toNat =
        (Model.countingSortRust ps 256 (Model.byteKey b)).length ∧
      ArrayAt 16 PairAt M' (M'.getMem (top + 18446744073709551512#64))
        (Model.countingSortRust ps 256 (Model.byteKey b)) := by
  obtain ⟨-, -, -, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 M'
  rw [hl, readPairs_eq hA] at hA'
  unfold CountingSortPairsW.sorted at hA'
  rw [hx13, c4] at hA'
  rw [c5] at hlen
  refine ⟨?_, hA'⟩
  rw [sort_length, ← hl]
  exact congrArg BitVec.toNat hlen

theorem passes_four (ps : List (Word × BitVec 16)) (b : Nat) :
    passes ps (b + 4) = Model.countingSortRust (Model.countingSortRust (Model.countingSortRust
      (Model.countingSortRust (passes ps b) 256 (Model.byteKey b)) 256 (Model.byteKey (b + 1))) 256
      (Model.byteKey (b + 2))) 256 (Model.byteKey (b + 3)) := by
  simp only [passes_succ]

-- Four calls, their frames and the slots kept across them exceed the default budget.
set_option maxHeartbeats 1300000 in
set_option rv_sym.heap true in
/-- **The first four sorts**, from instruction 132 to instruction 179, the pairs sorted on bytes `0` to `3`. -/
theorem sorts1F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hn : 112 ≤ need) (hnS : 112 + needS ≤ need)
    (hcs : CountingSortPairsW.FnT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {block : List Word}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h179 : ∀ R M, InvSF env m top ret regs (passes (scan block (regs .x12).toNat) 4) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 179, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv132F env m top ret regs block R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hcs' := csRead hcs
  have hlay := env.layout
  obtain ⟨hI, hl0, hA0⟩ := hI
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, hB⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  rv_introT hI
  rv_symT hp stop [179] with [hL] using [hcs']
  · show BufT env m1 (MachineState.getMem m1 (top + 18446744073709551520#64))
      (MachineState.getMem m1 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · show BufT env m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
      (MachineState.getMem m2 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  · show BufT env m3 (MachineState.getMem m3 (top + 18446744073709551520#64))
      (MachineState.getMem m3 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
  have s1 := sort_res (b := 0) rfl hA0 hl0 hret1_22 hret1_24
  have s2 := sort_res (b := 1) rfl s1.2 s1.1 hret2_22 hret2_24
  have s3 := sort_res (b := 2) rfl s2.2 s2.1 hret3_22 hret3_24
  have s4 := sort_res (b := 3) rfl s3.2 s3.1 hret4_22 hret4_24
  have hp4 := passes_four (scan block (regs .x12).toNat) 0
  simp only [Nat.zero_add, show passes (scan block (regs .x12).toNat) 0 = scan block (regs .x12).toNat from rfl]
    at hp4
  rw [← hp4] at s4
  refine h179 _ _ ⟨⟨?_, rfl, rfl, ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩⟩, s4.1, s4.2, ?_⟩
  · unfold Common
    rv_closeT
    slots4
  · obtain ⟨-, -, -, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 m4
    rw [c5] at hret4_22
    rw [c4] at hret4_23
    rcases hret4_23 with h0 | ⟨hf1, -⟩
    · exact .inl (by rw [← s4.1]; exact (congrArg BitVec.toNat hret4_22).trans h0)
    · have e1 := hret1_14.1
      have e2 := hret2_14.1
      have e3 := hret3_14.1
      exact .inr (hnm.trans (e1.trans (e2.trans (e3.trans hf1))))

-- Four calls, their frames and the slots kept across them exceed the default budget.
set_option maxHeartbeats 1975000 in
set_option rv_sym.heap true in
/-- **The last four sorts**, from instruction 179 to instruction 227, the pairs sorted on bytes `4` to `7`. -/
theorem sorts2F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hn : 112 ≤ need) (hnS : 112 + needS ≤ need)
    (hcs : CountingSortPairsW.FnT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ps : List (Word × BitVec 16)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h227 : ∀ R M, InvSF env m top ret regs (passes ps 8) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 227, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSF env m top ret regs (passes ps 4) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 179, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hcs' := csRead hcs
  have hlay := env.layout
  obtain ⟨hI, hl0, hA0, -⟩ := hI
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hV⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hB0 := pairs_buf hV
  rv_introT hI
  rv_symT hp stop [227] with [hL] using [hcs']
  · show BufT env m1 (MachineState.getMem m1 (top + 18446744073709551520#64))
      (MachineState.getMem m1 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · show BufT env m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
      (MachineState.getMem m2 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  · show BufT env m3 (MachineState.getMem m3 (top + 18446744073709551520#64))
      (MachineState.getMem m3 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
  have s1 := sort_res (b := 4) rfl hA0 hl0 hret1_22 hret1_24
  have s2 := sort_res (b := 4 + 1) rfl s1.2 s1.1 hret2_22 hret2_24
  have s3 := sort_res (b := 4 + 2) rfl s2.2 s2.1 hret3_22 hret3_24
  have s4 := sort_res (b := 4 + 3) rfl s3.2 s3.1 hret4_22 hret4_24
  rw [← passes_four] at s4
  refine h227 _ _ ⟨⟨?_, rfl, rfl, ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩⟩, s4.1, s4.2, ?_⟩
  · unfold Common
    rv_closeT
    slots4
  · obtain ⟨-, -, -, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 m4
    rw [c5] at hret4_22
    rw [c4] at hret4_23
    rcases hret4_23 with h0 | ⟨hf1, -⟩
    · exact .inl (by rw [← s4.1]; exact (congrArg BitVec.toNat hret4_22).trans h0)
    · have e1 := hret1_14.1
      have e2 := hret2_14.1
      have e3 := hret3_14.1
      exact .inr (hnm.trans (e1.trans (e2.trans (e3.trans hf1))))

end Rv64mc.Proof.Bytecode.GroupByWordW
