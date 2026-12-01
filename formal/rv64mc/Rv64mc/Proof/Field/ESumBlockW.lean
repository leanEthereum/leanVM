/-
  Rv64mc.Proof.Field.ESumBlockW

  `E::sum` over `block.iter().map(|(word, at)| E::sum(at.iter().map(|&i| low_weights[i as usize])) * *word)`
  (`Bytecode::evaluate`'s block value, index 24) computes its sum: a total contract with the sum in its
  postcondition (`SumFnT`), from which the windowed partial contract follows (`specW`). Beside `ESumBlockT`'s safety
  precondition it asks the block to hold `block` (`BlockData`: each member's word, its positions' `u16`s
  (`Spec.Walk.HalvesAt`) and their count, the positions owned by the caller) and the weights to be `lw` (`EListAt`,
  their length word, owned by the caller), so that the calls keep them. The sum is `Model.eSum` of each member's
  inner sum (`ESumU16W.terms`) times its word (`Model.eMulK`). The loop is `ESumBlockT.loop_ok`'s, its invariant
  carrying the sum so far in `s1`, `s0`; the inner sum through `ESumU16W`'s functional contract, `base_mul` through
  its total contract, whose postcondition is the product.

  ## Main definitions

  * `BlockData`, `bterm`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `kept'`, `getByte_kept`, `HalvesAt.kept`, `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumBlockT
import Rv64mc.Proof.Field.ESumU16W
import Rv64mc.Proof.Field.ESumNovelW

namespace Rv64mc.Proof.Field.ESumBlockW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumNovelW (owned_keeps)
open Rv64mc.Proof.Field.ESumBlockT (U16sW SumPreT Mem call_back iter_ok rd3 rd3_ref and_mask32 elem_ok)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813 (Link tmpl)

/-- A member's term: its positions' inner sum times its word. -/
def bterm (lw : List Model.Limbs) (mw : BitVec 64 × List (BitVec 16)) : Model.Limbs :=
  Model.eMulK (Model.eSum (ESumU16W.terms mw.2 lw)) mw.1

/-- The sum of the first `j` terms. -/
def acc (block : List (BitVec 64 × List (BitVec 16))) (lw : List Model.Limbs) (j : Nat) : Model.Limbs :=
  ((block.map (bterm lw)).take j).foldl Model.eAdd Model.eZero

theorem acc_succ {block : List (BitVec 64 × List (BitVec 16))} {lw : List Model.Limbs} {j : Nat}
    (hj : j < block.length) : acc block lw (j + 1) = Model.eAdd (acc block lw j) (bterm lw block[j]) := by
  have hj' : j < (block.map (bterm lw)).length := by simp [hj]
  rw [acc, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj']
  simp [acc]

theorem acc_len (block : List (BitVec 64 × List (BitVec 16))) (lw : List Model.Limbs) :
    acc block lw block.length = Model.eSum (block.map (bterm lw)) := by
  rw [acc, show block.length = (block.map (bterm lw)).length by simp, List.take_length]; rfl

/-- **The block's members at `q`** (`32` bytes each: the word, then the `Vec<u16>`'s capacity, pointer and length)
    hold `block`, each member's positions owned by the caller at `top`. -/
structure BlockData (env : Env) (top : Word) (m : MachineState) (q : Word)
    (block : List (BitVec 64 × List (BitVec 16))) : Prop where
  bnd : q.toNat + 32 * block.length < 2 ^ 64
  word : ∀ j (h : j < block.length), m.getMem (q + BitVec.ofNat 64 (32 * j)) = block[j].1
  pos : ∀ j (h : j < block.length), Spec.Walk.HalvesAt m (m.getMem (q + BitVec.ofNat 64 (32 * j) + 16#64)) block[j].2
  plen : ∀ j (h : j < block.length),
    m.getMem (q + BitVec.ofNat 64 (32 * j) + 24#64) = BitVec.ofNat 64 block[j].2.length
  pown : ∀ j (h : j < block.length),
    env.Owned m top (m.getMem (q + BitVec.ofNat 64 (32 * j) + 16#64)) (2 * block[j].2.length)

/-- The functional precondition: `ESumBlockT`'s, the block's members `block` (`BlockData`, the end after them) and
    the weights `lw` (`EListAt`, their length word, owned by the caller). -/
def PreF (env : Env) (block : List (BitVec 64 × List (BitVec 16))) (lw : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    m.getMem (regs .x10 + 8#64) = m.getMem (regs .x10) + BitVec.ofNat 64 (32 * block.length) ∧
    BlockData env (regs .x2) m (m.getMem (regs .x10)) block ∧
    EListAt m (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64)) lw ∧
    m.getMem (m.getMem (regs .x10 + 16#64) + 16#64) = BitVec.ofNat 64 lw.length ∧
    env.Owned m (regs .x2) (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64)) (16 * lw.length)

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (block : List (BitVec 64 × List (BitVec 16))) (lw : List Model.Limbs) (_regs : Reg → Word)
    (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eSum (block.map (bterm lw))).1 ∧ r' .x11 = (Model.eSum (block.map (bterm lw))).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block lw, HoldsT env p i need (PreF env block lw) (PostF block lw) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block lw, HoldsW env p i need (PreF env block lw) (PostF block lw) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun block lw => (h block lw).holds_abort_code

/-- A word below `NEXT` or at or above the stack top, kept by a frame from that top. -/
theorem kept' {env : Env} {top : Word} {out : Word → Prop} {m M : MachineState} (hf : env.Frame top out m M)
    (hout : ∀ a, ¬ out a) (hlim : env.stackLimit.toNat ≤ top.toNat) {a : Word}
    (ho : a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat) : M.getMem a = m.getMem a := by
  have hl := env.layout
  have hn := hf.2.1
  have hn' := hf.1
  refine hf.2.2 a fun hw => ?_
  unfold Env.MayWrite at hw
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · exact hout _ hw

/-- **A byte of what the caller owns**, kept by a frame from a stack top that is a multiple of `8`: its doubleword
    lies below `NEXT` or at or above the top. -/
theorem getByte_kept {env : Env} {top : Word} {out : Word → Prop} {m M : MachineState} (hf : env.Frame top out m M)
    (hout : ∀ a, ¬ out a) (hlim : env.stackLimit.toNat ≤ top.toNat) (hal : top.toNat % 8 = 0) {b : Word}
    (ho : b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat) : M.getByte b = m.getByte b := by
  rw [MachineState.getByte, MachineState.getByte, kept' hf hout hlim]
  have := toNat_alignToDword b
  rcases ho with h | h <;> [left; right] <;> omega

/-- **The positions, read in a memory a frame from the top keeps.** -/
theorem HalvesAt.kept {env : Env} {top : Word} {out : Word → Prop} {m M : MachineState} (hf : env.Frame top out m M)
    (hout : ∀ a, ¬ out a) (hlim : env.stackLimit.toNat ≤ top.toNat) (hal : top.toNat % 8 = 0) {a : Word}
    {hs : List (BitVec 16)} (h : Spec.Walk.HalvesAt m a hs) (ho : env.Owned m top a (2 * hs.length)) :
    Spec.Walk.HalvesAt M a hs := by
  refine ⟨h.1, fun k hk => ?_⟩
  rw [getByte_kept hf hout hlim hal, getByte_kept hf hout hlim hal]
  · exact h.2 k hk
  all_goals have := h.1; rw [toNat_add_ofNat (by omega)]; rcases ho.1 with h' | h' <;> omega

/-- The loop's head: `ESumBlockT.LInv`, the sum of the first `n - d` terms in `s1`, `s0`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (block : List (BitVec 64 × List (BitVec 16))) (lw : List Model.Limbs) (q h : Word) (d : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ESumBlockT.LInv env ret top regs m q h block.length d R M ∧ R .x9 = (acc block lw (block.length - d)).1 ∧
    R .x8 = (acc block lw (block.length - d)).2

-- One symbolic run over the inner sum and both `base_mul`s with their functional pre- and postconditions exceeds
-- the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: the member's positions' pointer and end, the inner sum over them, the member's word
    times its two coordinates (`base_mul`), added, then back to the head (one member fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumU16W.SumFnT env p L.sumMapIterU16EvaluateCloH33077ef9.idx needS)
    (hbm : BaseMulT.specT env p L.baseMul.idx needM) {block : List (BitVec 64 × List (BitVec 16))}
    {lw : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF block lw) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {q h : Word} (hwq : InWin env q (32 * block.length)) (haq : q.toNat % 8 = 0)
    (hoq : env.Owned m top q (32 * block.length)) (hus : U16sW env m q block.length) (hah : h.toNat % 8 = 0)
    (hwh : InWin env h 24) (hoh : env.Owned m top h 24)
    (htab : TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64))) (hb : BlockData env top m q block)
    (hlw : EListAt m (m.getMem (h + 8#64)) lw) (hll : m.getMem (h + 16#64) = BitVec.ofNat 64 lw.length)
    (how : env.Owned m top (m.getMem (h + 8#64)) (16 * lw.length)) :
    ∀ d R M, LInv env ret top regs m block lw q h d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m block lw q h) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, h21, h22, h23, hd1, hdn, hM⟩, h9, h8⟩ := id hI
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hwl := hwq.lt
  have hj : block.length - d < block.length := by omega
  have hpack : PLift (BlockData env top m q block ∧ EListAt m (m.getMem (h + 8#64)) lw ∧
      m.getMem (h + 16#64) = BitVec.ofNat 64 lw.length ∧ env.Owned m top (m.getMem (h + 8#64)) (16 * lw.length)) :=
    ⟨⟨hb, hlw, hll, how⟩⟩
  clear hb hlw hll how
  obtain ⟨us, hus'⟩ : ∃ us, (block[block.length - d]'hj).2 = us := ⟨_, rfl⟩
  have hsu := hsum us lw
  clear hsum
  obtain ⟨hb, hlw, hll, how⟩ := hpack.down
  have hpos := hb.pos _ hj
  have hpl := hb.plen _ hj
  have hpo := hb.pown _ hj
  have hwd := hb.word _ hj
  rw [hus'] at hpos hpl hpo
  have hwhl := hwh.lt
  have ej : (q + BitVec.ofNat 64 (32 * (block.length - d))).toNat = q.toNat + 32 * (block.length - d) :=
    toNat_add_ofNat (by omega)
  have e0 : R .x22 + 18446744073709551592#64 = q + BitVec.ofNat 64 (32 * (block.length - d)) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, ej, h22]; simp only [BitVec.toNat_ofNat]; omega)
  have kw : M.getMem (R .x22 + 18446744073709551592#64) = block[block.length - d].1 := by
    rw [e0, ← hwd]; exact kept hM (by omega) (by rw [ej]; rcases hoq.1 with h | h <;> omega)
  have hs := acc_succ (block := block) (lw := lw) hj
  have ht : bterm lw block[block.length - d] =
      Model.eMulK (Model.eSum (ESumU16W.terms us lw)) block[block.length - d].1 := by rw [bterm, hus']
  have hpk : PLift (Spec.Walk.HalvesAt m (m.getMem (q + BitVec.ofNat 64 (32 * (block.length - d)) + 16#64)) us ∧
      m.getMem (q + BitVec.ofNat 64 (32 * (block.length - d)) + 24#64) = BitVec.ofNat 64 us.length ∧
      env.Owned m top (m.getMem (q + BitVec.ofNat 64 (32 * (block.length - d)) + 16#64)) (2 * us.length) ∧
      EListAt m (m.getMem (h + 8#64)) lw ∧ m.getMem (h + 16#64) = BitVec.ofNat 64 lw.length ∧
      env.Owned m top (m.getMem (h + 8#64)) (16 * lw.length) ∧
      acc block lw (block.length - d + 1) =
        Model.eAdd (acc block lw (block.length - d))
          (Model.eMulK (Model.eSum (ESumU16W.terms us lw)) (M.getMem (R .x22 + 18446744073709551592#64)))) :=
    ⟨⟨hpos, hpl, hpo, hlw, hll, how, by rw [hs, ht, kw]⟩⟩
  clear hpos hpl hpo hlw hll how hs ht kw hb hwd hus' e0 ej
  rv_introT hI
  rv_symT hp stop [40] with [hL, hlim] using [hsu, hbm, hbm]
  all_goals
    obtain ⟨hpos, hpl, hpo, hlw, hll, how, hs⟩ := hpk.down
    obtain ⟨k16, k24, hE, hp2, hlen⟩ := elem_ok hM hlim hwq hoq hus hd1 hdn h22
    have h8 := kept hM (by omega) (a := h + 8#64)
      (by have := hwh.lt; rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)
    have h16 := kept hM (by omega) (a := h + 16#64)
      (by have := hwh.lt; rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)
    have hph : h.toNat + 24 ≤ top.toNat - 96 ∨ top.toNat - 72 ≤ h.toNat := by
      have := hM.1.1; have := hM.1.2.1
      rcases hoh.1 with hh | hh <;> omega
  -- the inner sum's precondition
  · rw [k16, k24, hE]; omega
  · rw [k16, k24, hE]; omega
  · rw [k16]; exact hp2
  · rw [k16, k24]
    rcases hlen with h0 | hw
    · exact .inl (by rw [BitVec.eq_of_toNat_eq (h0.trans (by rfl) : _ = (0#64).toNat)]; simp)
    · exact .inr (by rw [hE]; simpa using hw)
  · rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega), h8, h16]
    exact htab
  · rw [k16]; exact hpos.1
  · rw [k16]
    exact (HalvesAt.kept (iter_ok hlim hM _ _ _).1 (fun _ h => h) (by omega) (by omega) hpos hpo).2
  · have := hpos.1
    rw [k16, k24, hpl]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · tnorm; simp only [Tactic.rf]
    rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega), h8]
    exact hlw.keep (owned_keeps (iter_ok hlim hM _ _ _).1 hnx (by omega) how)
  · tnorm; simp only [Tactic.rf]
    rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega), h16, hll]
  all_goals
    have hM1 := call_back hret1_14 keep1_1 (by assumption) hret1_15 hlim (iter_ok hlim hM _ _ _)
    have hM2 := call_back hret2_14 keep2_1 hret2_17 hret2_15 hlim hM1
    have hM3 := call_back hret3_14 keep3_1 hret3_17 hret3_15 hlim hM2
  -- back to the head, one member fewer
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h' => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, h22, h23]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, h23, by omega, by omega, hM3⟩, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show block.length - (d - 1) = block.length - d + 1 by omega, hs]; exact BitVec.xor_comm _ _
    · rw [show block.length - (d - 1) = block.length - d + 1 by omega, hs]; exact BitVec.xor_comm _ _
  -- the return
  all_goals
    have hd1' : d = 1 := Nat.le_antisymm (Nat.le_of_not_lt fun h' => by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add, h22, h23] at this; simp at this; omega) hd1
    subst hd1'
    rw [← acc_len, show block.length = block.length - 1 + 1 by omega, hs]; exact BitVec.xor_comm _ _

set_option rv_sym.heap true in
/-- **`Bytecode::evaluate`'s block value computes its sum**: none for an empty block, else the loop from its first
    member. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumU16W.SumFnT env p L.sumMapIterU16EvaluateCloH33077ef9.idx needS)
    (hbm : BaseMulT.specT env p L.baseMul.idx needM) :
    SumFnT env p i need := by
  intro block lw
  rv_autoT hp stop [40] with [hL]
  all_goals
    have hbd := hpre_20.bnd
    have hlen : (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat = 32 * block.length := by
      rw [hpre_19, toNat_add_ofNat (by omega)]; omega
  · obtain rfl : block = [] := List.eq_nil_of_length_eq_zero (by rw [← hc] at hlen; omega)
    rfl
  · obtain rfl : block = [] := List.eq_nil_of_length_eq_zero (by rw [← hc] at hlen; omega)
    rfl
  have hne : (m.getMem (regs .x10)).toNat ≠ (m.getMem (regs .x10 + 8#64)).toNat :=
    fun h => hc (BitVec.eq_of_toNat_eq h)
  have hsub : (m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10)).toNat =
      (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat := by
    rw [BitVec.toNat_sub]; omega
  have hmask := and_mask32 (m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10)) (by rw [hsub]; exact hpre_11)
  obtain ⟨hwq, haq, hoq⟩ := hpre_12.resolve_left (Ne.symm hc)
  have hwl := hwq.lt
  rw [hlen] at hwq hoq
  rw [hlen, show 32 * block.length / 32 = block.length by omega] at hpre_13
  rw [hpre_2] at hoq hpre_16 hpre_20 hpre_23
  refine loop_ok env p i L hp hL hnS hnM hsum hbm hk hstop hpre_3 hpre_25 hpre_26 hpre_5 hwq haq hoq hpre_13 hpre_14
    hpre_15 ⟨hpre_16, hpre_17⟩ hpre_18 hpre_20 hpre_21 hpre_22 ⟨hpre_23, hpre_24⟩ block.length _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, by omega, le_rfl, ?_⟩, ?_, ?_⟩
  · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
  · have := hwq; unfold InWin at this
    have := hpre_26.heapEnd_le
    simp only [Tactic.rf]; rw [hmask, BitVec.toNat_add, toNat_add_ofNat (by omega), hsub]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  all_goals simp only [Tactic.rf, Nat.sub_self]; rfl

end Rv64mc.Proof.Field.ESumBlockW
