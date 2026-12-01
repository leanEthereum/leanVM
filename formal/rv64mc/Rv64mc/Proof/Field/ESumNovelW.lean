/-
  Rv64mc.Proof.Field.ESumNovelW

  `E::sum` over `values.iter().zip(basis).map(|(v, b)| v.base_mul(b))` (`novel_eval`'s sum, index 18) computes its
  sum: a total contract with the sum in its postcondition (`SumFnT`), from which the windowed partial contract follows
  (`specW`). Beside `ESumNovelT`'s safety precondition it asks the `E`s to be `cs` (`EListAt`) and the `K`s `ks`
  (`WordsAt`), each side ending where its elements do and owned by the caller (`Env.Owned` at the stack pointer, so
  that the calls keep them). The sum is `Model.eSum` of `Model.eMulK` over the zipped pairs. The loop is
  `ESumNovelT.loop_ok`'s, its invariant carrying the sum so far in `s1`, `s0`; `base_mul` through its total contract,
  whose postcondition is the product.

  ## Main definitions

  * `terms`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `owned_keeps`, `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumNovelT
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Field.ESumNovelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumNovelT (SliceW SumPreT Mem call_back shr_sub)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0 (Link tmpl)

/-- The terms: each `E` times its `K`. -/
def terms (cs : List Model.Limbs) (ks : List Word) : List Model.Limbs :=
  (cs.zip ks).map fun ck => Model.eMulK ck.1 ck.2

/-- The sum of the first `j` terms. -/
def acc (cs : List Model.Limbs) (ks : List Word) (j : Nat) : Model.Limbs :=
  ((terms cs ks).take j).foldl Model.eAdd Model.eZero

theorem acc_succ {cs : List Model.Limbs} {ks : List Word} {j : Nat} (hc : j < cs.length) (hk : j < ks.length) :
    acc cs ks (j + 1) = Model.eAdd (acc cs ks j) (Model.eMulK cs[j] ks[j]) := by
  have hj : j < (terms cs ks).length := by simp [terms]; omega
  rw [acc, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  simp [terms, acc]

theorem acc_len (cs : List Model.Limbs) (ks : List Word) :
    acc cs ks (min cs.length ks.length) = Model.eSum (terms cs ks) := by
  rw [acc, show min cs.length ks.length = (terms cs ks).length by simp [terms], List.take_length]; rfl

/-- The functional precondition: `ESumNovelT`'s, the `E`s `cs` and the `K`s `ks`, each side ending after its
    elements and owned by the caller. -/
def PreF (env : Env) (cs : List Model.Limbs) (ks : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ EListAt m (m.getMem (regs .x10)) cs ∧
    m.getMem (regs .x10 + 8#64) = m.getMem (regs .x10) + BitVec.ofNat 64 (16 * cs.length) ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10)) (16 * cs.length) ∧ WordsAt m (m.getMem (regs .x10 + 24#64)) ks ∧
    m.getMem (regs .x10 + 40#64) = m.getMem (regs .x10 + 24#64) + BitVec.ofNat 64 (8 * ks.length) ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 24#64)) (8 * ks.length)

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (cs : List Model.Limbs) (ks : List Word) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eSum (terms cs ks)).1 ∧ r' .x11 = (Model.eSum (terms cs ks)).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs ks, HoldsT env p i need (PreF env cs ks) (PostF cs ks)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs ks, HoldsW env p i need (PreF env cs ks) (PostF cs ks) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun cs ks => (h cs ks).holds_stop_code fun _ _ _ _ _ h => h.elim

/-- **What the caller owns, a frame from its stack top keeps.** -/
theorem owned_keeps {env : Env} {top a : Word} {n : Nat} {m M : MachineState}
    (hf : env.Frame top (fun _ => False) m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (ho : env.Owned m top a n) : Keeps m M a n := by
  rcases ho.1 with h | h
  · exact hf.keeps_live hnx h fun _ _ h => h
  · exact hf.keeps_above hlim h fun _ _ h => h

/-- The loop's head (instruction 29): `ESumNovelT.LInv`, the sum of the first `n - k` terms in `s1`, `s0`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cs : List Model.Limbs)
    (ks : List Word) (qa qk : Word) (n k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ESumNovelT.LInv env ret top regs m qa qk n k R M ∧ R .x9 = (acc cs ks (n - k)).1 ∧ R .x8 = (acc cs ks (n - k)).2

set_option rv_sym.heap true in
/-- **The loop**, from its head: the next `K` and `E` read, two `base_mul`s, the product added, then back to the head
    (one pair fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 80 + needM ≤ need) (hbm : BaseMulT.specT env p L.baseMul.idx needM)
    {cs : List Model.Limbs} {ks : List Word}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF cs ks) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {qa qk : Word} (hwa : InWin env qa (16 * min cs.length ks.length)) (haa : qa.toNat % 8 = 0)
    (hwk : InWin env qk (8 * min cs.length ks.length)) (hak : qk.toNat % 8 = 0)
    (hea : EListAt m qa cs) (hoa : env.Owned m top qa (16 * cs.length)) (hek : WordsAt m qk ks)
    (hok : env.Owned m top qk (8 * ks.length)) :
    ∀ k R M, LInv env ret top regs m cs ks qa qk (min cs.length ks.length) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m cs ks qa qk (min cs.length ks.length)) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, h21, hk1, hkn, h22, h23, hM⟩, h9, h8⟩ := id hI
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hla := hwa.lt
  have hlk := hwk.lt
  have hdk := hwk.dword (x := R .x22) (o := 8 * (min cs.length ks.length - k)) hW hak h22 (by omega) (by omega)
  have hea' : (R .x23 + 18446744073709551608#64).toNat = qa.toNat + 16 * (min cs.length ks.length - k) := by
    rw [BitVec.toNat_add, h23, BitVec.toNat_ofNat]; omega
  have hd0 := hwa.dword hW haa hea' (by omega) (by omega)
  have hd8 := hwa.dword (x := R .x23) (o := 16 * (min cs.length ks.length - k) + 8) hW haa (by omega) (by omega)
    (by omega)
  have hjc : min cs.length ks.length - k < cs.length := by omega
  have hjk : min cs.length ks.length - k < ks.length := by omega
  have hka := hea.keep (owned_keeps hM.1 hnx (by omega) hoa)
  have hkk := hek.keep (owned_keeps hM.1 hnx (by omega) hok)
  have hva := hka.2 _ hjc
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero] at hva
  have e0 : R .x23 + 18446744073709551608#64 = qa + BitVec.ofNat 64 (16 * (min cs.length ks.length - k)) := by
    apply BitVec.eq_of_toNat_eq; rw [hea', toNat_add_ofNat (by omega)]
  have e8 : R .x23 = qa + BitVec.ofNat 64 (16 * (min cs.length ks.length - k)) + 8#64 := by
    rw [← e0, BitVec.add_assoc]; simp
  have ek : R .x22 = qk + BitVec.ofNat 64 (8 * (min cs.length ks.length - k)) := by
    apply BitVec.eq_of_toNat_eq; rw [h22, toNat_add_ofNat (by omega)]
  have v0 : M.getMem (R .x23 + 18446744073709551608#64) = cs[min cs.length ks.length - k].1 := by rw [e0, hva.1]
  have v8 : M.getMem (R .x23) = cs[min cs.length ks.length - k].2 := by rw [e8, hva.2]
  have vk : M.getMem (R .x22) = ks[min cs.length ks.length - k] := by rw [ek, hkk.2 _ hjk]
  have hs := acc_succ (cs := cs) (ks := ks) hjc hjk
  clear hka hkk hva e0 e8 ek hea hek hoa hok
  rv_introT hI
  rv_symT hp stop [58] with [hL, hlim] using [hbm]
  all_goals
    have hM1 := call_back hret1_14 keep1_1 hret1_17 hret1_15 hlim hM
    have hM2 := call_back hret2_14 keep2_1 hret2_17 hret2_15 hlim hM1
  -- back to the head, one pair fewer
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, by omega, ?_, ?_, hM2⟩, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show min cs.length ks.length - (k - 1) = min cs.length ks.length - k + 1 by omega, hs, v0, vk]
      exact BitVec.xor_comm _ _
    · rw [show min cs.length ks.length - (k - 1) = min cs.length ks.length - k + 1 by omega, hs, v8, vk]
      exact BitVec.xor_comm _ _
  -- the return
  · have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
    subst hk1'
    obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := hM
    refine ⟨?_, hM2.1, hM2.2.2.1, ?_, ?_⟩
    · simp only [AbiRegs, Tactic.rf]
      exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, trivial, trivial, trivial, trivial⟩
    all_goals simp only [Tactic.rf]
    · rw [← acc_len, show min cs.length ks.length = min cs.length ks.length - 1 + 1 by omega, hs, v0, vk]
      exact BitVec.xor_comm _ _
    · rw [← acc_len, show min cs.length ks.length = min cs.length ks.length - 1 + 1 by omega, hs, v8, vk]
      exact BitVec.xor_comm _ _

end Rv64mc.Proof.Field.ESumNovelW

namespace Rv64mc.Proof.Field.ESumNovelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Field.ESumNovelT (SliceW shr_sub)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0 (Link tmpl)

set_option rv_sym.heap true in
/-- **`novel_eval`'s sum computes its sum**: the shorter side's length, then nothing more for none, or the loop from
    the zip's first pair. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 80 + needM ≤ need) (hbm : BaseMulT.specT env p L.baseMul.idx needM) :
    SumFnT env p i need := by
  intro cs ks
  rv_autoT hp stop [58] with [hL]
  all_goals
    have hlay := env.layout
    have hsa : SliceW env (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)) := ⟨hpre_11, hpre_12⟩
    have hsk : SliceW env (m.getMem (regs .x10 + 24#64)) (m.getMem (regs .x10 + 40#64)) := ⟨hpre_13, hpre_14⟩
    have ea : ((m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10)) >>> 4).toNat = cs.length := by
      rw [shr_sub (s := 4) hpre_11, hpre_16, toNat_add_ofNat (by omega)]; omega
    have ek : ((m.getMem (regs .x10 + 40#64) - m.getMem (regs .x10 + 24#64)) >>> 3).toNat = ks.length := by
      rw [shr_sub (s := 3) hpre_13, hpre_20, toNat_add_ofNat (by omega)]; omega
    try simp only [hpre_10, BitVec.zero_shiftLeft, BitVec.zero_add, BitVec.add_zero]
  all_goals
    have hlt := hc_1
    try rw [BitVec.lt_def] at hlt
    try rw [BitVec.le_def] at hlt
    rw [ea, ek] at hlt
  -- an empty side: nothing to sum
  all_goals try
    have h0 := congrArg BitVec.toNat hc
    simp only [ea, ek, BitVec.toNat_ofNat] at h0
    have ht : terms cs ks = [] := by
      simp only [terms, List.map_eq_nil_iff, List.zip_eq_nil_iff]
      first | exact .inl (List.eq_nil_of_length_eq_zero h0) | exact .inr (List.eq_nil_of_length_eq_zero h0)
    rw [ht]; rfl
  -- the loop from the zip's first pair, over the shorter side's length
  all_goals
    have h0 : ¬ _ = 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact h))
    simp only [ea, ek] at h0
    rw [hpre_2] at hpre_17 hpre_21
    have hna : (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat = 16 * cs.length := by
      rw [hpre_16, toNat_add_ofNat (by omega)]; omega
    have hnk : (m.getMem (regs .x10 + 40#64)).toNat - (m.getMem (regs .x10 + 24#64)).toNat = 8 * ks.length := by
      rw [hpre_20, toNat_add_ofNat (by omega)]; omega
    obtain ⟨hwa, haa⟩ := hsa.win (s := 4) (n := min cs.length ks.length) (by omega) (by omega) (by decide)
    obtain ⟨hwk, hak⟩ := hsk.win (s := 3) (n := min cs.length ks.length) (by omega) (by omega) (by decide)
    have := hwa.lt
    refine loop_ok env p i L hp hL hnM hbm hk hpre_3 hpre_23 hpre_24 hpre_5 hwa haa hwk hak hpre_15
      ⟨hpre_17, hpre_18⟩ hpre_19 ⟨hpre_21, hpre_22⟩ (min cs.length ks.length) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, le_rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    rotate_left 3
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
    all_goals simp only [Tactic.rf, Nat.sub_self]
    all_goals try rfl
    all_goals try (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    simp only [ea, ek]; omega

end Rv64mc.Proof.Field.ESumNovelW
