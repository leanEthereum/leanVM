/-
  Rv64mc.Proof.Bytecode.BytecodeNewW

  `Bytecode::new(words)` (function 215) returns `Model.newRust ws` (`total`, contract `FnT`): from
  `BytecodeNewT.PreT` and the result's slot at or above the stack pointer (`PreF`), it writes `BytecodeNewT.PostT`'s
  result and `Spec.Bytecode.New.ResultBytecodeAt` of `Model.newRust ws`, on both paths: the error tag where the words
  are not a valid encoding (the encoding check's verdict, `IsValidEncodingT.specT`), else the `Bytecode` with its
  length, its IV (`keccak_hash` of `TAG` and the words' bytes, `KeccakHashSafeT` with
  `Spec.Hash.KeccakHash.specS`) and its blocks (`block_members` of each chunk, `BmT`); or the run ends with the
  guest's abort. Its windowed partial contract is `specW` (`ofT`). `Model.newRust_ok` then gives `BytecodeOk`.

  The proof is `BytecodeNewT.total`'s with its parts made functional: `bytesPartW`, `copyPartW`, `hashPartW`, `loopW`,
  `tailW` (`BytecodeNewW/`).

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Bytes

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Hash.KeccakHashT (KeccakHashSafeT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots saved9 saved9_ok hdr_ok)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

set_option rv_sym.heap true in
/-- **`Bytecode::new` returns `Model.newRust ws`**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV needH needA needR needM needK needB : Nat} (hn : 128 ≤ need) (hnV : 128 + needV ≤ need)
    (hnH : 128 + needH ≤ need) (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnM : 128 + needM ≤ need)
    (hnK : 128 + needK ≤ need) (hnB : 128 + needB ≤ need)
    (hiv : IsValidEncodingT.specT env p L.isValidEncodingOfALeanisaProgram.idx needV)
    (hhe : Aborts env p L.handleError.idx needH) (hal : AllocSpecT env p L.alloc.idx needA)
    (hrs : ReserveSpecT env 1 1 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hkh : KeccakHashSafeT env p L.keccakHash.idx needK) (hks : Spec.Hash.KeccakHash.specS env p L.keccakHash.idx needK)
    (hbm : BmT env p L.blockMembers.idx needB) :
    FnT env p i need := by
  intro ws
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hiv' := hiv ws
  rv_autoT hp stop [82] with [hL] using [hiv', hal', hhe, hrs]
  · exact .inl rfl
  · have hv : Model.validEncodingRust ws = false := by
      by_contra h
      simp [h] at hc
    have hnone : Model.newRust ws = none := by simp only [Model.newRust, hv]; rfl
    rw [hnone]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0⟩ := saved9_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved9] at hM0 hn0
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hM0.call_below (K := 72) (F := 128) slots (by omega) hlim t128 hret1_14 keep1_1 hret1_17
      hret1_15
    have hnm1 : (env.next m).toNat ≤ (env.next m1).toNat := by rw [← hn0]; exact hret1_14.1
    have hge := hpre_17.next_ge
    have hW1 := hpre_17.heapEnd_le
    have hL64 : ws.length < 2 ^ 28 := by unfold Env.Live at hpre_12; omega
    have hl12 : (regs .x12).toNat = ws.length := by rw [hpre_10, BitVec.toNat_ofNat]; omega
    have hsh : (BitVec.ofNat 64 ws.length <<< 3).toNat = 8 * ws.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    have hsz : (BitVec.ofNat 64 ws.length <<< 3 + 9#64).toNat = 8 * ws.length + 9 := by
      rw [BitVec.toNat_add, hsh, show (9#64 : Word).toNat = 9 from rfl]; omega
    have hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat := by
      unfold Env.Live at hpre_12; omega
  · rw [hsz]; omega
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 72) (F := 128) slots (by omega) hlim t128 hret2_14 keep2_1 hret2_19
      hret2_15
    have hn2 := hret2_14.1
    obtain ⟨hMY, hnY, hcY, hpY, hlY⟩ := hdr_ok (X := m2) (C := BitVec.ofNat 64 ws.length <<< 3 + 9#64)
      (P := r2 .x10) hM2 hlim
    rw [hsz] at hret2_18
  · rw [hcY, hpY]; right; unfold Env.Live; rw [hnY, hsz]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; rw [hsz]; omega
  · rw [hcY, hpY]; right; refine ⟨by omega, by unfold Env.Live; rw [hnY, hsz]; omega, hret2_17⟩
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; rw [hsz]; omega
  · -- after `reserve`: the preimage's tag, words and hash, then the blocks
    have hv : Model.validEncodingRust ws = true := by
      by_contra h
      simp [h] at hc_1
    have g := Runtime.SavedT.hdr_at top 18446744073709551488#64
    have hgo : ∀ a : Word, GrowOut (updReg (Tactic.rf (r2 .x0) L.s3.hi (top + 18446744073709551488#64) (r2 .x3)
        (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (regs .x10) (BitVec.ofNat 64 ws.length) (top + 18446744073709551488#64)
        (BitVec.ofNat 64 ws.length <<< 3 + 9#64) (r2 .x12) (r2 .x13) (r2 .x14) (r2 .x15) (r2 .x16) (r2 .x17)
        (regs .x11) (BitVec.ofNat 64 ws.length <<< 3) (BitVec.ofNat 64 ws.length <<< 3 + 9#64) (regs .x21)
        (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (r2 .x28) (r2 .x29) (r2 .x30)
        (r2 .x31)) .x1 (L.base + 164#64)) (((m2.setMem (top + 18446744073709551488#64)
        (BitVec.ofNat 64 ws.length <<< 3 + 9#64)).setMem (top + 18446744073709551496#64) (r2 .x10)).setMem
        (top + 18446744073709551504#64) 0#64) a → top.toNat - 128 ≤ a.toNat ∧ a.toNat + 72 < top.toNat := by
      intro a ha
      simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
      have t120 : (top + (18446744073709551488#64 + 8#64)).toNat = top.toNat - 120 :=
        toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
      rcases ha with rfl | rfl
      · rw [(g m).1, t128]; omega
      · rw [(g m).2.1, t120]; omega
    obtain ⟨hM4, -⟩ := hMY.call_at (K := 72) (F := 128) slots (by omega) hlim t128 hret4_14 hgo keep4_1 hret4_25
      hret4_15
    rw [(g m).1] at hcY
    rw [(g m).2.1] at hpY
    rw [(g _).2.2.1, hcY, hlY] at hret4_17
    obtain ⟨-, hp4⟩ := hret4_17 (by simp)
    rw [(g m4).2.2.2.1, (g _).2.2.2.1, hpY] at hp4
    rw [hlY, (g m4).2.2.2.2] at hret4_16
    have hown : env.Owned m top (regs .x10) 64 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hx : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_15
    refine bytesPartW hp hL hn hnM hcp hpre_3 hpre_17 hpre_16 hpre_13 hpre_14 hsn hpre_11 hl12 hx (P := r2 .x10)
      (hashPartW hp hL hn hnK hnA hnH hnB hnM hkh hks hal hhe hbm hcp hk hstop hpre_3 hpre_17 hpre_16 hown hpre_8
        hpre_9 hpre_13 hpre_14 hsn hv hpre_10 hpre_11 hx) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨rfl, rfl, hpre_10.symm, rfl, rfl, rfl, rfl, hM4⟩
    · rfl
    · show BitVec.ofNat 64 ws.length <<< 3 = _; rw [hpre_10]
    · exact hp4
    · exact hret4_16
    · omega
    · exact hret2_17
    · have h4 : (env.next m2).toNat ≤ (env.next m4).toNat := hnY ▸ hret4_14.1
      rw [hl12]; omega

end Rv64mc.Proof.Bytecode.BytecodeNewW

/-- info: 'Rv64mc.Proof.Bytecode.BytecodeNewW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BytecodeNewW.total
