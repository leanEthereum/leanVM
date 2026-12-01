/-
  Rv64mc.Proof.Bytecode.BytecodeNewB

  `Bytecode::new(words)` never aborts (`total`, `SpecB`) under `PreB` (`Fits` of `nbBudget`), chained from the entry
  as `BytecodeNewT.total` chains its parts: `is_valid_encoding_of_a_leanisa_program` (heap use `0`), the preimage's
  `alloc` and `reserve` (no grow: the capacity is the length asked), the bytes (`bytesPartB`, `NEXT` kept), then
  `hashPartB`. With the `Bytecode` its postcondition gives every block's positions below `min(len, 2^14)` and fresh
  since the entry (`PostB`); `preB_lower` gives the heap use (`HoldsT.within`).

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewHashB
import Rv64mc.Proof.Bytecode.BytecodeNewBytesB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Bytecode.BytecodeNewT

namespace Rv64mc.Proof.Bytecode.BytecodeNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (PreT PostT Common Mem slots saved9 saved9_ok hdr_ok bytesPartB)
open Rv64mc.Proof.Hash.KeccakHashT (HashPreT)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- A word below `2^63` is not negative. -/
theorem slt_ofNat {c : Nat} (h : c < 2 ^ 63) : (BitVec.ofNat 64 c).slt 0#64 = false := by
  have : (BitVec.ofNat 64 c).toNat = c := by simp; omega
  rw [Bool.eq_false_iff]; intro h'
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h'
  simp only [this] at h'
  split at h' <;> simp at h' <;> omega

set_option rv_sym.heap true in
/-- **`Bytecode::new` never aborts**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV needH needA needR needM needK needB : Nat} (hn : 128 ≤ need) (hnV : 128 + needV ≤ need)
    (hnH : 128 + needH ≤ need) (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnM : 128 + needM ≤ need)
    (hnK : 128 + needK ≤ need) (hnB : 128 + needB ≤ need)
    (hiv : ∀ ws, HoldsT env p L.isValidEncodingOfALeanisaProgram.idx needV (IsValidEncodingT.PreT env ws)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hhe : Aborts env p L.handleError.idx needH)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hrs : Runtime.ReserveB.ReserveSpecBW env 1 1 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hkh : HoldsT env p L.keccakHash.idx needK (Hash.KeccakHashB.HashPreBP env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hbm : HoldsT env p L.blockMembers.idx needB (BlockMembersB.PreB env)
      (fun r m r' m' => BlockMembersB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BlockMembersB.bmBudget r m) SretVecOut) :
    SpecB env p i need := by
  intro ws
  have hiv' := hiv ws
  unfold Runtime.ReserveB.ReserveSpecBW at hrs
  rv_autoT hp stop [82] with [hL] using [hiv', hal, hhe, hrs]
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
    have hfit := hpre_15
    unfold nbBudget at hfit
    rw [hl12] at hfit
    have hn1' := hret1_16
  · exact .inl rfl
  · exact .inl rfl
  · rw [hsz]; omega
  · -- `alloc`'s `Fits`
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hsz]; omega
  rotate_right
  · -- the size check passes: `8 len + 9` bytes fit an `isize`
    rw [show BitVec.ofNat 64 ws.length <<< 3 + 9#64 = BitVec.ofNat 64 (8 * ws.length + 9) from
      BitVec.eq_of_toNat_eq (by rw [hsz, BitVec.toNat_ofNat]; omega), slt_ofNat (by omega)] at hc
    exact absurd hc (by decide)
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 72) (F := 128) slots (by omega) hlim t128 hret2_14 keep2_1 hret2_20
      hret2_15
    have hn2 := hret2_14.1
    obtain ⟨hMY, hnY, hcY, hpY, hlY⟩ := hdr_ok (X := m2) (C := BitVec.ofNat 64 ws.length <<< 3 + 9#64)
      (P := r2 .x10) hM2 hlim
    rw [hsz] at hret2_18
  · rw [hcY, hpY]; right; unfold Env.Live; rw [hnY, hsz]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; rw [hsz]; omega
  · rw [hcY, hpY]; right; refine ⟨by omega, by unfold Env.Live; rw [hnY, hsz]; omega, hret2_17⟩
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; rw [hsz]; omega
  · -- `reserve`'s `Fits`
    have g := Runtime.SavedT.hdr_at top 18446744073709551488#64
    rw [(g m).1] at hcY
    have h2 := hret2_19
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h2
    rw [hsz] at h2
    simp only [Runtime.ReserveB.reserveBudget, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11]
    rw [(g _).2.2.1, hcY, hlY, hsz, show (0#64 : Word).toNat = 0 from rfl]
    omega
  · -- after `reserve`: the preimage's tag, words and hash, then the blocks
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
    obtain ⟨hM4, -⟩ := hMY.call_at (K := 72) (F := 128) slots (by omega) hlim t128 hret4_14 hgo keep4_1 hret4_27
      hret4_15
    rw [(g m).1] at hcY
    rw [(g m).2.1] at hpY
    have h4 := hret4_26
    simp only [Runtime.ReserveB.reserveBudget, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11] at h4
    rw [(g _).2.2.1, hcY, hlY, hsz, show (0#64 : Word).toNat = 0 from rfl] at h4
    have h2 := hret2_19
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h2
    rw [hsz] at h2
    rw [(g _).2.2.1, hcY, hlY] at hret4_17
    obtain ⟨-, hp4⟩ := hret4_17 (by simp)
    rw [(g m4).2.2.2.1, (g _).2.2.2.1, hpY] at hp4
    rw [hlY, (g m4).2.2.2.2] at hret4_16
    have hown : env.Owned m top (regs .x10) 64 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hfit4 : (env.next m4).toNat + nbTail (regs .x12).toNat ≤ env.heapEnd.toNat := by
      rw [hl12]; have := hnY ▸ h4; omega
    refine bytesPartB hp hL hn hnM hcp hpre_3 hpre_17 hpre_16 hpre_13 hpre_14 hsn (P := r2 .x10) (Nx := env.next m4)
      (fun R' M' hc' h18 h20 h12 hP0 hPn hN => hashPartB hp hL hn hnK hnA hnH hnB hnM hkh hal hhe hbm hcp hk hpre_3
        hpre_17 hpre_16 hown hpre_8 hpre_9 hpre_13 hpre_14 hsn R' M' hc' h18 h20 h12 hP0 hPn
        (by rw [hN]; exact hfit4)) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
    · exact ⟨rfl, rfl, hpre_10.symm, rfl, rfl, rfl, rfl, hM4⟩
    · rfl
    · show BitVec.ofNat 64 ws.length <<< 3 = _; rw [hpre_10]
    · exact hp4
    · exact hret4_16
    · omega
    · exact hret2_17
    · have h4' : (env.next m2).toNat ≤ (env.next m4).toNat := hnY ▸ hret4_14.1
      rw [hl12]; omega

/-- `PreB` at the heap end `hE = NEXT + nbBudget`: the result's slot a caller's (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {ws : List Word} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (PreB env ws) ret top regs m)
    (hle : (env.next m).toNat + nbBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) ws regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hsl, hl, h0, h8⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hpl : Runtime.WinB.Placed env m (regs .x10) 64 := by
    rcases ho.1 with h1 | h1
    · exact .inl h1
    · exact .inr (by rw [ht] at h1; omega)
  refine ⟨⟨⟨ho.1, ho.2⟩, Runtime.WinB.InWin.lower hw hpl hn (by omega), ha, hsl, hl, h0, h8⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bytecode.BytecodeNewB

/-- info: 'Rv64mc.Proof.Bytecode.BytecodeNewB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BytecodeNewB.total
