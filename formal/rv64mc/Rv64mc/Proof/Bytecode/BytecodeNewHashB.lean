/-
  Rv64mc.Proof.Bytecode.BytecodeNewHashB

  `Bytecode::new` from the hash on with no abort (`hashPartB`), over `BytecodeNewHashT.hashPart`: `keccak_hash` with
  its heap use (`KeccakHashB`: `NEXT` kept, the digest's slot in the frame `Placed`), `alloc(24 K)` under `Fits`,
  then the blocks loop (`loop114B`, its potential `pot len (K - 1)` from `nbTail`) or, with no block, the tail.

  ## Main results

  * `hashPartB`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewPartsB
import Rv64mc.Proof.Bytecode.BytecodeNewHashT
import Rv64mc.Proof.Hash.KeccakHashB

namespace Rv64mc.Proof.Bytecode.BytecodeNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT After)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots LInv114 blocks_toNat size24_toNat)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

set_option rv_sym.heap true in
/-- **From the hash on** (instruction 140, label 70): `keccak_hash` of the preimage (`P`, `8 len + 9` bytes, fresh)
    into the frame, the blocks' count `K`, then either no block (the tail) or `alloc(24 K)` and the blocks loop from
    its first block. A count `0` with words, or the converse, is refuted. -/
theorem hashPartB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needA needH needB needM : Nat} (hn : 128 ≤ need) (hnK : 128 + needK ≤ need)
    (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need) (hnB : 128 + needB ≤ need) (hnM : 128 + needM ≤ need)
    (hkh : HoldsT env p L.keccakHash.idx needK (Hash.KeccakHashB.HashPreBP env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    (hbm : HoldsT env p L.blockMembers.idx needB (BlockMembersB.PreB env)
      (fun r m r' m' => BlockMembersB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BlockMembersB.bmBudget r m) SretVecOut)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) (Spec.Whir.SretOut 64) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 64) (hwin : InWin env (regs .x10) 64) (hal8 : (regs .x10).toNat % 8 = 0)
    (hs0 : 0x10000000 ≤ (regs .x11).toNat) (hs8 : (regs .x11).toNat % 8 = 0)
    (hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat) {P : Word} :
    ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x20 = P →
      (R .x12).toNat = 8 * (regs .x12).toNat + 9 → (env.next m).toNat ≤ P.toNat →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat →
      (env.next M).toNat + nbTail (regs .x12).toNat ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h18 h20 h12 hP0 hPn hfit
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnxM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hI := And.intro hcom (And.intro h18 h20)
  have hlen : (regs .x12).toNat < 2 ^ 28 := by omega
  have hK := blocks_toNat (len := regs .x12) (by omega)
  have hsz := size24_toNat (K := (regs .x12 + 16383#64) >>> 14) (by omega)
  have h12' := h12
  rv_introT hI
  rv_symT hp stop [228, 238] with [hL] using [hkh, hal, hhe]
  · -- `keccak_hash`'s data
    rw [h12']
    refine .inr ⟨?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  all_goals
    have hdo : ∀ a, Spec.Hash.DigestOut (top + 18446744073709551488#64) a →
        top.toNat - 128 ≤ a.toNat ∧ a.toNat + 72 < top.toNat := fun a ha => by
      unfold Spec.Hash.DigestOut DwordsOf InRange at ha
      rw [toNat_alignToDword, t128] at ha
      simp only [Layouts.Digest.byteSize] at ha
      omega
    obtain ⟨hM1, -⟩ := hMem.call_at (K := 72) (F := 128) slots (by omega) (by omega) t128 hret1_14 hdo keep1_1
      hret1_17 hret1_15
    have hn1 := hret1_14.1
    have hn1' := hret1_16
  · -- no blocks
    have hK0 : ((regs .x12 + 16383#64) >>> 14).toNat = 0 := by rw [hc_1]; rfl
    exact tailB hp hL hn hnM hcp hk hstk hW h16 hown hwin hal8 (K := (regs .x12 + 16383#64) >>> 14) (Bk := 8#64)
      _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩ rfl rfl hc_1.symm (by omega) (.inl hK0)
      (fun j hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega)) (by rw [hK0]; exact BPos.zero)
  · -- no blocks, with words: impossible
    have h0 : ((regs .x12 + 16383#64) >>> 14).toNat = 0 := by rw [hc_1]; rfl
    exact absurd (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)) hc
  · -- `alloc`'s `Fits`
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hsz]
    unfold nbTail nbK at hfit
    rw [hK] at *
    omega
  · -- `alloc` returns no null
    intro _ _ _ _ _ _
    have h0 := congrArg BitVec.toNat hc
    rw [show (0#64 : Word).toNat = 0 from rfl] at h0
    omega
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 72) (F := 128) slots (by omega) (by omega) t128 hret2_14 keep2_1
      hret2_20 hret2_15
    have hn2 := hret2_14.1
    have hKn : ((regs .x12 + 16383#64) >>> 14).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    rw [hsz] at hret2_18
  · -- the blocks' loop, from its first block
    have hl0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine loop114B (K := (regs .x12 + 16383#64) >>> 14) (Bk := r2 .x10) hp hL hn hnB hbm hstk hW h16
      (fun R' M' hc' h21 h19 h18' hbl haf hnx hbp =>
      tailB hp hL hn hnM hcp hk hstk hW h16 hown hwin hal8 R' M' hc' h21 h19 h18' (by omega)
        (.inr ⟨by omega, hnx, hret2_17⟩) hbl haf hbp) (((regs .x12 + 16383#64) >>> 14).toNat - 1) _ _ ⟨?_, ?_, ?_⟩
    rotate_left 1
    · rw [show ((regs .x12 + 16383#64) >>> 14).toNat - (((regs .x12 + 16383#64) >>> 14).toNat - 1 + 1) = 0 by
        omega]
      exact BPos.zero
    · -- the loop's potential
      have h2 := hret2_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h2
      rw [hsz] at h2
      unfold nbTail nbK at hfit
      rw [← hK] at hfit
      have hm2 : (env.next m2).toNat ≤ (env.next M).toNat + (24 * ((regs .x12 + 16383#64) >>> 14).toNat + 7) := by
        have := hret1_16; omega
      exact (Nat.add_le_add_right hm2 _).trans (by rw [Nat.add_assoc]; exact hfit)
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩, rfl, rfl, ?_, ?_, hret2_17, ?_, hs0, hs8, hsn, 0, ?_, rfl,
      ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    · omega
    · omega
    · omega
    · omega
    · show (r2 .x10).toNat = (r2 .x10).toNat + 24 * 0; omega
    · show (regs .x11).toNat = _; omega
    · show (regs .x12).toNat + 16384 * 0 = _; omega
    · show _ < (regs .x12).toNat; omega
    · show (regs .x12).toNat ≤ _; omega
  · exact absurd (by rw [hc]; decide) hc_1

end Rv64mc.Proof.Bytecode.BytecodeNewB
