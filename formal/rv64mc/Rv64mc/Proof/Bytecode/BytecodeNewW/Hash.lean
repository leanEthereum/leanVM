/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Hash

  `Bytecode::new` from its hash on, functionally (`hashPartW`, instruction 140, label 70): `BytecodeNewT.hashPart`
  with `keccak_hash`'s total and partial contracts combined (`HoldsT.of_holds`), so the digest at `sp` is
  `Model.fiatShamirIvRust ws` of the preimage's bytes, then the blocks loop (`loopW`) from its first block. The
  words being valid, there is a block.

  ## Main results

  * `hashPartW`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Loop
import Rv64mc.Proof.Bytecode.BytecodeNewW.Tail
import Rv64mc.Proof.Merkle.HashLeafP
import Rv64mc.Spec.Hash.DigestStack

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Hash.KeccakHashT (KeccakHashSafeT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots blocks_toNat size24_toNat)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The preimage of the IV: `TAG`, then the words' little-endian bytes. -/
abbrev preimage (ws : List Word) : List (BitVec 8) := Model.tagRust ++ ws.flatMap Model.toLeBytes

set_option rv_sym.heap true in
/-- **From the hash on, functionally** (instruction 140, label 70). -/
theorem hashPartW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needA needH needB needM : Nat} (hn : 128 ≤ need) (hnK : 128 + needK ≤ need)
    (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need) (hnB : 128 + needB ≤ need) (hnM : 128 + needM ≤ need)
    (hkh : KeccakHashSafeT env p L.keccakHash.idx needK) (hks : Spec.Hash.KeccakHash.specS env p L.keccakHash.idx needK)
    (hal : AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hbm : BmT env p L.blockMembers.idx needB)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) {ws : List Word}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env ws) (Spec.Whir.SretOut 64) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 64) (hwin : InWin env (regs .x10) 64) (hal8 : (regs .x10).toNat % 8 = 0)
    (hs0 : 0x10000000 ≤ (regs .x11).toNat) (hs8 : (regs .x11).toNat % 8 = 0)
    (hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat)
    (hv : Model.validEncodingRust ws = true) (h12 : regs .x12 = BitVec.ofNat 64 ws.length)
    (hws : WordsAt m (regs .x11) ws) (hx : top.toNat ≤ (regs .x10).toNat) {P : Word} :
    ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x20 = P →
      (R .x12).toNat = 8 * (regs .x12).toNat + 9 → (env.next m).toNat ≤ P.toNat →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat → BytesAt M P (preimage ws) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h18 h20 h12' hP0 hPn hpre
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hkc := HoldsT.of_holds hkh (hks (preimage ws))
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnxM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hI := And.intro hcom (And.intro h18 h20)
  have hlen : (regs .x12).toNat < 2 ^ 28 := by omega
  have hl : (regs .x12).toNat = ws.length := by have := hws.1; rw [h12, BitVec.toNat_ofNat]; omega
  have hK := blocks_toNat (len := regs .x12) (by omega)
  have hsz := size24_toNat (K := (regs .x12 + 16383#64) >>> 14) (by omega)
  have hn0 := valid_ne hv
  have hplen : (preimage ws).length = 8 * (regs .x12).toNat + 9 := by
    rw [List.length_append, tag_eq, Merkle.HashLeafP.length_flat, hl]
    simp only [List.length_cons, List.length_nil]; omega
  rv_introT hI
  rv_symT hp stop [228, 238] with [hL] using [hkc, hal', hhe]
  · -- `keccak_hash`'s data
    rw [h12']
    refine .inr ⟨?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hplen, h12']
    omega
  all_goals
    have hdo : ∀ a, Spec.Hash.DigestOut (top + 18446744073709551488#64) a →
        top.toNat - 128 ≤ a.toNat ∧ a.toNat + 72 < top.toNat := fun a ha => by
      unfold Spec.Hash.DigestOut DwordsOf InRange at ha
      rw [toNat_alignToDword, t128] at ha
      simp only [Layouts.Digest.byteSize] at ha
      omega
    obtain ⟨hM1, -⟩ := hMem.call_at (K := 72) (F := 128) slots (by omega) (by omega) t128 hret1_14 hdo keep1_1
      hret1_18 hret1_15
    have hn1 := hret1_14.1
    have hdg := hret1_16
    clear hret1_16 hret1_17 hpre
  · -- no blocks: impossible, the words being some
    have hK0 : ((regs .x12 + 16383#64) >>> 14).toNat = 0 := by rw [hc_1]; rfl
    omega
  · -- no blocks, with words: impossible
    have h0 : ((regs .x12 + 16383#64) >>> 14).toNat = 0 := by rw [hc_1]; rfl
    exact absurd (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)) hc
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 72) (F := 128) slots (by omega) (by omega) t128 hret2_14 keep2_1
      hret2_19 hret2_15
    have hn2 := hret2_14.1
    have hKn : ((regs .x12 + 16383#64) >>> 14).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    rw [hsz] at hret2_18
  · -- the blocks' loop, from its first block
    have hl0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hdg2 : BytesAt m2 (top + 18446744073709551488#64) (Model.fiatShamirIvRust ws) := by
      exact bytes_keep hdg fun b h1 h2 => keep2_1 b (BitVec.le_def.2 (by rw [t128] at h1 ⊢; omega))
    refine loopW (K := (regs .x12 + 16383#64) >>> 14) (Bk := r2 .x10) hp hL hn hnB hbm hstop hstk hW h16 hws hl hx
      (fun R' M' hc' h21 h19 h18' hbl haf hnx hdg' hbw =>
      tailW hp hL hn hnM hcp hk hstk hW h16 hown hwin hal8 hv h12 R' M' hc' h21 h19 h18' (by omega)
        (by omega) hnx hret2_17 hbl haf hdg' (by rw [hK, hl]) hbw) (((regs .x12 + 16383#64) >>> 14).toNat - 1) _ _
      ⟨?_, hdg2, fun j hj => absurd hj (by omega)⟩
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

end Rv64mc.Proof.Bytecode.BytecodeNewW
