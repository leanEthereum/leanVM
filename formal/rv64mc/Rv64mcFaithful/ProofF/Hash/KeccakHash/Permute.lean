/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.Permute

  `keccak_hash`'s absorb loop closed: block `j` XORed in is `xor_block`'s state (`wordsAt_of_lanes`), `keccak_f`
  permutes it (`KeccakFC`), so the state is `St bs (j + 1)` (`St_succ`); the loop goes back to its head while blocks
  are left, else loads the state's first fifteen lanes into registers and reaches the join (`permute_ok`, labels 476
  to 495). The whole loop is `Total.loop` with the blocks left as the measure (`loop_ok`).

  ## Main results

  * `permute_ok`, `loop_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.BlockA
import Rv64mcFaithful.ProofF.Hash.KeccakHash.BlockB
import Rv64mcFaithful.ProofF.Hash.KeccakHash.BlockC
import Rv64mcFaithful.ProofF.Hash.KeccakHash.BlockD

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.Proof.Hash.KeccakHashP (St)
open Rv64mc.ProofF.Shared (KeccakFC)

set_option rv_sym.heap true in
/-- **Block `j` permuted** (labels 476 to 495): to the loop's head with a block more, or to the join. -/
theorem permute_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needF : Nat} (hkf : KeccakFC env p L.keccakF.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) (hneed : env.stackLimit.toNat + (FRAME + needF) ≤ top.toNat) {j : Nat}
    (hhead : ∀ R M, Head env ret top regs m (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩)
    (hjoin : ∀ R M, Join env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 992, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hA : Absorbed env ret top regs m j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 952, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, ⟨h2, h8, h18, h30⟩, hj, h19, hl⟩ := hA
  obtain ⟨hsN, hsw, hss⟩ := blk_win C hj
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hst := hK.2.2.1
  have hcode := hK.2.2.2
  have htop := hW.top_le
  have hlen := length_bytesFrom m (regs .x11) (regs .x12).toNat
  unfold Head Join at *
  generalize bytesFrom m (regs .x11) (regs .x12).toNat = bs at hl hhead hjoin hlen
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  have hwa := wordsAt_of_lanes (by omega) htop (by omega) hl
  have hkfw := hkf (Model.xorBlockRust (St bs j) ((bs.drop (136 * j)).take 136))
  have hl25 : (Model.xorBlockRust (St bs j) ((bs.drop (136 * j)).take 136)).length = 25 := by
    rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, Proof.Hash.KeccakHashP.length_St]
  have hnx := next_blk C hj
  have hR := And.intro h2 (And.intro h8 (And.intro h18 h19))
  rv_introT hR
  rv_symTH hp stop [102, 992] with [hL] using [hkfw]
  all_goals
    have e1 : (top + 18446744073709551120#64).toNat = top.toNat - 0x1f0 := toNat_add_neg' rfl (by omega)
    have e2 : (top + 18446744073709551176#64).toNat = top.toNat - 0x1b8 := toNat_add_neg' rfl (by omega)
    have hkf' : ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x1f0) →
        ¬ (top.toNat - 0x1b8 ≤ a.toNat ∧ a.toNat < top.toNat - 0x1b8 + 200) → m1.getMem a = M.getMem a :=
      fun a h1 h2 => hret1_14 a fun hw => by
        unfold StackW Shared.stateW at hw
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e1, e2] at hw
        omega
    have hkw : FrameW (BodyW env top) M m1 := fun a ha => hkf' a (fun h => ha ⟨h.1, by omega⟩)
      (fun h => ha ⟨by omega, by omega⟩)
    have h30' : m1.getMem (top + 18446744073709551168#64) = BitVec.ofNat 64 ((regs .x12).toNat % 136) := by
      rw [hkf' _ (by rw [toNat_add_neg' (k := 0x1c0) rfl (by omega)]; omega)
        (by rw [toNat_add_neg' (k := 0x1c0) rfl (by omega)]; omega)]
      exact h30
    have hw25 := lanes_of_words hret1_16 (Proof.Hash.KeccakHashP.length_keccakFRust hl25)
  · have hq : j + 1 < (regs .x12).toNat / 136 := by
      rw [hnx.1, hnx.2] at hc; omega
    refine hhead _ _ ⟨Kept.body hroom hK hkw hret1_15 hret1_17, ⟨rfl, rfl, rfl, h30'⟩, hq, ?_, fun l hl' => ?_⟩
    · simp only [Tactic.rf]; exact hnx.1
    · rw [hw25 l hl', xl, Proof.Hash.KeccakHashP.St_succ]; rfl
  · have hq : j + 1 = (regs .x12).toNat / 136 := by
      rw [hnx.1, hnx.2] at hc; exact hc
    refine hjoin _ _ ⟨Kept.body hroom hK hkw hret1_15 hret1_17, ⟨rfl, rfl, rfl, h30'⟩, fun l hl' => ?_, ?_⟩
    · rw [hw25 l hl', xl, ← hq, Proof.Hash.KeccakHashP.St_succ]; rfl
    · rw [← hq, Proof.Hash.KeccakHashP.St_succ]
      exact ⟨hw25 0 (by decide), hw25 1 (by decide), hw25 2 (by decide), hw25 3 (by decide), hw25 4 (by decide),
        hw25 5 (by decide), hw25 6 (by decide), hw25 7 (by decide), hw25 8 (by decide), hw25 9 (by decide),
        hw25 10 (by decide), hw25 11 (by decide), hw25 12 (by decide), hw25 13 (by decide), hw25 14 (by decide)⟩

/-- **The absorb loop**, from its head with `j` blocks absorbed, to the join. -/
theorem loop_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needF : Nat} (hkf : KeccakFC env p L.keccakF.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) (hneed : env.stackLimit.toNat + (FRAME + needF) ≤ top.toNat)
    (hjoin : ∀ R M, Join env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 992, ret, top⟩ :: rest, R, M⟩)
    (j : Nat) (R : Reg → Word) (M : MachineState) (hH : Head env ret top regs m j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have hj := hH.2.2.1
  have e : (regs .x12).toNat / 136 - ((regs .x12).toNat / 136 - j) = j := by omega
  refine Total.loop (I := rvIsa) (fun k R M => k ≤ (regs .x12).toNat / 136 ∧
    Head env ret top regs m ((regs .x12).toNat / 136 - k) R M) (fun k R M hI ih => ?_)
    ((regs .x12).toNat / 136 - j) R M ⟨by omega, by rw [e]; exact hH⟩
  obtain ⟨hk, hH⟩ := hI
  have hj := hH.2.2.1
  have e' : (regs .x12).toNat / 136 - (k - 1) = (regs .x12).toNat / 136 - k + 1 := by omega
  exact blockA hp C (fun R M h => blockB hp C (fun R M h => blockC hp C (fun R M h => blockD hp C
    (fun R M h => permute_ok hp hL hkf C hneed (fun R M h' => ih (k - 1) R M (by omega) ⟨by omega, by
      rw [e']; exact h'⟩) hjoin h) h) h) h) hH

end Rv64mc.ProofF.Hash.KeccakHash
