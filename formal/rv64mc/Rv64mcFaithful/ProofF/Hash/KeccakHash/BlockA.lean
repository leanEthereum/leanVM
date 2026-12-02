/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.BlockA

  `keccak_hash`'s absorb loop, block `j`, labels 51 to 172: block `j`'s words 0 to 3 assembled from its bytes
  (`XorBlockLanes.asm8`) and XORed into the state's lanes, from `Head` to `Mid`.

  ## Main results

  * `blockA`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)

set_option maxHeartbeats 320000 in -- one executor run: 122 instructions, 41 byte loads
set_option rv_sym.heap true in
/-- **Words 0 to 3 of block `j` XORed in** (labels 51 to 172). -/
theorem blockA {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) {j : Nat}
    (hk : ∀ R M, Mid env ret top regs m j 4 .x16 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 346, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hH : Head env ret top regs m j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, ⟨h2, h8, h18, h30⟩, hj, h19, hl⟩ := hH
  obtain ⟨hsN, hsw, hss⟩ := blk_win C hj
  have hb := blk_byte C hK.2.1 hj
  unfold Mid at hk
  generalize bytesFrom m (regs .x11) (regs .x12).toNat = bs at hb hl hk
  generalize hs : regs .x11 + BitVec.ofNat 64 (136 * j) = s at hsN hsw hss hb h19
  have hb0 : M.getByte s = bs.getD (136 * j + 0) 0 := by simpa using hb 0 (by decide)
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hst := hK.2.2.1
  have hcode := hK.2.2.2
  have hR := And.intro h2 (And.intro h8 (And.intro h18 h19))
  rv_introT hR
  rv_symTH hp stop [346]
  refine hk _ _ ?_
  refine ⟨Kept.body hroom hK ?fr ?st ?code, ⟨rfl, rfl, rfl, ?h30⟩, hj, ?hs, ?lanes, ?w, ?b⟩
  case fr => kh_frame hroom
  case st => rv_staticTH
  case code => simp only [MachineState.code_setMem]
  case h30 => rv_mem; exact h30
  case hs => exact hs.symm
  case w =>
    simp only [Tactic.rf]
    simp (disch := decide) only [hb]
    rw [Proof.Hash.XorBlockLanes.asm8, wd_list]
  case b =>
    simp only [Tactic.rf]
    simp (disch := decide) only [hb]
  case lanes =>
    intro l hl'
    rcases (show l < 0 ∨ (0 ≤ l ∧ l < 4) ∨ 4 ≤ l by omega) with h4 | ⟨h4, h4'⟩ | h4
    · simp (disch := omega) only [getMem_setMem_lane]
      rw [xl_keep (g := 0) (.inl h4) (by decide), hl l hl']
    · interval_cases l
      all_goals
        have e := hl _ hl'
        simp only [laneA, Nat.reduceMul, Nat.reduceAdd] at e ⊢
        rv_mem
        simp (disch := decide) only [hb, hb0, e]
        rw [Proof.Hash.XorBlockLanes.asm8]
        simp only [xl, wd_list, Nat.reduceLT, ite_true, ite_false, Nat.reduceMul, Nat.reduceAdd]
    · simp (disch := omega) only [getMem_setMem_lane]
      rw [xl_keep (g := 0) (.inr h4) (by decide), hl l hl']

end Rv64mc.ProofF.Hash.KeccakHash
