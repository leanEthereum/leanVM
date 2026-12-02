/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.BlockD

  `keccak_hash`'s absorb loop, block `j`, labels 373 to 475: block `j`'s words 12 to 16 assembled from its bytes
  (`XorBlockLanes.asm8`) and XORed into the state's lanes, from `Mid` to `Absorbed`.

  ## Main results

  * `blockD`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)

set_option maxHeartbeats 300000 in -- one executor run: 103 instructions, 31 byte loads
set_option rv_sym.heap true in
/-- **Words 12 to 16 of block `j` XORed in** (labels 373 to 475). -/
theorem blockD {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) {j : Nat}
    (hk : ∀ R M, Absorbed env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 952, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hH : Mid env ret top regs m j 12 .x5 R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 746, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, ⟨h2, h8, h18, h30⟩, hj, h19, hl, hw, hby⟩ := hH
  obtain ⟨hsN, hsw, hss⟩ := blk_win C hj
  have hb := blk_byte C hK.2.1 hj
  unfold Absorbed at hk
  generalize bytesFrom m (regs .x11) (regs .x12).toNat = bs at hb hl hk hw hby
  generalize hs : regs .x11 + BitVec.ofNat 64 (136 * j) = s at hsN hsw hss hb h19
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hst := hK.2.2.1
  have hcode := hK.2.2.2
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h19 hby)))
  rv_introT hR
  rv_symTH hp stop [952]
  refine hk _ _ ?_
  refine ⟨Kept.body hroom hK ?fr ?st ?code, ⟨rfl, rfl, rfl, ?h30⟩, hj, ?hs, ?lanes⟩
  case fr => kh_frame hroom
  case st => rv_staticTH
  case code => simp only [MachineState.code_setMem]
  case h30 => rv_mem; exact h30
  case hs => exact hs.symm
  case lanes =>
    intro l hl'
    rcases (show l < 12 ∨ (12 ≤ l ∧ l < 17) ∨ 17 ≤ l by omega) with h4 | ⟨h4, h4'⟩ | h4
    · simp (disch := omega) only [getMem_setMem_lane]
      rw [xl_keep (g := 12) (.inl h4) (by decide), hl l hl']
    · interval_cases l
      · have e := hl _ hl'
        simp only [laneA, Nat.reduceMul, Nat.reduceAdd] at e ⊢
        rv_mem
        rw [e, hw]
        simp only [xl, Nat.reduceLT, ite_true, ite_false]
      all_goals
        have e := hl _ hl'
        simp only [laneA, Nat.reduceMul, Nat.reduceAdd] at e ⊢
        rv_mem
        simp (disch := decide) only [hb, e]
        rw [Proof.Hash.XorBlockLanes.asm8]
        simp only [xl, wd_list, Nat.reduceLT, ite_true, ite_false, Nat.reduceMul, Nat.reduceAdd]
    · simp (disch := omega) only [getMem_setMem_lane]
      rw [xl_keep (g := 12) (.inr h4) (by decide), hl l hl']

end Rv64mc.ProofF.Hash.KeccakHash
