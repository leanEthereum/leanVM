/-
  Rv64mc.Proof.Hash.KeccakF.Loop

  `keccak_f`'s round loop, from its head (instruction 116) with `k` rounds left, composed of the parts `R1` to `R4`.

  ## Main results

  * `loop_ok`
-/

import Rv64mc.Proof.Hash.KeccakF.R1
import Rv64mc.Proof.Hash.KeccakF.R2
import Rv64mc.Proof.Hash.KeccakF.R3
import Rv64mc.Proof.Hash.KeccakF.R4

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Hash.KeccakFT
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {Q : State rvIsa → Prop}
  {ws : List Word} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- **The round loop**, by `Total.loop` with the rounds left as the measure: each round θ (`r1_ok`), the `π` loop
    (`r2_ok`), χ and ι (`r3_ok`), the test (`r4_ok`). -/
theorem loop_ok (C : CtxF env p i L needC Q ws ret top rest regs m) :
    ∀ k r M, HeadF env ret top regs m ws k r M → k ≤ 24 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, r, M⟩ := by
  intro k r M hH hk
  refine Total.loop (I := rvIsa) (fun k r M => HeadF env ret top regs m ws k r M ∧ k ≤ 24)
    (fun k r M ⟨hH, hk⟩ ih => r1_ok C (r2_ok C (fun r M hB => r3_ok C hk (fun r M hP => r4_ok C
      (fun r M hH' => ih (k - 1) r M (by have := hH.1.2.2.2; omega) ⟨hH', by omega⟩) hP) hB) 25) hH)
    k r M ⟨hH, hk⟩

end Rv64mc.Proof.Hash.KeccakF
