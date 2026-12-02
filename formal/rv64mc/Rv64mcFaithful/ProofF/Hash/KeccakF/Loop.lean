/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Loop

  `keccak_f`'s round loop on the faithful image, from its head (label 58) with `k` rounds left: `Total.loop` with
  the rounds left as the measure, each round θ's `d` (`Theta1.theta1_ok`), θ's first twenty lanes stored
  (`Theta2.theta2_ok`), the last five and `memset` (`Theta3.theta3_ok`),
  the `π` loop (`PiLoop.pi_entry`, `PiLoop.pi_loop`), χ and ι to the head with a round fewer or to the epilogue
  (`Chi.chi_ok`).

  ## Main results

  * `loop_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Theta1
import Rv64mcFaithful.ProofF.Hash.KeccakF.Theta2
import Rv64mcFaithful.ProofF.Hash.KeccakF.Theta3
import Rv64mcFaithful.ProofF.Hash.KeccakF.PiLoop
import Rv64mcFaithful.ProofF.Hash.KeccakF.Chi

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl)
open Rv64mc.ProofF.Mem (MemsetGH)

/-- **The round loop**, from its head with `k` rounds left, to the epilogue. -/
theorem loop_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needS : Nat} (hset : MemsetGH env p L.memset.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) (hneed : env.stackLimit.toNat + (640 + needS) ≤ top.toNat)
    (hws : ws.length = 25)
    (hexit : ∀ R M, ExitIn env ret top regs m ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 750, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, Head env L ret top regs m ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  intro k R M hH
  refine Total.loop (I := rvIsa) (Head env L ret top regs m ws) (fun k R M hH ih => ?_) k R M hH
  have hk0 := hH.2.2.1
  exact theta1_ok hp C (fun R M hD => theta2_ok hp C hws (fun R M hT => theta3_ok hp hL hset C hneed hws
    (fun R M hO => pi_entry hp C (fun R M hI => pi_loop hp C hws (fun R M hC => chi_ok hp C hws
      (fun R M hH' => ih (k - 1) R M (by omega) hH') hexit hC) 25 R M hI) hO) hT) hD) hH

end Rv64mc.ProofF.Hash.KeccakF

/-- info: 'Rv64mc.ProofF.Hash.KeccakF.loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Hash.KeccakF.loop_ok
