/-
  Rv64mc.Proof.Hash.KeccakFP.R3

  `keccak_f`'s χ and ι (instructions 430 to 751) in the windows-free partial proof, `KeccakF/R3.lean`'s by `rv_sym`,
  from `ChiFP`: each entry of the array the `π` loop filled is `piR`'s (`Round.piR_getD`), and every lane the code
  leaves, in the round loop's registers and slots and in the state, is the next round's (`Round.round_getD`,
  `stAt_pred`), up to `x ^^^ -1 = ~~~x` (`Round.xor_allOnes`) and the order of `&&&` and `^^^`.

  ## Main results

  * `r3_ok`
-/

import Rv64mc.Proof.Hash.KeccakFP.Defs
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Hash.KeccakFP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT
open Rv64mc.Proof.Hash.KeccakF
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop}
  {ws : List Word} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- `MemInvP` through the stores of a part: into the state, or into the stack below the saved slots. -/
local macro "mem_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInvP.state0 $F ?_
    | with_reducible refine MemInvP.stateAt $F ?_ (by decide)
    | with_reducible refine MemInvP.stack ?_ ?_ ?_)
  · exact $hM
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

-- one run through χ's 160 instructions, then fifty lanes matched with the Model's
set_option maxHeartbeats 900000 in
set_option rv_sym.heap true in
/-- χ and ι, from `ChiFP` to `PostChiFP`. -/
theorem r3_ok (C : CtxFP env p i L needC G bud Q ws ret top rest regs m) {k : Nat} (hk24 : k ≤ 24)
    (hn : ∀ r M, PostChiFP env ret top regs m ws k r M →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 751, ret, top⟩ :: rest, r, M⟩)
    {r : Reg → Word} {M : MachineState} (hB : ChiFP env ret top regs m ws k r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 430, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨⟨h2, h8, hM⟩, h23, h13, hk0⟩, hrc, hrcs, hb⟩ := hB
  have hp := C.hp; have F := C.F
  have hroom := F.room; have hwin := F.swin; have hly := env.layout
  have hS := hM.2.1; have hsv := hM.2.2.1
  have hown := F.own
  simp only [stateBytes] at hown
  have hlen := length_stAt C.hws k
  have hθ := length_thetaR hlen
  have hbq : ∀ q < 25, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)) =
      (piR (thetaR (stAt ws k))).getD q 0 := fun q hq => by
    rw [piR_getD hθ hq]
    have := hb _ (piInv_lt q hq)
    rwa [pi_piInv q hq] at this
  have b0 : M.getMem (top + 18446744073709551312#64) = (piR (thetaR (stAt ws k))).getD 0 0 := by
    have := hbq 0 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 0) : Word) =
      18446744073709551312#64 from rfl] at this
  have b1 : M.getMem (top + 18446744073709551320#64) = (piR (thetaR (stAt ws k))).getD 1 0 := by
    have := hbq 1 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 1) : Word) =
      18446744073709551320#64 from rfl] at this
  have b2 : M.getMem (top + 18446744073709551328#64) = (piR (thetaR (stAt ws k))).getD 2 0 := by
    have := hbq 2 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 2) : Word) =
      18446744073709551328#64 from rfl] at this
  have b3 : M.getMem (top + 18446744073709551336#64) = (piR (thetaR (stAt ws k))).getD 3 0 := by
    have := hbq 3 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 3) : Word) =
      18446744073709551336#64 from rfl] at this
  have b4 : M.getMem (top + 18446744073709551344#64) = (piR (thetaR (stAt ws k))).getD 4 0 := by
    have := hbq 4 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 4) : Word) =
      18446744073709551344#64 from rfl] at this
  have b5 : M.getMem (top + 18446744073709551352#64) = (piR (thetaR (stAt ws k))).getD 5 0 := by
    have := hbq 5 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 5) : Word) =
      18446744073709551352#64 from rfl] at this
  have b6 : M.getMem (top + 18446744073709551360#64) = (piR (thetaR (stAt ws k))).getD 6 0 := by
    have := hbq 6 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 6) : Word) =
      18446744073709551360#64 from rfl] at this
  have b7 : M.getMem (top + 18446744073709551368#64) = (piR (thetaR (stAt ws k))).getD 7 0 := by
    have := hbq 7 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 7) : Word) =
      18446744073709551368#64 from rfl] at this
  have b8 : M.getMem (top + 18446744073709551376#64) = (piR (thetaR (stAt ws k))).getD 8 0 := by
    have := hbq 8 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 8) : Word) =
      18446744073709551376#64 from rfl] at this
  have b9 : M.getMem (top + 18446744073709551384#64) = (piR (thetaR (stAt ws k))).getD 9 0 := by
    have := hbq 9 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 9) : Word) =
      18446744073709551384#64 from rfl] at this
  have b10 : M.getMem (top + 18446744073709551392#64) = (piR (thetaR (stAt ws k))).getD 10 0 := by
    have := hbq 10 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 10) : Word) =
      18446744073709551392#64 from rfl] at this
  have b11 : M.getMem (top + 18446744073709551400#64) = (piR (thetaR (stAt ws k))).getD 11 0 := by
    have := hbq 11 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 11) : Word) =
      18446744073709551400#64 from rfl] at this
  have b12 : M.getMem (top + 18446744073709551408#64) = (piR (thetaR (stAt ws k))).getD 12 0 := by
    have := hbq 12 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 12) : Word) =
      18446744073709551408#64 from rfl] at this
  have b13 : M.getMem (top + 18446744073709551416#64) = (piR (thetaR (stAt ws k))).getD 13 0 := by
    have := hbq 13 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 13) : Word) =
      18446744073709551416#64 from rfl] at this
  have b14 : M.getMem (top + 18446744073709551424#64) = (piR (thetaR (stAt ws k))).getD 14 0 := by
    have := hbq 14 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 14) : Word) =
      18446744073709551424#64 from rfl] at this
  have b15 : M.getMem (top + 18446744073709551432#64) = (piR (thetaR (stAt ws k))).getD 15 0 := by
    have := hbq 15 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 15) : Word) =
      18446744073709551432#64 from rfl] at this
  have b16 : M.getMem (top + 18446744073709551440#64) = (piR (thetaR (stAt ws k))).getD 16 0 := by
    have := hbq 16 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 16) : Word) =
      18446744073709551440#64 from rfl] at this
  have b17 : M.getMem (top + 18446744073709551448#64) = (piR (thetaR (stAt ws k))).getD 17 0 := by
    have := hbq 17 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 17) : Word) =
      18446744073709551448#64 from rfl] at this
  have b18 : M.getMem (top + 18446744073709551456#64) = (piR (thetaR (stAt ws k))).getD 18 0 := by
    have := hbq 18 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 18) : Word) =
      18446744073709551456#64 from rfl] at this
  have b19 : M.getMem (top + 18446744073709551464#64) = (piR (thetaR (stAt ws k))).getD 19 0 := by
    have := hbq 19 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 19) : Word) =
      18446744073709551464#64 from rfl] at this
  have b20 : M.getMem (top + 18446744073709551472#64) = (piR (thetaR (stAt ws k))).getD 20 0 := by
    have := hbq 20 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 20) : Word) =
      18446744073709551472#64 from rfl] at this
  have b21 : M.getMem (top + 18446744073709551480#64) = (piR (thetaR (stAt ws k))).getD 21 0 := by
    have := hbq 21 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 21) : Word) =
      18446744073709551480#64 from rfl] at this
  have b22 : M.getMem (top + 18446744073709551488#64) = (piR (thetaR (stAt ws k))).getD 22 0 := by
    have := hbq 22 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 22) : Word) =
      18446744073709551488#64 from rfl] at this
  have b23 : M.getMem (top + 18446744073709551496#64) = (piR (thetaR (stAt ws k))).getD 23 0 := by
    have := hbq 23 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 23) : Word) =
      18446744073709551496#64 from rfl] at this
  have b24 : M.getMem (top + 18446744073709551504#64) = (piR (thetaR (stAt ws k))).getD 24 0 := by
    have := hbq 24 (by decide); rwa [BitVec.add_assoc, show (0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * 24) : Word) =
      18446744073709551504#64 from rfl] at this
  clear hbq hb
  have hR := And.intro h2 (And.intro h8 h23)
  rv_intro hR
  rv_sym hp stop [751]
  refine hn _ _ ⟨⟨?_, ?_, ?mem⟩, ?_, ?cnt, ?_, hk0, ?lanes, ?rc, ?st⟩
  case lanes =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rv_mem
      simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21,
        b22, b23, b24, hrcs]
      rw [stAt_pred ws hk0 hk24, round_getD hlen _ (by decide)]
      simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.succ_ne_zero, ↓reduceIte]
      simp only [xor_allOnes]
      simp only [BitVec.and_comm, BitVec.xor_comm]
  case st =>
    intro j hj
    interval_cases j
    all_goals
      simp only [Nat.reduceMul, BitVec.add_zero]
      rv_mem
      simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21,
        b22, b23, b24, hrcs]
      rw [stAt_pred ws hk0 hk24, round_getD hlen _ (by decide)]
      simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.succ_ne_zero, ↓reduceIte]
      simp only [xor_allOnes]
      simp only [BitVec.and_comm, BitVec.xor_comm]
  case rc =>
    intro c hc
    have hA : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat = top.toNat - 0x1f0 + 8 * c := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hn1 : ∀ d : Word, (d.toNat + 0x1f8 ≤ 2 ^ 64 ∨ 2 ^ 64 - 0x130 ≤ d.toNat) →
        top + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    have hn2 : ∀ d : Word, d.toNat + 8 ≤ 200 →
        regs .x10 + d ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro d hd h; have := congrArg BitVec.toNat h; rw [hA, BitVec.toNat_add] at this; omega
    have hn3 : regs .x10 ≠ top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c) := by
      intro h; have := congrArg BitVec.toNat h; rw [hA] at this; omega
    rv_mem
    exact hrc c hc
  case mem => mem_close F hM
  case cnt =>
    rv_mem
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  all_goals rv_close

end Rv64mc.Proof.Hash.KeccakFP
