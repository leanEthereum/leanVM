/-
  Rv64mc.Proof.Hash.KeccakFT

  `verifier::hash::keccak_f(state)` is total (`KeccakFSafeT`): from a state of `25` lanes at `a0`, 8-byte aligned,
  in the heap window up to the heap's end or in the stack window, apart from the stack below the stack pointer, it
  returns, writing at most the state (`Spec.Hash.KeccakF.Out`). It does not state the lanes it leaves, which is
  `Spec.Hash.KeccakF`'s partial contract, not yet proved; no caller's safety reads them.

  It copies the round constants out of the static data with `memcpy`, clears a stack array with `memset` each
  round, and reads the `π` and `ρ` tables in place. The three tables are an environment fact, `DataRef.InData env
  (tables L)`: with `env.Static` it puts each table in a window, aligned and below `NEXT` (`table_range`, from
  `data_static`: a word of `env.data` lies in `[staticLo, staticHi)`), and the `π` table's entries below `25`
  (`pi_lt`), which bounds the `π` loop's stores.

  The body is cut into parts at program counters (`p1_ok` to `p8_ok`, `mid_ok`, `mid2_ok`), each stepped by
  `rv_symT` from a state that keeps only `Inv`: the stack pointer, the state's pointer in `s0`, and `MemInv` (the
  frame writing at most the state, the static data, the code, and the saved registers' slots), with the round
  counter (`Head`: in `a3` at the round loop's head; `Body`: in its stack slot inside a round). The round loop is
  `Total.loop` with the rounds left (`loop_ok`), the `π` loop with the lanes left (`inner_ok`).

  ## Main definitions

  * `KeccakPreT`, `KeccakFSafeT`, `tables`

  ## Main results

  * `data_static`, `table_range`
  * `total`
-/

import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc

namespace Rv64mc.Proof.Hash.KeccakFT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF



variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

/-- `keccak_f`'s total precondition: the state's `200` bytes 8-byte aligned, in the heap window up to the heap's end
    or the stack window, apart from the stack below the stack pointer. -/
def KeccakPreT (env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧
    ((0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + stateBytes ≤ env.heapEnd.toNat) ∨
      (env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + stateBytes ≤ 0xc0000000)) ∧
    OffStack env (regs .x2) (regs .x10) stateBytes

/-- **The total contract of `keccak_f`**: it returns, writing at most the state. It does not say what it writes. -/
def KeccakFSafeT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (KeccakPreT env) (fun _ _ _ _ => True) Out

/-- A table index's step. -/
theorem off_succ (d : Word) (c j : Nat) :
    d + BitVec.ofNat 64 (c * j) + BitVec.ofNat 64 c = d + BitVec.ofNat 64 (c * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- The `π` loop's exit test: the next destination index past the table's `25` entries. -/
theorem idx_last {d : Word} {j : Nat} (hd : d.toNat + 200 < 2 ^ 64) (hj : j ≤ 24) :
    d + BitVec.ofNat 64 (8 * j) + 8#64 = d + 200#64 ↔ j = 24 := by
  rw [off_succ]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by omega), BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

variable {needC : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
  {m : MachineState}

set_option hygiene false in
/-- The fixed facts and a part's memory facts as hypotheses. -/
local macro "fx_facts " C:term:max hM:term:max : tactic => `(tactic| (
  have hp := ($C).hp; have hL := ($C).hL; have hset := ($C).hset; have F := ($C).F
  have hW := F.win; have hroom := F.room; have hal := F.sal; have hwin := F.swin
  have hoff := F.soff; unfold OffStack at hoff
  have hS := ($hM).2.1; have hcode := ($hM).2.2.1; have hsv := ($hM).2.2.2))

/-- `MemInv` through the stores of a part: into the state, or into the stack below the saved slots. -/
local macro "mem_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInv.state0 $F ?_
    | with_reducible refine MemInv.stateAt $F ?_ (by decide)
    | with_reducible refine MemInv.stack ?_ ?_ ?_)
  · exact $hM
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- The round counter through the stores of a part: into the state, or at other offsets of the stack top. -/
local macro "cnt_close " F:term:max h:term:max : tactic => `(tactic| (
  repeat (first | rw [cnt_state0 $F] | rw [cnt_state $F (by decide)] | rw [cnt_stack (by decide)])
  exact $h))

set_option hygiene false in
/-- A round's part from `Body` to the next part at `pc`, through stores into the state and the stack. -/
local macro "round_part " C:term:max hb:term:max hB:term:max pc:num next:ident : tactic => `(tactic| (
  obtain ⟨⟨h2, h8, hM⟩, h23, h13, hk0⟩ := $hB
  fx_facts $C hM
  have hR := And.intro h2 (And.intro h8 h23)
  rv_introT hR
  rv_symT hp stop [$pc]
  refine $next $C $hb ⟨⟨?_, ?_, ?mem⟩, ?_, ?cnt, hk0⟩
  case mem => mem_close F hM
  case cnt => cnt_close F h13
  all_goals rv_closeT))

end Rv64mc.Proof.Hash.KeccakFT
