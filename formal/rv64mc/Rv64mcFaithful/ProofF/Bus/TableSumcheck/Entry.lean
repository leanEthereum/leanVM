/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Entry

  **`table_sumcheck`'s entry** (labels 0 to 26): the frame (`sp = top - 0x240`), the thirteen saves (`mem0`), ten
  arguments spilled (`mem1`), to the heights' test (label 27).

  ## Main definitions

  * `mem1`

  ## Main results

  * `mem1_read`, `Mx.stkc`, `Mx.mem1`, `entry`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Mem
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Bus.FromElemForms (mem0)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The memory at label 27**: the saves, then ten arguments spilled into the frame: `t6` at `0x90`, `t5`, `t4` at
`0x58`, `0x50`, `t3`, `a7` at `0x70`, `0x68`, `a5` at `0x60`, `a2` at `0x40`, `a1` at `0x88`, `a0` at `0x28`, `a3` at
`0x98`. -/
def mem1 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((mem0 m top ret regs).setMem (top + 18446744073709551184#64) (regs .x31)).setMem
    (top + 18446744073709551128#64) (regs .x30)).setMem (top + 18446744073709551120#64) (regs .x29)).setMem
    (top + 18446744073709551152#64) (regs .x28)).setMem (top + 18446744073709551144#64) (regs .x17)).setMem
    (top + 18446744073709551136#64) (regs .x15)).setMem (top + 18446744073709551104#64) (regs .x12)).setMem
    (top + 18446744073709551176#64) (regs .x11)).setMem (top + 18446744073709551080#64) (regs .x10)).setMem
    (top + 18446744073709551192#64) (regs .x13)

set_option maxHeartbeats 30000 in -- ten reads through twenty-three stores
/-- **The spilled arguments read back.** -/
theorem mem1_read (m : MachineState) (top ret : Word) (regs : Reg → Word) :
    (mem1 m top ret regs).getMem (top + 18446744073709551184#64) = regs .x31 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551128#64) = regs .x30 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551120#64) = regs .x29 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551152#64) = regs .x28 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551144#64) = regs .x17 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551136#64) = regs .x15 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551104#64) = regs .x12 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551176#64) = regs .x11 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551080#64) = regs .x10 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551192#64) = regs .x13 := by
  simp (disch := simp) only [mem1, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  trivial

/-- **`Mx` survives a store** into the frame below the saves, at `top - k`. -/
theorem Mx.stkc {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 576 ≤ top.toNat) {c v : Word} (k : Nat) (hc : c.toNat + k = 2 ^ 64)
    (h1 : 104 < k) (h2 : k ≤ 576) : Mx env Out live lv τ' top ret regs m (M.setMem (top + c) v) :=
  h.stk hx2 (by omega) (by rw [toNat_neg hc (by omega)]; omega) (by rw [toNat_neg hc (by omega)]; omega)

/-- **`Mx` at label 27**, from the entry. -/
theorem Mx.mem1 {Out : Word → Prop} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 576 ≤ top.toNat) (hst : env.Static m) (hw : WindowsH env top m) :
    Mx env Out live live τ top ret regs m (mem1 m top ret regs) :=
  ((((((((((Mx.mem0 (ret := ret) hA hτ hx2 (by omega) hst hw).stkc hx2 hlim 432 rfl (by omega) (by omega)).stkc
    hx2 hlim 488 rfl (by omega) (by omega)).stkc hx2 hlim 496 rfl (by omega) (by omega)).stkc hx2 hlim 464 rfl
    (by omega) (by omega)).stkc hx2 hlim 472 rfl (by omega) (by omega)).stkc hx2 hlim 480 rfl (by omega)
    (by omega)).stkc hx2 hlim 512 rfl (by omega) (by omega)).stkc hx2 hlim 440 rfl (by omega) (by omega)).stkc hx2
    hlim 536 rfl (by omega) (by omega)).stkc hx2 hlim 424 rfl (by omega) (by omega)

set_option maxHeartbeats 90000 in -- one executor stretch of twenty-three stores
set_option rv_sym.heap true in
/-- **The entry** (labels 0 to 26): the frame, the saves, the spills; `s5` the bus forms' length, `s6` and `a4` the
heights', `s0` eight times it, `a3` the heights' pointer. -/
theorem entry (hp : p[i]? = some (tmpl L)) {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hx2 : regs .x2 = top)
    (hx1 : regs .x1 = ret)
    (hk : ∀ r, r .x2 = top + 18446744073709551040#64 → r .x8 = regs .x14 <<< 3 → r .x13 = regs .x13 →
      r .x14 = regs .x14 → r .x21 = regs .x16 → r .x22 = regs .x14 → At p i Q ret top rest 54 r (mem1 m top ret regs)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hR := And.intro hx2 hx1
  rv_introT hR
  rv_symTH hp stop [54]
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rfl

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entry

end Rv64mc.ProofF.Bus.TableSumcheck
