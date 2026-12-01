/-
  Rv64mc.Proof.Bus.BusBalT.Fin

  The epilogue of `verify_bus_balance` (instruction 69) and the error paths' stores into the result before it:
  `fin_ok` from `FInv` (`BaseM` and the result's `ResOk` and `ClaimsFresh`); `err_ok` runs each error path's stores
  (`XInv`), after which the result's first word is the niche `-1`, so `ResOk` and `ClaimsFresh` hold vacuously.
  `FormFoot` and `FPiece` (the bus forms' heap pieces), which `ClaimsFresh` names, are defined here.

  ## Main definitions

  * `FormFoot`, `FPiece`, `ClaimsFresh`, `FInv`, `XInv`

  ## Main results

  * `fin_ok`, `bres`, `err_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Base
import Rv64mc.Gen.Tmpl.Verifier.Bus.VerifyBusBalance

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The `Form` at `h`'s heap**: its terms' buffer and each term's monomial's buffer. -/
def FormFoot (M : MachineState) (h b : Word) : Prop :=
  InRange (vecPtr M h) (40 * (vecCap M h).toNat) b ∨
    ∃ t, t < (vecLen M h).toNat ∧ InRange (vecPtr M (vecPtr M h + BitVec.ofNat 64 (40 * t)))
      (8 * (vecCap M (vecPtr M h + BitVec.ofNat 64 (40 * t))).toNat) b

/-- **A piece of the forms** at `P` (`n` `Vec<Form>`s): its buffer, an element's buffer (its `Form`s' headers), a
    `Form`'s heap. -/
def FPiece (M : MachineState) (P : Word) (n : Nat) (b : Word) : Prop :=
  InRange P (24 * n) b ∨
    (∃ i, i < n ∧ InRange (vecPtr M (P + BitVec.ofNat 64 (24 * i)))
      (24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat) b) ∨
    ∃ i s, i < n ∧ s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat ∧
      FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b

/-- **The claims fresh, unless `Err`**: at the result `a` whose first word is not the niche `-1`, the claims'
    capacity `0`, or their buffer at or above `NEXT` at the entry `m` and apart from every piece of the forms (the
    vector at `a + 72`). -/
def ClaimsFresh (env : Env) (m M : MachineState) (a : Word) : Prop :=
  M.getMem a ≠ 18446744073709551615#64 →
    (vecCap M a).toNat = 0 ∨ ((env.next m).toNat ≤ (vecPtr M a).toNat ∧
      ∀ b, FPiece M (vecPtr M (a + 72#64)) (vecLen M (a + 72#64)).toNat b →
        ¬ InRange (vecPtr M a) (48 * (vecCap M a).toNat) b)

/-- The epilogue (instruction 69): the stack pointer, `BaseM`, the result's `ResOk` and `ClaimsFresh`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ BaseM env ret top regs m M ∧ ResOk env M (regs .x10) ∧
    ClaimsFresh env m M (regs .x10)

set_option rv_sym.heap true in
/-- **The epilogue and the return.** -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨hR, ⟨hM, hT, hO, hP⟩, hRes, -⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`BaseM` across a store into the result at `+ k`**, backwards. -/
theorem bres (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {k : Nat} {v : Word}
    (hk : k + 8 ≤ 120) (hB : BaseM env ret top regs m M) :
    BaseM env ret top regs m (M.setMem (regs .x10 + BitVec.ofNat 64 k) v) := by
  have hl := hC.wS.lt
  have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  exact (base_res hB hC hlim (by omega) (by omega)).1

/-- `bres` at `+ 0`. -/
theorem bres0 (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {v : Word}
    (hB : BaseM env ret top regs m M) : BaseM env ret top regs m (M.setMem (regs .x10) v) :=
  have hl := hC.wS.lt
  (base_res hB hC hlim (Nat.le_refl _) (by omega)).1

/-- An error path's start: the stack pointer, the result `x8`, `BaseM`, and the registers some paths store (`x9`,
    `x10`, `x13` the niche `-1`, `x11` one of `8` and `16`) as each path needs. -/
def XInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pc : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M ∧
    (pc = 122 → R .x9 = 18446744073709551615#64) ∧ (pc = 316 → R .x13 = 18446744073709551615#64) ∧
    (pc = 704 → R .x10 = 18446744073709551615#64) ∧ (pc = 1800 → R .x11 = 8#64 ∨ R .x11 = 16#64)

set_option hygiene false in
/-- An error path's end at the epilogue: `BaseM` by `bres`, `ResOk` and `ClaimsFresh` from the first word's
    niche. -/
local macro "err_fin" : tactic => `(tactic| (
  refine hfin _ _ ⟨?_, ?_, fun h => absurd ?_ h, fun h => absurd ?_ h⟩
  · rfl
  · repeat (first | apply bres hC hlim (by omega) | apply bres0 hC hlim)
    exact hX.down
  · repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])
  · repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])))

set_option hygiene false in
/-- An error path to the epilogue: its stores into the result, then `err_fin`. -/
local macro "err_close" : tactic => `(tactic| (
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  first | err_fin | (rv_symT hp stop [138] with [hlim]; err_fin)))

set_option rv_sym.heap true in
/-- The error path from program counter `122`. -/
theorem err_122 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 122 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = 18446744073709551615#64 :=
    ⟨h2, h8, h9 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `130`. -/
theorem err_130 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 130 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10  :=
    ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `132`. -/
theorem err_132 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 132 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10  :=
    ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `298`. -/
theorem err_298 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 298 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10  :=
    ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `306`. -/
theorem err_306 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 306 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10  :=
    ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `316`. -/
theorem err_316 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 316 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 316, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 18446744073709551615#64 :=
    ⟨h2, h8, h13 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `548`. -/
theorem err_548 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 548 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10  :=
    ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `704`. -/
theorem err_704 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 704 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x10 = 18446744073709551615#64 :=
    ⟨h2, h8, h10 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `1796`. -/
theorem err_1796 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 1796 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1796, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10  :=
    ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_close

set_option rv_sym.heap true in
/-- The error path from program counter `1800`. -/
theorem err_1800 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInv env ret top regs m 1800 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1800, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  rcases h11 rfl with h | h
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 8#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_close
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 16#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_close

/-- **An error's stores into the result, to the epilogue**, from each error path's start (instructions 61, 65, 66,
    149, 153, 158, 274, 352, 898, 900). -/
theorem err_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) (pc : Nat)
    (hpc : pc = 122 ∨ pc = 130 ∨ pc = 132 ∨ pc = 298 ∨ pc = 306 ∨ pc = 316 ∨ pc = 548 ∨ pc = 704 ∨
      pc = 1796 ∨ pc = 1800) :
    ∀ R M, XInv env ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact err_122 env p i L hp hstk hn hW hC hfin
  · exact err_130 env p i L hp hstk hn hW hC hfin
  · exact err_132 env p i L hp hstk hn hW hC hfin
  · exact err_298 env p i L hp hstk hn hW hC hfin
  · exact err_306 env p i L hp hstk hn hW hC hfin
  · exact err_316 env p i L hp hstk hn hW hC hfin
  · exact err_548 env p i L hp hstk hn hW hC hfin
  · exact err_704 env p i L hp hstk hn hW hC hfin
  · exact err_1796 env p i L hp hstk hn hW hC hfin
  · exact err_1800 env p i L hp hstk hn hW hC hfin

end Rv64mc.Proof.Bus.BusBalT
