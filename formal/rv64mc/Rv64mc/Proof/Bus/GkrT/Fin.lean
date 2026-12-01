/-
  Rv64mc.Proof.Bus.GkrT.Fin

  The epilogue of `verify_gkr_grand_products` (instruction 39) and the stores into the result before it: `fin_ok`
  from `FInv` (`BaseM` and the result's `ResOk`), `err3` (an `Err`'s three words stored, `ResOk` vacuous) and `ok8`
  (the eight words of `Ok((count, point, values))`, both vectors from their header words' `VecOk`); `err_ok` runs
  each error path's stores (`XInv`), `okr_ok` the `Ok`'s (`OInv`).

  ## Main definitions

  * `FInv`, `Ok8`, `XInv`, `OInv`

  ## Main results

  * `fin_ok`, `err3`, `ok8`, `err_ok`, `okr_ok`
-/

import Rv64mc.Proof.Bus.GkrT.Base
import Rv64mc.Gen.Tmpl.Verifier.Bus.VerifyGkrGrandProducts

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- The epilogue (instruction 39): the stack pointer, `BaseM`, the result's `ResOk`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ BaseM env ret top regs m M ∧ ResOk env M (regs .x10)

set_option rv_sym.heap true in
/-- **The epilogue and the return.** -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **An `Err`'s three words stored into the result**: `BaseM` kept, `ResOk` vacuous. -/
theorem err3 (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (a b : Word) :
    BaseM env ret top regs m
        (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b) ∧
      ResOk env (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem
        (regs .x10 + 16#64) b) (regs .x10) := by
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_res (a := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _) (by omega)
  obtain ⟨b2, -⟩ := base_res (a := regs .x10 + 8#64) (v := a) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, -⟩ := base_res (a := regs .x10 + 16#64) (v := b) b2 hC hlim (by omega) (by omega)
  refine ⟨b3, fun h => absurd ?_ h⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- The eight stores of `Ok((count, point, values))`. -/
abbrev Ok8 (M : MachineState) (a v0 v1 v2 v3 v4 v5 v6 v7 : Word) : MachineState :=
  (((((((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64) v3).setMem (a + 32#64)
    v4).setMem (a + 40#64) v5).setMem (a + 48#64) v6).setMem (a + 56#64) v7

/-- **`Ok((count, point, values))` stored into the result**: `BaseM` kept, both vectors `VecT` from their words'
    `VecOk`. -/
theorem ok8 (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) {v0 v1 v2 v3 v4 v5 v6 v7 : Word}
    (hp : VecOk env M v0 v1 v2) (hv : VecOk env M v5 v6 v7) :
    BaseM env ret top regs m (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) ∧
      ResOk env (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) (regs .x10) := by
  have hl := hC.wS.lt
  have ha := hC.aS
  have e : ∀ k : Nat, k < 64 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have e8 := e 8 (by omega)
  have e16 := e 16 (by omega)
  have e24 := e 24 (by omega)
  have e32 := e 32 (by omega)
  have e40 := e 40 (by omega)
  have e48 := e 48 (by omega)
  have e56 := e 56 (by omega)
  obtain ⟨b1, n1⟩ := base_res (a := regs .x10) (v := v0) hB hC hlim (Nat.le_refl _) (by omega)
  obtain ⟨b2, n2⟩ := base_res (a := regs .x10 + 8#64) (v := v1) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, n3⟩ := base_res (a := regs .x10 + 16#64) (v := v2) b2 hC hlim (by omega) (by omega)
  obtain ⟨b4, n4⟩ := base_res (a := regs .x10 + 24#64) (v := v3) b3 hC hlim (by omega) (by omega)
  obtain ⟨b5, n5⟩ := base_res (a := regs .x10 + 32#64) (v := v4) b4 hC hlim (by omega) (by omega)
  obtain ⟨b6, n6⟩ := base_res (a := regs .x10 + 40#64) (v := v5) b5 hC hlim (by omega) (by omega)
  obtain ⟨b7, n7⟩ := base_res (a := regs .x10 + 48#64) (v := v6) b6 hC hlim (by omega) (by omega)
  obtain ⟨b8, n8⟩ := base_res (a := regs .x10 + 56#64) (v := v7) b7 hC hlim (by omega) (by omega)
  have hn : env.next (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) = env.next M := by
    rw [n8, n7, n6, n5, n4, n3, n2, n1]
  refine ⟨b8, fun _ => ⟨vecT_of (hC.wS.sub (Nat.le_refl _) (by omega)) ha ?_ ?_ ?_ (hp.mono (by rw [hn])),
    vecT_of (hC.wS.sub (by omega) (by omega)) (by omega) ?_ ?_ ?_ (hv.mono (by rw [hn]))⟩⟩
  all_goals
    simp only [Ok8, BitVec.add_assoc, BitVec.reduceAdd]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

/-- An error path's start: the stack pointer, the result `x8`, `BaseM`. -/
def XInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **An error's three stores into the result, to the epilogue**, from each of the error paths' starts
    (instructions 35, 420, 425, 428, 430, 435, 436, 441). -/
theorem err_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (pc : Nat)
    (hpc : pc = 70 ∨ pc = 840 ∨ pc = 850 ∨ pc = 856 ∨ pc = 860 ∨ pc = 870 ∨ pc = 872 ∨ pc = 882) :
    ∀ R M, XInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB h2 h8
  have hwS := hC.wS
  have haS := hC.aS
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rv_introT hR
    rv_symT hp stop [78] with [hlim]
    refine hfin _ _ ⟨?_, err3 hX.down hC hlim _ _⟩
    rfl

/-- The `Ok`'s stores (instruction 407): the stack pointer, the result `x8`, `BaseM`, the point `(x10, x25, x20)`
    and the values `(x21, x24, x23)` vectors' words `VecOk`. -/
def OInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M ∧
    VecOk env M (R .x10) (R .x25) (R .x20) ∧ VecOk env M (R .x21) (R .x24) (R .x23)

set_option rv_sym.heap true in
/-- **`Ok((count, point, values))` into the result, to the epilogue** (instruction 407). -/
theorem okr_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, hP, hV⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hP hV))
  clear hB h2 h8 hP hV
  have hwS := hC.wS
  have haS := hC.aS
  rv_introT hR
  rv_symT hp stop [78] with [hlim]
  refine hfin _ _ ⟨?_, ok8 hX.down.1 hC hlim hX.down.2.1 hX.down.2.2⟩
  rfl

end Rv64mc.Proof.Bus.GkrT
