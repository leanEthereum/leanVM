/-
  Rv64mc.Proof.Bus.BusBalBC.Defs

  `verify_bus_balance`'s fourth no-abort contract (`specBC`), beside `BusBalBX.specBX`: the same precondition
  (`BusBalB.PreB`) and budget (`bbB`), and a postcondition adding, unless the result is `Err`, its four claims
  (`PostCl`): columns `0` to `3`, points `log_memory`, `log_memory`, `log_memory` and `log_bytecode` long
  (`ClaimsV`), and so, where the `Layout` places those columns as `walk`'s `Layout` does (`PlFit`), each claim
  `ClaimOk` (`claimsOk_of`).

  The claims' column words (`c + 24`) and point lengths (`c + 16`) are written in part A and read in part D; parts B
  and C neither write nor read them. Those parts are stated over a join parameter `J`, any fact that reads only the
  claims' words (`ClaimW`: the header at `sp + 0x1f8` and the claims' buffer) and so is kept by every store and call
  outside them (`KeepJ`): `PartBG`, `PartCG` carry `J` from `C2InvB` (pc 532) to `LInvB0` (pc 954) and on to
  `OInvBX` (pc 1686), for this contract's `JCl` and any later one. The error paths are stated over the epilogue's
  join with the result's `Err` tag (`ErrStmtG`), which every later join that adds facts only unless `Err` takes
  (`errCont_of`).

  ## Main definitions

  * `clH`, `ClaimW`, `KeepJ`, `ClLow`
  * `ClaimV`, `clLog`, `ClaimsV`, `PlFit`, `PostCl`, `PostBC`, `specBC`, `JCl`, `FInvBC`
  * `PartAC`, `PartBG`, `PartCG`, `ErrStmtG`, `OkStmtC`, `FinStmtC`

  ## Main results

  * `keepJ_low`, `ClLow.mono`, `ClLow.of_fr`, `clLow_of_claimsT`, `clLow_snap`, `keepJ_JCl`, `claimsOk_of`,
    `errCont_of`
-/

import Rv64mc.Proof.Bus.BusBalBX.Defs
import Rv64mc.Proof.Runtime.ExtendDesugaredB.Defs

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (PreB FInvB C2InvB LInvB0 Cont ErrCont CtxB TXB)
open Rv64mc.Proof.Bus.BusBalBX (PostBX OInvBX FInvBX)
open Rv64mc.Proof.Bus.BusBalT (Ctx Out EInv FR ClaimsT)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk)
open Rv64mc.Proof.Bus.OnStackBL (plAt)

/-! ## The claims' words and the join parameter -/

/-- The claims' header in the frame: `sp + 0x1f8`. -/
abbrev clH (top : Word) : Word := top + 18446744073709550968#64

/-- **The claims' words at `M`**: the header's three words and the claims' buffer, `48` bytes a claim, as many as
    the header's length. -/
def ClaimW (top : Word) (M : MachineState) (a : Word) : Prop :=
  InRange (clH top) 24 a ∨ InRange (vecPtr M (clH top)) (48 * (vecLen M (clH top)).toNat) a

/-- **`J` reads only the claims' words**: it holds at every memory agreeing with one where it holds on them. -/
def KeepJ (top : Word) (J : MachineState → Prop) : Prop :=
  ∀ M M', J M → (∀ a, ClaimW top M a → M'.getMem a = M.getMem a) → J M'

/-- **The claims' buffer below `N`**, unless empty. -/
def ClLow (top : Word) (M : MachineState) (N : Nat) : Prop :=
  (vecLen M (clH top)).toNat = 0 ∨ (vecPtr M (clH top)).toNat + 48 * (vecLen M (clH top)).toNat ≤ N

theorem clH_toNat {top : Word} (ht : 1152 ≤ top.toNat) : (clH top).toNat = top.toNat - 648 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- **`J` kept** by a memory agreeing below `N`, above which the claims' buffer does not reach, and on the header's
    frame words. -/
theorem keepJ_low {top : Word} {J : MachineState → Prop} {M M' : MachineState} {N : Nat} (hJ : KeepJ top J)
    (h : J M) (ht : 1152 ≤ top.toNat) (hl : ClLow top M N)
    (hk : ∀ a : Word, a.toNat < N → M'.getMem a = M.getMem a)
    (hf : FR (top.toNat - 648) (top.toNat - 624) M M') : J M' := by
  refine hJ M M' h fun a ha => ?_
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [clH_toNat ht] at h1 h2
    exact hf a (by omega) (by omega)
  · rcases hl with hl | hl
    · omega
    · exact hk a (by omega)

theorem ClLow.mono {top : Word} {M : MachineState} {N N' : Nat} (h : ClLow top M N) (hN : N ≤ N') :
    ClLow top M N' :=
  h.imp_right fun h => by omega

/-- `ClLow` read through the header's frame words. -/
theorem ClLow.of_fr {top : Word} {M M' : MachineState} {N : Nat} (h : ClLow top M N) (ht : 1152 ≤ top.toNat)
    (hf : FR (top.toNat - 648) (top.toNat - 624) M M') : ClLow top M' N := by
  have e : ∀ c, c < 24 → (clH top + BitVec.ofNat 64 c).toNat = top.toNat - 648 + c := fun c hc => by
    rw [toNat_add_ofNat (by rw [clH_toNat ht]; omega), clH_toNat ht]
  have hp : vecPtr M' (clH top) = vecPtr M (clH top) := hf _ (by rw [e 8 (by omega)]; omega)
    (by rw [e 8 (by omega)]; omega)
  have hn : vecLen M' (clH top) = vecLen M (clH top) := hf _ (by rw [e 16 (by omega)]; omega)
    (by rw [e 16 (by omega)]; omega)
  unfold ClLow; rw [hp, hn]; exact h

/-- **The claims' buffer below `NEXT`** where they are `ClaimsT`. -/
theorem clLow_of_claimsT {env : Env} {top : Word} {M : MachineState} (h : ClaimsT env M (clH top)) :
    ClLow top M (env.next M).toNat := by
  obtain ⟨⟨-, ⟨-, -, hb, -⟩, hle⟩, -⟩ := h
  have ec : M.getMem (rvCapAt (clH top)) = vecCap M (clH top) := by
    rw [Runtime.VecHdrT.vecCap_eq]; simp only [rvCapAt, Layouts.RawVecInner.cap]
    exact congrArg _ (BitVec.add_zero _)
  have ep : M.getMem (rvPtrAt (clH top)) = vecPtr M (clH top) := rfl
  rw [ec, ep] at hb
  rcases hb with hc | ⟨-, hL, -⟩
  · exact .inl (by omega)
  · refine .inr ?_
    unfold Env.Live at hL
    have := Nat.mul_le_mul_left 48 hle
    omega

/-- **The claims' buffer below `NEXT` at a snapshot `M0`** where they are `ClaimsT`, the header's words kept since. -/
theorem clLow_snap {env : Env} {top : Word} {M0 M : MachineState} (h : ClaimsT env M0 (clH top))
    (ht : 1152 ≤ top.toNat) (hf : FR (top.toNat - 648) (top.toNat - 624) M0 M) :
    ClLow top M (env.next M0).toNat :=
  (clLow_of_claimsT h).of_fr ht hf

/-! ## The claims -/

/-- **The claim at `c`**: column `j`, its point `n` long. -/
def ClaimV (M : MachineState) (c : Word) (j : Nat) (n : Word) : Prop :=
  M.getMem (c + 24#64) = BitVec.ofNat 64 j ∧ M.getMem (c + 16#64) = n

/-- Claim `j`'s point length: the `Layout`'s (at `la`, read at `m`) `log_memory` for `j < 3`, `log_bytecode` for
    `3`. -/
def clLog (m : MachineState) (la : Word) (j : Nat) : Word :=
  m.getMem (la + BitVec.ofNat 64 (if j = 3 then Layouts.Layout.log_bytecode else Layouts.Layout.log_memory))

/-- **`verify_bus_balance`'s four claims at the header `a`**: columns `0` to `3`, points `log_memory` three times
    and `log_bytecode` long (`clLog`), the buffer not wrapping. -/
def ClaimsV (m M : MachineState) (a la : Word) : Prop :=
  vecLen M a = 4#64 ∧ (vecPtr M a).toNat + 192 < 2 ^ 64 ∧
    ∀ j, j < 4 → ClaimV M (vecPtr M a + BitVec.ofNat 64 (48 * j)) j (clLog m la j)

/-- **The `Layout` at `la` places columns `0` to `3` as their claims' points** (at `M`; the logarithms read at
    `m`): more than three placements, each of the four either off the stack (its tag's low bit clear) or of
    `variables` at most `stack_log` and equal to its claim's point length. -/
def PlFit (m M : MachineState) (la : Word) : Prop :=
  3#64 < M.getMem (la + 112#64) ∧ ∀ j, j < 4 →
    (M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j)) &&& 1#64 ≠ 0#64 →
      (M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) + 8#64)).toNat ≤
          (M.getMem (la + 168#64)).toNat ∧
        M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) + 8#64) = clLog m la j)

/-- **The postcondition's addition**: unless `sret` holds `Err`, the result's claims (`+ 0`) `ClaimsV` of the
    entry's `Layout`, and, where the `Layout` places their columns (`PlFit`), at most four, each `ClaimOk`. -/
def PostCl (_env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    ClaimsV m m' (regs .x10) (regs .x11) ∧
      (PlFit m m' (regs .x11) → (vecLen m' (regs .x10)).toNat ≤ 4 ∧ ∀ j, j < (vecLen m' (regs .x10)).toNat →
        ClaimOk (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * j)) (regs .x11) m')

/-- The fourth postcondition with no abort: `BusBalBX.PostBX` and `PostCl`. -/
def PostBC (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostBX env regs m r' m' ∧ PostCl env regs m m'

/-- **`verify_bus_balance` with no abort, its claims**: `PreB` to `PostBC`. -/
def specBC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostBC env) Out

/-- The column word `ofNat j` scaled by a placement's `24` bytes. -/
theorem col24 {j : Nat} (hj : j < 4) :
    BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (24 * j) := by
  interval_cases j <;> decide

/-- **`ClaimsV` and `PlFit` give `ClaimOk`** of each claim. -/
theorem claimsOk_of {m M : MachineState} {a la : Word} (h : ClaimsV m M a la) (hP : PlFit m M la) :
    (vecLen M a).toNat ≤ 4 ∧ ∀ j, j < (vecLen M a).toNat →
      ClaimOk (vecPtr M a + BitVec.ofNat 64 (48 * j)) la M := by
  obtain ⟨hl, -, hc⟩ := h
  rw [hl]
  refine ⟨by decide, fun j hj => ?_⟩
  have hj4 : j < 4 := by simpa using hj
  obtain ⟨hcol, hpt⟩ := hc j hj4
  have hpl : plAt (vecPtr M a + BitVec.ofNat 64 (48 * j)) la M =
      M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) := by
    unfold plAt; rw [hcol, col24 hj4]
  obtain ⟨hcnt, hfit⟩ := hP
  refine ⟨?_, fun ht => ?_⟩
  · have := BitVec.lt_def.mp hcnt
    rw [hcol, BitVec.lt_def, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [hpl] at ht ⊢
    obtain ⟨h1, h2⟩ := hfit j hj4 ht
    exact ⟨h1, by rw [hpt, h2]⟩

/-- **The join's claims** (header `sp + 0x1f8`): `ClaimsV` of the entry's `Layout` at `la`. -/
def JCl (m : MachineState) (la top : Word) (M : MachineState) : Prop := ClaimsV m M (clH top) la

/-- **`JCl` reads only the claims' words.** -/
theorem keepJ_JCl {m : MachineState} {la top : Word} (ht : 1152 ≤ top.toNat) : KeepJ top (JCl m la top) := by
  intro M M' ⟨hl, hb, hc⟩ hk
  have e : ∀ c, c < 24 → (clH top + BitVec.ofNat 64 c).toNat = (clH top).toNat + c := fun c hc => by
    rw [toNat_add_ofNat (by rw [clH_toNat ht]; omega)]
  have hh : ∀ c, c < 24 → M'.getMem (clH top + BitVec.ofNat 64 c) = M.getMem (clH top + BitVec.ofNat 64 c) :=
    fun c hc => hk _ (.inl ⟨by rw [e c hc]; omega, by rw [e c hc]; omega⟩)
  have hp : vecPtr M' (clH top) = vecPtr M (clH top) := hh 8 (by omega)
  have hn : vecLen M' (clH top) = vecLen M (clH top) := hh 16 (by omega)
  refine ⟨by rw [hn]; exact hl, by rw [hp]; exact hb, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hc j hj
  have hb' : ∀ d, d < 48 → (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d).toNat =
      (vecPtr M (clH top)).toNat + 48 * j + d := fun d hd => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ d, d < 48 → M'.getMem (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) =
      M.getMem (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) := fun d hd =>
    hk _ (.inr ⟨by rw [hb' d hd]; omega, by rw [hb' d hd, hl]; simp only [BitVec.toNat_ofNat]; omega⟩)
  unfold ClaimV
  rw [hp]
  exact ⟨(hw 24 (by omega)).trans h1, (hw 16 (by omega)).trans h2⟩

/-- **At the epilogue** (instruction 69): `FInvBX` and, unless `Err`, `PostCl`'s facts. -/
def FInvBC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInvBX env ret top regs m R M ∧ PostCl env regs m M

/-! ## The parts' statements -/

/-- **Part A with the claims**: from the prologue (pc 28) to `C2InvB` (pc 532) with the claims `JCl` of the entry's
    `Layout`. -/
def PartAC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → ErrCont env p i Q ret top rest regs m →
    Cont p i Q ret top rest 532 (fun R M => C2InvB env ret top regs m R M ∧ JCl m (regs .x11) top M) →
    Cont p i Q ret top rest 28 (fun R M => EInv env ret top regs m R M ∧ TXB env regs m 0 M)

/-- **Part B over a join parameter `J`** reading only the claims' words: from `C2InvB` (pc 532) to `LInvB0`
    (pc 954), `J` carried. -/
def PartBG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {J : MachineState → Prop}, KeepJ top J →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → ErrCont env p i Q ret top rest regs m →
    Cont p i Q ret top rest 954 (fun R M => LInvB0 env ret top regs m R M ∧ J M) →
    Cont p i Q ret top rest 532 (fun R M => C2InvB env ret top regs m R M ∧ J M)

/-- **Part C over a join parameter `J`** reading only the claims' words: from `LInvB0` (pc 954) to `OInvBX`
    (pc 1686), `J` carried. -/
def PartCG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {J : MachineState → Prop}, KeepJ top J →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → ErrCont env p i Q ret top rest regs m →
    Cont p i Q ret top rest 1686 (fun R M => OInvBX env ret top regs m R M ∧ J M) →
    Cont p i Q ret top rest 954 (fun R M => LInvB0 env ret top regs m R M ∧ J M)

/-- **The error paths over the epilogue's join with the `Err` tag**: from `XInv` at each `ErrPc` to `FInvB` with
    `sret` holding `Err`. -/
def ErrStmtG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → Ctx env top regs m →
    Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64) →
    ErrCont env p i Q ret top rest regs m

/-- **The error paths for any join** that `FInvB` with the `Err` tag gives. -/
theorem errCont_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ErrStmtG env p i need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {F : (Reg → Word) → MachineState → Prop}
    (hF : ∀ R M, FInvB env ret top regs m R M → M.getMem (regs .x10) = 18446744073709551615#64 → F R M)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 F) : ErrCont env p i Q ret top rest regs m :=
  h hstk hW hC fun R M ⟨h1, h2⟩ => hfin R M (hF R M h1 h2)

/-- **Part D, the result's stores with the claims**: from `OInvBX` and `JCl` (pc 1686) to `FInvBC` (pc 138). -/
def OkStmtC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvBC env ret top regs m) →
    Cont p i Q ret top rest 1686 (fun R M => OInvBX env ret top regs m R M ∧ JCl m (regs .x11) top M)

/-- **Part D, the epilogue**: from `FInvBC` (pc 138) to the return with `PostBC`. -/
def FinStmtC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ r' m', HoldsT.post env (PostBC env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Cont p i Q ret top rest 138 (FInvBC env ret top regs m)

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.keepJ_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.keepJ_low
