/-
  Rv64mc.Proof.Bus.ShuntScalarsB

  The `GenericShunt` over `verify_gkr_grand_products`' `next_scalars` closure (index 171) never aborts when no ground
  challenge waits and the heap holds one `next_scalars` call's budget (`specB`): `ShuntScalarsT`'s total contract
  with no stopping set, under `PreB`, `ShuntScalarsT.PreT`, the transcript's ground state `none`
  (`TranscriptOkB.Ground`), its stream `Placed`, the size word owned by the caller (so that the shunt's frame keeps
  it until it is read) and `Fits` of `shuntBudget`, `next_scalars`' `nsBudget` at the count `1 << size`
  (`shuntCount`, the shift as the code computes it). It returns `ShuntScalarsT.PostT` with the ground state still
  `none`. `PreB` lowers for `HoldsT.within` as it stands (`preB_lower`: every object owned, so `Placed`). The proof
  is `ShuntScalarsT`'s, `next_scalars` through `NextScalarsB` (`sealed`), the parts' invariants carrying the tag
  (`FInvB`, `TInvB`, `CInvB`, `BInvB`), and up to the call the stream, `NEXT` and the size word.

  ## Main definitions

  * `shuntCount`, `shuntBudget`, `PreB`, `PostB`, `specB`, `PostKB`, `FInvB`, `CallPre`, `TInvB`, `CInvB`, `BInvB`

  ## Main results

  * `fin_ok`, `sealed`, `tail_ok`, `call_ok`, `sp_of_get`, `body_ok`, `entry_ok`, `kept`, `total`, `ObjT.lower`,
    `preB_lower`
-/

import Rv64mc.Proof.Bus.ShuntScalarsT
import Rv64mc.Proof.Transcript.NextScalarsB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Bus.ShuntScalarsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.ShuntScalarsT (ObjT PreT Adv PostT OutT PostK offs Mem slots Mem.out KeepR FInv Ctx BInv ex_eq
  TInv nsOut CInv out_miss)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Link tmpl)

/-- The count `next_scalars` is called with: `1 << size`, the size word at the closure's reference (the shunt's
    second word), as the code shifts it. -/
def shuntCount (regs : Reg → Word) (m : MachineState) : Word :=
  1#64 <<< (m.getMem (m.getMem (regs .x11 + 8#64)) &&& 63#64).toNat

/-- The shunt's budget: `next_scalars`' at `shuntCount`. -/
def shuntBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  71 + (48 * (shuntCount regs m).toNat + 151) * (shuntCount regs m).toNat

/-- The precondition with no abort: `ShuntScalarsT.PreT`, no ground challenge waiting, the stream `Placed`, the size
    word the caller's, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (m.getMem (regs .x11)) false ∧ StreamPlaced env m (m.getMem (regs .x11)) ∧
    env.Owned m (regs .x2) (m.getMem (regs .x11 + 8#64)) 8 ∧ Fits env shuntBudget regs m

/-- The postcondition with no abort: `ShuntScalarsT.PostT`, no ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Ground m' (m.getMem (regs .x11)) false

/-- **The shunt's `next` with no abort**: `PreB` to `PostB`, writing at most `OutT` besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) OutT

/-- What the run gives: `ShuntScalarsT.PostK`, the tag `None`'s. -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ m'.getMem (m.getMem (regs .x11)) = 0#64

/-- `ShuntScalarsT.FInv`, the tag `None`'s. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInv env ret top regs m R M ∧ M.getMem (m.getMem (regs .x11)) = 0#64

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The epilogue and the return.** -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 112 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    ∀ R M, FInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨⟨-, hKR, hM, hS, hA⟩, hg⟩ := id hI
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ Mem env ret top regs m M := ⟨hI.1.1, hKR, hM⟩
  rv_introT hR
  rv_symT hp with [hlim]
  obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := hM
  refine ⟨?_, hF, hst, ⟨hS, hA⟩, hg⟩
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, trivial, trivial⟩

/-- `next_scalars`' arguments at the one call, sealed so that the executor leaves it as one goal: the stack pointer
    and the slot `top - 112`, the transcript `T`, the count `c`, the memory `M1`. -/
@[irreducible] def CallPre (top T c : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551504#64 ∧ r .x10 = top + 18446744073709551504#64 ∧ r .x11 = T ∧ r .x12 = c ∧
    M' = M1

/-- **`next_scalars`' contract at the one call** with no abort: `ShuntScalarsT.sealed`'s, with the tag `None`'s,
    the stream `Placed` and the heap holding the count's budget in the memory `M1`. -/
theorem sealed {env : Env} {p : Lprog (Op Reg) Reg} {j needS : Nat} {top T c : Word} {M1 : MachineState}
    (hns : Transcript.NextScalarsB.specB env p j needS) (hT1 : TranscriptAtT env M1 T) (hOt : OwnedT env M1 top T)
    (hO1 : OwnedT env M1 (top + 18446744073709551504#64) T) (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hg : M1.getMem T = 0#64) (hsp : StreamPlaced env M1 T)
    (hfit : (env.next M1).toNat + (71 + (48 * c.toNat + 151) * c.toNat) ≤ env.heapEnd.toNat) :
    HoldsT env p j needS (CallPre top T c M1)
      (Transcript.NextScalarsB.PostB env) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  have hlay := env.layout
  have hsp' : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallPre at hcp
  obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
  subst eM
  obtain ⟨⟨ho1, ho2⟩, ⟨ho3, ho4⟩⟩ := hOt
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at ho1 ho2 ho3 ho4
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [e11]; exact hT1
  · rw [e11, e2]; exact hO1
  · rw [e10]; exact Or.inr ⟨by omega, by simp only [Layouts.ResultE.byteSize]; omega⟩
  · rw [e10, hsp']; omega
  · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]
    rcases ho1 with h | h <;> omega
  · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultE.byteSize, Layouts.Proof.byteSize]
    rcases ho3 with h | h <;> omega
  · rw [e10, e2]; exact ⟨Or.inr (Nat.le_refl _), by simp only [Layouts.ResultE.byteSize]; omega⟩
  · rw [e11]; exact hg
  · rw [e11]; exact hsp
  · unfold Fits Transcript.NextScalarsB.nsBudget; rw [e12]; exact hfit

/-- `ShuntScalarsT.TInv`, the tag `None`'s. -/
def TInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  TInv env ret top regs m R M ∧ M.getMem (m.getMem (regs .x11)) = 0#64

set_option rv_sym.heap true in
/-- **After `next_scalars`**: its error into the residual and `None`, or `Some` of its vector; the back edge on
    `usize::MAX - 1` refuted (`OkVec`: an `Ok` vector's capacity is below `2^59`). -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 112 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, TInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, -, -, hM, hS, hV, h16, hse⟩, hg⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧
      R .x19 = m.getMem (regs .x11 + 32#64) ∧ R .x24 = 18446744073709551615#64 ∧
      R .x25 = 18446744073709551614#64 :=
    ⟨hI.1.1, hI.1.2.1, hI.1.2.2.1, hI.1.2.2.2.1, hI.1.2.2.2.2.1, hI.1.2.2.2.2.2.1⟩
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  clear hI hM
  rv_introT hR
  rv_symT hp stop [98, 52] with [hlim]
  all_goals
    have hM := hpack.down
    have hlS := hwS.lt
    have hlR := hwR.lt
    have hlT := hC.tT.2.1.lt
    have hlA := hC.oA.1.lt
    have hST := hC.oS.2.2.2.1
    have hRT := hC.oR.2.2.2.1
    have hSA := hC.apSA
    have hRA := hC.apRA
    have hoS := hC.oS.2.2.1
    have hoR := hC.oR.2.2.1
    unfold Apart at hST hRT hSA hRA
    simp only [Layouts.Transcript.byteSize] at hST hRT hlT
    have hnx' := hM.1.2.1
    have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have e320 : (m.getMem (regs .x11) + 320#64).toNat = (m.getMem (regs .x11)).toNat + 320 :=
      toNat_add_ofNat (by omega)
    have eR8 := toNat_add_ofNat (a := m.getMem (regs .x11 + 32#64)) (k := 8) (by omega)
    have eS8 := toNat_add_ofNat (a := regs .x10) (k := 8) (by omega)
    have eS16 := toNat_add_ofNat (a := regs .x10) (k := 16) (by omega)
    have sl : ∀ (b : Word) (n : Nat) (o : Nat), env.Owned m top b n → o + 8 ≤ n → b.toNat + n < 2 ^ 64 →
        (b + BitVec.ofNat 64 o).toNat + 8 ≤ top.toNat - 88 ∨ top.toNat ≤ (b + BitVec.ofNat 64 o).toNat :=
      fun b n o ho h1 h2 => by rw [toNat_add_ofNat (by omega)]; have := hM.1.1; rcases ho.1 with h | h <;> omega
  -- the error into the residual, then `None`
  · have hM1 := Mem.out hM (a := m.getMem (regs .x11 + 32#64)) (v := M.getMem (top + 18446744073709551512#64))
      (by omega) (hwR.sub (Nat.le_refl _) (by omega)) (by simpa using sl _ 16 0 hoR (by omega) (by omega))
      (.inr (.inr (.inr (.inr ⟨Nat.le_refl _, by omega⟩))))
    have hM2 := Mem.out hM1 (a := m.getMem (regs .x11 + 32#64) + 8#64)
      (v := M.getMem (top + 18446744073709551520#64)) (by omega)
      (hwR.sub (by omega) (by omega)) (sl _ 16 8 hoR (by omega) (by omega))
      (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
    have hM3 := Mem.out hM2 (a := regs .x10) (v := 18446744073709551615#64) (by omega)
      (hwS.sub (Nat.le_refl _) (by omega)) (by simpa using sl _ 24 0 hoS (by omega) (by omega))
      (.inl ⟨Nat.le_refl _, by omega⟩)
    refine fin_ok env p i L hp hk hstk hn hal hW _ _ ⟨⟨rfl, ⟨rfl, rfl⟩, hM3, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine spongeT_of_get hS ?_ ?_ <;>
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · intro _; exact MachineState.getMem_setMem_eq
    · intro _
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h16]
    · intro h; exact absurd MachineState.getMem_setMem_eq h
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hg
  -- the back edge: never taken
  · exfalso
    have hv := (hV hc_1).2.1.2.2.2
    have e : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 := by
      simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
    rw [e, hc] at hv
    simp at hv
  -- `Some` of the vector
  · obtain ⟨-, ⟨-, -, hbuf, hcap⟩, hle⟩ := hV hc_1
    have ec : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 := by
      simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
    have ep : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 := by
      simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
    have el : top + 18446744073709551504#64 + 16#64 = top + 18446744073709551520#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ec, ep] at hbuf
    rw [ec] at hcap
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el] at hle
    have hM1 := Mem.out hM (a := regs .x10) (v := M.getMem (top + 18446744073709551504#64)) (by omega)
      (hwS.sub (Nat.le_refl _) (by omega)) (by simpa using sl _ 24 0 hoS (by omega) (by omega))
      (.inl ⟨Nat.le_refl _, by omega⟩)
    have hM2 := Mem.out hM1 (a := regs .x10 + 8#64) (v := M.getMem (top + 18446744073709551512#64)) (by omega)
      (hwS.sub (by omega) (by omega)) (sl _ 24 8 hoS (by omega) (by omega)) (.inl ⟨by omega, by omega⟩)
    have hM3 := Mem.out hM2 (a := regs .x10 + 16#64) (v := M.getMem (top + 18446744073709551520#64)) (by omega)
      (hwS.sub (by omega) (by omega)) (sl _ 24 16 hoS (by omega) (by omega)) (.inl ⟨by omega, by omega⟩)
    refine fin_ok env p i L hp hk hstk hn hal hW _ _ ⟨⟨rfl, ⟨rfl, rfl⟩, hM3, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine spongeT_of_get hS ?_ ?_ <;>
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · intro h; exact absurd hse h
    · intro _
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h16]
    · intro _
      exact Transcript.NextScalarsT.vecT_stores hwS haS hbuf hcap hle
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hg

/-- `ShuntScalarsT.CInv`, the tag `None`'s, the stream `Placed`, nothing allocated, the count in `x12`. -/
def CInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  CInv env ret top regs m R M ∧ M.getMem (m.getMem (regs .x11)) = 0#64 ∧ StreamPlaced env M (m.getMem (regs .x11)) ∧
    (env.next M).toNat ≤ (env.next m).toNat ∧ R .x12 = shuntCount regs m

set_option rv_sym.heap true in
/-- **`next_scalars` and the result**: `Some` of its vector, or its error into the residual and `None`; the back edge
    on `usize::MAX - 1` refuted by `OkVec`. -/
theorem call_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsB.specB env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : Fits env shuntBudget regs m) :
    ∀ R M, CInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hM, hT, hO, hO1, h328, h16, hse⟩, hg, hsp, hnM, hx12⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hfit' := hfit
  unfold Fits shuntBudget at hfit'
  have hns' := sealed (c := shuntCount regs m) hns hT hO hO1 hnxM hlim hW.top_le hal hg hsp (by omega)
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
      R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 ∧
      R .x10 = top + 18446744073709551504#64 ∧ R .x11 = m.getMem (regs .x11) :=
    ⟨hI.1.1, hI.1.2.1, hI.1.2.2.1, hI.1.2.2.2.1, hI.1.2.2.2.2.1, hI.1.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.1,
      hI.1.2.2.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.2.2.2.1⟩
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hO⟩⟩
  clear hI hM hT hO hO1 hg hsp
  rv_introT hR
  rv_symT hp stop [70] with [hL, hlim] using [hns']
  -- `next_scalars`' arguments
  · unfold CallPre; exact ⟨rfl, rfl, rfl, hx12, rfl⟩
  · obtain ⟨hM, hT, hO⟩ := hpack.down
    have hsp : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
    have hO' := hO
    obtain ⟨⟨ho1, ho2⟩, -⟩ := hO'
    simp only [Layouts.Transcript.byteSize] at ho1 ho2
    have hoA := hC.oA
    obtain ⟨hwA, -, ⟨hoA1, hoA2⟩, hapAT, -⟩ := hoA
    unfold Apart at hapAT
    simp only [Layouts.Transcript.byteSize] at hapAT
    have hlA := hwA.lt
    have r10 : (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551504#64) (R .x3) (R .x4) (R .x5) (R .x6)
        (R .x7) (regs .x10) (regs .x11) (top + 18446744073709551504#64) (m.getMem (regs .x11)) (R .x12)
        (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (m.getMem (regs .x11))
        (m.getMem (regs .x11 + 32#64)) (R .x20) (R .x21) (R .x22) (R .x23) (18446744073709551615#64)
        (18446744073709551614#64) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31))
      .x1 (L.base + 140#64)) .x10 = top + 18446744073709551504#64 := rfl
    have r11 : (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551504#64) (R .x3) (R .x4) (R .x5) (R .x6)
        (R .x7) (regs .x10) (regs .x11) (top + 18446744073709551504#64) (m.getMem (regs .x11)) (R .x12)
        (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (m.getMem (regs .x11))
        (m.getMem (regs .x11 + 32#64)) (R .x20) (R .x21) (R .x22) (R .x23) (18446744073709551615#64)
        (18446744073709551614#64) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31))
      .x1 (L.base + 140#64)) .x11 = m.getMem (regs .x11) := rfl
    have hM1 := hM.call (K := 88) slots (by omega) (by rw [hsp]; omega) hret1_14 hret1_32 hret1_15
      (fun a ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp] at h; exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      (fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by rw [hsp]; omega)) (fun ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp] at h; omega
        · unfold InRange at h; rcases ho1 with h' | h' <;> omega
        · have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
          simp only [Layouts.Transcript.stream_offset] at this
          rcases ho1 with h' | h' <;> omega))
    have h16' : m1.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64 := by
      have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
      rw [keep1_2 _ (by rw [e16, hsp]; rcases hoA1 with h | h <;> omega) (fun ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp, e16] at h; rcases hoA1 with h' | h' <;> omega
        · unfold InRange at h; rw [e16] at h; omega
        · have := congrArg BitVec.toNat h
          rw [e16, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
          simp only [Layouts.Transcript.stream_offset] at this
          omega)]
      exact h16
    exact tail_ok env p i L hp hk hstk (by omega) hal hW hC _ _
      ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, hM1, ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_30, h16', hse⟩,
        hret1_31⟩

/-- `ShuntScalarsT.BInv`, the tag `None`'s, the stream `Placed`, nothing allocated, the size word the entry's. -/
def BInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mx : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BInv env ret top regs m mx R M ∧ M.getMem (m.getMem (regs .x11)) = 0#64 ∧
    StreamPlaced env M (m.getMem (regs .x11)) ∧ (env.next M).toNat ≤ (env.next m).toNat ∧
    M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64))

/-- `StreamPlaced` in a memory agreeing on the words it reads, `NEXT` no lower. -/
theorem sp_of_get {env : Env} {m M : MachineState} {T : Word} (h : StreamPlaced env m T)
    (h328 : M.getMem (T + 328#64) = m.getMem (T + 328#64))
    (h8 : M.getMem (m.getMem (T + 328#64) + 8#64) = m.getMem (m.getMem (T + 328#64) + 8#64))
    (h16 : M.getMem (m.getMem (T + 328#64) + 16#64) = m.getMem (m.getMem (T + 328#64) + 16#64))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : StreamPlaced env M T := by
  unfold StreamPlaced Placed at *
  rw [h328]
  rw [show (0x10#64 : Word) = 16#64 from rfl] at h ⊢
  rw [h8, h16]
  omega

set_option rv_sym.heap true in
/-- **The body**: the exhausted range's `None`, or the start advanced and `next_scalars`, then `Some` of its vector,
    or its error into the residual and `None`; every path to the epilogue. -/
theorem body_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsB.specB env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : Fits env shuntBudget regs m) {mx : Word}
    (hmx : (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 24#64)) ∨
      (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 16#64))) :
    ∀ R M, BInvB env ret top regs m mx R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, hM, hT, hO, h328, h16⟩, hg, hspl, hnM0, hsz⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11) ∧ R .x20 = m.getMem (regs .x11 + 8#64) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
      R .x21 = m.getMem (regs .x11 + 16#64) + 1#64 ∧ R .x22 = 0#64 - mx ∧ R .x23 = 1#64 ∧
      R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 :=
    ⟨hI.1.1, hI.1.2.1, hI.1.2.2.1, hI.1.2.2.2.1, hI.1.2.2.2.2.1, hI.1.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.1,
      hI.1.2.2.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.2.2.2.1, hI.1.2.2.2.2.2.2.2.2.2.2.1,
      hI.1.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hwA := hC.oA.1
  have haA := hC.oA.2.1
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hwC := hC.wC
  have haC := hC.aC
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hO⟩⟩
  have hpk3 : PLift (M.getMem (m.getMem (regs .x11)) = 0#64 ∧ StreamPlaced env M (m.getMem (regs .x11)) ∧
      (env.next M).toNat ≤ (env.next m).toNat ∧
      M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64))) := ⟨⟨hg, hspl, hnM0, hsz⟩⟩
  have hpk2 : PLift ((m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧
      mx = m.getMem (regs .x11 + 24#64)) ∨
      (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 16#64))) := ⟨hmx⟩
  clear hI hM hT hO hmx hg hspl hnM0 hsz
  rv_introT hR
  rv_symT hp stop [98, 66] with [hL, hlim]
  all_goals
    obtain ⟨hM, hT, hO⟩ := hpack.down
    obtain ⟨hg, hspl, hnM0, hsz⟩ := hpk3.down
    have hmx := hpk2.down
    have hlS := hwS.lt
    have hlA := hwA.lt
    have hlT := hC.tT.2.1.lt
    have hlP := hC.tT.2.2.2.2.1.lt
    have hST := hC.oS.2.2.2.1
    have hSA := hC.apSA
    have hAT := hC.oA.2.2.2.1
    have hAP := hC.oA.2.2.2.2
    have hoS := hC.oS.2.2.1
    have hoA := hC.oA.2.2.1
    unfold Apart at hST hSA hAT hAP
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hST hAT hAP hlT hlP
    have hnx' := hM.1.2.1
    have hnm' := hM.1.1
    have e16 := toNat_add_ofNat (a := regs .x11) (k := 16) (by omega)
    have e320 := toNat_add_ofNat (a := m.getMem (regs .x11)) (k := 320) (by omega)
    have e328 := toNat_add_ofNat (a := m.getMem (regs .x11)) (k := 328) (by omega)
    have eP8 := toNat_add_ofNat (a := m.getMem (m.getMem (regs .x11) + 328#64)) (k := 8) (by omega)
    have eP16 := toNat_add_ofNat (a := m.getMem (m.getMem (regs .x11) + 328#64)) (k := 16) (by omega)
  -- the range exhausted: `None`
  · have hM1 := Mem.out hM (a := regs .x10) (v := 18446744073709551615#64) (by omega)
      (hwS.sub (Nat.le_refl _) (by omega))
      (by have := hM.1.1; rcases hoS.1 with h | h <;> omega) (.inl ⟨Nat.le_refl _, by omega⟩)
    have hex := ex_eq hc
    refine fin_ok env p i L hp hk hstk (by omega) hal hW _ _ ⟨⟨rfl, ⟨rfl, rfl⟩, hM1, ?_, ?_, ?_, ?_⟩,
      by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hg⟩
    · exact spongeT_of_get hT.1 (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    · intro _; exact MachineState.getMem_setMem_eq
    · intro hlt
      rcases hmx with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h] at hex; rw [hex] at hlt; exact absurd hlt (BitVec.lt_irrefl _)
      · exact absurd hlt h
    · intro h; exact absurd MachineState.getMem_setMem_eq h
  -- the start advanced: `next_scalars`' call
  · have hse : m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) := by
      rcases hmx with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (by rw [h]; bv_omega) hc
    have rd : ∀ a : Word, a.toNat + 8 ≤ (regs .x11).toNat + 16 ∨ (regs .x11).toNat + 24 ≤ a.toNat →
        (M.setMem (regs .x11 + 16#64) (m.getMem (regs .x11 + 16#64) + 1#64)).getMem a = M.getMem a := fun a ha =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have hn1 : env.next (M.setMem (regs .x11 + 16#64) (m.getMem (regs .x11 + 16#64) + 1#64)) = env.next M :=
      Tactic.next_setMem (hwA.ne_next_add (o := 16) (by omega))
    have r328 := rd (m.getMem (regs .x11) + 328#64) (by omega)
    have hT1 := hT.of_get (rd _ (by omega)) (rd _ (by omega)) r328 (by rw [h328]; exact rd _ (by omega))
      (by rw [h328]; exact rd _ (by omega))
    have hOt := hO.of_next (by rw [hn1]) r328
    refine call_ok env p i L hp hL hnS hns hk hstk hal hW hC hfit _ _
      ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Mem.out hM (by omega) (hwA.sub (by omega) (by omega))
          (by have := hM.1.1; rcases hoA.1 with h | h <;> omega) (.inr (.inl rfl)),
        hT1, hOt, hOt.mono (by tn), by rw [r328, h328], MachineState.getMem_setMem_eq, hse⟩,
        by rw [rd _ (by omega)]; exact hg,
        sp_of_get hspl r328 (by rw [h328]; exact rd _ (by omega)) (by rw [h328]; exact rd _ (by omega))
          (by rw [hn1]),
        by rw [hn1]; exact hnM0, ?_⟩
    simp only [Tactic.rf]
    unfold shuntCount
    rw [hsz]

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 24): the shunt's words read, `max(start, end)`, up to the range's check. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsB.specB env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hC : Ctx env top regs m) (hfit : Fits env shuntBudget regs m)
    (hg0 : m.getMem (m.getMem (regs .x11)) = 0#64) (hsp0 : StreamPlaced env m (m.getMem (regs .x11)))
    (hsz0 : env.Owned m top (m.getMem (regs .x11 + 8#64)) 8) :
    ∀ R M, R .x2 = top + 18446744073709551504#64 → R .x10 = regs .x10 → R .x11 = regs .x11 → KeepR regs R →
      Mem env ret top regs m M →
      (∀ a : Word, a.toNat + 8 ≤ top.toNat - 88 ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 hKR hM hK
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hcode := hM.2.1
  have hwA := hC.oA.1
  have haA := hC.oA.2.1
  have hlA := hwA.lt
  have hoA := hC.oA.2.2.1
  have ko : ∀ o : Nat, o + 8 ≤ 40 →
      M.getMem (regs .x11 + BitVec.ofNat 64 o) = m.getMem (regs .x11 + BitVec.ofNat 64 o) :=
    fun o ho => hK _ (by rw [toNat_add_ofNat (by omega)]; rcases hoA.1 with h | h <;> omega)
  have k0 : M.getMem (regs .x11) = m.getMem (regs .x11) := by simpa using ko 0 (by omega)
  have k8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) := ko 8 (by omega)
  have k16 : M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) := ko 16 (by omega)
  have k24 : M.getMem (regs .x11 + 24#64) = m.getMem (regs .x11 + 24#64) := ko 24 (by omega)
  have k32 : M.getMem (regs .x11 + 32#64) = m.getMem (regs .x11 + 32#64) := ko 32 (by omega)
  have hO := hC.tO
  obtain ⟨⟨ho1, ho2⟩, ⟨ho3, ho4⟩⟩ := id hO
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at ho1 ho2 ho3 ho4
  have kt : ∀ (b : Word) (n o : Nat), env.Owned m top b n → o + 8 ≤ n →
      M.getMem (b + BitVec.ofNat 64 o) = m.getMem (b + BitVec.ofNat 64 o) := fun b n o h h' =>
    hK _ (by have := h.2; rw [toNat_add_ofNat (by omega)]; rcases h.1 with h | h <;> omega)
  have r328 : M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) :=
    kt _ 360 328 hO.1 (by omega)
  have hT := hC.tT.of_get (by simpa using kt _ 360 0 hO.1 (by omega)) (kt _ 360 320 hO.1 (by omega)) r328
    (kt _ 48 8 hO.2 (by omega)) (kt _ 48 16 hO.2 (by omega))
  have hOM := hO.of_next hM.1.1 r328
  have hgM : M.getMem (m.getMem (regs .x11)) = m.getMem (m.getMem (regs .x11)) := by
    simpa using kt _ 360 0 hO.1 (by omega)
  have hspM := sp_of_get hsp0 r328 (kt _ 48 8 hO.2 (by omega)) (kt _ 48 16 hO.2 (by omega)) hM.1.1
  have hnM : (env.next M).toNat ≤ (env.next m).toNat := by
    have e : M.getMem env.nextAddr = m.getMem env.nextAddr := hK _ (by have := env.layout; omega)
    unfold Env.next; rw [e]
  have hszM : M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64)) := by
    simpa using kt _ 8 0 hsz0 (by omega)
  have hR : R .x2 = top + 18446744073709551504#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ KeepR regs R :=
    ⟨h2, h10, h11, hKR⟩
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hOM⟩⟩
  have hpk3 : PLift (M.getMem (m.getMem (regs .x11)) = 0#64 ∧ StreamPlaced env M (m.getMem (regs .x11)) ∧
      (env.next M).toNat ≤ (env.next m).toNat ∧
      M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64))) :=
    ⟨⟨hgM.trans hg0, hspM, hnM, hszM⟩⟩
  clear hM hT hOM hO ho1 ho2 ho3 ho4 kt ko hK hgM hspM hnM hszM hsp0 hsz0 hg0
  rv_introT hR
  rv_symT hp stop [52] with [hL, hlim]
  all_goals
    obtain ⟨hM, hT, hOM⟩ := hpack.down
    have hB := hpk3.down
    rw [k16, k24] at hc
  · refine body_ok env p i L hp hL hnS hns hk hstk hal hW hC hfit (mx := m.getMem (regs .x11 + 24#64))
      (.inl ⟨hc, rfl⟩) _ _ ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hM, hT, hOM, r328, k16⟩, hB⟩
    all_goals simp only [Tactic.rf]
    · exact k0
    · exact k8
    · exact k32
    · rw [k16]
    · rw [k24]
  · refine body_ok env p i L hp hL hnS hns hk hstk hal hW hC hfit (mx := m.getMem (regs .x11 + 16#64))
      (.inr ⟨fun h => absurd (BitVec.lt_def.mp h) (Nat.not_lt.mpr (BitVec.le_def.mp hc)), rfl⟩) _ _
      ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hM, hT, hOM, r328, k16⟩, hB⟩
    all_goals simp only [Tactic.rf]
    · exact k0
    · exact k8
    · exact k32
    · rw [k16]
    · rw [k16]

set_option rv_sym.heap true in
/-- **The shunt's `next` returns `PostK`.** -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsB.specB env p L.nextScalars.idx needS) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (m.getMem (regs .x11)) = 0#64 ∧
      StreamPlaced env m (m.getMem (regs .x11)) ∧ env.Owned m (regs .x2) (m.getMem (regs .x11 + 8#64)) 8 ∧
      Fits env shuntBudget regs m) (PostKB env) OutT := by
  rv_autoT hp stop [24] with [hL]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, ⟨hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩,
    ⟨hpre_25, hpre_26, ⟨hpre_27, hpre_28⟩, hpre_29, hpre_30⟩, hpre_31, ⟨hpre_32, hpre_33, ⟨hpre_34, hpre_35⟩, hpre_36,
    hpre_37⟩, hpre_38, hpre_39, hpre_40⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40
  refine entry_ok env p i L hp hL hnS hns hk hpre_3 hpre_46 hpre_47 hpre_5 hC hpre_45 hpre_41 hpre_42
    (hpre_2 ▸ ⟨hpre_43, hpre_44⟩) _ _ rfl rfl rfl ⟨rfl, rfl⟩ ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlay := env.layout
    intro a ha
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

/-- **The shunt's `next` never aborts with no ground challenge waiting and the heap holding `next_scalars`' budget**,
    from `kept` and `OutT`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsB.specB env p L.nextScalars.idx needS) : specB env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnS hns) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hA⟩, hg⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hA⟩, hg⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `ObjT` at a heap end no lower than `NEXT`: the object owned, so `Placed`. -/
theorem ObjT.lower {m : MachineState} {sp a T P hE : Word} {n : Nat} (h : ObjT env m sp a n T P)
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : ObjT (env.lowerHeap hE) m sp a n T P :=
  ⟨Runtime.WinB.InWin.lower h.1 (Multilinear.OwnSliceB.placed_of_owned h.2.2.1 hlim) hn hle, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩

/-- `PreB` at the heap end `hE = NEXT + shuntBudget`: the transcript and its proof, the shunt, the slot, the residual
    and the size word owned, the stream `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + shuntBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hA, hS, hSA, hR, hRA, hwC, haC⟩, hg, hsp, hoC, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO, ObjT.lower hA hlim hn hge,
    ObjT.lower hS hlim hn hge, hSA, ObjT.lower hR hlim hn hge, hRA,
    Runtime.WinB.InWin.lower hwC (Multilinear.OwnSliceB.placed_of_owned hoC hlim) hn hge, haC⟩, hg, hsp, hoC, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bus.ShuntScalarsB

/-- info: 'Rv64mc.Proof.Bus.ShuntScalarsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ShuntScalarsB.total
