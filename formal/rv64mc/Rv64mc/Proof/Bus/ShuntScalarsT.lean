/-
  Rv64mc.Proof.Bus.ShuntScalarsT

  `<GenericShunt<Map<Range<usize>, verify_gkr_grand_products::{closure}>, _> as Iterator>::next` (index 171) is total
  (`specT`): passed the result's slot (`a0`, an `Option<Vec<E>>`) and the shunt (`a1`: the transcript's address, the
  closure's reference to the layer's size word, the range's start and end, the residual's address), it returns `None`
  (`usize::MAX` in the slot) on an exhausted range, else advances the start, calls `Transcript::next_scalars` for
  `1 << size` scalars into its frame and returns `Some` of the vector, or on `Err` stores the error in the residual
  and returns `None`; or the run ends with `a0 = 2` where `next_scalars` does. It writes at most `OutT`: the slot, the
  start, the transcript's sponge and stream offset, the residual.

  The precondition (`PreT`): `ScalarsIterT.PreT`'s shape, the transcript `TranscriptAtT` and owned with its proof, the
  shunt, the slot and the residual owned, in windows, aligned and apart from each other and from the transcript and its
  proof, and the size word in a window. The postcondition (`PostT`): the transcript kept (`TranscriptAtT`, owned, its
  proof's address); on an exhausted range the slot holds `None`, otherwise the start advanced by one (the measure of
  `verify_gkr_grand_products`' loop); unless `None`, the slot a vector of `E`s (`VecT`, from `next_scalars`' `OkVec`).
  The code's back edge on the tag `usize::MAX - 1` (`GenericShunt`'s `try_fold` continuing) is never taken: an `Ok`
  vector's capacity is below `2^59` (`OkVec`), so no `Total.loop` is needed.

  The proof is `kept` (the run, with the sponge `SpongeT` as its post, `PostK`) and `total` (the transcript by
  `TranscriptAtT.frameS`, as `ScalarsIterT.total`). `kept` steps the prologue, then `entry_ok` with the memory abstract
  (`Mem`) up to the range's check (instruction 52), then `body_ok`, whose returns meet at the epilogue (`fin_ok`,
  instruction 98).

  ## Main definitions

  * `PreT`, `Adv`, `PostT`, `OutT`, `specT`, `PostK`, `Mem`

  ## Main results

  * `fin_ok`, `body_ok`, `entry_ok`, `kept`, `total`
-/

import Rv64mc.Proof.Transcript.NextScalarsT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Proof.Runtime.VecHdrT
import Rv64mc.Gen.Tmpl.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next

namespace Rv64mc.Proof.Bus.ShuntScalarsT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Link tmpl)

/-- `n` bytes at `a` in a window, 8-byte aligned, the caller's at `sp`, apart from the transcript `T` and its proof
    `P`. -/
def ObjT (env : Env) (m : MachineState) (sp a : Word) (n : Nat) (T P : Word) : Prop :=
  InWin env a n ∧ a.toNat % 8 = 0 ∧ env.Owned m sp a n ∧ Apart a n T Layouts.Transcript.byteSize ∧
    Apart a n P Layouts.Proof.byteSize

/-- The total precondition: the transcript (the shunt's first word) `TranscriptAtT` and owned with its proof; the
    shunt (`40` bytes), the slot (`24`) and the residual (`16`, the shunt's fifth word) `ObjT`s, the slot and the
    residual apart from the shunt; the size word (the closure's reference, the shunt's second word) in a window,
    8-byte aligned. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAtT env m (m.getMem (regs .x11)) ∧ OwnedT env m (regs .x2) (m.getMem (regs .x11)) ∧
    ObjT env m (regs .x2) (regs .x11) 40 (m.getMem (regs .x11)) (m.getMem (m.getMem (regs .x11) + 328#64)) ∧
    ObjT env m (regs .x2) (regs .x10) 24 (m.getMem (regs .x11)) (m.getMem (m.getMem (regs .x11) + 328#64)) ∧
    Apart (regs .x10) 24 (regs .x11) 40 ∧
    ObjT env m (regs .x2) (m.getMem (regs .x11 + 32#64)) 16 (m.getMem (regs .x11))
      (m.getMem (m.getMem (regs .x11) + 328#64)) ∧
    Apart (m.getMem (regs .x11 + 32#64)) 16 (regs .x11) 40 ∧
    InWin env (m.getMem (regs .x11 + 8#64)) 8 ∧ (m.getMem (regs .x11 + 8#64)).toNat % 8 = 0

/-- What the caller's loop needs: on an exhausted range (`start ≥ end`) the slot holds `None` (`usize::MAX`),
    otherwise the start advanced by one; unless `None`, the slot a vector of `E`s. -/
def Adv (env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) → m'.getMem (regs .x10) = 18446744073709551615#64) ∧
    (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) →
      m'.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env m' (regs .x10) 16)

/-- The total postcondition: the transcript `TranscriptAtT` and owned again, its proof's address kept, `Adv`. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (m.getMem (regs .x11)) ∧ OwnedT env m' (regs .x2) (m.getMem (regs .x11)) ∧
    m'.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) ∧ Adv env regs m m'

/-- What it may write of its caller's: the slot, the start, the transcript's sponge and stream offset, the
    residual. -/
def OutT (regs : Reg → Word) (m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) 24 b ∨ b = regs .x11 + 16#64 ∨ InRange (m.getMem (regs .x11)) Layouts.Sponge.byteSize b ∨
    b = m.getMem (regs .x11) + BitVec.ofNat 64 Layouts.Transcript.stream_offset ∨
    InRange (m.getMem (regs .x11 + 32#64)) 16 b

/-- **The total contract of the shunt's `next`**: `PreT` to `PostT`, writing at most `OutT`, or `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT (Stop := AbortStop)

/-- What the run gives, from which `PostT` follows with the frame: the sponge `SpongeT`, `Adv`. -/
def PostK (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (m.getMem (regs .x11)) ∧ Adv env regs m m'

/-- The saved slots' offsets from `top`: `top - 8` (the return address) down to `top - 88` (`s9`). -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64]

/-- What every part keeps of memory: `SavedT.MemOk` writing at most `OutT`, with the eleven saved registers'
    slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (OutT regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25]
    m M

/-- The saved slots lie in the `88` bytes below `top`. -/
theorem slots : SlotsIn 88 offs := slots_le

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`Mem` across a store into `OutT`**, at an address in a window, not the slots. -/
theorem Mem.out {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 88 ≤ top.toNat) (hw : InWin env a 8)
    (hslot : a.toNat + 8 ≤ top.toNat - 88 ∨ top.toNat ≤ a.toNat) (ha : OutT regs m a) :
    Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  have hl := hw.lt
  have hna : a ≠ env.nextAddr := hw.ne_next (Nat.le_refl _) (by omega)
  refine ⟨Tactic.frame_out hM.1 ha hna, by rw [MachineState.code_setMem]; exact hM.2.1,
    Tactic.static_store hM.2.2.1 ?_, hM.2.2.2.keep (K := 88) (by omega) (fun x h1 h2 => ?_) slots⟩
  · unfold InWin at hw; rcases hw with h | h <;> omega
  · exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- The registers above `x25` the function never writes. -/
def KeepR (regs R : Reg → Word) : Prop := R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- The epilogue (instruction 98): the stack pointer, `KeepR`, `Mem`, `PostK` of the memory. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ Mem env ret top regs m M ∧
    SpongeT env M (m.getMem (regs .x11)) ∧ Adv env regs m M

set_option rv_sym.heap true in
/-- **The epilogue and the return.** -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 112 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    ∀ R M, FInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, hKR, hM, hS, hA⟩ := id hI
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ Mem env ret top regs m M := ⟨hI.1, hKR, hM⟩
  rv_introT hR
  rv_symT hp with [hlim]
  obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := hM
  refine ⟨?_, hF, hst, hS, hA⟩
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, trivial, trivial⟩

/-- `PreT`'s facts at the stack top `top`, held whole so that the executor's `omega` does not split them. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  tT : TranscriptAtT env m (m.getMem (regs .x11))
  tO : OwnedT env m top (m.getMem (regs .x11))
  oA : ObjT env m top (regs .x11) 40 (m.getMem (regs .x11)) (m.getMem (m.getMem (regs .x11) + 328#64))
  oS : ObjT env m top (regs .x10) 24 (m.getMem (regs .x11)) (m.getMem (m.getMem (regs .x11) + 328#64))
  apSA : Apart (regs .x10) 24 (regs .x11) 40
  oR : ObjT env m top (m.getMem (regs .x11 + 32#64)) 16 (m.getMem (regs .x11))
    (m.getMem (m.getMem (regs .x11) + 328#64))
  apRA : Apart (m.getMem (regs .x11 + 32#64)) 16 (regs .x11) 40
  wC : InWin env (m.getMem (regs .x11 + 8#64)) 8
  aC : (m.getMem (regs .x11 + 8#64)).toNat % 8 = 0

/-- The range's check (instruction 52), on the first pass: the stack pointer, `KeepR`, the slot `x8`, the shunt
    `x9`, the transcript `x18`, the size word's address `x20`, the residual `x19`, the start plus one `x21`, minus
    `max(start, end)` in `x22`, the constants `1`, `-1`, `-2`; `Mem`, the transcript kept, the start word kept. -/
def BInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mx : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x18 = m.getMem (regs .x11) ∧ R .x20 = m.getMem (regs .x11 + 8#64) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
    R .x21 = m.getMem (regs .x11 + 16#64) + 1#64 ∧ R .x22 = 0#64 - mx ∧ R .x23 = 1#64 ∧
    R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 ∧ Mem env ret top regs m M ∧
    TranscriptAtT env M (m.getMem (regs .x11)) ∧ OwnedT env M top (m.getMem (regs .x11)) ∧
    M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) ∧
    M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64)

/-- The range is exhausted exactly when `max(start, end)` is the start. -/
theorem ex_eq {mx s : Word} (h : 0#64 - mx + (s + 1#64) = 1#64) : mx = s := by bv_omega

/-- `next_scalars`' arguments at the one call, sealed so that the executor leaves it as one goal: the stack pointer
    and the slot `top - 112`, the transcript `T`, the memory `M1`. -/
@[irreducible] def CallPre (top T : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551504#64 ∧ r .x10 = top + 18446744073709551504#64 ∧ r .x11 = T ∧ M' = M1

/-- **`next_scalars`' contract at the one call**: its precondition from the transcript `TranscriptAtT` and owned
    (from the caller's stack top `top` and from the call's `top - 112`) in the memory `M1` the call sees, with the
    slot `top - 112`. -/
theorem sealed {env : Env} {p : Lprog (Op Reg) Reg} {j needS : Nat} {top T : Word} {M1 : MachineState}
    (hns : Transcript.NextScalarsT.specT env p j needS) (hT1 : TranscriptAtT env M1 T) (hOt : OwnedT env M1 top T)
    (hO1 : OwnedT env M1 (top + 18446744073709551504#64) T) (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needS (CallPre top T M1)
      (Transcript.NextScalarsT.PostT env) (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallPre at hcp
  obtain ⟨e2, e10, e11, eM⟩ := hcp
  subst eM
  obtain ⟨⟨ho1, ho2⟩, ⟨ho3, ho4⟩⟩ := hOt
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at ho1 ho2 ho3 ho4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e11]; exact hT1
  · rw [e11, e2]; exact hO1
  · rw [e10]; exact Or.inr ⟨by omega, by simp only [Layouts.ResultE.byteSize]; omega⟩
  · rw [e10, hsp]; omega
  · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]
    rcases ho1 with h | h <;> omega
  · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultE.byteSize, Layouts.Proof.byteSize]
    rcases ho3 with h | h <;> omega
  · rw [e10, e2]; exact ⟨Or.inr (Nat.le_refl _), by simp only [Layouts.ResultE.byteSize]; omega⟩

/-- After `next_scalars` (instruction 70): the stack pointer, `KeepR`, the slot `x8`, the residual `x19`, the
    constants `-1`, `-2`; `Mem`, the sponge `SpongeT`, `next_scalars`' `OkVec` at its slot `top - 112`, the start
    advanced from below the end. -/
def TInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
    R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 ∧ Mem env ret top regs m M ∧
    SpongeT env M (m.getMem (regs .x11)) ∧
    (M.getMem (top + 18446744073709551504#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551504#64) 16) ∧
    M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64 ∧
    m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64)

/-- `next_scalars`' `out` at the call, as addresses: its slot, the sponge, the stream offset. -/
theorem nsOut {r : Reg → Word} {M : MachineState} {a sp T : Word} (h10 : r .x10 = sp) (h11 : r .x11 = T)
    (h : NextScalar.Out Layouts.ResultVecE.byteSize r M a) :
    InRange sp 24 a ∨ InRange T 328 a ∨ a = T + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  unfold NextScalar.Out at h; rw [h10, h11] at h; exact h

/-- Before `next_scalars`' call (instruction 66): `BInv`'s registers with the call's arguments, the start advanced in
    the memory, `Mem`, the transcript `TranscriptAtT` and owned (from `top` and from the call's stack pointer). -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x18 = m.getMem (regs .x11) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
    R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 ∧
    R .x10 = top + 18446744073709551504#64 ∧ R .x11 = m.getMem (regs .x11) ∧ Mem env ret top regs m M ∧
    TranscriptAtT env M (m.getMem (regs .x11)) ∧ OwnedT env M top (m.getMem (regs .x11)) ∧
    OwnedT env M (top + 18446744073709551504#64) (m.getMem (regs .x11)) ∧
    M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) ∧
    M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64 ∧
    m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64)

set_option rv_sym.heap true in
/-- **After `next_scalars`**: its error into the residual and `None`, or `Some` of its vector; the back edge on
    `usize::MAX - 1` refuted (`OkVec`: an `Ok` vector's capacity is below `2^59`). -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 112 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, TInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, hM, hS, hV, h16, hse⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧
      R .x19 = m.getMem (regs .x11 + 32#64) ∧ R .x24 = 18446744073709551615#64 ∧
      R .x25 = 18446744073709551614#64 := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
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
    refine fin_ok env p i L hp hk hstk hn hal hW _ _ ⟨rfl, ⟨rfl, rfl⟩, hM3, ?_, ?_, ?_, ?_⟩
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
    refine fin_ok env p i L hp hk hstk hn hal hW _ _ ⟨rfl, ⟨rfl, rfl⟩, hM3, ?_, ?_, ?_, ?_⟩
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

set_option rv_sym.heap true in
/-- **`next_scalars` and the result**: `Some` of its vector, or its error into the residual and `None`; the back edge
    on `usize::MAX - 1` refuted by `OkVec`. -/
theorem call_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) :
    ∀ R M, CInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hM, hT, hO, hO1, h328, h16, hse⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hns' := sealed hns hT hO hO1 hnxM hlim hW.top_le hal
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
      R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 ∧
      R .x10 = top + 18446744073709551504#64 ∧ R .x11 = m.getMem (regs .x11) :=
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1,
      hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1⟩
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hO⟩⟩
  clear hI hM hT hO hO1
  rv_introT hR
  rv_symT hp stop [70] with [hL, hlim] using [hns']
  -- `next_scalars`' arguments
  · unfold CallPre; exact ⟨rfl, rfl, rfl, rfl⟩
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
    have hM1 := hM.call (K := 88) slots (by omega) (by rw [hsp]; omega) hret1_14 hret1_31 hret1_15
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
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, hM1, ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_30, h16', hse⟩

set_option rv_sym.heap true in
/-- **The body**: the exhausted range's `None`, or the start advanced and `next_scalars`, then `Some` of its vector,
    or its error into the residual and `None`; every path to the epilogue. -/
theorem body_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {mx : Word}
    (hmx : (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 24#64)) ∨
      (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 16#64))) :
    ∀ R M, BInv env ret top regs m mx R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hM, hT, hO, h328, h16⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11) ∧ R .x20 = m.getMem (regs .x11 + 8#64) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
      R .x21 = m.getMem (regs .x11 + 16#64) + 1#64 ∧ R .x22 = 0#64 - mx ∧ R .x23 = 1#64 ∧
      R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 :=
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1,
      hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1⟩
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
  have hpk2 : PLift ((m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧
      mx = m.getMem (regs .x11 + 24#64)) ∨
      (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 16#64))) := ⟨hmx⟩
  clear hI hM hT hO hmx
  rv_introT hR
  rv_symT hp stop [98, 66] with [hL, hlim]
  all_goals
    obtain ⟨hM, hT, hO⟩ := hpack.down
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
    refine fin_ok env p i L hp hk hstk (by omega) hal hW _ _ ⟨rfl, ⟨rfl, rfl⟩, hM1, ?_, ?_, ?_, ?_⟩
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
    refine call_ok env p i L hp hL hnS hns hk hstop hstk hal hW hC _ _
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Mem.out hM (by omega) (hwA.sub (by omega) (by omega))
          (by have := hM.1.1; rcases hoA.1 with h | h <;> omega) (.inr (.inl rfl)),
        hT1, hOt, hOt.mono (by tn), by rw [r328, h328], MachineState.getMem_setMem_eq, hse⟩

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 24): the shunt's words read, `max(start, end)`, up to the range's check. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hC : Ctx env top regs m) :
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
  have hR : R .x2 = top + 18446744073709551504#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ KeepR regs R :=
    ⟨h2, h10, h11, hKR⟩
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hOM⟩⟩
  clear hM hT hOM hO ho1 ho2 ho3 ho4 kt ko hK
  rv_introT hR
  rv_symT hp stop [52] with [hL, hlim]
  all_goals
    obtain ⟨hM, hT, hOM⟩ := hpack.down
    rw [k16, k24] at hc
  · refine body_ok env p i L hp hL hnS hns hk hstop hstk hal hW hC (mx := m.getMem (regs .x11 + 24#64))
      (.inl ⟨hc, rfl⟩) _ _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hM, hT, hOM, r328, k16⟩
    all_goals simp only [Tactic.rf]
    · exact k0
    · exact k8
    · exact k32
    · rw [k16]
    · rw [k24]
  · refine body_ok env p i L hp hL hnS hns hk hstop hstk hal hW hC (mx := m.getMem (regs .x11 + 16#64))
      (.inr ⟨fun h => absurd (BitVec.lt_def.mp h) (Nat.not_lt.mpr (BitVec.le_def.mp hc)), rfl⟩) _ _
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hM, hT, hOM, r328, k16⟩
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
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS) :
    HoldsT env p i need (PreT env) (PostK env) OutT (Stop := AbortStop) := by
  rv_autoT hp stop [24] with [hL]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, ⟨hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩,
    ⟨hpre_25, hpre_26, ⟨hpre_27, hpre_28⟩, hpre_29, hpre_30⟩, hpre_31, ⟨hpre_32, hpre_33, ⟨hpre_34, hpre_35⟩, hpre_36,
    hpre_37⟩, hpre_38, hpre_39, hpre_40⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40
  refine entry_ok env p i L hp hL hnS hns hk hstop hpre_3 hpre_41 hpre_42 hpre_5 hC _ _ rfl rfl rfl ⟨rfl, rfl⟩ ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlay := env.layout
    intro a ha
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

/-- `OutT` misses the proof's address and the stream's words: the slot, the shunt and the residual apart from the
    transcript and its proof, the proof apart from the transcript. -/
theorem out_miss {env : Env} {regs : Reg → Word} {m : MachineState} (h : PreT env regs m) :
    ¬ OutT regs m (m.getMem (regs .x11) + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ OutT regs m (m.getMem (m.getMem (regs .x11) + 328#64) + BitVec.ofNat 64 k) := by
  obtain ⟨⟨_, hT, hA, _, hQ, _⟩, _, ⟨hwA, _, _, hAT, hAP⟩, ⟨hwS, _, _, hST, hSP⟩, _, ⟨hwR, _, _, hRT, hRP⟩, _, _⟩ := h
  have ha := hT.lt
  have hq := hQ.lt
  have hs := hwA.lt
  have hS := hwS.lt
  have hr := hwR.lt
  unfold Apart at hA hAT hAP hST hSP hRT hRP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at *
  have h336 : (m.getMem (regs .x11) + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat =
      (m.getMem (regs .x11)).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  have h16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have h328 : (m.getMem (regs .x11) + BitVec.ofNat 64 328).toNat = (m.getMem (regs .x11)).toNat + 328 :=
    toNat_add_ofNat (by omega)
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [OutT, InRange, Layouts.Sponge.byteSize, not_or]
    refine ⟨by omega, fun he => ?_, by omega, fun he => ?_, by omega⟩
    · have := congrArg BitVec.toNat he; rw [h328, h16] at this; omega
    · have := congrArg BitVec.toNat he; rw [h328, h336] at this; omega
  · have hk' : (m.getMem (m.getMem (regs .x11) + 328#64) + BitVec.ofNat 64 k).toNat =
        (m.getMem (m.getMem (regs .x11) + 328#64)).toNat + k := toNat_add_ofNat (by omega)
    simp only [OutT, InRange, Layouts.Sponge.byteSize, not_or]
    refine ⟨by omega, fun he => ?_, by omega, fun he => ?_, by omega⟩
    · have := congrArg BitVec.toNat he; rw [hk', h16] at this; omega
    · have := congrArg BitVec.toNat he; rw [hk', h336] at this; omega

/-- **The shunt's `next` is total**, from `kept` and `OutT`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS) :
    specT env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnS hns) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hA⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', hT.1, he.2 ▸ hT.2.1, hT.2.2, hA⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.ShuntScalarsT

/-- info: 'Rv64mc.Proof.Bus.ShuntScalarsT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ShuntScalarsT.total
