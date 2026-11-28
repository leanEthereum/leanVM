/-
  Rv64mc.Proof.Transcript.NextScalarsB

  `Transcript::next_scalars` never aborts when no ground challenge waits and the heap at entry holds its budget
  (`specB`): `NextScalarsT`'s total contract with no stopping set, under `PreB`, `NextScalarsT.PreT`, the ground state
  `none` (`TranscriptOkB.Ground`), the stream `Placed` (the iterator's `within` corollary asks it at every call) and
  `Fits` of `nsBudget`, returning `NextScalarsT.PostT` with the ground state still `none`.

  The budget: the first element allocates a block of four (`alloc(64)`, `71` with the rounding); each later element
  that finds the vector full calls `reserve(1)`, whose stated charge at length and capacity `L` is `48 L + 151`.
  `ReserveB.ReservePostB` bounds the new capacity only from above, so the stated contracts allow a `reserve` at every
  push, and the heap used with `L` elements is at most `nsAt L = 71 + (48 L + 151) (L - 1)`; `nsBudget` is
  `nsAt (count + 1)`'s bound `71 + (48 count + 151) count`, quadratic in `count`. The proof is `NextScalarsT`'s, the
  iterator through its heap use (`ScalarsIterB`, budget `0`), `alloc` through `AllocB`'s, `reserve` through
  `ReserveSpecBW`; the invariants carry the tag, `len + left = count` and the heap bound (`CallInvB`, `LInvB`,
  `SInvB`, `FinInvB`). `specBL` adds that an `Ok` vector holds at most `count` elements (`LenOk`, from `len + left =
  count`), what a caller's budget over the result's length reads (`sumcheck_round_poly`'s `concat`).

  ## Main definitions

  * `nsAt`, `nsBudget`, `PreB`, `PostB`, `specB`, `LenOk`, `PostBL`, `specBL`, `PostKB`, `IterW`, `CallInvB`,
    `LInvB`, `SInvB`, `FinInvB`

  ## Main results

  * `nsAt_one`, `nsAt_mono`, `nsAt_step`, `nsAt_le`, `le_nsBudget`, `sret_tag`, `fin_ok`, `store_ok`, `loop`,
    `first_ok`, `kept`, `totalL`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Transcript.NextScalarsT
import Rv64mc.Proof.Transcript.ScalarsIterB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB

namespace Rv64mc.Proof.Transcript.NextScalarsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.NextScalarsT (PreT PostT OkVec PostK Ctx BaseR BaseM Base Shunt Hdr LInv SInv FinInv
  CallInv not_iterOut iter_keep baseM_iter tr_words baseM_store baseM_callF hdr_words growOut_hdr vecT_hdr hdr_of_vecT
  baseM_callS sret_spongeT vecT_stores rd_heap2)
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

/-- The heap used once the vector holds `L` elements, by the stated contracts: the first block, and a `reserve(1)`
    at each later push. -/
def nsAt (L : Nat) : Nat := 71 + (48 * L + 151) * (L - 1)

/-- `next_scalars`' budget, from the count (`a2`): `nsAt (count + 1)`'s bound. -/
def nsBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  71 + (48 * (regs .x12).toNat + 151) * (regs .x12).toNat

theorem nsAt_one : nsAt 1 = 71 := rfl

theorem nsAt_mono (L : Nat) : nsAt L ≤ nsAt (L + 1) := by
  unfold nsAt
  rw [Nat.add_sub_cancel]
  have : (48 * L + 151) * (L - 1) ≤ (48 * L + 151) * L := Nat.mul_le_mul_left _ (Nat.sub_le L 1)
  have : (48 * L + 151) * L ≤ (48 * (L + 1) + 151) * L := Nat.mul_le_mul_right _ (by omega)
  omega

theorem nsAt_step {L : Nat} (h : 1 ≤ L) : nsAt L + (48 * L + 151) ≤ nsAt (L + 1) := by
  unfold nsAt
  rw [Nat.add_sub_cancel]
  have e : (48 * L + 151) * (L - 1) + (48 * L + 151) = (48 * L + 151) * L := by
    rw [← Nat.mul_succ]; congr 1; omega
  have : (48 * L + 151) * L ≤ (48 * (L + 1) + 151) * L := Nat.mul_le_mul_right _ (by omega)
  omega

theorem nsAt_le {L c : Nat} (h : L + 1 ≤ c) : nsAt (L + 1) ≤ 71 + (48 * c + 151) * c := by
  unfold nsAt
  rw [Nat.add_sub_cancel]
  have := Nat.mul_le_mul (show 48 * (L + 1) + 151 ≤ 48 * c + 151 by omega) (show L ≤ c by omega)
  omega

theorem le_nsBudget (c : Nat) : c ≤ 71 + (48 * c + 151) * c := by
  have : c ≤ (48 * c + 151) * c := Nat.le_mul_of_pos_left c (by omega)
  omega

/-- The precondition with no abort: `NextScalarsT.PreT`, no ground challenge waiting, the stream `Placed`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x11) false ∧ StreamPlaced env m (regs .x11) ∧ Fits env nsBudget regs m

/-- The postcondition with no abort: `NextScalarsT.PostT`, no ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Ground m' (regs .x11) false

/-- **`Transcript::next_scalars` with no abort**: `PreB` to `PostB`, writing at most the slot, the sponge and the
    stream offset besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- Unless the slot holds `Err`, the vector's length at most the count. -/
def LenOk (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 → (m'.getMem (regs .x10 + 16#64)).toNat ≤ (regs .x12).toNat

/-- `PostB` and `LenOk`. -/
def PostBL (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ LenOk regs m'

/-- **`Transcript::next_scalars` with no abort and its length bounded**: `PreB` to `PostBL`. -/
def specBL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostBL env) (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- What the run gives: `NextScalarsT.PostK`, the tag `None`'s, `LenOk`. -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ m'.getMem (regs .x11) = 0#64 ∧ LenOk regs m'

/-- The iterator's contract as taken here: from `PreBP` (its ground tag and stream unfolded), its postcondition and
    its heap use `0` (`ScalarsIterB` through `HoldsT.within`). -/
def IterW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => (ScalarsIterT.PreT env regs m ∧ m.getMem (m.getMem (regs .x11)) = 0#64) ∧
      StreamPlaced env m (m.getMem (regs .x11)))
    (fun regs m r' m' => (ScalarsIterT.PostT env regs m r' m' ∧ m'.getMem (m.getMem (regs .x11)) = 0#64) ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0) ScalarsIter.Out

/-- The result's three words stored into a slot in a window, apart from the transcript, keep its tag word. -/
theorem sret_tag {env : Env} {M : MachineState} {a T v0 v1 v2 : Word} (hw : InWin env a 24)
    (hap : Apart a 24 T Layouts.Transcript.byteSize) :
    (((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).getMem T = M.getMem T := by
  have hlt := hw.lt
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- `NextScalarsT.FinInv`, the tag `None`'s, the length at most the count. -/
def FinInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FinInv env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64 ∧ (R .x19).toNat ≤ (regs .x12).toNat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- From the exit: `Ok` of the vector or the residual's error into the slot, the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, FinInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hBM := hinv.1.1.2
  have hbuf := hinv.1.2
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  all_goals
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have hsT : SpongeT env M (regs .x11) := ⟨hinv_19, hinv_20, hinv_21, hinv_22⟩
    have o0 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10) :=
      Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
    have o16 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have n8 : regs .x10 + 8#64 ≠ env.nextAddr := hwS.ne_next_add (o := 8) (by omega)
    have n16 : regs .x10 + 16#64 ≠ env.nextAddr := hwS.ne_next_add (o := 16) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_9 o0 n0) o8 n8) o16 n16
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.1
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.2
  · intro _; exact vecT_stores hwS haS hinv_33 hinv_34 hinv_35
  · rw [sret_tag hwS hC.apST]; exact hinv_36
  · refine ⟨?_, Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_9 o0 n0) o8 n8) o16 n16, ?_,
      ⟨sret_spongeT hwS hsT hC.apST hlT, fun h => absurd ?_ h⟩, by rw [sret_tag hwS hC.apST]; exact hinv_36,
      fun h => absurd ?_ h⟩
    all_goals rv_closeT

/-- The loop's head, `k` items left: `NextScalarsT.LInv`, the tag `None`'s, the length and the items left summing to
    the count, the heap used since the entry within `nsAt` of the length. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m k R M ∧ M.getMem (regs .x11) = 0#64 ∧ (R .x19).toNat + k = (regs .x12).toNat ∧
    (env.next M).toNat ≤ (env.next m).toNat + nsAt (R .x19).toNat

/-- The element's store, `k` items left after it: `NextScalarsT.SInv`, the tag `None`'s, the length, the element
    and the items left summing to the count, the heap within `nsAt` of the length after the store. -/
def SInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  SInv env ret top regs m k R M ∧ M.getMem (regs .x11) = 0#64 ∧ (R .x19).toNat + k + 1 = (regs .x12).toNat ∧
    (env.next M).toNat ≤ (env.next m).toNat + nsAt ((R .x19).toNat + 1)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `NEXT` read through stores into the frame and into the buffer. -/
local macro "next_thru" : tactic => `(tactic| (
  repeat (rw [Tactic.next_setMem]; rotate_left; exact Tactic.ne_of_toNat (by
    first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | ((try rw [h8b]); omega)))))

set_option rv_sym.heap true in
/-- The element stored, the length advanced, back to the loop's head. -/
theorem store_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {k : Nat}
    (ih : ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvB env ret top regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hBM := hinv.1.1.1.2
  have hnM := hBM.1.2.1
  obtain ⟨-, ⟨-, -, hb, hc16, -, hnp, hl1, h18⟩, -⟩ := hinv.1.1
  have hlt := hinv.1.2
  have hg := hinv.2.1
  have hcnt := hinv.2.2.1
  have hheap := hinv.2.2.2
  obtain ⟨hp0, hpl, hpa⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hpl
  have hA : (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64).toNat =
      (M.getMem (top + 18446744073709551488#64)).toNat + 16 * (R .x19).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  have hA8 : (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64).toNat =
      (M.getMem (top + 18446744073709551488#64)).toNat + 16 * (R .x19).toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  clear hb
  rv_introT hinv
  rv_symT hp stop [104] with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  have hlay := env.layout
  have hx19 : (R .x19 + 1#64).toNat = (R .x19).toNat + 1 := toNat_add_ofNat (by omega)
  have hx18 : (R .x18 + 16#64).toNat = (R .x18).toNat + 16 := toNat_add_ofNat (by omega)
  have hb1 : (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64).toNat < env.heapEnd.toNat := by omega
  have hb2 : (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64).toNat < env.heapEnd.toNat := by omega
  have hnb1 : M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64 ≠ env.nextAddr :=
    Tactic.ne_of_toNat (by omega)
  have r128 : ((M.setMem (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64) (R .x20)).setMem
      (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64) (R .x21)).getMem (top + 18446744073709551488#64) =
      M.getMem (top + 18446744073709551488#64) := rd_heap2 (by tn) hb1 hb2
  have r136 : ((M.setMem (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64) (R .x20)).setMem
      (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64) (R .x21)).getMem (top + 18446744073709551480#64) =
      M.getMem (top + 18446744073709551480#64) := rd_heap2 (by tn) hb1 hb2
  have r112 : ((M.setMem (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64) (R .x20)).setMem
      (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64) (R .x21)).getMem (top + 18446744073709551504#64) =
      M.getMem (top + 18446744073709551504#64) := rd_heap2 (by tn) hb1 hb2
  have r104 : ((M.setMem (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64) (R .x20)).setMem
      (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64) (R .x21)).getMem (top + 18446744073709551512#64) =
      M.getMem (top + 18446744073709551512#64) := rd_heap2 (by tn) hb1 hb2
  have r96 : ((M.setMem (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64) (R .x20)).setMem
      (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64) (R .x21)).getMem (top + 18446744073709551520#64) =
      M.getMem (top + 18446744073709551520#64) := rd_heap2 (by tn) hb1 hb2
  have r88 : ((M.setMem (M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64) (R .x20)).setMem
      (M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64) (R .x21)).getMem (top + 18446744073709551528#64) =
      M.getMem (top + 18446744073709551528#64) := rd_heap2 (by tn) hb1 hb2
  refine ih _ _ ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩,
    ?tg, ?cn, ?hh⟩
  case tg =>
    have e1 : M.getMem (top + 18446744073709551488#64) + R .x18 + 16#64 ≠ regs .x11 :=
      Tactic.ne_of_toNat (by rw [hA]; omega)
    have e2 : M.getMem (top + 18446744073709551488#64) + R .x18 + 24#64 ≠ regs .x11 :=
      Tactic.ne_of_toNat (by rw [hA8]; omega)
    have e3 : top + 18446744073709551496#64 ≠ regs .x11 := Tactic.ne_of_toNat (by
      have := hBM.1.1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [MachineState.getMem_setMem_ne e3.symm, MachineState.getMem_setMem_ne e2.symm,
      MachineState.getMem_setMem_ne e1.symm]
    exact hg
  case cn => simp only [Tactic.rf]; rw [hx19]; omega
  case hh =>
    simp only [Tactic.rf]
    next_thru
    rw [hx19]; exact hheap
  iterate 8 · rv_closeT
  · repeat (refine baseM_store ?_ hC.tO (by omega) ?_)
    · exact hBM
    all_goals first
      | (left; constructor <;> tn)
      | (right; (try rw [Tactic.next_setMem hnb1]); omega)
  all_goals simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf]
  all_goals (try simp only [r128, r136, r112, r104, r96, r88])
  · refine Or.inr ⟨hp0, ?_, hpa⟩
    unfold Env.Live
    next_thru
    omega
  · exact hc16
  · rw [hx19]; omega
  · exact hinv_38
  · rw [hx19]; omega
  · rw [hx18, hx19, h18]; omega
  · exact hinv_41
  · exact hinv_42
  · exact hinv_43
  · exact hinv_44

-- the iterator's call and the three exits, one through `reserve`, do not fit the default
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: the iterator's call, then the exit, or the element stored (after `reserve` where
    the vector is full) and back to the head, one item fewer left. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needR : Nat} (hnI : 192 + needI ≤ need) (hnR : 192 + needR ≤ need)
    (hsi : IterW env p L.next.idx needI) (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (hfit : Fits env nsBudget regs m) :
    ∀ k R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env ret top regs m) fun k R M hI ih => ?_
  have hBM := hI.1.1.2
  have hH := hI.1.2.1
  have hS := hI.1.2.2
  have hg := hI.2.1
  have hcnt := hI.2.2.1
  have hheap := hI.2.2.2
  have hspl := hSP M hBM.1
  have hfit' := hfit
  unfold Fits nsBudget at hfit'
  have hEnd := hW.heapEnd_le
  have hcb := le_nsBudget (regs .x12).toNat
  rv_introT hI
  rw [← hI_41] at hI_19 hI_20 hI_21 hI_22 hI_23 hI_24 hI_25
  rw [← hI_41] at hI_26 hI_27 hI_28 hI_29 hI_30 hI_31 hg hspl
  have hnM := hI_9.1
  rv_symT hp stop [112] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hsi]
  have hlay := env.layout
  have hsp : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hT1 : TranscriptAtT env m1 (regs .x11) :=
    hI_41 ▸ ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hB1 : BaseM env ret top regs m m1 := baseM_iter hBM (by omega) hret1_14 hret1_33 hret1_15 hT1
    (by rw [← hI_41]; exact hret1_29)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hI_41)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]; exact hI_43)
  have hg1 : m1.getMem (regs .x11) = 0#64 := by
    have h := hret1_31
    rw [hI_41] at h
    exact h
  have hn1 : (env.next m1).toNat ≤ (env.next M).toNat := by have := hret1_32; omega
  have hOw := hBM.2.2.2.2.2.2.2.2.2.2.2.1
  have hk_ := fun (a : Word) (h1 : top.toNat - 192 ≤ a.toNat) (h2 : a.toNat < top.toNat)
      (h3 : a.toNat < top.toNat - 80 ∨ top.toNat - 56 ≤ a.toNat) (h4 : top.toNat - 104 ≠ a.toNat)
      (h5 : a.toNat < top.toNat - 184 ∨ top.toNat - 168 ≤ a.toNat) =>
    iter_keep (a := a) hret1_14 (by omega) hBM.1.2.1 h1 h2
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
      h5 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hI_41) hOw.1
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]
          exact hI_43)
  have e136 := hk_ (top + 18446744073709551480#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e128 := hk_ (top + 18446744073709551488#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e120 := hk_ (top + 18446744073709551496#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e112 := hk_ (top + 18446744073709551504#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e96 := hk_ (top + 18446744073709551520#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e88 := hk_ (top + 18446744073709551528#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have hAdv := hret1_30
  rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551504#64 : Word) + 8#64 = 18446744073709551512#64
    from by decide, show (18446744073709551504#64 : Word) + 16#64 = 18446744073709551520#64 from by decide,
    hI_42] at hAdv
  obtain ⟨hx9, hlen, hbuf, hc16, hlc, hnp, hl1, hx18⟩ := hH
  have hV : VecT env m1 (top + 18446744073709551480#64) 16 :=
    vecT_hdr (by omega) hW.top_le hal (by rw [e136, e128]; exact hbuf.mono (by have := hret1_14.1; omega))
      (by rw [e136]; exact hc16) (by rw [e136, e120, hlen]; exact hlc)
  have hnM1 := hret1_14.1
  have hst : ∀ hc1 : m1.getMem (top + 18446744073709551536#64) ≠ 0#64,
      (m1.getMem (top + 18446744073709551512#64)).toNat + (k - 1) = (regs .x12).toNat ∧ 1 ≤ k := fun hc1 => by
    obtain ⟨hlt, heq⟩ := hAdv hc1
    have := hI_44
    rw [heq, toNat_add_ofNat (by omega)]
    omega
  obtain ⟨-, -, -, h4⟩ := hdr_words top
  have hlen1 : (m1.getMem (top + 18446744073709551496#64)).toNat = (R .x19).toNat := by rw [e120, hlen]
  have hcap1 : (m1.getMem (top + 18446744073709551480#64)).toNat = (M.getMem (top + 18446744073709551480#64)).toNat :=
    by rw [e136]
  have hres' : HoldsT env p L.reserve.idx needR
      (fun regs m => Runtime.ReserveB.ReservePreB env 8 16 regs m)
      (fun regs m r' m' => Runtime.ReserveB.ReservePostB env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + reserveBudget 16 regs m) GrowOut := hres
  rv_symT hp stop [92, 146] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hres']
  -- the exit: `None`
  · refine fin_ok env p i L hp hk hstk (by omega) hnx hal hW hC _ _
      ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ?_, ?_, ?_⟩, hg1, ?ln⟩
    case ln => simp only [Tactic.rf]; omega
    iterate 8 · rv_closeT
    all_goals simp only [Tactic.rf]
    · exact (hdr_of_vecT hV).1
    · exact (hdr_of_vecT hV).2.1
    · rw [e136]; exact hlc
  -- the element stored: the vector has room
  · obtain ⟨hs1, hs2⟩ := hst hc_1
    refine store_ok env p i L hp hstk (by omega) hal hW hC (k := k - 1)
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _
      ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, hs1⟩⟩, ?_⟩,
        hg1, ?cn, ?hh⟩
    case cn => simp only [Tactic.rf]; omega
    case hh => simp only [Tactic.rf]; have := nsAt_mono (R .x19).toNat; omega
    iterate 8 · rv_closeT
    all_goals (try simp only [Tactic.rf])
    · exact e128.symm
    · rw [e120, hlen]
    · exact (hdr_of_vecT hV).1
    · exact (hdr_of_vecT hV).2.1
    · rw [e136]; exact hlc
    · rw [e128]; exact hnp
    · exact hl1
    · exact hx18
    · rw [e112, hI_41]
    · rw [e96, hI_42]
    · rw [e88, hI_43]
    · have : (R .x19).toNat ≠ (m1.getMem (top + 18446744073709551480#64)).toNat := fun h =>
        hc (BitVec.eq_of_toNat_eq h)
      rw [e136] at this ⊢
      omega
  -- `reserve`'s budget: the heap used so far and its charge at length and capacity `L` within `nsBudget`
  · obtain ⟨hs1, hs2⟩ := hst hc_1
    have hcap := congrArg BitVec.toNat hc
    simp only [reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, Lprog.updReg_apply, Tactic.rf,
      reduceCtorEq, ↓reduceIte, BitVec.add_assoc]
    simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1, ← hcap,
      show (1#64 : Word).toNat = 1 from rfl]
    have := nsAt_step hl1
    have := nsAt_le (L := (R .x19).toNat) (c := (regs .x12).toNat) (by omega)
    omega
  -- the element stored after `reserve` grew the vector
  · obtain ⟨hs1, hs2⟩ := hst hc_1
    have hV2 : VecT env m1 (top + 18446744073709551480#64) 16 :=
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩
    obtain ⟨hb2, hc2, hl2⟩ := hdr_of_vecT hV2
    have hlenE : m1.getMem (top + 18446744073709551496#64) = R .x19 := by
      have := hret1_16
      simp only [vecLen, h4] at this
      rw [this, e120, hlen]
    have hcap := congrArg BitVec.toNat hc
    have hrb := hret1_26
    simp only [reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, Lprog.updReg_apply, Tactic.rf,
      reduceCtorEq, ↓reduceIte, BitVec.add_assoc] at hrb
    simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1, ← hcap,
      show (1#64 : Word).toNat = 1 from rfl] at hrb
    obtain ⟨hG1, hG2, -⟩ := hret1_18 (by
      simp only [vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_assoc]
      simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
        show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1, ← hcap,
        show (1#64 : Word).toNat = 1 from rfl]
      omega)
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, vecLen, Layouts.Vec.len,
      BitVec.add_assoc] at hG1 hG2
    simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 8 = 18446744073709551488#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1] at hG1 hG2
    have h192 : 192 ≤ top.toNat := by omega
    have hkr := fun (a : Word) (h1 : top.toNat - 120 ≤ a.toNat) (h2 : a.toNat + 56 ≤ top.toNat) =>
      hret1_14.getMem_above (a := a) (by omega) (by rw [hsp]; omega) fun h => by
        have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h
        omega
    have hOw1 := hB1.2.2.2.2.2.2.2.2.2.2.2.1
    have hown := TranscriptOkB.owned_lt hOw1.1 (by decide)
    have hnB := hB1.1.2.1
    have hg2 : m1.getMem (regs .x11) = 0#64 := by
      rcases hown with h | h
      · rw [hret1_14.getMem_below_next hnB h fun h' => by
          have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h'
          omega]
        exact hg1
      · rw [hret1_14.getMem_above (by omega) (by rw [hsp]; omega) fun h' => by
          have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h'
          omega]
        exact hg1
    refine store_ok env p i L hp hstk (by omega) hal hW hC (k := k - 1)
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _
      ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, baseM_callS hB1 hC.tO (by rw [hsp]; omega) (by omega) (by rw [hsp]; omega)
        hret1_14 hret1_27 hret1_15 fun a h => by
          have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h
          omega⟩, ⟨?_, hlenE, hb2, hc2, ?_, ?_, hl1, hx18⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩, hg2, ?cn, ?hh⟩
    case cn => simp only [Tactic.rf]; omega
    case hh =>
      simp only [Tactic.rf]
      have := nsAt_step hl1
      omega
    iterate 8 · rv_closeT
    all_goals (try simp only [Tactic.rf])
    · rw [hlenE] at hl2; exact hl2
    · have := hG2.1; omega
    · rw [hkr _ (by tn) (by tn), e112, hI_41]
    · rw [hkr _ (by tn) (by tn), e96, hI_42]
    · rw [hkr _ (by tn) (by tn), e88, hI_43]
    · rw [hkr _ (by tn) (by tn)]; exact hs1
    · rw [show (1#64 : Word).toNat = 1 from rfl] at hG1; omega

/-- `NextScalarsT.CallInv`, the tag `None`'s, `NEXT` the entry's. -/
def CallInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  CallInv env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64 ∧ (env.next M).toNat ≤ (env.next m).toNat

-- the iterator's call, `alloc` and the eleven stores before the loop do not fit the default
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- The iterator's first call. -/
theorem first_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needA needH needR : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnH : 192 + needH ≤ need) (hnR : 192 + needR ≤ need) (hsi : IterW env p L.next.idx needI)
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (hfit : Fits env nsBudget regs m) :
    ∀ R M, CallInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hBM := hinv.1.1.2
  have hg := hinv.2.1
  have hn0 := hinv.2.2
  have hspl := hSP M hBM.1
  have hfit' := hfit
  unfold Fits nsBudget at hfit'
  rv_introT hinv
  rw [← hinv_40] at hinv_19 hinv_20 hinv_21 hinv_22 hinv_23 hinv_24 hinv_25
  rw [← hinv_40] at hinv_26 hinv_27 hinv_28 hinv_29 hinv_30 hinv_31 hg hspl
  have hnM := hinv_9.1
  rv_symT hp stop [40] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hsi]
  have hlay := env.layout
  have hsp : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hT1 : TranscriptAtT env m1 (regs .x11) :=
    hinv_40 ▸ ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hB1 : BaseM env ret top regs m m1 := baseM_iter hBM (by omega) hret1_14 hret1_33 hret1_15 hT1
    (by rw [← hinv_40]; exact hret1_29)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hinv_40)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]; exact hinv_43)
  have hg1 : m1.getMem (regs .x11) = 0#64 := by
    have h := hret1_31
    rw [hinv_40] at h
    exact h
  have hn1 : (env.next m1).toNat ≤ (env.next M).toNat := by have := hret1_32; omega
  have hAdv := hret1_30
  have hF1 := hret1_14
  have hnM1 := hret1_14.1
  rv_symT hp stop [104, 146] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hac, hhe]
  · refine fin_ok env p i L hp hk hstk (by omega) hnx hal hW hC _ _
      ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ?_, ?_, ?_⟩, hg1, ?ln⟩
    case ln => simp only [Tactic.rf]; exact Nat.zero_le _
    iterate 8 · rv_closeT
    · exact Or.inl (by simp only [Tactic.rf]; rw [hc]; rfl)
    · simp only [Tactic.rf]; rw [hc]; decide
    · simp only [Tactic.rf]; rw [hc]
  -- `alloc`'s budget
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      show (64#64 : Word).toNat = 64 from rfl]
    omega
  -- `alloc`'s null: below `NEXT`, not returned
  · exfalso
    have := hW.next_ge
    have h0 := congrArg BitVec.toNat hc
    rw [show (0#64 : Word).toNat = 0 from rfl] at h0
    omega
  · have hB2 : BaseM env ret top regs m m1 :=
      baseM_callF hB1 (by rw [hsp]; omega) (by rw [hsp]; omega) hret1_14 hret1_20 hret1_15
    have hadv0 := hAdv hc_1
    rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551448#64 : Word) + 8#64 = 18446744073709551456#64
      from by decide, show (18446744073709551448#64 : Word) + 16#64 = 18446744073709551464#64 from by decide,
      hinv_41, hinv_42] at hadv0
    refine loop env p i L hp hL hnI hnR hsi hres hk hstk hnx hal hW hC hSP hfit ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?tg, ?cn, ?hh⟩
    case cn =>
      have h0 := hadv0.1
      rw [show (0#64 : Word).toNat = 0 from rfl] at h0
      simp only [Tactic.rf, show (1#64 : Word).toNat = 1 from rfl]
      omega
    case hh =>
      have hb0 : (env.next m).toNat ≤ (r1 .x10).toNat := by have := hF1.1; omega
      have hb1 := hret1_18
      rw [show (64#64 : Word).toNat = 64 from rfl] at hb1
      have h8b : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have hr := hret1_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        show (64#64 : Word).toNat = 64 from rfl] at hr
      simp only [Tactic.rf, show (1#64 : Word).toNat = 1 from rfl, nsAt_one]
      next_thru
      omega
    case tg =>
      have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
      have hb0 : (env.next m).toNat ≤ (r1 .x10).toNat := by have := hF1.1; omega
      have hb1 := hret1_18
      rw [show (64#64 : Word).toNat = 64 from rfl] at hb1
      have hb2 := hret1_14.2.1
      have h8b : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have hnm := hB1.1.1
      simp (disch := exact Tactic.ne_of_toNat (by
        first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | (rw [h8b]; omega) | omega))
        only [MachineState.getMem_setMem_ne]
      rw [keep1_2 _ (by rw [hsp]; omega)]
      exact hg1
    all_goals
      have hb0 : (env.next m).toNat ≤ (r1 .x10).toNat := by have := hF1.1; omega
      have hb1 : (r1 .x10).toNat + 64 = (env.next m1).toNat := hret1_18
      have hb2 := hret1_14.2.1
      have hbna : r1 .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
      have h8b : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have hO := hBM.2.2.2.2.2.2.2.2.2.2.2.1
      have hk_ := fun (a : Word) (h1 : top.toNat - 192 ≤ a.toNat) (h2 : a.toNat < top.toNat)
        (h3 : a.toNat < top.toNat - 112 ∨ top.toNat - 88 ≤ a.toNat) (h4 : top.toNat - 160 ≠ a.toNat)
        (h5 : a.toNat < top.toNat - 184 ∨ top.toNat - 168 ≤ a.toNat) =>
        iter_keep (a := a) hF1 (by omega) hBM.1.2.1 h1 h2
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          h5 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hinv_40) hO.1
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]
              exact hinv_43)
      try simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf]
    · repeat (refine baseM_store ?_ hC.tO (by omega) ?_)
      · exact hB2
      all_goals first
        | (left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        | (right; (try rw [Tactic.next_setMem hbna]); (try rw [h8b]); omega)
    · refine Or.inr ⟨by have := hW.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      next_thru
      rw [show (4#64 : Word).toNat = 4 from rfl]; omega
    · decide
    · decide
    · exact hb0
    · decide
    · decide
    · rw [hk_ _ (by tn) (by tn) (by tn) (by tn) (by tn)]; exact hinv_40
    · rw [hk_ _ (by tn) (by tn) (by tn) (by tn) (by tn)]; exact hinv_42
    · rw [hk_ _ (by tn) (by tn) (by tn) (by tn) (by tn)]; exact hinv_43
    · have h0 := hadv0.1
      rw [hadv0.2, show (0#64 + 1#64 : Word) = 1#64 from by decide, show (1#64 : Word).toNat = 1 from rfl]
      rw [show (0#64 : Word).toNat = 0 from rfl] at h0
      omega

/-- The stream `Placed` across every frame of `NextScalar.Out` from the entry: it misses the proof's words. -/
theorem sp_frame {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hP : NextSafeT.PreT env regs m)
    (hO : OwnedT env m top (regs .x11)) (hsp : StreamPlaced env m (regs .x11))
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11) :=
  fun _ hf => TranscriptOkB.StreamPlaced.frame hsp hO hf hnx hlim (NextScalarT.out_miss hP).1
    (NextScalarT.out_miss hP).2

set_option rv_sym.heap true in
/-- **`Transcript::next_scalars` returns `PostKB`.** -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterW env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧
      StreamPlaced env m (regs .x11) ∧ Fits env nsBudget regs m) (PostKB env)
      (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸
    ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩,
    ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_23, hpre_24⟩, hpre_21, hpre_22⟩
  have hP : NextSafeT.PreT env regs m := ⟨hC.tT, hpre_2 ▸ hC.tO, hC.wS, hC.aS, hC.apST, hC.apSP⟩
  have hSP := sp_frame hP hC.tO hpre_26 hpre_5 (by omega)
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hP
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  rv_symT hp stop [36] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  refine first_ok env p i L hp hL hnI hnA hnH hnR hsi hres hac hhe hk hpre_3 hpre_5 hpre_28 hpre_29 hC hSP hpre_27 _ _
    ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?tg, ?nx⟩
  case tg =>
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 192)]
    exact hpre_25
  case nx =>
    have hlay := env.layout
    next_thru
  iterate 8 · rv_closeT
  · iterate 5 (refine baseM_store ?_ hC.tO (by omega) ?_)
    · refine ⟨by rv_closeT, by rv_closeT, by rv_closeT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      iterate 7 simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    all_goals (left; constructor <;> tn)
  all_goals simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf]

/-- **`Transcript::next_scalars` never aborts with no ground challenge waiting and the heap holding its budget**,
    and returns at most `count` elements, from `kept` and `NextScalar.Out`'s frame (`TranscriptAtT.frameS`). -/
theorem totalL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterW env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    specBL env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnI hnA hnR hnH hsi hac hres hhe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hg, hl⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', ⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg⟩, hl⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`Transcript::next_scalars` never aborts with no ground challenge waiting and the heap holding its budget**:
    `totalL`, the length dropped. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterW env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    specB env p i need :=
  Isa.TContract.mono (totalL env p i L hp hL hnI hnA hnR hnH hsi hac hres hhe) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst', hP⟩, hc⟩ => ⟨⟨ha, hf, hst', hP.1⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + nsBudget`: the transcript and its proof owned, the stream `Placed`, the slot
    owned. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + nsBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hT, hO, hw, ha, hA1, hA2⟩, hos⟩, hg, hsp, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hA1, hA2⟩, hos⟩, hg, hsp,
    ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Transcript.NextScalarsB

/-- info: 'Rv64mc.Proof.Transcript.NextScalarsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarsB.total

/-- info: 'Rv64mc.Proof.Transcript.NextScalarsB.totalL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarsB.totalL
