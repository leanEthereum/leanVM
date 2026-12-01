/-
  Rv64mc.Proof.Transcript.MerkleB

  `Transcript::merkle` never aborts where the root is `Placed` and the heap at entry holds its budget (`specB`):
  `MerkleT`'s total contract with no stopping set, under `PreB`, `MerkleT.PreT`, the root `Placed` (for `memcmp`'s
  `within` corollary) and `Fits` of `merkleBudget = q (32 w + 32) + 16 q + 7` (`q` the queries, `w` the leaf's words):
  each path's `MerklePath::root` charges `hash_leaf`'s budget over its leaf, `32 w + 32` once the shape's check passed
  (`Shaped`), and the leaves' vector is `16 q` bytes (the opening has `q` paths once the lengths' check passed). It
  returns `MerkleT.PostT`. `PreBP` adds the stream and the queries `Placed`, for `HoldsT.within`. The proof is
  `MerkleT`'s: the leaves' copy, the exit and the error (`MerkleT.loop4`, `fin_ok`, `err_ok`) are its own; the shape's
  and positions' checks and the branch after them (`loop1`, `loop2`, `mid_ok`) are re-proved to carry `Shaped` and
  that nothing was allocated, the roots' check (`loop3`) the heap used (`root` and `memcmp` through their heap use),
  and the collection (`coll_ok`) `alloc` through its heap use with the capacity's check refuted (`cap_pass`).

  ## Main definitions

  * `merkleBudget`, `PreB`, `specB`, `Shaped`, `L1InvB`, `L2InvB`, `pathCharge`, `L3InvB`, `DInvB`, `PreBP`

  ## Main results

  * `loop1`, `loop2`, `charge_step`, `charge_le`, `loop3`, `mid_ok`, `cap_pass`, `coll_ok`, `kept`, `total`, `totalP`,
    `SliceKT.lower`, `PathT.lower`, `OpeningsT.lower`, `preBP_lower`
-/

import Rv64mc.Proof.Transcript.MerkleT
import Rv64mc.Proof.Merkle.RootB
import Rv64mc.Proof.Runtime.MemcmpB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Multilinear.OwnSliceB
import Rv64mc.Proof.Transcript.TranscriptOkB

namespace Rv64mc.Proof.Transcript.MerkleB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (PreT PostT PostK Ctx OffOut BaseR BaseM EInv Base L1Inv L2Inv OpenT L3Inv DInv
  L4Inv FInv keepLow PathT.keep SliceKT.leaf digestOut_low baseM_call add_ofNat_add shl8 shl56 cap_ok)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl)

/-- `merkle`'s budget, from the queries' count (`a5`) and the leaf's words (`a6`). -/
def merkleBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  (regs .x15).toNat * (32 * (regs .x16).toNat + 32) + 16 * (regs .x15).toNat + 7

/-- The precondition with no abort: `MerkleT.PreT`, the root `Placed`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Placed env m (regs .x12) Layouts.Digest.byteSize ∧ Fits env merkleBudget regs m

/-- **`Transcript::merkle` with no abort**: `PreB` to `MerkleT.PostT`, writing at most the slot and the opening
    offset besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) Merkle.Out

/-- The opening `o`'s first `n` paths' leaves of `w` words (the length word of path `j`'s leaf, at `56 j + 16`). -/
def Shaped (m : MachineState) (o w : Word) (n : Nat) : Prop :=
  ∀ j < n, m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j) + 16#64) = w

/-- The shape's check's head, `k` paths left: `MerkleT.L1Inv`, the paths checked `Shaped`, nothing allocated. -/
def L1InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L1Inv env ret top regs m o k R M ∧ Shaped m o (regs .x16) ((m.getMem (o + 16#64)).toNat - k) ∧
    (env.next M).toNat ≤ (env.next m).toNat

/-- The positions' check's head, `k` paths left: `MerkleT.L2Inv`, nothing allocated. -/
def L2InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L2Inv env ret top regs m o k R M ∧ (env.next M).toNat ≤ (env.next m).toNat

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseM` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
    by rv_closeT⟩, $hm, by rv_closeT⟩)

set_option rv_sym.heap true in
/-- **The shape's check**, recording each path's leaf length. -/
theorem loop1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (_hstk : env.stackLimit.toNat + need ≤ top.toNat) (_hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m) (hO : OpenT env m o)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, EInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (hnext : Shaped m o (regs .x16) (m.getMem (o + 16#64)).toNat → regs .x15 = m.getMem (o + 16#64) →
      ∀ R M, L2InvB env ret top regs m o (m.getMem (o + 16#64)).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L1InvB env ret top regs m o k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L1InvB env ret top regs m o) fun k R M hI ih => ?_
  obtain ⟨hI, hSh, hN⟩ := hI
  have hBM := hI.1.2.1
  have hPw : (m.getMem (o + 16#64)).toNat = 0 ∨
      (InWin env (m.getMem (o + 8#64)) (56 * (m.getMem (o + 16#64)).toNat) ∧ (m.getMem (o + 8#64)).toNat % 8 = 0) :=
    hO.ps.imp id fun h => ⟨h.2.2.1, h.1⟩
  have hb56 : 56 * (m.getMem (o + 16#64)).toNat < 2 ^ 64 := by
    rcases hPw with h | ⟨h, -⟩
    · omega
    · have := h.lt; omega
  have hx29 : (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * ((m.getMem (o + 16#64)).toNat - k))).toNat =
      (m.getMem (o + 8#64)).toNat + 56 * ((m.getMem (o + 16#64)).toNat - k) := by
    rcases hPw with h | ⟨h, -⟩
    · rw [show (m.getMem (o + 16#64)).toNat - k = 0 by omega]; simp
    · exact toNat_add_ofNat (by have := h.lt; omega)
  have hTl := hC.tT.2.1.lt
  have hTs := hC.tS
  rv_introT hI
  rv_symT hp stop [84, 112, 132] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- the opening's length is not the queries'
  · exact herr _ _ (base_regs hBM)
  -- every path checked: on to the positions' check
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc_1; rw [hI_29] at this; simpa using this
    refine hnext (by subst hk0; simpa using hSh) hc.symm _ _
      ⟨⟨base_regs hBM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _⟩, hN⟩
    iterate 6 · rv_closeT
    · exact hc.symm
    · rv_closeT
    · simp only [Tactic.rf]; exact shl56 hb56
    · simp only [Tactic.rf]; rw [← hc]; exact shl8 (by omega)
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  -- a path left
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [hI_29, h]; rfl))
    clear hc
    obtain ⟨hPw', hPa⟩ := hPw.resolve_left (by omega)
    have w16 := hPw'.dword_add (k := 16) hW hPa hx29 (by omega) (by omega)
    have w40 := hPw'.dword_add (k := 40) hW hPa hx29 (by omega) (by omega)
    rv_symT hp stop [82, 132] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    any_goals (first | exact w16.1 | exact w40.1)
    · exact herr _ _ (base_regs hBM)
    · refine ih (k - 1) _ _ (by omega)
        ⟨⟨base_regs hBM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ?_, hN⟩
      iterate 10 · rv_closeT
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, hI_29]; simp; omega
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · intro j hj
        rcases Nat.lt_or_ge j ((m.getMem (o + 16#64)).toNat - k) with hjk | hjk
        · exact hSh j hjk
        · have hj' : j = (m.getMem (o + 16#64)).toNat - k := by omega
          subst hj'
          obtain ⟨-, hPl, -, -⟩ := hO.ps.resolve_left (by omega)
          unfold Env.Live at hPl
          have hPlt := hPw'.lt
          rw [← keepLow hBM.1 hnx hTs hTl hW (by omega) (by
            rw [toNat_add_ofNat (by rw [hx29]; omega), hx29]; omega)]
          exact hc_1
    · exact herr _ _ (base_regs hBM)

set_option rv_sym.heap true in
/-- **The positions' check**, nothing allocated. -/
theorem loop2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hO : OpenT env m o)
    (hQ : (regs .x15).toNat = 0 ∨ (InWin env (regs .x14) (8 * (regs .x15).toNat) ∧ (regs .x14).toNat % 8 = 0))
    (herr : ∀ R M, EInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, L2InvB env ret top regs m o 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L2InvB env ret top regs m o k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L2InvB env ret top regs m o) fun k R M hI ih => ?_
  obtain ⟨hI, hN⟩ := hI
  have hBM := hI.1.2.1
  have hPw : (m.getMem (o + 16#64)).toNat = 0 ∨
      (InWin env (m.getMem (o + 8#64)) (56 * (m.getMem (o + 16#64)).toNat) ∧ (m.getMem (o + 8#64)).toNat % 8 = 0) :=
    hO.ps.imp id fun h => ⟨h.2.2.1, h.1⟩
  rv_introT hI
  rv_symT hp stop [114, 154] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- every position checked
  · refine hnext _ _ ⟨⟨base_regs hBM, ?_, ?_, ?_, ?_, ?_, ?_, hI_25, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩, hN⟩
    iterate 7 · rv_closeT
    · simp only [Tactic.rf]; rw [hc]; rfl
    · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hI_27] at this; simpa using this
      subst hk0; simp only [Tactic.rf]; exact hI_28
    · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hI_27] at this; simpa using this
      subst hk0; rv_closeT
    · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hI_27] at this; simpa using this
      subst hk0; rv_closeT
  -- a path left
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [hI_27, h]; rfl))
    clear hc
    obtain ⟨hPw', hPa⟩ := hPw.resolve_left (by omega)
    rw [hI_25] at hQ
    obtain ⟨hQw, hQa⟩ := hQ.resolve_left (by omega)
    have hx7 : (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * ((m.getMem (o + 16#64)).toNat - k))).toNat =
        (m.getMem (o + 8#64)).toNat + 56 * ((m.getMem (o + 16#64)).toNat - k) :=
      toNat_add_ofNat (by have := hPw'.lt; omega)
    have hx14 : (regs .x14 + BitVec.ofNat 64 (8 * ((m.getMem (o + 16#64)).toNat - k))).toNat =
        (regs .x14).toNat + 8 * ((m.getMem (o + 16#64)).toNat - k) :=
      toNat_add_ofNat (by have := hQw.lt; omega)
    have w48 := hPw'.dword_add (k := 48) hW hPa hx7 (by omega) (by omega)
    have wq := hQw.dword_add (k := 0) hW hQa hx14 (by omega) (by omega)
    rv_symT hp stop [112, 132] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    · exact herr _ _ (base_regs hBM)
    · refine ih (k - 1) _ _ (by omega)
        ⟨⟨base_regs hBM, ?_, ?_, ?_, ?_, ?_, ?_, hI_25, ?_, ?_, ?_, ?_, ?_, by omega⟩, hN⟩
      iterate 7 · rv_closeT
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, hI_27]; simp; omega
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, hI_28]; simp; omega
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
    · exact herr _ _ (base_regs hBM)

/-- What one path's root charges once the shape's check passed: `hash_leaf`'s budget over `w` words. -/
def pathCharge (regs : Reg → Word) : Nat := 32 * (regs .x16).toNat + 32

/-- The roots' check's head, `k` paths left: `MerkleT.L3Inv`, the heap used since the entry within one charge per
    path checked. -/
def L3InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L3Inv env ret top regs m o k R M ∧
    (env.next M).toNat ≤ (env.next m).toNat + ((m.getMem (o + 16#64)).toNat - k) * pathCharge regs

/-- The leaves' collection: `MerkleT.DInv`, the heap used since the entry within one charge per path. -/
def DInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  DInv env ret top regs m o R M ∧
    (env.next M).toNat ≤ (env.next m).toNat + (m.getMem (o + 16#64)).toNat * pathCharge regs

theorem charge_step {n k C : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) : (n - k) * C + C = (n - (k - 1)) * C := by
  rw [show n - (k - 1) = (n - k) + 1 by omega, Nat.succ_mul]

theorem charge_le {n k C : Nat} : (n - k) * C ≤ n * C := Nat.mul_le_mul_right _ (Nat.sub_le n k)

set_option rv_sym.heap true in
/-- **The roots' check** with no abort: each path's root within its charge, then `memcmp`. -/
theorem loop3 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needC : Nat} (hnR : 80 + needR ≤ need) (hnC : 80 + needC ≤ need)
    (hro : HoldsT env p L.root.idx needR (Merkle.RootB.PreBP env)
      (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Merkle.RootB.rootBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hmc : HoldsT env p L.memcmp.idx needC (Runtime.MemcmpB.PreBP env)
      (fun r m r' m' => CmpPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hO : OpenT env m o) (hC : Ctx env top regs m)
    (hS : Shaped m o (regs .x16) (m.getMem (o + 16#64)).toNat) (hq : regs .x15 = m.getMem (o + 16#64))
    (hrP : Placed env m (regs .x12) Layouts.Digest.byteSize) (hfit : Fits env merkleBudget regs m)
    (herr : ∀ R M, EInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, DInvB env ret top regs m o R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L3InvB env ret top regs m o k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L3InvB env ret top regs m o) fun k R M hI ih => ?_
  obtain ⟨hI, hheap⟩ := hI
  have hBM := hI.1.2.1
  have hPw : (m.getMem (o + 16#64)).toNat = 0 ∨
      (InWin env (m.getMem (o + 8#64)) (56 * (m.getMem (o + 16#64)).toNat) ∧ (m.getMem (o + 8#64)).toNat % 8 = 0) :=
    hO.ps.imp id fun h => ⟨h.2.2.1, h.1⟩
  have hTl := hC.tT.2.1.lt
  have hTs := hC.tS
  have hOw := hO.w
  have hOl := hO.l
  unfold Env.Live at hOl
  have k8 := keepLow hBM.1 hnx hTs hTl hW (by omega) (a := o + 8#64)
    (by rw [toNat_add_ofNat (by have := hOw.lt; omega)]; omega)
  have k16 := keepLow hBM.1 hnx hTs hTl hW (by omega) (a := o + 16#64)
    (by rw [toNat_add_ofNat (by have := hOw.lt; omega)]; omega)
  have hfit' := hfit
  unfold Fits merkleBudget at hfit'
  rw [hq] at hfit'
  have hle := charge_le (n := (m.getMem (o + 16#64)).toNat) (k := k) (C := pathCharge regs)
  rv_introT hI
  rv_symT hp stop [164, 204] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- every root checked
  · refine hnext _ _ ⟨⟨base_regs hBM, by simp only [Tactic.rf]; exact k8, by simp only [Tactic.rf]; exact k16⟩, ?_⟩
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hI_22] at this; simpa using this
    subst hk0
    simpa using hheap
  -- a path left: its root
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [hI_22, h]; rfl))
    clear hc
    obtain ⟨hPa, hPl, hPw', hPs⟩ := hO.ps.resolve_left (by omega)
    unfold Env.Live at hPl
    have hPlt := hPw'.lt
    have hx : (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * ((m.getMem (o + 16#64)).toNat - k))).toNat =
        (m.getMem (o + 8#64)).toNat + 56 * ((m.getMem (o + 16#64)).toNat - k) := toNat_add_ofNat (by omega)
    have hpm := (hPs _ (by omega : (m.getMem (o + 16#64)).toNat - k < (m.getMem (o + 16#64)).toNat)).keep
      (M := M) (fun c hc => keepLow hBM.1 hnx hTs hTl hW (by omega)
        (by rw [toNat_add_ofNat (by omega), hx]; rcases hc with hc | hc | hc | hc <;> subst hc <;> omega))
      hBM.1.1
    have hlw : M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * ((m.getMem (o + 16#64)).toNat - k)) + 16#64) =
        regs .x16 := by
      rw [keepLow hBM.1 hnx hTs hTl hW (by omega) (by rw [toNat_add_ofNat (by rw [hx]; omega), hx]; omega)]
      exact hS _ (by omega)
    have hnM := hBM.1.1
    have hwR := hC.wR
    have hstp := charge_step (n := (m.getMem (o + 16#64)).toNat) (C := pathCharge regs) hk1 hI_23
    have hle1 := charge_le (n := (m.getMem (o + 16#64)).toNat) (k := k - 1) (C := pathCharge regs)
    rv_symT hp stop [174] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hro]
    · exact hpm.1.leaf
    · simp only [Merkle.RootB.rootBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [hlw]
      unfold pathCharge at hheap hstp hle1
      omega
    have hB1 := baseM_call hBM (by omega) hret1_14 (fun b h => digestOut_low (by omega) hal h) hret1_17 hret1_15
    have hn1 : (env.next m1).toNat ≤ (env.next M).toNat + pathCharge regs := by
      have h := hret1_16
      simp only [Merkle.RootB.rootBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
      rw [hlw] at h
      exact h
    have hrP1 : Placed env m1 (regs .x12) Layouts.Digest.byteSize :=
      hrP.imp (fun h => by have := hBM.1.1; have := hret1_14.1; omega) id
    have hsP : Placed env m1 (top + 18446744073709551536#64) Layouts.Digest.byteSize :=
      Placed.of_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rv_symT hp stop [162, 132] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hmc]
    all_goals have hB2 := baseM_call hB1 (by omega) hret1_14 (fun b h => h.elim) hret1_18 hret1_15
    · refine ih (k - 1) _ _ (by omega) ⟨⟨base_regs hB2, ?_, ?_, ?_, ?_, by omega⟩, ?_⟩
      iterate 2 · rv_closeT
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, hI_22]; simp; omega
      · have := hret1_17
        omega
    · exact herr _ _ (base_regs hB2)

set_option rv_sym.heap true in
/-- After the positions' check: the roots' check when the transcript is checked, else straight to the leaves;
    nothing allocated. -/
theorem mid_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hO : OpenT env m o) (hC : Ctx env top regs m)
    (hL3 : ∀ R M, L3InvB env ret top regs m o (m.getMem (o + 16#64)).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩)
    (hD : ∀ R M, DInvB env ret top regs m o R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L2InvB env ret top regs m o 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hI, hN⟩ := hI
  have hBM := hI.1.2.1
  have hTw := hC.tT.2.1
  rv_introT hI
  rv_symT hp stop [162, 204] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  · exact hD _ _ ⟨⟨base_regs hBM, by rv_closeT, by simp only [Tactic.rf]; exact hI_25⟩, by omega⟩
  · refine hL3 _ _ ⟨⟨base_regs hBM, by rv_closeT, by rv_closeT, ?_, ?_, Nat.le_refl _⟩, by simpa using hN⟩
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf]; exact shl56 hO.b56

/-- The capacity's check passes for fewer than `2^64 / 56` paths. -/
theorem cap_pass {x : Word} (h : 56 * x.toNat < 2 ^ 64) :
    BinOp.ult.eval 0#64 (x >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 4) = 0#64 := by
  have h1 : ¬ BitVec.ult 0#64 (x >>> 60) := by
    simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, decide_eq_true_eq,
      BitVec.toNat_ofNat]
    omega
  have h2 : ¬ BitVec.ult 9223372036854775800#64 (x <<< 4) := by
    simp only [BitVec.ult, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega
  simp only [BinOp.eval, h1, h2]
  decide

set_option rv_sym.heap true in
/-- The leaves' collection with no abort: the capacity's check passes, `alloc` within the budget left. -/
theorem coll_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hO : OpenT env m o)
    (hq : regs .x15 = m.getMem (o + 16#64)) (hfit : Fits env merkleBudget regs m)
    (hL4 : ∀ R M, L4Inv env ret top regs m o (m.getMem (o + 16#64)).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩)
    (hF : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInvB env ret top regs m o R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hI, hheap⟩ := hI
  have hBM := hI.1.2.1
  rv_introT hI
  have hnM := hBM.1.1
  have hb56 := hO.b56
  have hfit' := hfit
  unfold Fits merkleBudget at hfit'
  rw [hq] at hfit'
  unfold pathCharge at hheap
  rv_symT hp stop [274, 288] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hac, hhe]
  -- no paths: the empty vector
  · refine hF _ _ ⟨base_regs hBM, Or.inl rfl, by simp only [Tactic.rf]; simp, by simp only [Tactic.rf]; simp [hc],
      Or.inl (by simp only [Tactic.rf]; simp [hc]), fun j hj => absurd hj (by simp only [Tactic.rf]; simp [hc])⟩
  · exact absurd (cap_ok hc_1).1 (by rw [hc_2]; have := (BitVec.toNat_ne_iff_ne).2 hc; simp at this ⊢; omega)
  · have := (cap_ok hc_1).2; rw [(cap_ok hc_1).1]; omega
  -- `alloc`'s budget: the roots' charges and the block within `merkleBudget`
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [(cap_ok hc_1).1]
    omega
  · exact absurd (by rw [hc]; rfl) hc_2
  -- the buffer allocated: on to the copy
  · obtain ⟨e16, hle⟩ := cap_ok hc_1
    have hB1 := baseM_call hBM (by omega) hret1_14 (fun b h => h.elim) hret1_20 hret1_15
    have hn1 : 1 ≤ (m.getMem (o + 16#64)).toNat := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
    have hnx1 := hret1_14.2.1
    rw [e16] at hret1_18
    refine hL4 _ _ ⟨base_regs hB1, by rv_closeT, by rv_closeT, hn1, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
      fun j hj => absurd hj (by omega)⟩
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; exact hret1_17
    · have := hW.heapEnd_le
      simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_add, e16]; simp; omega
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  -- `alloc`'s null: below `NEXT`, not returned
  · exfalso
    have := hW.next_ge
    have h0 := congrArg BitVec.toNat hc
    rw [show (0#64 : Word).toNat = 0 from rfl] at h0
    omega
  -- the capacity's check fails: not for an opening's paths
  · exact absurd (cap_pass hb56) hc


set_option rv_sym.heap true in
/-- **`Transcript::merkle` returns `MerkleT.PostK`** with no abort. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (MerkleT.tables L)) {need needR needC needA needH : Nat} (hnR : 80 + needR ≤ need)
    (hnC : 80 + needC ≤ need) (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hro : HoldsT env p L.root.idx needR (Merkle.RootB.PreBP env)
      (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Merkle.RootB.rootBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hmc : HoldsT env p L.memcmp.idx needC (Runtime.MemcmpB.PreBP env)
      (fun r m r' m' => CmpPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (PreB env) (PostK env) Merkle.Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸
    ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩,
    ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, hpre_21, hpre_22, ⟨hpre_23, hpre_24⟩, hpre_25, hpre_26,
    hpre_27, hpre_28⟩
  clear hpre_7 hpre_8 hpre_9 hpre_11 hpre_14 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27
    hpre_28
  obtain ⟨hca, hcw, -⟩ : _ ∧ inWindow (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) 8 = true ∧ _ :=
    Hash.KeccakFT.table_range (ws := Gen.Verifier.Transcript.Transcript.Merkle.d_c8_14ca7de5_words)
    hpre_32 hpre_4 (hdata _ (List.mem_cons_self ..)) (by decide) (by decide)
  obtain ⟨-, hbw, -⟩ : _ ∧ inWindow (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo) 64 = true ∧ _ :=
    Hash.KeccakFT.table_range
    (ws := Gen.Verifier.Transcript.Transcript.Merkle.d_c64_b1d69b10_words) hpre_32 hpre_4
    (hdata _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) (by decide)
  have hT := hC.tT
  have hTw := hT.2.1
  have hQ := hT.2.2.2
  have herr := MerkleT.err_ok env p i L hp hk hpre_3 (by omega) hpre_5 hpre_31 hpre_32 hC
  rv_symT hp stop [32, 132] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  · exact herr _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT⟩, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT, by rv_closeT⟩, by rv_closeT⟩
  · have hoff := BitVec.lt_def.1 hc
    rcases hC.oP with h0 | ⟨hPa, hPl, hPw, hPs⟩
    · exact absurd hoff (by omega)
    have hPlt := hPw.lt
    have hy := MerkleT.shl24 (x := m.getMem (regs .x11 + 344#64)) (by omega)
    have hxo : (m.getMem (m.getMem (regs .x11 + 328#64) + 32#64) + (m.getMem (regs .x11 + 344#64) <<< 4 +
        m.getMem (regs .x11 + 344#64) <<< 3)).toNat = (m.getMem (m.getMem (regs .x11 + 328#64) + 32#64)).toNat +
        24 * (m.getMem (regs .x11 + 344#64)).toNat := by
      rw [BitVec.toNat_add, hy]; omega
    clear hc
    have hO := MerkleT.openT_of hPa hPl hPw hPs hoff hy
    rv_symT hp stop [82, 132] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    · exact hcw
    · exact MerkleT.byte_in hbw _
    have hfin := MerkleT.fin_ok env p i L hp hk hpre_3 (by omega) hpre_5 hpre_31 hpre_32 hC
    have h4 := MerkleT.loop4 env p i L hp hpre_3 (by omega) hpre_5 hpre_31 hpre_32 hO hC hfin
    have hD := fun hq => coll_ok env p i L hp hL hnA hnH hac hhe hpre_3 hpre_31 hpre_32 hO hq hpre_30 (h4 _) hfin
    have h2 := fun hS hq => loop2 env p i L hp hpre_3 (by omega) hpre_31 hpre_32 hO hC.wQ herr
      (mid_ok env p i L hp hpre_3 (by omega) hpre_31 hpre_32 hO hC
        (loop3 env p i L hp hL hnR hnC hro hmc hpre_3 hpre_5 hpre_31 hpre_32 hO hC hS hq hpre_29 hpre_30 herr
          (hD hq) _) (hD hq))
    · refine loop1 env p i L hp hpre_3 (by omega) hpre_5 hpre_32 hO hC herr (fun hS hq => h2 hS hq _) _ _ _
        ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, Nat.le_refl _⟩, fun j hj => absurd hj (by omega), ?nx⟩
      case nx =>
        have hlay := env.layout
        rw [Tactic.next_setMem (hTw.ne_next_add (o := 344) (by decide))]
        repeat (rw [Tactic.next_setMem]; rotate_left; exact Tactic.ne_of_toNat (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      all_goals try rv_closeT
      · exact Tactic.frame_out (by rv_closeT) rfl (hTw.ne_next_add (o := 344) (by decide))
      · exact shl56 hO.b56
      · simp only [Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  · exact herr _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT⟩, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT, by rv_closeT⟩, by rv_closeT⟩

/-- **`Transcript::merkle` never aborts where the root is `Placed` and the heap holds its budget**, from `kept` and
    `Merkle.Out`'s frame (`TranscriptAtT.frame`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (MerkleT.tables L)) {need needR needC needA needH : Nat} (hnR : 80 + needR ≤ need)
    (hnC : 80 + needC ≤ need) (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hro : HoldsT env p L.root.idx needR (Merkle.RootB.PreBP env)
      (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Merkle.RootB.rootBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hmc : HoldsT env p L.memcmp.idx needC (Runtime.MemcmpB.PreBP env)
      (fun r m r' m' => CmpPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) : specB env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hdata hnR hnC hnA hnH hro hmc hac hhe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', hV⟩, hc⟩ => by
      have hT := hP.1.frame (he.2 ▸ hP.2.1) hf hn (by omega) (MerkleT.out_miss hP).1 (MerkleT.out_miss hP).2
      exact ⟨⟨ha, hf, hst', hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB`, the stream `Placed` and the queries `Placed`, what `HoldsT.within` asks. -/
def PreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ TranscriptOkB.StreamPlaced env m (regs .x11) ∧
    ((regs .x15).toNat = 0 ∨ Placed env m (regs .x14) (8 * (regs .x15).toNat))

/-- **`Transcript::merkle` never aborts from `PreBP`**: `total`, its precondition strengthened. -/
theorem totalP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (PreBP env) (PostT env) Merkle.Out :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- An allocated window, at a heap end no lower than `NEXT`. -/
theorem inWin_live {m : MachineState} {a hE : Word} {n : Nat} (hw : InWin env a n) (hl : env.Live m a n)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    InWin (env.lowerHeap hE) a n :=
  Runtime.WinB.InWin.lower hw (.inl hl) hn hle

theorem SliceKT.lower {m : MachineState} {s hE : Word} (h : MerkleT.SliceKT env m s)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    MerkleT.SliceKT (env.lowerHeap hE) m s :=
  h.imp id fun ⟨hl, hw, ha⟩ => ⟨hl, inWin_live hw hl hn hle, ha⟩

theorem PathT.lower {m : MachineState} {a hE : Word} (h : MerkleT.PathT env m a)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    MerkleT.PathT (env.lowerHeap hE) m a :=
  ⟨SliceKT.lower h.1 hn hle, h.2.imp id fun ⟨hl, hw⟩ => ⟨hl, inWin_live hw hl hn hle⟩⟩

theorem OpeningsT.lower {m : MachineState} {q hE : Word} (h : MerkleT.OpeningsT env m q)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    MerkleT.OpeningsT (env.lowerHeap hE) m q :=
  h.imp id fun ⟨ha, hl, hw, hs⟩ => ⟨ha, hl, inWin_live hw hl hn hle, fun k hk =>
    (hs k hk).imp id fun ⟨ha', hl', hw', hs'⟩ =>
      ⟨ha', hl', inWin_live hw' hl' hn hle, fun j hj => PathT.lower (hs' j hj) hn hle⟩⟩

/-- `PreBP` at the heap end `hE = NEXT + merkleBudget`: the transcript, its proof and the slot owned, the stream
    `Placed`, the openings allocated, the root and the queries `Placed`. -/
theorem preBP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env) ret top regs m)
    (hle : (env.next m).toNat + merkleBudget regs m = hE.toNat) : PreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hT, hO, hTs, hOp, hw, ha, hos, hA1, hA2, hwR, hQ⟩, hrP, hf⟩, hsp, hqP⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO, hTs, OpeningsT.lower hOp hn hge,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hos, hA1, hA2,
    Runtime.WinB.InWin.lower hwR hrP hn hge, ?_⟩, hrP, ?_⟩, hsp, hqP⟩
  · rcases hQ with h0 | ⟨hqw, hqa⟩
    · exact .inl h0
    · rcases hqP with h0 | hp
      · exact .inl h0
      · exact .inr ⟨Runtime.WinB.InWin.lower hqw hp hn hge, hqa⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

end Rv64mc.Proof.Transcript.MerkleB

/-- info: 'Rv64mc.Proof.Transcript.MerkleB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.MerkleB.total
