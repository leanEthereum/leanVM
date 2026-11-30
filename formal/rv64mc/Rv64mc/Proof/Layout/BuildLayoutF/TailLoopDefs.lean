/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailLoopDefs

  What `build_layout` (function 45)'s placements (labels 338 to 457) carry of the values: `next`'s functional
  contract at a call site (`nxr_sealed`, its precondition `PlacementNextF.ExtraF` from the frame's words by
  `extraF_of`, its outcome `NxV` at the result `s` and the shunt `it`), the kappas and the offsets as `column_kappas`
  and `stack` left them at label 338 (`VD`, read back through `Fr` and `Hi`), and the loop's head with `k` kappas
  done (`PRF`): `BuildLayoutT.PR`'s state, the cursor at kappa `k`, the count `k`, the residual unset (`-1`), and the
  placements so far, the Model's (`mapM` of the first `k`), in the placements' buffer.

  ## Main definitions

  * `FunR`, `NxV`, `VD`, `PRF`

  ## Main results

  * `ks_pos`, `offs_len`, `nxr_sealed`, `extraF_of`, `nxv_of`, `VD.vecAt`, `VD.vecAt'`, `VD.fin`, `VD.kappa`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailMid

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt UsizesAt OptPlacementAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Fr Kb hPl)
open Rv64mc.Proof.Layout.StackF (OptU64At)
open Rv64mc.Proof.Layout.PlacementNextT (IterT OutT)
open Rv64mc.Proof.Layout.PlacementNextF (ExtraF FunF ResF)

variable {env : Env}

/-! ## The kappas and the offsets -/

private theorem fold_len (g : Nat → List Nat) (ops acc : List Nat) :
    acc.length ≤ (ops.foldl (fun acc o => acc ++ g o) acc).length := by
  induction ops generalizing acc with
  | nil => exact Nat.le_refl _
  | cons o ops ih => exact le_trans (by simp) (ih (acc ++ g o))

/-- There are kappas: the five leading ones at least. -/
theorem ks_pos (bc : BytecodeRust) (regs : Reg → Word) (rows : List (BitVec 64)) : 0 < (ksB bc regs rows).length := by
  unfold ksB ksOf
  rw [ColumnKappasVals.columnKappasRust_eq]
  unfold ColumnKappasVals.kapsOf
  exact lt_of_lt_of_le (by simp) (fold_len _ _ _)

/-- `stack`'s offsets, one per kappa. -/
theorem offs_len (ks : List Nat) : (stackRust ks).1.length = ks.length := by
  rw [← StackF.acc_full, StackF.acc_length]

/-! ## `next` at a call site -/

/-- `next`'s functional postcondition and the residual kept, sealed. -/
@[irreducible] def FunR (offs : List (Option (BitVec 64))) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  FunF offs regs m m' ∧ RKeep offs regs m m'

theorem nxr_sealed {p : Lprog (Op Reg) Reg} {j need : Nat} (hnx : NextR env p j need)
    (offs : List (Option (BitVec 64))) :
    HoldsT env p j need (fun r m => PlacementNextT.PreT env r m ∧ ExtraF env offs r m)
      (fun r m r' m' => PlacementNextT.PostT env r m r' m' ∧ FunR offs r m m') OutT AbortStop := by
  refine Isa.TContract.mono (hnx offs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  refine ⟨⟨ha, hf, hst, hP.1.1, ?_⟩, hc⟩
  unfold FunR
  exact ⟨hP.1.2, hP.2⟩

/-- `ExtraF` from the frame's words, for the result `s` and the shunt `it`. -/
theorem extraF_of {offs : List (Option (BitVec 64))} {r : Reg → Word} {M : MachineState} {s it : Word}
    (h10 : r .x10 = s) (h11 : r .x11 = it) (hd : it.toNat + 24 ≤ s.toNat)
    (hr1 : (M.getMem (it + 32#64)).toNat + 8 ≤ it.toNat + 16 ∨ it.toNat + 24 ≤ (M.getMem (it + 32#64)).toNat)
    (hr2 : (M.getMem (it + 32#64)).toNat + 8 ≤ s.toNat ∨ s.toNat + 24 ≤ (M.getMem (it + 32#64)).toNat)
    (hend : (M.getMem (it + 8#64)).toNat ≤ (env.next M).toNat)
    (hv : ∃ q cap, VecAt (ElemsAt 16 OptU64At) M (M.getMem (M.getMem (it + 24#64))) q cap offs) :
    ExtraF env offs r M := by
  unfold ExtraF
  rw [h10, h11]
  exact ⟨hd, hr1, hr2, hend, hv⟩

/-- **`next`'s outcome** at the result `s` and the shunt `it`: at the end tag `2`, the count and the residual kept;
    else the count advanced, `ResF`, and the residual kept unless `Model.placementRust` errs. -/
def NxV (offs : List (Option (BitVec 64))) (s it : Word) (M M' : MachineState) : Prop :=
  (M.getMem it = M.getMem (it + 8#64) → M'.getMem s = 2#64 ∧ M'.getMem (it + 16#64) = M.getMem (it + 16#64) ∧
      M'.getMem (M.getMem (it + 32#64)) = M.getMem (M.getMem (it + 32#64))) ∧
    (M.getMem it ≠ M.getMem (it + 8#64) → M'.getMem (it + 16#64) = M.getMem (it + 16#64) + 1#64 ∧
      ResF offs (M.getMem (M.getMem it)) (M.getMem (it + 16#64)) M' s (M.getMem (it + 32#64)) ∧
      (placementRust offs ((M.getMem (M.getMem it)).toNat, (M.getMem (it + 16#64)).toNat) ≠ none →
        M'.getMem (M.getMem (it + 32#64)) = M.getMem (M.getMem (it + 32#64))))

theorem nxv_of {offs : List (Option (BitVec 64))} {r : Reg → Word} {M M' : MachineState} {s it : Word}
    (h : FunR offs r M M') (h10 : r .x10 = s) (h11 : r .x11 = it) : NxV offs s it M M' := by
  unfold FunR at h
  obtain ⟨hF, hK⟩ := h
  unfold FunF at hF
  unfold RKeep at hK
  rw [h10, h11] at hF
  rw [h11] at hK
  exact ⟨fun hc => ⟨(hF.1 hc).1, (hF.1 hc).2.1, hK (.inl hc)⟩,
    fun hc => ⟨(hF.2 hc).1, (hF.2 hc).2.1, fun hn => hK (.inr hn)⟩⟩

/-! ## The kappas and the offsets at label 338 -/

/-- **The kappas `ks` at `kp` and the offsets at `q`** in `M1`, below `NEXT` there; the offsets' header
    (`sp + 0xb8`) and the slice's end (`sp + 0xe0`) in `ME`. -/
def VD (env : Env) (top : Word) (ks : List Nat) (M1 ME : MachineState) (kp q : Word) (cap : Nat) : Prop :=
  UsizesAt M1 kp ks ∧ kp.toNat + 8 * ks.length ≤ (env.next M1).toNat ∧ 0 < ks.length ∧ (∀ k ∈ ks, k < 2 ^ 64) ∧
    ElemsAt 16 OptU64At M1 q (stackRust ks).1 ∧ q.toNat + 16 * ks.length ≤ (env.next M1).toNat ∧
    ME.getMem (top + 18446744073709551256#64) = BitVec.ofNat 64 cap ∧ ME.getMem (top + 18446744073709551264#64) = q ∧
    ME.getMem (top + 18446744073709551272#64) = BitVec.ofNat 64 ks.length ∧ ks.length ≤ cap ∧ cap < 2 ^ 63 ∧
    ME.getMem (top + 18446744073709551296#64) = kp + BitVec.ofNat 64 (8 * ks.length) ∧
    ME.getMem (top + 18446744073709551312#64) = top + 18446744073709551280#64 ∧
    ME.getMem (top + 18446744073709551280#64) = top + 18446744073709551256#64

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The offsets' vector** at `sp + 0xb8`, through `Fr` and `Hi`. -/
theorem VD.vecAt {ks : List Nat} {M1 ME M : MachineState} {kp q : Word} {cap : Nat} (h : VD env top ks M1 ME kp q cap)
    (hF : Fr env ret top regs m M1 M) (hH : Hi top ME M) (hlim : 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    VecAt (ElemsAt 16 OptU64At) M (top + 18446744073709551256#64) q cap (stackRust ks).1 := by
  obtain ⟨-, -, -, -, he, hq, h0, h8, h16', hle, hcap, -, -, -⟩ := h
  have hk := hF.get.2.2.1
  refine ⟨?_, ?_, ?_, by rw [offs_len]; exact hle, hcap, ?_⟩
  · rw [vecPtr_eq, BitVec.add_assoc, show (18446744073709551256#64 : Word) + 8#64 = 18446744073709551264#64 from rfl,
      hH.get hlim h16 (by decide) (by decide) (by decide) (by decide) (by decide), h8]
  · rw [vecCap_eq, hH.get hlim h16 (by decide) (by decide) (by decide) (by decide) (by decide), h0]
  · rw [vecLen_eq, BitVec.add_assoc, show (18446744073709551256#64 : Word) + 16#64 = 18446744073709551272#64 from rfl,
      hH.get hlim h16 (by decide) (by decide) (by decide) (by decide) (by decide), h16', offs_len]
  · refine StackF.elems_keep he fun b h1 h2 => hk b ?_
    rw [offs_len] at h2; omega

/-- **The offsets' vector** through the shunt's closure environment. -/
theorem VD.vecAt' {ks : List Nat} {M1 ME M : MachineState} {kp q : Word} {cap : Nat}
    (h : VD env top ks M1 ME kp q cap) (hF : Fr env ret top regs m M1 M) (hH : Hi top ME M) (hlim : 544 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) :
    ∃ q cap, VecAt (ElemsAt 16 OptU64At) M (M.getMem (M.getMem (top + 18446744073709551312#64))) q cap
      (stackRust ks).1 := by
  refine ⟨q, cap, ?_⟩
  rw [hH.get hlim h16 (by decide) (by decide) (by decide) (by decide) (by decide), h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hH.get hlim h16 (by decide) (by decide) (by decide) (by decide) (by decide), h.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact h.vecAt hF hH hlim h16

/-- The slice's end, through `Hi`. -/
theorem VD.fin {ks : List Nat} {M1 ME M : MachineState} {kp q : Word} {cap : Nat}
    (h : VD env top ks M1 ME kp q cap) (hH : Hi top ME M) (hlim : 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    M.getMem (top + 18446744073709551296#64) = kp + BitVec.ofNat 64 (8 * ks.length) := by
  rw [hH.get hlim h16 (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact h.2.2.2.2.2.2.2.2.2.2.2.1

/-- **Kappa `k`** at `kp + 8 k`, through `Fr`. -/
theorem VD.kappa {ks : List Nat} {M1 ME M : MachineState} {kp q : Word} {cap : Nat} (h : VD env top ks M1 ME kp q cap)
    (hF : Fr env ret top regs m M1 M) {k : Nat} (hk : k < ks.length) :
    (M.getMem (kp + BitVec.ofNat 64 (8 * k))).toNat = ks[k] := by
  obtain ⟨hu, hb, -, hlt, -⟩ := h
  have hlt' := (env.next M1).isLt
  rw [hF.get.2.2.1 _ (by rw [toNat_add_ofNat (by omega)]; omega)]
  have := hu.2 k (by simpa using hk)
  simp only [List.getElem_map] at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hk))]

/-! ## The loop's head -/

/-- **The placements loop's head** (label 411, pc 822) with `k` kappas done: `BuildLayoutT.PR`'s state (`Fr` from
    label 338's `M1`, the placements' buffer allocated since), `SF`, `XF` at the outer loop's exit `M0`, `x18`,
    `x20`, `x23` as `OkSF` states them, the kappas and offsets (`VD`, `Hi` since the loop's entry `ME`), the cursor
    at `kp + 8 k`, the count `k`, the residual `-1`, and the placements `ps` of the first `k` kappas, the Model's, in
    the buffer. -/
def PRF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl M1 ME kp q cap ps, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    R .x9 = 2#64 ∧ SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M1 ∧
    Fr env ret top regs m M1 M ∧ XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows) ∧
    VecT env M (hPl top) 24 ∧
    ((vecCap M (hPl top)).toNat = 0 ∨ (env.next M1).toNat ≤ (vecPtr M (hPl top)).toNat) ∧
    R .x22 = vecPtr M (hPl top) ∧ R .x21 = vecLen M (hPl top) ∧ R .x8 = BitVec.ofNat 64 (24 * (R .x21).toNat) ∧
    M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64 ∧
    IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64) ∧
    R .x18 = BitVec.ofNat 64 (lbOf bc.len) ∧ R .x20 = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps ∧
    R .x23 = BitVec.ofNat 64 (stackRust (ksB bc regs rows)).2 ∧
    VD env top (ksB bc regs rows) M1 ME kp q cap ∧ Hi top ME M ∧ k ≤ (ksB bc regs rows).length ∧
    M.getMem (top + 18446744073709551288#64) = kp + BitVec.ofNat 64 (8 * k) ∧
    M.getMem (top + 18446744073709551304#64) = BitVec.ofNat 64 k ∧
    M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64 ∧
    ((ksB bc regs rows).zipIdx.take k).mapM (placementRust (stackRust (ksB bc regs rows)).1) = some ps ∧
    ps.length = k ∧ (R .x21).toNat = k ∧ ArrayAt 24 OptPlacementAt M (R .x22) ps

end Rv64mc.Proof.Layout.BuildLayoutF
