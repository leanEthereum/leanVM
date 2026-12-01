/-
  Rv64mc.Proof.Whir.SubspaceNewB

  `<verifier::whir::Subspace>::new(log_n)` never aborts where the heap at entry holds `snBudget` (`specB`):
  `SubspaceNewT`'s contract with no stopping set under `PreB`. `subspace_roots` takes its `srBudget`
  (`SubspaceRootsB`), the inverses' block of `n = log_n + 1` words `8 n + 7`, its `reserve(n)` (the room is there) at
  most its stated `24 n + 71`. The parts after `reserve` allocate nothing and are `SubspaceNewT`'s (`loop`,
  `fin_ok`); the entry (`total`) and `mid` are restated with the callees' heap use.

  ## Main definitions

  * `snBudget`, `PreB`, `specB`

  ## Main results

  * `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.SubspaceNewT
import Rv64mc.Proof.Whir.SubspaceRootsB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Whir.SubspaceNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3 ovf)
open Rv64mc.Proof.Whir.SubspaceNewT
open Rv64mc.Gen.Verifier.Whir.Subspace.New (Link tmpl)

/-- `Subspace::new`'s heap: `subspace_roots`', the inverses' block and its `reserve`, `n = log_n + 1`. -/
def snBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  SubspaceRootsB.srBudget regs m + 32 * ((regs .x11).toNat + 1) + 78

/-- The precondition with no abort: `PreT`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env snBudget regs m

/-- **`Subspace::new` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Subspace.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **After `subspace_roots`, with no abort**: `mid`, the inverses' block under `Fits`, `reserve` with its heap use,
    the size check passed by `Fits`. -/
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR : Nat} (hnA : 112 + needA ≤ need) (hnH : 112 + needH ≤ need) (hnR : 112 + needR ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : (env.next m).toNat + snBudget regs m ≤ env.heapEnd.toNat)
    (hl : ∀ q R M, LInv env ret top regs m q ((regs .x11).toNat + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv env ret top regs m R M →
      (env.next M).toNat ≤ (env.next m).toNat + SubspaceRootsB.srBudget regs m →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  have hf : (env.next m).toNat + snBudget regs m ≤ env.heapEnd.toNat := hfit
  unfold snBudget at hf
  have hlay := env.layout
  obtain ⟨-, -, -, hM, hR⟩ := id hI
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := id hR
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hHE := hW.heapEnd_le
  have hge := hW.next_ge
  have hnM := hM.next_le
  rv_introT hI
  rv_symT hp stop [104, 118] with [hL, hlim] using [hal, hhe, hres]
  all_goals
    have h3 : (M.getMem (top + 18446744073709551528#64) <<< 3).toNat = 8 * (M.getMem
      (top + 18446744073709551528#64)).toNat := shl3 (by omega)
  -- `n = 0`, `n * 8 = 0`, `n` words past `2^63` bytes: refuted
  all_goals
    try first
    | (have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega)
    | (have := congrArg BitVec.toNat hc_1; simp only [BitVec.toNat_ofNat] at this; omega)
    | (have := congrArg BitVec.toNat hc_2; simp only [BitVec.toNat_ofNat] at this; omega)
  -- the inverses' block: its bytes, its `Fits`
  · unfold Fits allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h3]
    unfold SubspaceRootsB.srBudget at hN hf
    omega
  rotate_right
  -- `n` words' size check fails: refuted by `Fits`
  · intro _ _ _ _ _ _
    exfalso
    unfold SubspaceRootsB.srBudget SubspaceRootsB.srTotal SubspaceRootsB.srA at hf
    exact hc (SubspaceRootsB.ovf_ok (by omega))
  all_goals
    obtain ⟨hM2, hR2, hn2, rd2⟩ := call_ok hlim hM hR hret2_14 keep2_1 hret2_20 hret2_15
    obtain ⟨hM2', hR2', s1, s2, s3, sn, s520⟩ := hdr_stores (c := M.getMem (top + 18446744073709551528#64))
      (q := r2 .x10) hlim hM2 hR2
    obtain ⟨bc, bp, -, -, -⟩ := hdrI top M
  -- `reserve(n)`'s precondition
  · rw [bc, bp, s1, s2]; exact .inr (by unfold Env.Live; rw [sn]; omega)
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc, s1]; omega
  · rw [bc, bp, s1, s2]; exact .inr ⟨by omega, by unfold Env.Live; rw [sn]; omega, hret2_17⟩
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc, s1]; omega
  · have h19 := hret2_19
    unfold allocBudget at h19
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h3] at h19
    unfold reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdrI top _).2.2.1, (hdrI top _).2.2.2.2, s1,
      s3, BitVec.toNat_ofNat]
    unfold SubspaceRootsB.srBudget at hN hf
    omega
  -- the loop's head
  · obtain ⟨hM3, hR3, hn3, g536, g544, g552, g520⟩ := res_ok (k := (M.getMem (top + 18446744073709551528#64)).toNat)
      hlim hM2' hR2' hret3_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep3_1 hret3_27 hret3_15 hret3_16 hret3_17 (by rw [s1, s3]; simp)
    rw [sn] at hn3
    rw [g552, s3, g544, s2]
    refine hl (r2 .x10) _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _, ?_,
      by rw [g544, s2], ⟨by omega, by omega, by omega, hret2_17⟩, hM3, hR3⟩
    all_goals try simp only [Tactic.rf]
    · omega
    · rw [BitVec.add_zero]; omega
    · rw [g520, s520, rd2 _ (by tn)]
    · rw [g520, s520, rd2 _ (by tn), BitVec.toNat_add, h3]; omega
    · rw [BitVec.zero_shiftLeft, BitVec.add_zero]
    · rw [g536, s1]; omega

set_option rv_sym.heap true in
/-- **`Subspace::new` never aborts where the heap holds `snBudget`**: the prologue, `subspace_roots` with its heap
    use, then `midB`, the loop and the exit. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA needH needR needI : Nat} (hnS : 112 + needS ≤ need) (hnA : 112 + needA ≤ need)
    (hnH : 112 + needH ≤ need) (hnR : 112 + needR ≤ need) (hnI : 112 + needI ≤ need)
    (hroots : HoldsT env p L.subspaceRoots.idx needS (SubspaceRootsB.PreB env)
      (fun regs m r' m' => SubspaceRootsT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SubspaceRootsB.srBudget regs m) (SretOut Layouts.Vec.byteSize))
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hinv : Field.KInvT.specT env p L.inv.idx needI) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 112 ≤ top.toNat)]
  have hfin := fin_ok env p i L hp (by omega : 112 ≤ need) hk hpre_3 hpre_11 hpre_12 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hmid := midB env p i L hp hL hnA hnH hnR hal hhe hres hpre_3 hpre_11 hpre_12 hpre_10
    fun q => loop env p i L hp hL hnI hinv hpre_3 hpre_11 hpre_12 (hfin q) _
  have hf : (env.next m).toNat + snBudget regs m ≤ env.heapEnd.toNat := hpre_10
  unfold snBudget SubspaceRootsB.srBudget at hf
  clear hfin
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  rv_symT hp stop [24] with [hL, hlim] using [hroots]
  -- `subspace_roots`' `Fits`
  · unfold Fits SubspaceRootsB.srBudget SubspaceRootsB.srTotal SubspaceRootsB.srA
    unfold SubspaceRootsB.srTotal SubspaceRootsB.srA at hf
    simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Lprog.updReg_apply, Tactic.rf,
      reduceCtorEq, ↓reduceIte, Env.next_setMem_stack]
    omega
  have hlay := env.layout
  have e512 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
  obtain ⟨bc, bp, bC, bP, bL⟩ := hdrR top m1
  rw [bc, bp] at hret1_19
  rw [bc] at hret1_20
  rw [bC, bL] at hret1_21
  rw [bL] at hret1_22
  rw [bC, bP] at hret1_23
  unfold Env.Live at hret1_19
  refine hmid _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, roots_ok hlim
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT) hret1_14 (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      omega) keep1_1 hret1_25 hret1_15, hret1_22, by omega, hret1_20, ?_⟩ ?_
  rcases hret1_19 with h | ⟨h1, h2, h3⟩
  · omega
  rcases hret1_23 with h0 | h0
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  · exact ⟨h0, h1, by omega, h3⟩
  · have h24 := hret1_24
    unfold SubspaceRootsB.srBudget at h24 ⊢
    exact h24

/-- `PreB` at the heap end `hE = NEXT + snBudget`: the slot `Owned` (below `NEXT` or above the stack pointer), so
    `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + snBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ho⟩, ?_⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`Subspace::new`'s heap use**: `NEXT` at most `snBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + snBudget regs m)
      (SretOut Layouts.Subspace.byteSize) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.SubspaceNewB

/-- info: 'Rv64mc.Proof.Whir.SubspaceNewB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceNewB.total
