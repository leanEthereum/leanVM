/-
  Rv64mc.Proof.Layout.FlushesKeccakB

  `flushes_keccak` (187) never aborts where the heap at entry holds `kT bcK`: its functional contract
  (`FlushesKeccakF.SpecF`) with no stopping set, under `Fits`. The budget is a constant (`FlushesKeccakBudB`): before
  the loops `state_step` (`946`, `self` empty), `alloc` (`295`), `reserve` (`1063`), twelve `col`s and `bytecode`
  (`preT bcK`); then each of the `26` cells (`passT`).

  **The contract is vacuous** (`preB_false`): each cell's `pair` charge is bounded by `pb` of all the heap used so
  far, so the budget at least multiplies by `7` per cell and `kT bcK` exceeds `2 ^ 64` (`kT_big`). The parts are
  what a usable contract re-runs once `self`'s capacities are bounded by its lengths, which makes `pair`'s charge at
  each cell a constant.

  The proof is `FlushesKeccakF`'s run over the callees' no-abort contracts: `state_step` with its value at `{}`
  (`FlushesSetB.SSPreB`, `SSPostB`), `alloc` by `AllocW` (its null result refuted: it is at least `NEXT`), then
  `FlushesKeccakPushB`, `FlushesKeccakBcB`, the outer prefix and the inner loop's body (`FlushesKeccakBodyB`,
  `FlushesKeccakStepB`), the outer test (`pTB`), the loops by `Total.loop` carrying `NEXT` at most `passT U j k` above
  the entry's (`innerB`, `outerB`), and the return as `FlushesKeccakF.finF`. The parts are stated over `bc` and `U`, so
  that no proof compares closed sums.

  ## Main definitions

  * `PreB`, `SpecB`, `PreBS`

  ## Main results

  * `preB_false`, `ssPreB_ofK`, `ss_nextK`, `pTB`, `innerB`, `outerB`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.FlushesKeccakStepB
import Rv64mc.Proof.Layout.FlushesKeccakF

namespace Rv64mc.Proof.Layout.FlushesKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call)
open Rv64mc.Proof.Layout.FlushesSetT (PreT OutT)
open Rv64mc.Proof.Layout.FlushesSetB (ProdAB SSPreB SSPostB BCPreB BCPostB)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakT
open Rv64mc.Proof.Layout.FlushesKeccakStepT (FPost)
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakBcF
open Rv64mc.Proof.Layout.FlushesKeccakBodyF
open Rv64mc.Proof.Layout.FlushesKeccakF
open Rv64mc.Proof.Layout.FlushesKeccakBudB
open Rv64mc.Proof.Layout.FlushesKeccakPushB
open Rv64mc.Proof.Layout.FlushesKeccakBcB
open Rv64mc.Proof.Layout.FlushesKeccakBodyB
open Rv64mc.Proof.Layout.FlushesKeccakStepB
open Rv64mc.Proof.Layout.BytecodeB (ColAB)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- **The precondition with no abort**: `PreT`, and the heap at entry holding `kT bcK`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => kT bcK) regs m

/-- **`flushes_keccak` with no abort**, returning `Model.flushesKeccakRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) OutT

/-- **`PreB` holds nowhere**: `kT bcK` exceeds every heap (`kT_big`), so `SpecB` is vacuous. `pair`'s charge at
    each of the `26` cells is bounded by all the heap used so far, which compounds; a usable budget needs `self`'s
    capacities bounded by its lengths. -/
theorem preB_false {regs : Reg → Word} {m : MachineState} : ¬ PreB env regs m := by
  rintro ⟨-, hf⟩
  have hf' : (env.next m).toNat + kT bcK ≤ env.heapEnd.toNat := hf
  have h := kT_big bcK
  have hE := env.heapEnd.isLt
  generalize kT bcK = K at h hf'
  omega

/-- `state_step`'s no-abort precondition at the entry: its functional one and `Fits`. -/
theorem ssPreB_ofK {R : Reg → Word} {M : MachineState} (h : SSPre env R M)
    (hf : (env.next M).toNat + StateStepB.ssBudget R M ≤ env.heapEnd.toNat) : SSPreB env R M := by
  unfold SSPre StateStepF.PreF at h
  unfold SSPreB StateStepB.PreB Fits
  exact ⟨⟨h.1, hf⟩, h.2⟩

/-- **`state_step`'s budget at the entry**: `self` empty, so at most `946`. -/
theorem ss_nextK {n0 n p : Nat} (hn : n = n0) (hp : p + 6 * n0 ≤ 6 * n + 446) : 124 + (376 + p) ≤ 946 := by omega

/-- **`NEXT` after `state_step`** at the entry: at most `946` above it. -/
theorem ss_postK {R r1 : Reg → Word} {m M M1 : MachineState} {a : Word} {N : Nat} (h : SSPostB env R M r1 M1)
    (hK : KInv env m a N M) (hn : (env.next M).toNat = (env.next m).toNat) (r10 : R .x10 = a) :
    (env.next M1).toNat ≤ (env.next m).toNat + 946 := by
  unfold SSPostB StateStepB.ssBudget StateDerivedB.sdBudget at h
  have := pair_leK hK (Nat.le_of_eq hn.symm) r10
  have := h.1.2
  omega

/-- **`state_step`'s `Fits`** at the entry. -/
theorem ssFitK {n0 n p bc E : Nat} (hn : n = n0) (hp : p + 6 * n0 ≤ 6 * n + 446) (hE : n0 + kT bc ≤ E) :
    n + (124 + (376 + p)) ≤ E := fitPre (c := 0) (by omega) (by have := ss_nextK hn hp; omega) hE

set_option rv_sym.heap true in
/-- **The outer test** (labels 214 to 218, pc 429) with no abort: `FlushesKeccakF.pTF`, pass `0`'s end the
    heap pass `1` starts from (`passT_one`). -/
theorem pTB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {D : Word} {j U : Nat} (hj : j ≤ 1)
    (hfin : ∀ R M, R .x2 = top + 18446744073709550368#64 → FK env top ret regs m M →
      M.getMem (top + 18446744073709550384#64) = regs .x10 → SelfIn env top M (flC 1 13) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 677, ret, top⟩ :: rest, R, M⟩)
    (h439 : j = 0 → ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 1#64 → R .x13 = 1#64 →
      R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 → OMemF env top ret regs m D 1 M →
      (env.next M).toNat ≤ (env.next m).toNat + passT U 1 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
      IMemF env top ret regs m D j 13 M → (env.next M).toNat ≤ (env.next m).toNat + passT U j 13 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r22 r27 hI hN
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hjw := hI.1.2
  replace hI : True → IMemF env top ret regs m D j 13 M := fun _ => hI
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + passT U j 13 := fun _ => hN
  have hR := And.intro r2 (And.intro r22 r27)
  rv_introT hR
  have htl := hW.top_le
  have a1216 := top_sub (top := top) (c := 18446744073709550400#64) (k := 1216) rfl (by omega)
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  all_goals
    rv_symT hp stop [439, 677]
    all_goals first
      | omega
      | exact absurd (by rw [hjw] at hc; exact hc) (by decide)
      | exact h439 rfl _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
          (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27])
          ⟨(hI trivial).1.1, (hI trivial).2.2.1, (hI trivial).2.2.2⟩ (by rw [passT_one]; exact hN trivial)
      | exact hfin _ _ (by rw [Tactic.rf_get_x2]) (hI trivial).1.1.1 (hI trivial).1.1.2.1 (hI trivial).2.2.1

/-- **The inner loop** of pass `j` with no abort, by `Total.loop` at pc 517 over the cells left. -/
theorem innerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needL needP needI needM : Nat} (hnL : 1248 + needL ≤ need) (hnP : 1248 + needP ≤ need)
    (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPreB env) (LLPostB env) SumArr3T.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmi : ∀ k, HoldsT env p L.memoryIf.idx needI (MIPreB env k) (MIPostB env k) PairT.OutT)
    (hm : ∀ j k, HoldsT env p L.memory.idx needM (MPreB env j k) (MPostB env j k) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {j U : Nat} (hj : j ≤ 1) (hfit : (env.next m).toNat + passT U 1 13 ≤ env.heapEnd.toNat)
    (h429 : ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 →
      R .x27 = top + 18446744073709551416#64 →
      IMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j 13 M →
      (env.next M).toNat ≤ (env.next m).toNat + passT U j 13 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, n < 13 ∧ IRegsF top (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j (12 - n) R ∧ R .x22 = 13#64 ∧
      IMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j (12 - n) M ∧
      (env.next M).toNat ≤ (env.next m).toNat + passT U j (12 - n) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun n R M hI ih => ?_
  obtain ⟨hn, hR, r22, hI, hN⟩ := hI
  have hk13 : 12 - n < 13 := by omega
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have NC : NContB env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j (12 - n) U :=
    ⟨fun hk1 R' M' hR' r22' hI' hN' => by
      have e : 12 - (n - 1) = 12 - n + 1 := by omega
      exact ih (n - 1) R' M' (by omega) ⟨by omega, by rwa [e], r22', by rwa [e], by rwa [e]⟩, h429⟩
  exact pB1B hp hL hnL hll hneed hW h16 hk13 hj hfit (pB2B hp hL hnL hll hneed hW h16 hk13 hj hfit
    (pB3B hp hD hlim hW h16 hj hk13 (pMIB hp hL hnP hnI hprod hmi hneed hW h16 hk13 hj hfit NC)
      (pMB hp hL hnP hnM hprod hm hneed hW h16 hk13 hj hfit NC))) R M hR r22 hI hN

/-- **The outer loop** with no abort, by `Total.loop` at pc 439 over the passes left. -/
theorem outerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needL needP needI needM : Nat} (hnL : 1248 + needL ≤ need) (hnP : 1248 + needP ≤ need)
    (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPreB env) (LLPostB env) SumArr3T.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmi : ∀ k, HoldsT env p L.memoryIf.idx needI (MIPreB env k) (MIPostB env k) PairT.OutT)
    (hm : ∀ j k, HoldsT env p L.memory.idx needM (MPreB env j k) (MPostB env j k) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) {U : Nat}
    (hfit : (env.next m).toNat + passT U 1 13 ≤ env.heapEnd.toNat) :
    ∀ n R M, n ≤ 1 ∧ R .x2 = top + 18446744073709550368#64 ∧ R .x10 = BitVec.ofNat 64 (1 - n) ∧
      R .x13 = BitVec.ofNat 64 (1 - n) ∧ R .x22 = 13#64 ∧ R .x27 = top + 18446744073709551416#64 ∧
      OMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) (1 - n) M ∧
      (env.next M).toNat ≤ (env.next m).toNat + passT U (1 - n) 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun n R M hI ih => ?_
  obtain ⟨hn, r2, r10, r13, r22, r27, hO, hN⟩ := hI
  have h439 : 1 - n = 0 → ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 1#64 →
      R .x13 = 1#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
      OMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) 1 M →
      (env.next M).toNat ≤ (env.next m).toNat + passT U 1 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := fun h0 R' M' a b c d e f g => by
    have hn1 : n = 1 := by omega
    subst hn1
    exact ih 0 R' M' (by omega) ⟨by omega, a, b, c, d, e, f, g⟩
  exact pOB hp hW hlim h16 (by omega) (fun R M hR r22 hI hN' => innerB hp hL hD hnL hnP hnI hnM hll hprod hmi hm
    hneed hW h16 (by omega) hfit (pTB hp hW hlim h16 (by omega) (finF hp hk hW h16 hlim hpre h2) h439) 12 R M
    ⟨by omega, hR, r22, hI, hN'⟩) R M r2 r10 r13 r22 r27 hO hN

/-- The no-abort precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
/-- **`flushes_keccak` never aborts** where the heap holds `kT bcK`, and returns `Model.flushesKeccakRust`, with 1248
    bytes of stack beyond its callees', given its static table's words. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needS needA needH needR needC needB needL needP needI needM : Nat} (hnS : 1248 + needS ≤ need)
    (hnA : 1248 + needA ≤ need) (hnH : 1248 + needH ≤ need) (hnR : 1248 + needR ≤ need)
    (hnC : 1248 + needC ≤ need) (hnB : 1248 + needB ≤ need) (hnL : 1248 + needL ≤ need)
    (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hss : HoldsT env p L.stateStep.idx needS (SSPreB env) (SSPostB env) PairT.OutT)
    (hal : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 24 p L.reserve.idx needR)
    (hcol : ColAB env p L.col.idx needC)
    (hbc : ∀ fl ops, HoldsT env p L.bytecode.idx needB (BytecodeB.PreB env fl ops)
      (fun regs m r' m' => BytecodeF.PostF env fl ops regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BytecodeB.bcBudget ops regs m) PairT.OutT)
    (hcl : ∀ odd, HoldsT env p L.keccakCellLanes.idx 0 (KeccakCellLanesB.PreBP env odd)
      (fun r m r' m' => KeccakCellLanesW.PostF odd r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      KeccakCellLanesT.CellOut)
    (hll : HoldsT env p L.layoutLimb.idx needL (LayoutLimbB.PreB env)
      (fun regs m r' m' => LayoutLimbF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + LayoutLimbB.limbBudget regs m) SumArr3T.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmi : ∀ fl flag addr c vals, HoldsT env p L.memoryIf.idx needI (MemoryIfB.PreB env fl flag addr c vals)
      (fun regs m r' m' => MemoryIfF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryIfB.miBudget flag addr c vals regs m) PairT.OutT)
    (hm : ∀ fl addr c vals, HoldsT env p L.memory.idx needM (MemoryB.PreB env fl addr c vals)
      (fun regs m r' m' => MemoryF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget addr c vals regs m) PairT.OutT) :
    SpecB env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    rw [BytecodeB.fitsS_eq]; exact hal
  have hres' : HoldsT env p L.reserve.idx needR (RPreB env) (RPostB env) GrowOut := by
    unfold RPreB RPostB; exact hres
  have hbc' : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT := by
    unfold BCPreB BCPostB; exact hbc _ _
  have hcl' := cl_specB hcl
  have hll' : HoldsT env p L.layoutLimb.idx needL (LLPreB env) (LLPostB env) SumArr3T.OutT := by
    unfold LLPreB LLPostB; exact hll
  have hmi' : ∀ k, HoldsT env p L.memoryIf.idx needI (MIPreB env k) (MIPostB env k) PairT.OutT := by
    unfold MIPreB MIPostB; exact fun k => hmi _ _ _ _ _
  have hm' : ∀ j k, HoldsT env p L.memory.idx needM (MPreB env j k) (MPostB env j k) PairT.OutT := by
    unfold MPreB MPostB; exact fun j k => hm _ _ _ _
  suffices h : HoldsT env p i need (PreBS env) (PostF env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [59] with [hL, hnS, hnA, hnH] using [hss, hal', hhe]
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hfit : (env.next m).toNat + kT bcK ≤ env.heapEnd.toNat := hPB.2
    have hP : PreT env regs m := hPB.1
    clear hPB
    have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
    obtain ⟨M0, S0, N0, K0⟩ := ent_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_7 hpre_4 hpre_5
    have htl := hpre_8.top_le
    have e0 : (env.next (ent m top ret regs)).toNat = (env.next m).toNat := by rw [N0]
    have hm0 : (env.next m).toNat ≤ (env.next (ent m top ret regs)).toNat := Nat.le_of_eq e0.symm
  · exact ssPreB_ofK (ss_preF hpre_8 hlim hpre_7 K0 rfl rfl) (ssFitK e0 (pair_leK K0 hm0 rfl) hfit)
  · have N1 := ss_postK hret1_16 K0 e0 rfl
    rw [BytecodeB.fitsS_eq]
    simp only [Fits, Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    exact fitPre N1 (by omega) hfit
  have N1 := ss_postK hret1_16 K0 e0 rfl
  have hv := hret1_16
  unfold SSPostB at hv
  obtain ⟨⟨hp1, -⟩, hp2, -⟩ := hv
  obtain ⟨M1, S1, K1⟩ := ss_ok hpre_8 hlim M0 S0 K0 rfl hret1_14 hret1_15 (by unfold FPost; exact hp1) hret1_17
  have fl1 : FlIn env (env.next m1).toNat m1 (top + 18446744073709550416#64) fl0 :=
    FlIn.of hp2 K1.1.1 K1.1.2.1
  have A2 := al_ok hpre_8 hlim hpre_7 M1 S1 K1 hret2_14 hret2_15 hret2_20 hret2_16 hret2_17 hret2_18
  have fl2 : FlIn env (env.next m1).toNat m2 (top + 18446744073709550416#64) fl0 := by
    have hlay := env.layout
    have e := top_sub (top := top) (c := 18446744073709550416#64) (k := 1200) rfl (by omega)
    have e2 := top_sub (top := top) (c := 18446744073709550368#64) (k := 1248) rfl (by omega)
    exact fl1.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have N2 := hret2_19
  simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
    BitVec.toNat_ofNat] at N2
  have hO : OContB env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) (preT bcK) :=
    fun R M r2 r10 r13 r22 r27 hO hN => outerB hp hL hD hnL hnP hnI hnM hll' hprod hmi' hm' hk hpre_3 hpre_8
      hpre_7 hP hpre_2 hfit 1 R M ⟨le_refl _, r2, r10, r13, r22, r27, hO, by rw [passT_zero]; exact hN⟩
  exact pResB hp hL hnR hres' hpre_3 hpre_8 hpre_7 hfit
    (push0B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <| push1B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <|
      push2B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <| push3B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <|
      push4B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <| push5B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <|
      push6B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <| push7B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <|
      push8B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <| push9B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <|
      push10B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <| push11B hp hL hnC hcol hpre_3 hpre_8 hpre_7 hfit <|
      pBCB hp hL hnB hbc' hcl' hpre_3 hpre_8 hpre_7 rfl hfit hO)
    _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) A2 fl2 (by omega)

/-- **`PreB` at the heap end `NEXT + kT bcK`**: `PreT` reads no heap. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + kT bcK = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hP, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + kT bcK ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := hle ▸ hf'
  refine ⟨hP, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`flushes_keccak`'s heap use**: `NEXT` at most `kT bcK` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostF env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + kT bcK) OutT :=
  HoldsT.within (Pre := fun e => PreB e) (B := fun _ _ => kT bcK) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FlushesKeccakB

/-- info: 'Rv64mc.Proof.Layout.FlushesKeccakB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesKeccakB.totalB

/-- info: 'Rv64mc.Proof.Layout.FlushesKeccakB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesKeccakB.within

/-- info: 'Rv64mc.Proof.Layout.FlushesKeccakB.preB_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesKeccakB.preB_false
