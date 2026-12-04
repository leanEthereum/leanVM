/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RunHead

  **`table_sumcheck` from its entry, its `Err` exit after `sumcheck` closed** (labels 0 to 137, 1515 to 1535):
  `TableSumcheckPre` unpacked for `front_call`, then on `sumcheck`'s `none` `call_err` to `TableSumcheckPost`; the
  `some` case is a continuation (`call_ok` enters it).

  ## Main results

  * `run_head`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrExit

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **From the entry, with `TableSumcheckPre`**: `front_call`, then `call_err` when `sumcheck`'s run is `none`,
returning with `TableSumcheckPost`; when it is `some ((ch, c), t₁)`, the continuation `hOk` at label 93 with
`front_call`'s facts (the memory `M0` before the call, `M'` after). -/
theorem run_head (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8 : L.d_c48_17b0761f_at8.addr = 0xa0002010#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {needS nD : Nat} (hSC : SumcheckC env p L.sumcheck.idx needS)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) {regs : Reg → Word} {m : MachineState}
    (hW : WindowsH env top m) (hroomS : env.stackLimit.toNat + 0x240 + needS ≤ top.toNat)
    (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hx2 : regs .x2 = top)
    (hx1 : regs .x1 = ret) {live : List Hole} {τ D : Nat} {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hτ : g.list.hi ≤ τ) (hst : env.Static m) {tables : List Model.TableRust} {heights : List Nat}
    {busForms : List (List Form)} {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hP : TableSumcheckPre env tables heights busForms cps fps eqp target t bs live [] τ regs m)
    (hdat : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc τ (alignSize (24 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopS : ∀ τ' fr st r' m', (maxHeight heights = 0 → τ' = τ) →
      (0 < maxHeight heights → τ' = τ + alignSize (24 * maxHeight heights)) →
      r' .x10 = 2 ∧ (¬ Room env.alloc τ' (sumcheckP 4 (maxHeight heights)) ∨
        sumcheckFail 4 (List.replicate (maxHeight heights) none) ([], target) t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hOk : ∀ r' M0 M' (lv lv' : List Hole) (g' : LHeap) (τ' : Nat) (q : Word) (ch : List E) (c : E)
      (t₁ : Model.TState),
      r' .x2 = top + 18446744073709551040#64 → r' .x8 = regs .x14 <<< 3 →
      r' .x18 = BitVec.ofNat 64 (maxHeight heights) → r' .x21 = regs .x16 → r' .x22 = regs .x14 → r' .x26 = q →
      Mx env (fun _ => False) live lv τ' top ret regs m M0 →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 128 →
        M0.getMem y = (mem1 m top ret regs).getMem y) →
      (maxHeight heights = 0 → lv = live ∧ τ' = τ ∧ q = 8#64) →
      (0 < maxHeight heights → lv = ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ :: live ∧
        τ' = τ + alignSize (24 * maxHeight heights) ∧ q.toNat % 8 = 0 ∧ env.alloc.bottom ≤ q.toNat ∧
        q.toNat + alignSize (24 * maxHeight heights) ≤ env.alloc.top) →
      FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trAddr regs m).toNat ≤ a.toNat ∧ a.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize)
        M0 M' →
      AllocAt env.alloc M' g' lv' → PostRel lv [] τ' (allocP (GenF.Layouts.E.byteSize * maxHeight heights)) lv' →
      env.Static M' → M'.code = M0.code →
      (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁) →
      ScPost env t bs target (List.replicate (maxHeight heights) none) (top + 18446744073709551448#64)
        (trAddr regs m) lv lv' M0 M' →
      At p i Q ret top rest 186 r' M') :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨-, h32, hpre, -, -, -, -, -, hU, hK, -, -, -, -, -, -, -, -, -, -, -, htg, -, -, -, hob, -⟩ := hP
  rw [hx2] at h32 hpre hU hK
  have htr : m.getMem (top + 24#64) = trAddr regs m := by rw [trAddr, arg, hx2]
  have hc : (m.getMem (top + 8#64), m.getMem (top + 16#64)) = Model.limbs target := by
    rw [← htg, arg, arg, hx2]
  simp only [GenF.Layouts.OptionE.byteSize] at hob
  refine front_call hp hL hae hDA hF hH hSC hW hroomS h16 h32 hx2 hx1 hA hτ hst hU hK (by omega) hdat hpre htr
    (congrArg Prod.fst hc) (congrArg Prod.snd hc) hstop hstopS
    fun r' M0 M' lv lv' g' τ' q e2 e8 e18 e21 e22 e26 hM hfr0 h0 hpos hfr hA' hPR hs hcd hpost => ?_
  rcases hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t with _ | ⟨⟨ch, c⟩, t₁⟩
  · exact call_err hp hL hae hDA14 hDA8 hDe hroomD h16 hx2 hpre rfl rfl (by omega) hk e2 e18 e26 hM hfr0
      (fun h => (h0 h).1) (fun h => (hpos h).1) hfr hA' hs hcd hrun hpost
  · exact hOk r' M0 M' lv lv' g' τ' q ch c t₁ e2 e8 e18 e21 e22 e26 hM hfr0 h0 hpos hfr hA' hPR hs hcd hrun hpost

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.run_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_head

end Rv64mc.ProofF.Bus.TableSumcheck
