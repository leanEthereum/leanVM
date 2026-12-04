/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkTerm

  **`table_sumcheck` from `sumcheck`'s `Ok` to the epilogue** (labels 93 to 1520 with at least one table,
  `campaign/faithful/maps/table_sumcheck.md`): `ok_mid`'s continuation at label 1063 run through `mid_term`, the
  transcript after `sumcheck` and the challenges' count read from its post, the proof's address `hq0` kept to the call.

  ## Main results

  * `bud_le`, `ok_term`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkMid
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.MidTerm

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Shared.Contracts (DotC ClmulC ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The terminal's budget from the entry's**: the reversed point, the weights, the rows' buffer, the rows and the
terminal on top of `sumcheck`'s top `hi` are within `tableSumcheckP`, for `hi` within `vec![None; n]` and
`sumcheck`'s peak. -/
theorem bud_le {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)} {τ0 τ2 hi : Nat}
    (hT0 : 0 < tables.length)
    (hg : hi ≤ τ0 + allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) + sumcheckP 4 (maxHeight heights))
    (hτ0 : maxHeight heights = 0 → τ2 = hi)
    (hτp : 0 < maxHeight heights → τ2 = hi + alignSize (16 * maxHeight heights)) :
    τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) + ((tables.zip heights).map rcost).sum +
      ((tables.zip busForms).map tcostT).sum ≤ τ0 + tableSumcheckP tables heights busForms := by
  have eT : allocP (GenF.Layouts.E.byteSize * tables.length) = alignSize (16 * tables.length) := by
    simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
  have eV : allocP (GenF.Layouts.VecEVecE.byteSize * tables.length) = alignSize (48 * tables.length) := by
    simp only [allocP, GenF.Layouts.VecEVecE.byteSize]; split <;> omega
  have eP : τ2 ≤ hi + allocP (GenF.Layouts.E.byteSize * maxHeight heights) := by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with h | h
    · rw [hτ0 h]; omega
    · rw [hτp h]; simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
  unfold tableSumcheckP
  rw [eT, eV]
  change _ ≤ _ + (_ + ((tables.zip heights).map rcost).sum + ((tables.zip busForms).map tcostT).sum)
  omega

/-- **From `sumcheck`'s `Ok` to the epilogue** (label 93): `ok_mid`, its continuation at label 1063 with a table run
through `mid_term` with the weights `wOut` and the claim's limbs; the zero-table continuation `hZ`, the stops, the
terminal's stops for an empty zip (`hKz`) and after the rows (`hKd`) stay as hypotheses, the terminal's budget
from `hDP` and `hg` (`bud_le`); `next_scalars`' `Err` returns through `hkp`. -/
theorem ok_term (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64) (hDA2 : L.d_ALLOCATOR_2.addr = 0xa0002008#64)
    (hDA3 : L.d_ALLOCATOR_3.addr = 0xa0002008#64) (hDA4 : L.d_ALLOCATOR_4.addr = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (hdat : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ env.data)
    {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {tables : List Model.TableRust} {heights : List Nat} {eqp : List E} {target : E} {t : Model.TState}
    {bs : List Hole} {sl : Word}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hsl0 : regs .x10 = sl) (hn : maxHeight heights ≤ 0x0555555555555555)
    (hT : regs .x12 = BitVec.ofNat 64 tables.length) (hTb : tables.length < 2 ^ 58)
    (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hKh : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hE : ESliceH env top (regs .x31) (arg regs m 0) eqp m)
    (hKe : KeptH env live [] top (regs .x31) (GenF.Layouts.E.byteSize * eqp.length))
    (h32 : top.toNat + 32 ≤ 0xc0000000)
    (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hAh : heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hAe : eqp = [] ∨ Apart (regs .x31) (GenF.Layouts.E.byteSize * eqp.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hle : heights.length ≤ tables.length) (hme : maxHeight heights ≤ eqp.length)
    {r' : Reg → Word} {M0 M' : MachineState} {lv lv' : List Hole} {g' : LHeap} {τ' : Nat} {q : Word}
    {ch : List E} {c : E} {t₁ : Model.TState}
    (e2 : r' .x2 = top + 18446744073709551040#64) (e8 : r' .x8 = regs .x14 <<< 3)
    (e18 : r' .x18 = BitVec.ofNat 64 (maxHeight heights)) (e21 : r' .x21 = regs .x16) (e22 : r' .x22 = regs .x14)
    (e26 : r' .x26 = q)
    (hM : Mx env (fun _ => False) live lv τ' top ret regs m M0)
    (hfr0 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 128 →
      M0.getMem y = (mem1 m top ret regs).getMem y)
    (hpos : 0 < maxHeight heights → lv = ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ :: live)
    (hfr : FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trAddr regs m).toNat ≤ a.toNat ∧ a.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize)
        M0 M')
    (hA' : AllocAt env.alloc M' g' lv') (hs : env.Static M') (hc : M'.code = M0.code)
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hpost : ScPost env t bs target (List.replicate (maxHeight heights) none) (top + 18446744073709551448#64)
      (trAddr regs m) lv lv' M0 M')
    (h0 : maxHeight heights = 0 → lv = live)
    (hstop : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc g'.list.hi (alignSize (16 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    {τ2 : Nat} (hτ0 : maxHeight heights = 0 → τ2 = g'.list.hi)
    (hτp : 0 < maxHeight heights → τ2 = g'.list.hi + alignSize (16 * maxHeight heights))
    (hstopW : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc τ2
      (alignSize (16 * tables.length)) → rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    (hZ : tables.length = 0 → ∀ r'' (M3 M5 : MachineState) (lv3 : List Hole),
      r'' .x2 = top + 18446744073709551040#64 → r'' .x8 = BitVec.ofNat 64 (8 * heights.length) →
      r'' .x22 = BitVec.ofNat 64 heights.length →
      Mx env (TrOut regs m) live lv3 τ2 top ret regs m M3 →
      (∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
        M3.getMem y = M'.getMem y) →
      (∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
        M3.getMem y = (mem1 m top ret regs).getMem y) →
      (∀ b ∈ live, b ∈ lv3) →
      lv3.Perm live → M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights) →
      M3.getMem (top + 18446744073709551056#64) = (Model.limbs c).1 →
      M3.getMem (top + 18446744073709551048#64) = (Model.limbs c).2 →
      M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length →
      M3.getMem (top + 18446744073709551192#64) = regs .x13 → M3.getMem (top + 18446744073709551184#64) = regs .x31 →
      M5.getMem (top + 18446744073709551096#64) = 8#64 →
      M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) →
      M5.getMem (top + 18446744073709551040#64) = regs .x16 →
      Mx env (TrOut regs m) live lv3 τ2 top ret regs m M5 →
      (∀ y, y.toNat ≠ top.toNat - 528 → y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 →
        M5.getMem y = M3.getMem y) →
      At p i Q ret top rest 2126 r'' M5)
    (hq0 : proofAddr M0 (trAddr regs m) = proofAddr m (trAddr regs m))
    (hDA5 : L.d_ALLOCATOR_5.addr = 0xa0002008#64) (hDA6 : L.d_ALLOCATOR_6.addr = 0xa0002008#64)
    {nM nN : Nat}
    (hMC : MemcpyGH env p L.memcpy.idx nM) (hNS : NextScalarsC env p L.nextScalars.idx nN)
    (hroomM : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat) (hroomN : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (hTW : ∀ k, k < 6 → (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.tableWidthsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hstopR : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc (τ2 + alignSize (16 * tables.length))
      (alignSize (48 * tables.length)) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopA : ∀ k (hk : k < (tables.zip heights).length) fr st r' m', r' .x10 = 2 ∧
      0 < (tables.zip heights)[k].2 ∧ ¬ Room env.alloc (τ2 + alignSize (16 * tables.length) +
        alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum) (alignSize (16 * (tables.zip heights)[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopN : ∀ k (hk : k < (tables.zip heights).length) rows t', rowsK ch.reverse (tables.zip heights) t₁ k =
      some (rows, t') → ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum + allocP (GenF.Layouts.E.byteSize * (tables.zip heights)[k].2))
        (collectP (tables.zip heights)[k].1.width) ∨ nextScalarsFail (tables.zip heights)[k].1.width t') →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hDA7 : L.d_ALLOCATOR_7.addr = 0xa0002008#64) (hDA8 : L.d_ALLOCATOR_8.addr = 0xa0002008#64)
    (hDA9 : L.d_ALLOCATOR_9.addr = 0xa0002008#64) (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64) (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64)
    (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8a : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) (hDA8b : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64)
    {nC nDt nE nCl : Nat} (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nDt)
    (hEv : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    (hroomC : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat)
    (hroomD : env.stackLimit.toNat + 0x240 + nDt ≤ top.toNat)
    (hroomE : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat)
    (hroomCl : env.stackLimit.toNat + 0x240 + nCl ≤ top.toNat)
    {busForms : List (List Form)} {cps fps : List E}
    (hx16 : regs .x16 = BitVec.ofNat 64 busForms.length)
    (hTf : (regs .x15).toNat + GenF.Layouts.Vec.byteSize * busForms.length < 2 ^ 64)
    (hKf : busForms = [] ∨ (regs .x15).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hRf : busForms = [] ∨ ReadAtH live top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hfm : ∀ k (h : k < busForms.length), ∃ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk ∧
        ∀ b ∈ bk, b ∈ live ∧ b.addr % 8 = 0)
    (hAf : busForms = [] ∨ Apart (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hAb : ∀ k (h : k < busForms.length), ∀ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk →
        ∀ b ∈ bk, Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hcps : ESliceH env top (regs .x17) (regs .x28) cps m)
    (hKc : KeptH env live [] top (regs .x17) (GenF.Layouts.E.byteSize * cps.length))
    (hAc : cps = [] ∨ Apart (regs .x17) (GenF.Layouts.E.byteSize * cps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hfps : ESliceH env top (regs .x29) (regs .x30) fps m)
    (hKp : KeptH env live [] top (regs .x29) (GenF.Layouts.E.byteSize * fps.length))
    (hAp : fps = [] ∨ Apart (regs .x29) (GenF.Layouts.E.byteSize * fps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hsum : (tables.map (·.nConstraints)).sum ≤ cps.length)
    (hNC : ∀ k, k < 6 → (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    {τ0 D : Nat}
    (hkp : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ0 D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ0 regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlnd : live.Nodup)
    (hKz : ∀ (wp : Word) (lv3 : List Hole) (M5 : MachineState) (rp : Word) (M0 : MachineState), 0 < tables.length →
      min tables.length heights.length = 0 →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M0 →
      ∀ bss, TmS env p L Q top regs m M0 tables [] busForms
        (wOut tables.length heights eqp ch.reverse ch.reverse.length) cps fps wp rp
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) t₁.checked bss)
    (hKd : ∀ (pp wp : Word) (lv3 : List Hole) (M5 : MachineState) (rp : Word) (M0 : MachineState),
      0 < min tables.length heights.length →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M0 →
      ∀ r' Mr lv' t' rows ebs, r' .x11 = BitVec.ofNat 64 (tables.zip heights).length →
      RW env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0)
        (tables.zip heights).length r' Mr lv' t' rows ebs →
      ∀ bss, TmS env p L Q top regs m Mr tables rows busForms
        (wOut tables.length heights eqp ch.reverse ch.reverse.length) cps fps wp rp lv'
        (rtau (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0) (tables.zip heights).length)
        t'.checked bss)
    (hDP : D = tableSumcheckP tables heights busForms)
    (hg : g'.list.hi ≤ τ0 + allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) +
      sumcheckP 4 (maxHeight heights)) :
    At p i Q ret top rest 186 r' M' := by
  have hlv : ∀ b ∈ live, b ∈ lv := by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with h | h
    · rw [h0 h]; exact fun b hb => hb
    · rw [hpos h]; exact fun b hb => List.mem_cons_of_mem _ hb
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM.blk (hlv b hb)
  have hW := hM.2.2.2.2.1
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  subst hsl0
  have hOut := out_safe hpre rfl rfl
  have hOs : ∀ y, TrOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat) := by
    intro y hy
    rcases hOut y (.inr hy) with h | ⟨b, hb, hm⟩
    · exact ⟨by omega, by omega, .inl (by omega)⟩
    · have := hblk b hb
      have hm' := hm
      simp only [Hole.Mem, Hole.stop] at hm'
      exact ⟨by omega, by omega, .inr ⟨b, hb, hm⟩⟩
  have hOf : ∀ y, TrOut regs m y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) := by
    intro y hy
    rcases hOut y (.inr hy) with h | ⟨b, hb, hm⟩
    · omega
    · have := hblk b hb
      simp only [Hole.Mem, Hole.stop] at hm
      omega
  have hch := sumcheck_length hrun
  rw [List.length_replicate] at hch
  have hpost' := hpost
  unfold ScPost at hpost'
  rw [hrun] at hpost'
  obtain ⟨-, -, -, -, -, hTs, hqs⟩ := hpost'
  rw [hq0] at hqs
  refine ok_mid hp hL hae hDA1 hDA2 hDA3 hDA4 hF hH hDe hroom h16 hdat hx2 hpre rfl hn hT hTb hU hKh hE hKe h32 hAs
    hAh hAe hle hme e2 e8 e18 e21 e22 e26 hM hfr0 hpos hfr hA' hs hc hrun hpost h0 hstop hτ0 hτp hstopW hZ ?_
  intro pp wp r'' M3 M1 M5 lv3 hT0 e2' e22' hkT hfr3 hM3 hl3 hpp hpw hpe hpz m552 m560 m568 m40 mn mP m98 _ _ hwb hwt
    hM1 hk1 m520 m30 m576 hwt5 hFr hko
  refine mid_term hp hL hae hDA5 hDA6 hF hH hMC hNS hroomM hroomN h16 hx2 hOs hOf hpre hTb hU hKh hAh hKt hRt hop hAt
    hTr h32 hAs hTW hn hch hTs hqs hT0 e2' e22' hkT hfr3 hM3 hl3 hpp hpw m40 mn mP m98 hwb hwt hM1 hk1 m30 hFr hko
    hstopR hstopA hstopN hDA7 hDA8 hDA9 hDA10 hDA11 hDA12 hDA13 hDA14 hDA8a hDA8b hC hD hDe hEv hCl hroomC hroomD hroom
    hroomE hroomCl hx16 hTf hKf hRf hfm hAf hAb hcps hKc hAc hfps hKp hAp hsum hNC m520 m576 hwt5
    (wOut_length _ _ _ _ _) m552 m560 m568 hkp hlnd hrun (fun b hb => ?_) (hKz wp lv3 M5) (hKd pp wp lv3 M5)
    (tableWeightsRust_wOut _ _ _ _).symm rfl fun hT0 => hDP ▸ bud_le hT0 hg hτ0 hτp
  rcases Nat.eq_zero_or_pos (maxHeight heights) with h | h
  · exact .inl ((hpz h).mem_iff.1 hb)
  · rcases List.mem_cons.1 ((hpe h).mem_iff.1 hb) with e | e
    · exact .inr ⟨h, e⟩
    · exact .inl e

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ok_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_term

end Rv64mc.ProofF.Bus.TableSumcheck
