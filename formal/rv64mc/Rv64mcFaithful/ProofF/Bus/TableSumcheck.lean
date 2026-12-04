/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck

  **`verifier::bus::table_sumcheck` meets `TableSumcheckC`** (wave B2), over any program holding its template, on
  the image's allocator; and at the faithful image (`total_image`).

  The run, cut as `campaign/faithful/maps/table_sumcheck.md`: from the entry to `sumcheck`'s call, with its `Err`
  exit to the return (`run_head`); from its `Ok` to the return (`ok_term`: the point, the weights, the rows, the
  terminal and the frees, or `zero_mid` with no table). Every stop is the contract's: `vec![None; n]` and `sumcheck`'s
  within `tableSumcheckP`'s first two summands, the later ones by `ok_term` from `Room τ P` and `TableSumcheckFail`.

  ## Main results

  * `run`, `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RunHead
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkTerm
import Rv64mcFaithful.ProofF.Transcript.SumcheckImage
import Rv64mcFaithful.ProofF.Transcript.NextScalarsImage
import Rv64mcFaithful.ProofF.Layout.TableConstraints
import Rv64mcFaithful.ProofF.Layout.FormEval
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Bus
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (DotC ClmulC)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- The allocator's static words at every allocation and free site of the template. -/
def AllocAddrs (L : Link) : Prop :=
  L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_1.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_2.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_3.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_4.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_5.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_6.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_7.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_8.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_9.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_10.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_11.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_12.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_13.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_14.addr = 0xa0002008#64 ∧ L.d_c48_17b0761f_at8.addr = 0xa0002010#64 ∧
    L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64 ∧ L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64

/-- A table of six words in the static data at `a`, `xs`'s, readable. -/
def Tab6 (env : EnvH) (a : Word) (xs : List Nat) : Prop :=
  ∀ k, k < 6 → (a + BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 (xs.getD k 0)) ∈ env.data ∧
    inWindow (a + BitVec.ofNat 64 (8 * k)) 8 = true ∧ (a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0

/-- The static data the template reads: the bound `0x0555…` of `vec![None; n]`, `clmul`'s class mask,
`TABLE_WIDTHS` and `N_CONSTRAINTS`. -/
def DataOk (env : EnvH) (L : Link) : Prop :=
  (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data ∧
    (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data ∧
    Tab6 env L.d_c48_a47cc263.addr Model.tableWidthsRust ∧ Tab6 env L.d_c48_401b839e.addr Model.nConstraintsRust

theorem not_room_le {ae : AllocEnv} {τ a b : Nat} (hab : a ≤ b) (h : ¬ Room ae τ a) : ¬ Room ae τ b :=
  fun hb => h (by unfold Room at hb ⊢; omega)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **From the entry, over the ghost allocator `g`**: `run_head`, its `Ok` continuation through `ok_term`, with
`τ2` the top after the point's buffer (none for `n = 0`), `sumcheck`'s top from `sc_hi` and the proof's address
from `tr_keep`; each stop is the contract's `hstop`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hDA : AllocAddrs L)
    (hdat : DataOk env L) (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    {nS nD nM nN nC nDt nE nCl : Nat} (hSC : SumcheckC env p L.sumcheck.idx nS)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hMC : MemcpyGH env p L.memcpy.idx nM)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nDt) (hEv : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    (hroom : ∀ n ∈ [nS, nD, nM, nN, nC, nDt, nE, nCl], env.stackLimit.toNat + 0x240 + n ≤ top.toNat)
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m) (h16 : top.toNat % 16 = 0)
    (hx2 : regs .x2 = top) (hx1 : regs .x1 = ret) {live : List Hole} {τ : Nat} {g : LHeap}
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hst : env.Static m) {tables : List Model.TableRust}
    {heights : List Nat} {busForms : List (List Form)} {cps fps eqp : List E} {target : E} {t : Model.TState}
    {bs : List Hole} (hP : TableSumcheckPre env tables heights busForms cps fps eqp target t bs live [] τ regs m)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ
      (tableSumcheckP tables heights busForms)
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (tableSumcheckP tables heights busForms) ∨
      TableSumcheckFail tables heights busForms fps target t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨hDA0, hDA1, hDA2, hDA3, hDA4, hDA5, hDA6, hDA7, hDA8, hDA9, hDA10, hDA11, hDA12, hDA13, hDA14, hDA8_0,
    hDA8a, hDA8b⟩ := hDA
  obtain ⟨hd5, hd8, hTW, hNC⟩ := hdat
  have hS := hroom nS (by simp)
  have hDr := hroom nD (by simp)
  have hMr := hroom nM (by simp)
  have hNr := hroom nN (by simp)
  have hCr := hroom nC (by simp)
  have hDtr := hroom nDt (by simp)
  have hEr := hroom nE (by simp)
  have hClr := hroom nCl (by simp)
  have hP' := hP
  obtain ⟨-, h32, hpre, hT, hTr, hKt, hRt, hop, hU, hKh, hx16, hTf, hKf, hRf, hfm, hcps, hKc, hfps, hKp, hE, hKe,
    -, hle, hme, hsum, hob, hAs, hAt, hAh, hAf, hAb, hAc, hAp, hAe⟩ := hP'
  rw [hx2] at h32 hpre hU hKh hKt hRt hKf hRf hcps hKc hfps hKp hE hKe hAs
  have hlnd : live.Nodup := canon_nodup hA.1.2.2.1
  have hbt : env.alloc.bottom ≤ τ := by
    have := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    rw [hA.1.1] at this; omega
  have hPn : allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) + sumcheckP 4 (maxHeight heights) ≤
      tableSumcheckP tables heights busForms := by
    unfold tableSumcheckP; omega
  refine run_head hp hL hae hDA0 hDA14 hDA8_0 hF hH hSC hDe hW hS hDr h16
    hx2 hx1 hA hτ hst hP (by rw [hL.d_c8_d6dfd6bc]; exact hd5) hk
    (fun fr st r' m' ⟨h2, hn, hR⟩ => hstop fr st r' m' ⟨h2, .inl (not_room_le (by
      have e : allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) = alignSize (24 * maxHeight heights) := by
        simp only [allocP, GenF.Layouts.OptionE.byteSize]; split <;> omega
      omega) hR)⟩)
    (fun τ' fr st r' m' h0 hpos ⟨h2, hs⟩ => hstop fr st r' m' ⟨h2, ?_⟩) ?_
  · rcases hs with hR | hf
    · refine .inl fun hR' => hR ?_
      have e : τ' = τ + allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) := by
        rcases Nat.eq_zero_or_pos (maxHeight heights) with h | h
        · rw [h0 h, h]; rfl
        · rw [hpos h]; simp only [allocP, GenF.Layouts.OptionE.byteSize]; split <;> omega
      unfold Room at hR' ⊢; omega
    · exact .inr (.inl hf)
  intro r' M0 M' lv lv' g' τ' q ch c t₁ e2 e8 e18 e21 e22 e26 hM hfr0 h0 hpos hfr hA' hPR hs hcd hrun hpost
  obtain ⟨g0, hA0, hτ0'⟩ := hM.1
  have hb' : env.alloc.bottom ≤ τ' := by
    have := GhostOk.bottom_le_hi hA0.1 env.alloc_ok.2.1
    rw [hA0.1.1] at this; omega
  have hg := sc_hi hA0.1 hτ0' hA'.1 hPR hb' (fun h => (h0 h).2.1) (fun h => (hpos h).2.1)
  obtain ⟨hbs, hpT, hoa, hoq, -⟩ := id hpre
  have hq0 := (tr_keep hae hM hx2 (by omega) hA hpT hoa hoq hbs).2
  refine ok_term (τ2 := if maxHeight heights = 0 then g'.list.hi else g'.list.hi + alignSize (16 * maxHeight heights))
    hp hL hae hDA1 hDA2 hDA3 hDA4 hF hH hDe hDr h16 (by rw [hL.d_c8_d07a1b83]; exact hd8) hx2 hpre rfl
    (by simp only [GenF.Layouts.OptionE.byteSize] at hob; omega) hT
    (by simp only [GenF.Layouts.Table.byteSize] at hTr; omega) hU hKh hE hKe h32 hAs hAh hAe hle hme e2 e8 e18
    e21 e22 e26 hM hfr0 (fun h => (hpos h).1) hfr hA' hs hcd hrun hpost (fun h => (h0 h).1)
    (fun h => by simp only [h, ↓reduceIte]) (fun h => by simp only [Nat.pos_iff_ne_zero.1 h, ↓reduceIte]) hq0
    hDA5 hDA6 hMC hNS hMr hNr hKt hRt hop hAt hTr
    (by rw [hL.d_c48_a47cc263]; exact hTW) hDA7 hDA8 hDA9 hDA10 hDA11 hDA12 hDA13 hDA14 hDA8a hDA8b hC hD hEv hCl
    hCr hDtr hEr hClr hx16 hTf hKf hRf hfm hAf hAb hcps hKc hAc hfps hKp hAp hsum
    (by rw [hL.d_c48_401b839e]; exact hNC) hk hlnd (fun fr st r' m' h2 hR => hstop fr st r' m' ⟨h2, .inl hR⟩)
    (fun fr st r' m' h2 hf => hstop fr st r' m' ⟨h2, .inr hf⟩) rfl hg

/-- **`table_sumcheck` meets `TableSumcheckC`**, with its `0x240` bytes of frame above each callee's need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hDA : AllocAddrs L)
    (hdat : DataOk env L) (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    {nS nD nM nN nC nDt nE nCl : Nat} (hSC : SumcheckC env p L.sumcheck.idx nS)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hMC : MemcpyGH env p L.memcpy.idx nM)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nDt) (hEv : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    {need : Nat} (hn : ∀ n ∈ [nS, nD, nM, nN, nC, nDt, nE, nCl], 0x240 + n ≤ need) :
    TableSumcheckC env p i need := by
  rintro tables heights busForms cps fps eqp target t bs live own τ Q ret top rest regs m
    ⟨⟨⟨hx1, hx2⟩, hstk, hst, ⟨hP, g, hA, -, hτ⟩, h16⟩, hW⟩ hstop hk
  obtain rfl := hP.1
  exact run hp hL hae hDA hdat hF hH hSC hDe hMC hNS hC hD hEv hCl (fun n hm => by have := hn n hm; omega) hW h16
    hx2 hx1 hA hτ hst hP hk hstop

/-- A table of the image's static data read as `Tab6`. -/
theorem tab6_of {env : EnvH} {a : Word} {ws : List Word} {xs : List Nat} (hd : DataWords env a ws)
    (hl : ws.length = 6) (hx : ∀ k (h : k < 6), ws[k]'(hl ▸ h) = BitVec.ofNat 64 (xs.getD k 0))
    (hw : ∀ k, k < 6 → inWindow (a + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0) : Tab6 env a xs := fun k hk =>
  ⟨hx k hk ▸ hd k (hl ▸ hk), hw k hk⟩

open MachineChecked.RiscV.Lift in
/-- **`table_sumcheck` of the faithful image meets `TableSumcheckC`**, for every `need` at least its generated need,
on the image's allocator, from `keccak_f`'s tables, `clmul`'s class mask, the bound `0x0555…`, `TABLE_WIDTHS` and
`N_CONSTRAINTS` in the static data and an 8-aligned stack limit. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd5 : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data)
    (hdW : DataWords env 0xa0001258#64 GenF.Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)
    (hdN : DataWords env 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.TableSumcheck ≤ need) :
    TableSumcheckC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.TableSumcheck need := by
  unfold GenF.Needs.Verifier.Bus.TableSumcheck at hn
  have hwin : ∀ a : Word, 0xa0000000 ≤ a.toNat → a.toNat + 48 ≤ 0xc0000000 → a.toNat % 8 = 0 →
      ∀ k, k < 6 → inWindow (a + BitVec.ofNat 64 (8 * k)) 8 = true ∧ (a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 :=
    fun a h1 h2 h3 k hk => by
      have e : (a + BitVec.ofNat 64 (8 * k)).toNat = a.toNat + 8 * k := by bv_omega
      rw [inWindow_iff, e]; omega
  refine total GenF.Verifier.Bus.TableSumcheck.tmpl_eq GenF.Verifier.Bus.TableSumcheck.wf hae
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hd5, hd, tab6_of hdW rfl (by decide) (hwin _ (by decide) (by decide) (by decide)),
      tab6_of hdN rfl (by decide) (hwin _ (by decide) (by decide) (by decide))⟩
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.halt_image env)
    (Transcript.Sumcheck.total_image hae hdata hsl hd le_rfl) (Alloc.Deallocate.total_image env le_rfl)
    (Mem.Closure.memcpy_image env le_rfl) (Transcript.NextScalars.total_image hae hdata hsl le_rfl)
    (Layout.TableConstraints.total_image env hae le_rfl hd) (Multilinear.Dot.total_image env hd le_rfl)
    (Layout.FormEval.total_image env le_rfl hd) (Field.Clmul.total_image env hd le_rfl) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (try simp only [GenF.Needs.Verifier.Transcript.Sumcheck, GenF.Needs.Verifier.Transcript.Transcript.NextScalars,
      GenF.Needs.Verifier.Layout.Table.Constraints, GenF.Needs.Verifier.Layout.Form.Evaluate]) <;> omega

end Rv64mc.ProofF.Bus.TableSumcheck

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.run

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.total

/--
info: 'Rv64mc.ProofF.Bus.TableSumcheck.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.total_image
