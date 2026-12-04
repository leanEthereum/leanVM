/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkMid

  **`table_sumcheck` from `sumcheck`'s `Ok` to the rows** (labels 93 to 1063, `n > 0`): `call_ok`, `rev_free`, then
  `wt_mid` with `Dv` from the inputs (`Dv.of_in`) and the point `ch.reverse`; the frame's words `wt_mid` reads traced
  from the entry's spills (`mem1`) and the point's allocation.

  ## Main results

  * `ok_pos`, `zero_frame`, `ok_zero`, `ok_mid`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkEntry
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RevFree
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.DvIn

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`spill3`'s three words**: the challenges' length and the claim's limbs, at the frame's `0x18`, `0x10`,
`0x08`. -/
theorem spill3_read (h : 576 ≤ top.toNat) (M : MachineState) :
    (spill3 top M).getMem (top + 18446744073709551064#64) = M.getMem (top + 18446744073709551464#64) ∧
      (spill3 top M).getMem (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551472#64) ∧
      (spill3 top M).getMem (top + 18446744073709551048#64) = M.getMem (top + 18446744073709551480#64) := by
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
  have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
  unfold spill3
  refine ⟨?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in -- three compositions and the frame's words traced through six stretches
/-- **From `run_head`'s continuation, `n > 0`**: `call_ok`, then `rev_free` (the point `ch.reverse` at `pp`), then
`wt_mid` with `Dv.of_in`; to the rows (label 1063) with the memory `M3` at the weights' entry, its frame's words
and the point, and `wt_mid`'s facts. -/
theorem ok_pos (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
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
    (hn0 : 0 < maxHeight heights)
    (hstop : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc g'.list.hi (alignSize (16 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    (hstopW : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc (g'.list.hi + alignSize (16 * maxHeight heights))
      (alignSize (16 * tables.length)) → rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    (hX : ∀ (pp wp : Word) r'' (M3 M1 M5 : MachineState) (lv3 : List Hole), 0 < tables.length →
      r'' .x2 = top + 18446744073709551040#64 → r'' .x22 = BitVec.ofNat 64 heights.length →
      (∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
        M3.getMem y = M'.getMem y) →
      (∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
        M3.getMem y = (mem1 m top ret regs).getMem y) →
      Mx env (TrOut regs m) live lv3 (g'.list.hi + alignSize (16 * maxHeight heights)) top ret regs m M3 →
      (∀ b ∈ live, b ∈ lv3) →
      (0 < maxHeight heights → (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 ∧
        (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∉ live) →
      (∀ j (h : j < ch.reverse.length), M3.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
        M3.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2) →
      (0 < maxHeight heights → lv3.Perm (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ :: live)) →
      (maxHeight heights = 0 → lv3.Perm live) →
      M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights) →
      M3.getMem (top + 18446744073709551056#64) = (Model.limbs c).1 →
      M3.getMem (top + 18446744073709551048#64) = (Model.limbs c).2 →
      M3.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length →
      M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length →
      M3.getMem (top + 18446744073709551072#64) = pp → M3.getMem (top + 18446744073709551192#64) = regs .x13 →
      M3.getMem (top + 18446744073709551184#64) = regs .x31 →
      wp.toNat % 8 = 0 → env.alloc.bottom ≤ wp.toNat → wp.toNat + alignSize (16 * tables.length) ≤ env.alloc.top →
      Mx env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (g'.list.hi + alignSize (16 * maxHeight heights) + alignSize (16 * tables.length)) top ret regs m M1 →
      (∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
        y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
        y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y) →
      M1.getMem (top + 18446744073709551096#64) = wp →
      M1.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) →
      M1.getMem (top + 18446744073709551040#64) = regs .x16 →
      WtAt M5 wp (wOut tables.length heights eqp ch.reverse ch.reverse.length) →
      FrW env top wp tables.length M1 M5 →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M5.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 2126 r'' M5) :
    At p i Q ret top rest 186 r' M' := by
  have hW0 := hM.2.2.2.2.1
  have hsl := hW0.stackLimit_ge
  have hlay := env.layout
  obtain ⟨a1, a2, a3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hW0
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hchl := sumcheck_length hrun
  rw [List.length_replicate] at hchl
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => by rw [hpos hn0]; exact List.mem_cons_of_mem _ hb
  obtain ⟨hOs, -⟩ := call_mx hae hx2 (by omega) hM hl hfr hA' hs hc (Out := TrOut regs m)
    (fun a h1 h2 => ⟨h1, h2⟩) (fun y hy => out_safe hpre hsl0 rfl y (.inr hy))
  -- the entry's blocks in use stay in use across the call and the options' free
  have hpost' := hpost
  unfold ScPost at hpost'
  rw [hrun] at hpost'
  obtain ⟨bufs, hperm, -⟩ := hpost'
  have hqn : (⟨q.toNat, alignSize (24 * maxHeight heights)⟩ : Hole) ∉ live := by
    have hnd := hM.nodup; rw [hpos hn0] at hnd; exact (List.nodup_cons.1 hnd).1
  have hl1 : ∀ b ∈ live, b ∈ lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ := fun b hb =>
    (List.mem_erase_of_ne fun e => hqn (by rw [← e]; exact hb)).2 (hperm.mem_iff.2 (List.mem_append_right _ (hl b hb)))
  -- the frame's words `wt_mid` reads, from `M0` to `M'`
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
  have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
  have t104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have t112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have t072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have t184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := toNat_neg rfl (by omega)
  have kM' : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 →
      M'.getMem y = (mem1 m top ret regs).getMem y := by
    intro y y1 y2
    rw [hfr y fun h => ?_, hfr0 y y1 (by omega)]
    rcases h with ⟨-, h⟩ | (⟨h, -⟩ | ⟨h1, h2⟩) | ⟨-, h⟩ | ⟨-, h, -⟩
    · omega
    · omega
    · rcases out_safe hpre hsl0 rfl y (.inr ⟨h1, h2⟩) with h | ⟨b, hb, hm⟩
      · omega
      · obtain ⟨-, b2, -⟩ := hM.blk (hl b hb)
        simp only [Hole.Mem, Hole.stop] at hm; omega
    · omega
    · omega
  obtain ⟨r31, -, -, -, -, -, r12, -, -, r13⟩ := mem1_read m top ret regs
  refine call_ok hp hL hae hDA1 hDA2 hF hH hDe hroom h16 hx2 hpre hsl0 rfl hn e2 e18 e26 hM
    (fun h => absurd h (by omega)) hpos hfr hA' hs hc hrun hpost hstop (fun h => absurd h (by omega))
    fun pp r2 M1 M2 _ k2 k8 k9 k19 k21 k22 k26 k10 k11 k18 qa qb qt m072 m112 hM2 hF1 hF2 hch => ?_
  obtain ⟨cap, c19, hlc, hcl, hbm, hbn, hpc, hsv⟩ := hch
  -- the frame's words at the reversal's entry
  have kM2 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 → y.toNat ≠ top.toNat - 552 →
      y.toNat ≠ top.toNat - 560 → y.toNat ≠ top.toNat - 568 → y.toNat ≠ top.toNat - 544 →
      y.toNat ≠ top.toNat - 504 → M2.getMem y = (mem1 m top ret regs).getMem y := by
    intro y y1 y2 n1 n2 n3 n4 n5
    have ns : ¬ StepW env (lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩)
        (top + 18446744073709551040#64) y := by
      rintro (⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩)
      · omega
      · exact h
      · omega
      · omega
    rw [hF2 y ns (by omega) (by omega) (by omega) n4 n5, hF1 y ns, ← kM' y y1 y2]
    unfold spill3
    rw [MachineState.getMem_setMem_ne fun e => n3 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n2 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n1 (by subst e; omega)]
  have gT := (kM2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    (r12.trans hT)
  have g13 := (kM2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans r13
  have g31 := (kM2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans r31
  -- the two blocks of the reversal
  have hnd2 := hM2.nodup
  have hpn := (List.nodup_cons.1 hnd2).1
  have hne : (⟨(r2 .x9).toNat, alignSize (16 * cap)⟩ : Hole) ≠ ⟨pp.toNat, alignSize (16 * ch.length)⟩ := by
    rw [hchl]; exact fun e => hpn (e ▸ hbm)
  have hl2 : ∀ b ∈ live, b ∈ (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ::
      lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ := fun b hb => List.mem_cons_of_mem _ (hl1 b hb)
  refine rev_free hp hL hae hDA3 hDe hroom h16 hM2 hx2 hl2 hOs (by omega) hlc hcl
    ⟨List.mem_cons_of_mem _ hbm, hbn⟩ ⟨by rw [hchl]; exact List.mem_cons_self .., fun h => hpn (by
      have := hl1 _ h; rwa [hchl] at this)⟩ hne hsv k2 (by rw [k10, k9, hchl]) k11 (by rw [k18, hchl]) rfl c19
    fun r3 M1r M3 lv3 l2 l8 l9 l19 l20 l21 l22 l26 hlv3 hM3 hpt hbk hkp3 => ?_
  -- the frame's words at the weights' entry
  have kM3 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 → M3.getMem y = M2.getMem y := by
    intro y y1 y2
    rw [hkp3 y fun h => ?_, hbk.1 y (.inl ⟨by omega, y2⟩)]
    rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · omega
    · exact h
    · omega
    · omega
  have hpp3 : (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 := by
    rw [hlv3]
    exact (List.mem_erase_of_ne fun e => hne (by rw [hchl]; exact e.symm)).2 (List.mem_cons_self ..)
  have hl3 : ∀ b ∈ live, b ∈ lv3 := fun b hb => by
    rw [hlv3]; exact (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl2 b hb)
  obtain ⟨p1, p2, p3⟩ := hM3.blk hpp3
  simp only at p1 p2 p3
  -- the blocks in use: the point's and the entry's
  have hP3 : lv3.Perm (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ :: live) := by
    clear hX hstopW
    have hq' : (⟨q.toNat, alignSize (24 * maxHeight heights)⟩ : Hole) ∈ lv' :=
      hpc.mem_iff.2 (List.mem_cons_of_mem _ (by rw [hpos hn0]; exact List.mem_cons_self ..))
    have hlq := hpc.length_eq
    rw [hpos hn0] at hlq
    simp only [List.length_cons] at hlq
    have hnl : live.Nodup := by have := hM.nodup; rw [hpos hn0] at this; exact (List.nodup_cons.1 this).2
    refine perm_of_sub (List.nodup_cons.2 ⟨fun h => hpn (hl1 _ h), hnl⟩)
      (fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ hpp3) (hl3 b)) ?_
    rw [hlv3, List.length_erase_of_mem (List.mem_cons_of_mem _ hbm), List.length_cons,
      List.length_erase_of_mem hq']
    simp only [List.length_cons]; omega
  -- the challenges' length and the claim, spilled at the frame's `0x18`, `0x10`, `0x08`
  obtain ⟨w18, w10, w08⟩ : M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights) ∧
      M3.getMem (top + 18446744073709551056#64) = (Model.limbs c).1 ∧
      M3.getMem (top + 18446744073709551048#64) = (Model.limbs c).2 := by
    clear hX hstopW
    have kS : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 → y.toNat ≠ top.toNat - 544 →
        y.toNat ≠ top.toNat - 504 → M3.getMem y = (spill3 top M').getMem y := by
      intro y y1 y2 n4 n5
      have ns : ¬ StepW env (lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩)
          (top + 18446744073709551040#64) y := by
        rintro (⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩)
        · omega
        · exact h
        · omega
        · omega
      rw [kM3 y y1 (by omega), hF2 y ns (by omega) (by omega) (by omega) n4 n5, hF1 y ns]
    obtain ⟨s0, s1, s2⟩ := spill3_read (top := top) (by omega) M'
    obtain ⟨v0, v1, v2⟩ := sc_words hrun hpost
    rw [hchl] at v0
    exact ⟨(kS _ (by omega) (by omega) (by omega) (by omega)).trans (s0.trans v0),
      (kS _ (by omega) (by omega) (by omega) (by omega)).trans (s1.trans v1),
      (kS _ (by omega) (by omega) (by omega) (by omega)).trans (s2.trans v2)⟩
  have hle16 := le_alignSize (16 * maxHeight heights)
  -- the entry's blocks in use and the caller's stack, kept since `sumcheck`'s return
  have hkT : ∀ y, ¬ StepW env live (top + 18446744073709551040#64) y →
      (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) → M3.getMem y = M'.getMem y := by
    clear hX hstopW
    intro y hy hfy
    have ns : ¬ StepW env (lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩)
        (top + 18446744073709551040#64) y := fun h => hy (stepW_lv h hl1)
    have hoff : OffW pp ch.length y := by
      by_contra hin
      simp only [OffW, not_or, Nat.not_lt, Nat.not_le] at hin
      rw [hchl] at hin
      obtain ⟨b, hb, hbm⟩ : ∃ b ∈ live, b.Mem y.toNat := by
        by_contra hnb
        exact hy (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hm⟩ => hnb ⟨b, hb, hm⟩⟩)))
      obtain ⟨⟨g3, hA3, -⟩, -⟩ := id hM3
      have hd := Layout.live_disj hA3 (hl3 b hb) hpp3 fun e => hpn (by rw [← e]; exact hl1 b hb)
      simp only [Disj, Hole.stop, Hole.Mem] at hd hbm
      omega
    rw [hkp3 y fun h => hy (stepW_lv h hl3), hbk.1 y (.inr hoff),
      hF2 y ns (by omega) (by omega) (by omega) (by omega) (by omega), hF1 y ns]
    unfold spill3
    rw [MachineState.getMem_setMem_ne fun e => by subst e; omega,
      MachineState.getMem_setMem_ne fun e => by subst e; omega,
      MachineState.getMem_setMem_ne fun e => by subst e; omega]
  have hW3 := hM3.2.2.2.2.1
  have hptd : ∀ j (h : j < ch.reverse.length), RdS env top lv3 (pp + BitVec.ofNat 64 (16 * j)) ∧
      RdS env top lv3 (pp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
      M3.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
      M3.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2 := by
    intro j hj
    rw [List.length_reverse, hchl] at hj
    have e0 : (pp + BitVec.ofNat 64 (16 * j)).toNat = pp.toNat + 16 * j := toNat_off (by omega)
    have e8 : (pp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = pp.toNat + 16 * j + 8 := toNat_off8 (by omega)
    have rds : ∀ y : Word, pp.toNat ≤ y.toNat → y.toNat + 8 ≤ pp.toNat + 16 * maxHeight heights →
        y.toNat % 8 = 0 → RdS env top lv3 y := fun y y1 y2 y3 =>
      ⟨⟨hW3.heap (by omega) (by omega), y3, by omega⟩, by omega,
        .inr ⟨_, hpp3, by simp only [Hole.Mem, Hole.stop]; omega⟩⟩
    exact ⟨rds _ (by omega) (by omega) (by omega), rds _ (by omega) (by omega) (by omega),
      hpt j (by rw [List.length_reverse, hchl]; exact hj)⟩
  have hDv := Dv.of_in hM3 hx2 hl3 h16 hlim (fun y hy => hy) (T := tables.length) hU hKh hE hKe h32 hAs hAh hAe
    hle hme (by rw [List.length_reverse, hchl]) hptd
  have hl14 : regs .x14 = BitVec.ofNat 64 heights.length := hU.1
  have hhl : heights.length < 2 ^ 58 := by omega
  have m40 := (kM3 _ (by omega) (by omega)).trans gT
  have m48 := (kM3 _ (by omega) (by omega)).trans m112
  have m20 := (kM3 _ (by omega) (by omega)).trans m072
  have m98 := (kM3 _ (by omega) (by omega)).trans g13
  have m90 := (kM3 _ (by omega) (by omega)).trans g31
  refine wt_mid hp hL hae hDA4 hF hH (by omega) h16 hdat hM3 hx2 hl3 hDv hTb m40
    (by rw [m48, List.length_reverse, hchl]) m20 m98 m90 l2
    (by rw [l8, k8, e8, hl14]; bv_omega) (by rw [l22, k22, e22, hl14]) hstopW
    (fun hT0 => absurd (hDv.hpos (by rw [List.length_reverse, hchl]; omega)) (by omega))
    fun wp r4 M1w M5 hT1 f2 f22 qa' qb' qt' hM1w hk1 m38 m30 m00 hwt hfw hko => ?_
  have hfr3 : ∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
      M3.getMem y = (mem1 m top ret regs).getMem y := by
    clear hX hstopW
    intro y y1 y2 y3
    exact (kM3 y (by omega) (by omega)).trans
      (kM2 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) y3)
  exact hX pp wp r4 M3 M1w M5 lv3 hT1 f2 f22 hkT hfr3 hM3 hl3 (fun _ => ⟨hpp3, fun h => hpn (hl1 _ h)⟩) hpt
    (fun _ => hP3) (fun h => absurd h (by omega)) w18 w10 w08 m40
    (by rw [m48, List.length_reverse, hchl]) m20
    m98 m90 qa' qb' qt' hM1w hk1 m38 m30 (m00.trans (l21.trans (k21.trans e21))) hwt hfw hko

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ok_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_pos

/-- **A frame word at or above `sp`** is outside a step's writes. -/
theorem frm_nStep0 {lv : List Hole} {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {y : Word} (h1 : top.toNat - 576 ≤ y.toNat) :
    ¬ StepW env lv (top + 18446744073709551040#64) y := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hlay := env.layout
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  rintro (⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- **`n = 0`: the frame's `0x18`, `0x10`, `0x08`** after `pt_none`, through its frees from `spill3`. -/
theorem zero_words {lv' lv3 : List Hole} {M M' M1 M1p M3 : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (hf2 : ∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → M3.getMem y = M1p.getMem y)
    (hf1 : ∀ y : Word, y.toNat ≠ top.toNat - 552 → y.toNat ≠ top.toNat - 504 → y.toNat ≠ top.toNat - 544 →
      M1p.getMem y = M1.getMem y)
    (hF1 : ∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M1.getMem y = (spill3 top M').getMem y)
    (z0 : M1p.getMem (top + 18446744073709551064#64) = 0#64) :
    M3.getMem (top + 18446744073709551064#64) = 0#64 ∧
      M3.getMem (top + 18446744073709551056#64) = M'.getMem (top + 18446744073709551472#64) ∧
      M3.getMem (top + 18446744073709551048#64) = M'.getMem (top + 18446744073709551480#64) := by
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
  have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
  obtain ⟨-, s1, s2⟩ := spill3_read (top := top) (by omega) M'
  refine ⟨(hf2 _ (frm_nStep0 hW hroom (by omega))).trans z0, ?_, ?_⟩
  · rw [hf2 _ (frm_nStep0 hW hroom (by omega)), hf1 _ (by omega) (by omega) (by omega),
      hF1 _ (frm_nStep0 hW hroom (by omega)), s1]
  · rw [hf2 _ (frm_nStep0 hW hroom (by omega)), hf1 _ (by omega) (by omega) (by omega),
      hF1 _ (frm_nStep0 hW hroom (by omega)), s2]

set_option maxRecDepth 8000 in
/-- **`n = 0`: the frame's words `wt_mid` reads** after `pt_none`, from the entry's spills (`mem1`) and
`pt_zero`'s words. -/
theorem zero_frame {lv' lv3 : List Hole} {M M' M1 M1p M3 : MachineState} {regs : Reg → Word} {m : MachineState}
    {tables : List Model.TableRust} {heights : List Nat} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (hf2 : ∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → M3.getMem y = M1p.getMem y)
    (hf1 : ∀ y : Word, y.toNat ≠ top.toNat - 552 → y.toNat ≠ top.toNat - 504 → y.toNat ≠ top.toNat - 544 →
      M1p.getMem y = M1.getMem y)
    (hF1 : ∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M1.getMem y = (spill3 top M').getMem y)
    (kM' : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 →
      M'.getMem y = (mem1 m top ret regs).getMem y)
    (z1 : M1p.getMem (top + 18446744073709551112#64) = 0#64) (z2 : M1p.getMem (top + 18446744073709551072#64) = 8#64)
    (hT : regs .x12 = BitVec.ofNat 64 tables.length) (hTb : tables.length < 2 ^ 58)
    (hle : heights.length ≤ tables.length) :
    M3.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length ∧
      M3.getMem (top + 18446744073709551192#64) = regs .x13 ∧ M3.getMem (top + 18446744073709551184#64) = regs .x31 ∧
      M3.getMem (top + 18446744073709551112#64) = 0#64 ∧ M3.getMem (top + 18446744073709551072#64) = 8#64 ∧
      heights.length < 2 ^ 58 ∧ (∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 →
        y.toNat ≠ top.toNat - 504 → M3.getMem y = (mem1 m top ret regs).getMem y) := by
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
  have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
  have t104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have t112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have t072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have t184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := toNat_neg rfl (by omega)
  obtain ⟨r31, -, -, -, -, -, r12, -, -, r13⟩ := mem1_read m top ret regs
  have kM3 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 →
      M3.getMem y = M1p.getMem y := fun y y1 _ => hf2 y (frm_nStep0 hW hroom y1)
  have kM1 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 → y.toNat ≠ top.toNat - 552 →
      y.toNat ≠ top.toNat - 560 → y.toNat ≠ top.toNat - 568 → y.toNat ≠ top.toNat - 544 →
      y.toNat ≠ top.toNat - 504 → M1p.getMem y = (mem1 m top ret regs).getMem y := by
    intro y y1 y2 n1 n2 n3 n4 n5
    rw [hf1 y n1 n5 n4, hF1 y (frm_nStep0 hW hroom y1), ← kM' y y1 y2]
    unfold spill3
    rw [MachineState.getMem_setMem_ne fun e => n3 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n2 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n1 (by subst e; omega)]
  have m40 := (kM3 _ (by omega) (by omega)).trans
    ((kM1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (r12.trans hT))
  have m98 := (kM3 _ (by omega) (by omega)).trans
    ((kM1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans r13)
  have m90 := (kM3 _ (by omega) (by omega)).trans
    ((kM1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans r31)
  exact ⟨m40, m98, m90, (kM3 _ (by omega) (by omega)).trans z1, (kM3 _ (by omega) (by omega)).trans z2, by omega,
    fun y y1 y2 y3 => (kM3 y (by omega) (by omega)).trans
      (kM1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) y3)⟩

set_option maxRecDepth 8000 in
/-- **From `run_head`'s continuation, `n = 0`**: `call_ok`, then `pt_none` (the empty point, the challenges'
block freed if any), then `wt_mid` with `Dv.of_in`; to the rows (label 1063) as `ok_pos`, or for no table with
`wt_mid`'s `T = 0` facts. -/
theorem ok_zero (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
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
    (h0 : lv = live)
    (hfr : FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trAddr regs m).toNat ≤ a.toNat ∧ a.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize)
        M0 M')
    (hA' : AllocAt env.alloc M' g' lv') (hs : env.Static M') (hc : M'.code = M0.code)
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hpost : ScPost env t bs target (List.replicate (maxHeight heights) none) (top + 18446744073709551448#64)
      (trAddr regs m) lv lv' M0 M')
    (hz0 : maxHeight heights = 0)
    (hstop : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc g'.list.hi (alignSize (16 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    (hstopW : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc g'.list.hi
      (alignSize (16 * tables.length)) → rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    (hZ : tables.length = 0 → ∀ r'' (M3 M5 : MachineState) (lv3 : List Hole),
      r'' .x2 = top + 18446744073709551040#64 → r'' .x8 = BitVec.ofNat 64 (8 * heights.length) →
      r'' .x22 = BitVec.ofNat 64 heights.length →
      Mx env (TrOut regs m) live lv3 g'.list.hi top ret regs m M3 →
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
      Mx env (TrOut regs m) live lv3 g'.list.hi top ret regs m M5 →
      (∀ y, y.toNat ≠ top.toNat - 528 → y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 →
        M5.getMem y = M3.getMem y) →
      At p i Q ret top rest 2126 r'' M5)
    (hX : ∀ (pp wp : Word) r'' (M3 M1 M5 : MachineState) (lv3 : List Hole), 0 < tables.length →
      r'' .x2 = top + 18446744073709551040#64 → r'' .x22 = BitVec.ofNat 64 heights.length →
      (∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
        M3.getMem y = M'.getMem y) →
      (∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
        M3.getMem y = (mem1 m top ret regs).getMem y) →
      Mx env (TrOut regs m) live lv3 g'.list.hi top ret regs m M3 →
      (∀ b ∈ live, b ∈ lv3) →
      (0 < maxHeight heights → (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 ∧
        (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∉ live) →
      (∀ j (h : j < ch.reverse.length), M3.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
        M3.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2) →
      (0 < maxHeight heights → lv3.Perm (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ :: live)) →
      (maxHeight heights = 0 → lv3.Perm live) →
      M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights) →
      M3.getMem (top + 18446744073709551056#64) = (Model.limbs c).1 →
      M3.getMem (top + 18446744073709551048#64) = (Model.limbs c).2 →
      M3.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length →
      M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length →
      M3.getMem (top + 18446744073709551072#64) = pp → M3.getMem (top + 18446744073709551192#64) = regs .x13 →
      M3.getMem (top + 18446744073709551184#64) = regs .x31 →
      wp.toNat % 8 = 0 → env.alloc.bottom ≤ wp.toNat → wp.toNat + alignSize (16 * tables.length) ≤ env.alloc.top →
      Mx env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (g'.list.hi + alignSize (16 * tables.length)) top ret regs m M1 →
      (∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
        y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
        y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y) →
      M1.getMem (top + 18446744073709551096#64) = wp →
      M1.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) →
      M1.getMem (top + 18446744073709551040#64) = regs .x16 →
      WtAt M5 wp (wOut tables.length heights eqp ch.reverse ch.reverse.length) →
      FrW env top wp tables.length M1 M5 →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M5.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 2126 r'' M5) :
    At p i Q ret top rest 186 r' M' := by
  have hW0 := hM.2.2.2.2.1
  have hsl := hW0.stackLimit_ge
  have hlay := env.layout
  obtain ⟨a1, a2, a3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hW0
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hchl := sumcheck_length hrun
  rw [List.length_replicate] at hchl
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => by rw [h0]; exact hb
  obtain ⟨hOs, -⟩ := call_mx hae hx2 (by omega) hM hl hfr hA' hs hc (Out := TrOut regs m)
    (fun a h1 h2 => ⟨h1, h2⟩) (fun y hy => out_safe hpre hsl0 rfl y (.inr hy))
  -- the entry's blocks in use stay in use across the call and the options' free
  have hpost' := hpost
  unfold ScPost at hpost'
  rw [hrun] at hpost'
  obtain ⟨bufs, hperm, -⟩ := hpost'
  have hl' : ∀ b ∈ live, b ∈ lv' := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ (hl b hb))
  -- the frame's words `wt_mid` reads, from `M0` to `M'`
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
  have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
  have t104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have t112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have t072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have t184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := toNat_neg rfl (by omega)
  have kM' : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 →
      M'.getMem y = (mem1 m top ret regs).getMem y := by
    intro y y1 y2
    rw [hfr y fun h => ?_, hfr0 y y1 (by omega)]
    rcases h with ⟨-, h⟩ | (⟨h, -⟩ | ⟨h1, h2⟩) | ⟨-, h⟩ | ⟨-, h, -⟩
    · omega
    · omega
    · rcases out_safe hpre hsl0 rfl y (.inr ⟨h1, h2⟩) with h | ⟨b, hb, hm⟩
      · omega
      · obtain ⟨-, b2, -⟩ := hM.blk (hl b hb)
        simp only [Hole.Mem, Hole.stop] at hm; omega
    · omega
    · omega
  refine call_ok hp hL hae hDA1 hDA2 hF hH hDe hroom h16 hx2 hpre hsl0 rfl hn e2 e18 e26 hM
    (fun _ => h0) (fun h => absurd h (by omega)) hfr hA' hs hc hrun hpost hstop
    (fun _ r2 M1 k2 k8 k9 k19 k21 k22 k26 hM1 hF1 hch => ?_) fun _ _ _ _ hn0 => absurd hn0 (by omega)
  have hch0 : ch = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hch0
  obtain ⟨cap, c19, hcl, hbC, hpc0, hpc1⟩ := hch
  refine pt_none hp hL hae hDA3 hDe hroom h16 hM1 hx2 hl' (fun y hy => (hOs y hy).1) hcl hbC k2 c19 rfl
    fun r3 M1p M3 lv3 l2 l8 l9 l19 l20 l21 l22 l26 hlv0 hlvp hM3 z0 z1 z2 hf1 hf2 => ?_
  -- the blocks in use, the entry's (the implications cleared: `omega` would split on them)
  have hP0 : lv3.Perm live := by
    rcases Nat.eq_zero_or_pos cap with hc | hc
    · rw [hlv0 hc, ← h0]; exact hpc0 hc
    · have := (hpc1 hc).erase ⟨(r2 .x9).toNat, alignSize (16 * cap)⟩
      rw [List.erase_cons_head, h0] at this
      rw [hlvp hc]; exact this
  clear hpc0 hpc1
  have hl3 : ∀ b ∈ live, b ∈ lv3 := fun b hb => by
    rcases Nat.eq_zero_or_pos cap with hc | hc
    · rw [hlv0 hc]; exact hl' b hb
    · rw [hlvp hc]; exact (List.mem_erase_of_ne fun e => (hbC hc).2 (by rw [← e]; exact hb)).2 (hl' b hb)
  -- the entry's blocks in use and the caller's stack, kept since `sumcheck`'s return
  have hkT : ∀ y, ¬ StepW env live (top + 18446744073709551040#64) y →
      (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) → M3.getMem y = M'.getMem y := by
    clear hX hZ hstopW
    intro y hy hfy
    rw [hf2 y fun h => hy (stepW_lv h hl3), hf1 y (by omega) (by omega) (by omega),
      hF1 y fun h => hy (stepW_lv h hl')]
    unfold spill3
    rw [MachineState.getMem_setMem_ne fun e => by subst e; omega,
      MachineState.getMem_setMem_ne fun e => by subst e; omega,
      MachineState.getMem_setMem_ne fun e => by subst e; omega]
  have hroom' : env.stackLimit.toNat + 0x240 ≤ top.toNat := by clear hX hZ hstopW; omega
  obtain ⟨m40, m98, m90, m48, m20, hhl, hfr3⟩ :=
    zero_frame (tables := tables) hM3.2.2.2.2.1 hroom' hf2 hf1 hF1 kM' z1 z2 hT hTb hle
  obtain ⟨w18, w10, w08⟩ := zero_words hM3.2.2.2.2.1 hroom' hf2 hf1 hF1 z0
  obtain ⟨-, v1, v2⟩ := sc_words hrun hpost
  rw [v1] at w10
  rw [v2] at w08
  rw [show (0#64 : Word) = BitVec.ofNat 64 (maxHeight heights) by rw [hz0]] at w18
  have hDv := Dv.of_in hM3 hx2 hl3 h16 hlim (fun y hy => hy) (T := tables.length) (pt := []) (pp := 8#64) hU hKh
    hE hKe h32 hAs hAh hAe hle hme (by simp [hz0]) (fun j h => absurd h (by simp))
  have hl14 : regs .x14 = BitVec.ofNat 64 heights.length := hU.1
  have r8 : r3 .x8 = BitVec.ofNat 64 (8 * heights.length) := by
    clear hX hZ hstopW; rw [l8, k8, e8, hl14]; bv_omega
  have r22 : r3 .x22 = BitVec.ofNat 64 heights.length := by rw [l22, k22, e22, hl14]
  refine wt_mid hp hL hae hDA4 hF hH hroom' h16 hdat hM3 hx2 hl3 hDv hTb m40 m48 m20 m98 m90 l2 r8 r22
    hstopW (fun hT0 r4 M5 f2 f8 f22 m38 m30 m00 hM5 hk5 =>
      hZ hT0 r4 M3 M5 lv3 f2 (f8.trans r8) (f22.trans r22) hM3 hkT hfr3 hl3 hP0 w18 w10 w08 m48 m98 m90 m38 m30
        (m00.trans (l21.trans (k21.trans e21))) hM5 hk5)
    fun wp r4 M1w M5 hT1 f2 f22 qa' qb' qt' hM1w hk1 m38 m30 m00 hwt hfw hko => ?_
  exact hX 8#64 wp r4 M3 M1w M5 lv3 hT1 f2 f22 hkT hfr3 hM3 hl3 (fun h => absurd hz0 (Nat.pos_iff_ne_zero.1 h))
    (fun j h => absurd h (by simp)) (fun h => absurd hz0 (Nat.pos_iff_ne_zero.1 h)) (fun _ => hP0) w18 w10 w08
    m40 m48 m20 m98 m90 qa' qb' qt' hM1w hk1 m38 m30 (m00.trans (l21.trans (k21.trans e21))) hwt hfw hko

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ok_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_zero

/-- **From `run_head`'s continuation** (labels 93 to 1063): `ok_zero` or `ok_pos` by `n`, the allocator's top
`τ2` after the point's allocation. -/
theorem ok_mid (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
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
    (hX : ∀ (pp wp : Word) r'' (M3 M1 M5 : MachineState) (lv3 : List Hole), 0 < tables.length →
      r'' .x2 = top + 18446744073709551040#64 → r'' .x22 = BitVec.ofNat 64 heights.length →
      (∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
        M3.getMem y = M'.getMem y) →
      (∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
        M3.getMem y = (mem1 m top ret regs).getMem y) →
      Mx env (TrOut regs m) live lv3 τ2 top ret regs m M3 →
      (∀ b ∈ live, b ∈ lv3) → (0 < maxHeight heights → (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 ∧
        (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∉ live) →
      (∀ j (h : j < ch.reverse.length), M3.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
        M3.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2) →
      (0 < maxHeight heights → lv3.Perm (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ :: live)) →
      (maxHeight heights = 0 → lv3.Perm live) →
      M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights) →
      M3.getMem (top + 18446744073709551056#64) = (Model.limbs c).1 →
      M3.getMem (top + 18446744073709551048#64) = (Model.limbs c).2 →
      M3.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length →
      M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length →
      M3.getMem (top + 18446744073709551072#64) = pp → M3.getMem (top + 18446744073709551192#64) = regs .x13 →
      M3.getMem (top + 18446744073709551184#64) = regs .x31 →
      wp.toNat % 8 = 0 → env.alloc.bottom ≤ wp.toNat → wp.toNat + alignSize (16 * tables.length) ≤ env.alloc.top →
      Mx env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M1 →
      (∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
        y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
        y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y) →
      M1.getMem (top + 18446744073709551096#64) = wp →
      M1.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) →
      M1.getMem (top + 18446744073709551040#64) = regs .x16 →
      WtAt M5 wp (wOut tables.length heights eqp ch.reverse ch.reverse.length) →
      FrW env top wp tables.length M1 M5 →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M5.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 2126 r'' M5) :
    At p i Q ret top rest 186 r' M' := by
  rcases Nat.eq_zero_or_pos (maxHeight heights) with hz0 | hn0
  · obtain rfl := hτ0 hz0
    exact ok_zero hp hL hae hDA1 hDA2 hDA3 hDA4 hF hH hDe hroom h16 hdat hx2 hpre hsl0 hn hT hTb hU hKh hE hKe h32 hAs
      hAh hAe hle hme e2 e8 e18 e21 e22 e26 hM hfr0 (h0 hz0) hfr hA' hs hc hrun hpost hz0 hstop hstopW hZ hX
  · obtain rfl := hτp hn0
    exact ok_pos hp hL hae hDA1 hDA2 hDA3 hDA4 hF hH hDe hroom h16 hdat hx2 hpre hsl0 hn hT hTb hU hKh hE hKe h32 hAs
      hAh hAe hle hme e2 e8 e18 e21 e22 e26 hM hfr0 hpos hfr hA' hs hc hrun hpost hn0 hstop hstopW hX

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ok_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_mid

end Rv64mc.ProofF.Bus.TableSumcheck
