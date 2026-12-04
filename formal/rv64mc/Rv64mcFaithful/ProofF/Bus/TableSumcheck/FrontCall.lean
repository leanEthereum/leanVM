/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.FrontCall

  **`table_sumcheck` from its entry through the `sumcheck` call** (labels 0 to 92): `front_opts` with nothing written
  outside the frame and the heap, so that the transcript, its proof and the proof's blocks are kept, then `sc_call`
  with its precondition at the spilled memory.

  ## Main results

  * `tr_keep`, `front_call`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Front
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.SumcheckCall
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The transcript is kept** while nothing is written outside the frame and the heap (`Mx` with no `Out`): its
360 bytes, its proof's and the proof's blocks lie above the frame or in blocks in use at the entry. -/
theorem tr_keep (hae : env.alloc = AllocEnv.image) {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env (fun _ => False) live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) {g : LHeap} (hA : AllocAt env.alloc m g live) {a : Word}
    {t : Model.TState} {bs : List Hole} (hT : TranscPre env top a t bs m)
    (hoa : OffFree env live a GenF.Layouts.Transcript.byteSize)
    (hoq : OffFree env live (proofAddr m a) GenF.Layouts.Proof.byteSize) (hbs : ∀ b ∈ bs, b ∈ live) :
    TranscriptAtH env M a t bs ∧ proofAddr M a = proofAddr m a := by
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hW := hM.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  obtain ⟨f1, -, f3, -⟩ := allocFacts env hW
  have key : ∀ x : Word, (top.toNat ≤ x.toNat ∨ (x.toNat < env.stackLimit.toNat ∧
      ¬ (env.alloc.heap ≤ x.toNat ∧ x.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top)) ∨ ∃ b ∈ live, b.Mem x.toNat) →
      ¬ MayWriteH env.stackLimit env.alloc live [] (regs .x2) (fun _ => False) x := by
    intro x hx hw
    rw [hx2] at hw
    rcases hx with hx | ⟨h1, h2, h3⟩ | ⟨b, hb, hm⟩
    · rcases hw with h | h | h | h
      · omega
      · exact h
      · omega
      · omega
    · rcases hw with h | h | h | h
      · omega
      · exact h
      · exact h2 h
      · exact h3 ⟨h.1, h.2.1⟩
    · have hbk := allocAt_block hA hb
      simp only [Hole.Mem, Hole.stop] at hm
      rcases hw with h | h | h | ⟨-, -, hp⟩
      · omega
      · exact h
      · omega
      · exact hp ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (regs .x2) fun _ => False) m M := hM.2.1
  obtain ⟨hTr, hd, hr, -⟩ := hT
  have hnw := hTr.nowrap
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hd hr hoa hoq hnw
  have hta : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 360 →
      ¬ MayWriteH env.stackLimit env.alloc live [] (regs .x2) (fun _ => False) x := by
    intro x h1 h2
    refine key x ?_
    rcases hd with h | h | h
    · omega
    · exact .inl (by omega)
    · rcases hoa with h' | h' | ⟨b, hb, hb1, hb2⟩
      · omega
      · omega
      · exact .inr (.inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)
  refine ⟨hTr.keep hf hta (fun x h1 h2 => key x ?_) (fun b hb x h1 h2 => key x ?_), ?_⟩
  · simp only [GenF.Layouts.Proof.byteSize] at h2
    rcases hr with h | ⟨-, h | h⟩
    · omega
    · rcases hoq with h' | h' | ⟨b, hb, hb1, hb2⟩
      · omega
      · exact .inr (.inl ⟨by omega, by omega, by omega⟩)
      · have := allocAt_block hA hb
        exact .inr (.inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)
    · exact .inl (by omega)
  · have := allocAt_block hA (hbs b hb)
    exact .inr (.inr ⟨b, hbs b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)
  · have e : (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = a.toNat + 328 := by
      simp only [GenF.Layouts.Transcript.proof]; bv_omega
    exact hf _ (hta _ (by omega) (by omega))

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tr_keep

/-- **From the entry through `sumcheck`** (labels 0 to 92): `front_opts` with `Out` empty, so the transcript, its
proof and the proof's blocks are kept (`tr_keep`); then `sc_call` on `vec![None; n]` with `n = maxHeight heights`
and the target's limbs from the caller's stack, its slot the frame's `0x198`. The continuation gets the memory `M0`
before the call (with `Mx` and no `Out`) and `sc_call`'s post. -/
theorem front_call (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {needS : Nat} (hSC : SumcheckC env p L.sumcheck.idx needS) {regs : Reg → Word}
    {m : MachineState} (hW : WindowsH env top m) (hroom : env.stackLimit.toNat + 0x240 + needS ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (h32 : top.toNat + 32 ≤ 0xc0000000) (hx2 : regs .x2 = top) (hx1 : regs .x1 = ret)
    {live : List Hole} {τ : Nat} {g : LHeap} (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ)
    (hst : env.Static m) {heights : List Nat} (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hK : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hn : maxHeight heights ≤ 0x0555555555555555)
    (hdat : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data)
    {t : Model.TState} {bs : List Hole} {trp sl : Word} {nS : Nat} (hpre : TranscSlotPre env live bs top trp sl nS t m)
    (htr : m.getMem (top + 24#64) = trp) {target : E} (hc1 : m.getMem (top + 8#64) = (Model.limbs target).1)
    (hc2 : m.getMem (top + 16#64) = (Model.limbs target).2)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc τ (alignSize (24 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopS : ∀ τ' fr st r' m', (maxHeight heights = 0 → τ' = τ) →
      (0 < maxHeight heights → τ' = τ + alignSize (24 * maxHeight heights)) →
      r' .x10 = 2 ∧ (¬ Room env.alloc τ' (sumcheckP 4 (maxHeight heights)) ∨
        sumcheckFail 4 (List.replicate (maxHeight heights) none) ([], target) t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M0 M' (lv lv' : List Hole) (g' : LHeap) (τ' : Nat) (q : Word),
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
        (trp.toNat ≤ a.toNat ∧ a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize)) M0 M' →
      AllocAt env.alloc M' g' lv' → PostRel lv [] τ' (allocP (GenF.Layouts.E.byteSize * maxHeight heights)) lv' →
      env.Static M' → M'.code = M0.code →
      ScPost env t bs target (List.replicate (maxHeight heights) none) (top + 18446744073709551448#64) trp lv lv' M0
        M' →
      At p i Q ret top rest 186 r' M') :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  obtain ⟨f1, -, f3, -⟩ := allocFacts env hW
  refine front_opts hp hL hae hDA hF hH hW (by omega) h16 hx2 hx1 (Out := fun _ => False) hA hτ hst
    (fun y hy => hy.elim) hU hK hn hdat hstop fun r' M' lv τ' q e2 e8 e21 e22 e16 e18 e26 hM hfr0 h0 hpos => ?_
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · rw [(h0 hn0).1]; exact hb
    · rw [(hpos hn0).1]; exact List.mem_cons_of_mem _ hb
  obtain ⟨hTr, hpq⟩ := tr_keep hae hM hx2 (by omega) hA hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.1
  have above : ∀ x : Word, top.toNat ≤ x.toNat →
      ¬ MayWriteH env.stackLimit env.alloc live [] (regs .x2) (fun _ => False) x := by
    intro x hx hw
    rw [hx2] at hw
    rcases hw with h | h | h | h
    · omega
    · exact h
    · omega
    · omega
  have t8 : (top + 8#64).toNat = top.toNat + 8 := by bv_omega
  have t16 : (top + 16#64).toNat = top.toNat + 16 := by bv_omega
  have t24 : (top + 24#64).toNat = top.toNat + 24 := by bv_omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  obtain ⟨-, ⟨-, hd0, hr0, -⟩, hoa, -⟩ := id hpre
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize, DstOk, ReadOk] at hd0 hr0
  have hpre' : TranscSlotPre env lv bs (top + 18446744073709551040#64) trp (top + 18446744073709551448#64)
      GenF.Layouts.ResultVecEE.byteSize t M' := by
    refine hpre.next hTr hpq hl (by omega) ?_ (by omega) ?_ ?_ ?_ fun b hb => ?_
    · simp only [DstOk, GenF.Layouts.ResultVecEE.byteSize]; omega
    · exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
    · simp only [Apart, GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize]; omega
    · simp only [Apart, GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Proof.byteSize]; omega
    · have := allocAt_block hA (hpre.1 b hb)
      have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
      simp only [Apart, GenF.Layouts.ResultVecEE.byteSize, e]; omega
  have m258 : M'.getMem (top + 24#64) = trp := (hM.2.1 _ (above _ (by omega))).trans htr
  have m248 : M'.getMem (top + 8#64) = (Model.limbs target).1 := (hM.2.1 _ (above _ (by omega))).trans hc1
  have m250 : M'.getMem (top + 16#64) = (Model.limbs target).2 := (hM.2.1 _ (above _ (by omega))).trans hc2
  have hW' := hM.2.2.2.2.1
  have hlenR : (List.replicate (maxHeight heights) (none : Option E)).length = maxHeight heights :=
    List.length_replicate ..
  simp only [GenF.Layouts.Transcript.byteSize] at hoa
  have hin : InputOk env lv (top + 18446744073709551040#64) trp q
      (GenF.Layouts.OptionE.byteSize * (List.replicate (maxHeight heights) (none : Option E)).length) := by
    rw [hlenR]
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · rw [hn0]; exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    obtain ⟨hlv, -, qa, qb, qt⟩ := hpos hn0
    have hle := le_alignSize (24 * maxHeight heights)
    simp only [GenF.Layouts.OptionE.byteSize]
    have hq8 : q.toNat / 8 * 8 = q.toNat := by omega
    refine ⟨.inr ⟨?_, .inl (by omega)⟩, .inr (.inr ⟨⟨q.toNat, alignSize (24 * maxHeight heights)⟩,
      by rw [hlv]; exact List.mem_cons_self .., ?_⟩), .inr ?_⟩
    · rw [hq8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hW'.heap (by omega) (by omega)
    · show q.toNat ≤ q.toNat ∧ q.toNat + 24 * maxHeight heights ≤ q.toNat + alignSize (24 * maxHeight heights)
      omega
    · simp only [Apart, GenF.Layouts.Transcript.byteSize]
      rcases hd0 with h | h | h
      · omega
      · omega
      · rcases hoa with h' | h' | ⟨b, hb, hb1, hb2⟩
        · omega
        · omega
        · obtain ⟨g1, hA1, -⟩ := hM.1
          have hdj := hA1.1.2.2.1.disj
          rw [hlv] at hdj
          have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hdj).2.1).1 b hb
          simp only [Disj, Hole.stop] at hd
          omega
  have hal : List.replicate (maxHeight heights) (none : Option E) = [] ∨ q.toNat % 8 = 0 := by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · left; rw [hn0]; rfl
    · exact .inr (hpos hn0).2.2.1
  have hopt : ∀ k (h : k < (List.replicate (maxHeight heights) (none : Option E)).length),
      OptEAtH M' (q + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
        ((List.replicate (maxHeight heights) (none : Option E))[k].map Model.limbs) := by
    intro k hk
    have hk' : k < maxHeight heights := by rw [hlenR] at hk; exact hk
    simp only [List.getElem_replicate, Option.map_none, OptEAtH, GenF.Layouts.OptionE.tagOffset,
      GenF.Layouts.OptionE.None.tag]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (hpos (by omega)).2.2.2.2.2 k hk'
  refine sc_call hp hL hSC (by omega) h16 hM hx2 (claim := target)
    (eqs := List.replicate (maxHeight heights) none) e2 e26 (by rw [hlenR]; exact e16) m258 m250 m248 hpre' hin
    hal hopt (by rw [hlenR]; exact hn) (hW'.stackObj (by omega) (by omega)) (hW'.stackObj (by omega) (by omega))
    (hW'.stackObj (by omega) (by omega))
    (fun fr st r'' m'' h => hstopS τ' fr st r'' m'' (fun hn0 => (h0 hn0).2.1) (fun hn0 => (hpos hn0).2.1)
      (by rwa [hlenR] at h))
    fun r'' M'' lv' g' f2 f8 f18 f21 f22 f26 hfr hA' hP hs hc hpost => ?_
  rw [hlenR] at hP
  exact hk r'' M' M'' lv lv' g' τ' q f2 (f8.trans e8) (f18.trans e18) (f21.trans e21) (f22.trans e22) f26 hM hfr0 h0
    (fun hn0 => let h := hpos hn0; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hfr hA' hP hs hc hpost

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.front_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms front_call

end Rv64mc.ProofF.Bus.TableSumcheck
