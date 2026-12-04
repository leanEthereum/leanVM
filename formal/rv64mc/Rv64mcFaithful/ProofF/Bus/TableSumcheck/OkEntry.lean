/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkEntry

  **`table_sumcheck` after `sumcheck`'s `Ok`, to the point's reversal** (labels 93 to 163): from `front_call`'s
  continuation with `sumcheck`'s `some`, `Mx` across the call (`call_mx`), `sc_ok` with the challenges' `Vec`
  header from `sumcheck`'s post, then `pt_alloc`.

  ## Main results

  * `call_ok`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrExit
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScOk
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.PtAlloc
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelL

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`sumcheck`'s `Ok`, to the reversal**: from `front_call`'s continuation with `sumcheck`'s `some ((ch, c), t₁)`
(the memory `M0` before the call, `M'` after), `Mx` with `TrOut` (the transcript only: the output slot is written
at an exit) across the call, `sc_ok` (the options' block freed, the challenges' capacity and length from their
`Vec` at `0x198`, `n` of them), then `pt_alloc`: to label 221 for `n = 0`, or to the reversal (label 164) with the
point's block new. Each continuation gets the memory `M1` after `sc_ok` and its frame facts, besides
`pt_alloc`'s. -/
theorem call_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64) (hDA2 : L.d_ALLOCATOR_2.addr = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {heights : List Nat} {target : E} {t : Model.TState} {bs : List Hole} {trp sl : Word}
    (hpre : TranscSlotPre env live bs top trp sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hsl0 : regs .x10 = sl) (htrA : trAddr regs m = trp) (hn : maxHeight heights ≤ 0x0555555555555555)
    {r' : Reg → Word} {M0 M' : MachineState} {lv lv' : List Hole} {g' : LHeap} {τ' : Nat} {q : Word}
    (e2 : r' .x2 = top + 18446744073709551040#64) (e18 : r' .x18 = BitVec.ofNat 64 (maxHeight heights))
    (e26 : r' .x26 = q) (hM : Mx env (fun _ => False) live lv τ' top ret regs m M0)
    (h0 : maxHeight heights = 0 → lv = live)
    (hpos : 0 < maxHeight heights → lv = ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ :: live)
    (hfr : FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trp.toNat ≤ a.toNat ∧ a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize)) M0 M')
    (hA' : AllocAt env.alloc M' g' lv') (hs : env.Static M') (hc : M'.code = M0.code) {ch : List E} {c : E}
    {t₁ : Model.TState}
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hpost : ScPost env t bs target (List.replicate (maxHeight heights) none) (top + 18446744073709551448#64) trp lv
      lv' M0 M')
    (hstop : ∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc g'.list.hi (alignSize (16 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩)
    (hz : maxHeight heights = 0 → ∀ r'' (M1 : MachineState), r'' .x2 = top + 18446744073709551040#64 →
      r'' .x8 = r' .x8 →
      r'' .x9 = M'.getMem (top + 18446744073709551456#64) → r'' .x19 = M'.getMem (top + 18446744073709551448#64) →
      r'' .x21 = r' .x21 → r'' .x22 = r' .x22 → r'' .x26 = q →
      Mx env (TrOut regs m) live lv' g'.list.hi top ret regs m M1 →
      (∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M1.getMem y = (spill3 top M').getMem y) →
      (∃ cap : Nat, r'' .x19 = BitVec.ofNat 64 cap ∧ cap < 2 ^ 60 ∧
        (0 < cap → (⟨(r'' .x9).toNat, alignSize (16 * cap)⟩ : Hole) ∈ lv' ∧
          (⟨(r'' .x9).toNat, alignSize (16 * cap)⟩ : Hole) ∉ live) ∧
        (cap = 0 → lv'.Perm lv) ∧ (0 < cap → lv'.Perm (⟨(r'' .x9).toNat, alignSize (16 * cap)⟩ :: lv))) →
      At p i Q ret top rest 442 r'' M1)
    (hk : ∀ (pp : Word) r'' (M1 M'' : MachineState), 0 < maxHeight heights → r'' .x2 = top + 18446744073709551040#64 →
      r'' .x8 = r' .x8 → r'' .x9 = M'.getMem (top + 18446744073709551456#64) →
      r'' .x19 = M'.getMem (top + 18446744073709551448#64) → r'' .x21 = r' .x21 → r'' .x22 = r' .x22 →
      r'' .x26 = q →
      r'' .x10 = M'.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (16 * (maxHeight heights - 1)) + 8#64 →
      r'' .x11 = pp + BitVec.ofNat 64 (16 * 0) + 8#64 →
      r'' .x18 = pp + BitVec.ofNat 64 (16 * maxHeight heights) + 8#64 → pp.toNat % 8 = 0 →
      env.alloc.bottom ≤ pp.toNat → pp.toNat + alignSize (16 * maxHeight heights) ≤ env.alloc.top →
      M''.getMem (top + 18446744073709551072#64) = pp →
      M''.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 (maxHeight heights) →
      Mx env (TrOut regs m) live
        (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ :: lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩)
        (g'.list.hi + alignSize (16 * maxHeight heights)) top ret regs m M'' →
      (∀ y, ¬ StepW env (lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩) (top + 18446744073709551040#64) y →
        M1.getMem y = (spill3 top M').getMem y) →
      (∀ y, ¬ StepW env (lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩) (top + 18446744073709551040#64) y →
        y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 →
        y.toNat ≠ top.toNat - 544 → y.toNat ≠ top.toNat - 504 → M''.getMem y = M1.getMem y) →
      (∃ cap : Nat, r'' .x19 = BitVec.ofNat 64 cap ∧ ch.length ≤ cap ∧ cap < 2 ^ 60 ∧
        (⟨(r'' .x9).toNat, alignSize (16 * cap)⟩ : Hole) ∈
          lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ ∧
        (⟨(r'' .x9).toNat, alignSize (16 * cap)⟩ : Hole) ∉ live ∧
        lv'.Perm (⟨(r'' .x9).toNat, alignSize (16 * cap)⟩ :: lv) ∧
        ∀ j (h : j < ch.length), M''.getMem (r'' .x9 + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch[j]).1 ∧
          M''.getMem (r'' .x9 + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch[j]).2) →
      At p i Q ret top rest 328 r'' M'') :
    At p i Q ret top rest 186 r' M' := by
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · rw [h0 hn0]; exact hb
    · rw [hpos hn0]; exact List.mem_cons_of_mem _ hb
  obtain ⟨hOs, hM'⟩ := call_mx hae hx2 (by omega) hM hl hfr hA' hs hc (Out := TrOut regs m)
    (fun a h1 h2 => ⟨by rw [htrA]; exact h1, by rw [htrA]; exact h2⟩)
    (fun y hy => out_safe hpre hsl0 htrA y (.inr hy))
  unfold ScPost at hpost
  rw [hrun] at hpost
  obtain ⟨bufs, hperm, hbn, hvec, -⟩ := hpost
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hlc, -, hpw, hbuf, hebl, hel, hbs⟩ := hvec
  have hchl := sumcheck_length hrun
  rw [List.length_replicate] at hchl
  have ecap : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0 +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap = top + 18446744073709551448#64 := by
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.cap]; bv_omega
  have elen : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0 +
      BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551464#64 := by
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.len]; bv_omega
  rw [ecap] at hcap
  have eptr : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0 +
      BitVec.ofNat 64 GenF.Layouts.Vec.ptr = top + 18446744073709551456#64 := by
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.ptr]; bv_omega
  rw [eptr] at hptr
  simp only [List.length_map] at hlc hebl
  -- the challenges' buffer: its block, apart from the entry's blocks, and the challenges in it
  have hbufs : bufs = buf := by
    rw [hbs, List.flatten_eq_nil_iff.2 fun l hl => ?_, List.append_nil]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hel k (by simp only [List.length_map]; omega) hk).2
  have hbe0 : cap = 0 → bufs = [] := fun hc => by
    rw [hbufs]
    exact (hbuf.resolve_right fun h => by simp only [GenF.Layouts.E.byteSize] at h; omega).2
  have hbe1 : 0 < cap → bufs = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => by
    obtain ⟨-, b, hb, ha, hs⟩ := hbuf.resolve_left (by simp only [GenF.Layouts.E.byteSize]; omega)
    rw [hbufs, hb]
    simp only [GenF.Layouts.E.byteSize] at hs
    cases b; simp only at ha hs; simp [ha, hs]
  have hblk : 0 < cap → (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ∈ bufs := fun hc => by
    obtain ⟨-, b, hb, ha, hs⟩ := hbuf.resolve_left (by simp only [GenF.Layouts.E.byteSize]; omega)
    rw [hbufs, hb]
    simp only [GenF.Layouts.E.byteSize] at hs
    cases b; simp only at ha hs; simp [ha, hs]
  rw [elen, List.length_map, hchl] at hlen
  simp only [GenF.Layouts.E.byteSize] at hpw
  have hl' : ∀ b ∈ live, b ∈ lv' := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ (hl b hb))
  have hbO : 0 < maxHeight heights → (⟨q.toNat, alignSize (24 * maxHeight heights)⟩ : Hole) ∈ lv' ∧
      (⟨q.toNat, alignSize (24 * maxHeight heights)⟩ : Hole) ∉ live := by
    intro hn0
    have hnd := hM.nodup
    rw [hpos hn0] at hnd
    refine ⟨hperm.mem_iff.2 (List.mem_append_right _ ?_), (List.nodup_cons.1 hnd).1⟩
    rw [hpos hn0]; exact List.mem_cons_self ..
  refine sc_ok hp hL hae hDA1 hDe hroom h16 hM' hx2 hl' (fun y hy => (hOs y hy).1) hn hbO e2 e18 e26 hcap
    (by omega) hlen fun r1 M1 lv1 f2 f8 f9 f11 f18 f19 _ f21 f22 _ _ _ f26 _ g0 gp hM1 hF1 => ?_
  have hl1 : ∀ b ∈ live, b ∈ lv1 := fun b hb => by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · rw [g0 hn0]; exact hl' b hb
    · rw [gp hn0]
      exact (List.mem_erase_of_ne fun e => (hbO hn0).2 (by rw [← e]; exact hb)).2 (hl' b hb)
  refine pt_alloc hp hL hae hDA2 hF hH (by omega) h16 hM1 hx2 hl1 hn f2 f11 f18 hstop
    (fun hn0 r2 k2 k8 k9 k19 k21 k22 k26 => ?_) fun pp r2 M2 hn0 k2 k8 k9 k19 k21 k22 k26 k10 k11 k18 qa qb qt
      m072 m112 hM2 hF2 => ?_
  · rw [g0 hn0] at hM1 hF1
    have e9 : r2 .x9 = ptr := by rw [k9, f9, hptr]
    refine hz hn0 r2 M1 k2 (k8.trans f8) (k9.trans f9) (k19.trans (f19.trans hcap.symm)) (k21.trans f21)
      (k22.trans f22) (k26.trans f26) hM1 hF1 ⟨cap, k19.trans f19, by omega, fun hc => ?_, fun hc => ?_,
        fun hc => ?_⟩
    · rw [e9]
      exact ⟨hperm.mem_iff.2 (List.mem_append_left _ (hblk hc)), fun h => hbn _ (hblk hc) (hl _ h)⟩
    · rw [hbe0 hc] at hperm; exact hperm
    · rw [hbe1 hc] at hperm; rw [e9]; exact hperm
  · rw [gp hn0] at hM1 hF1 hF2 hM2
    have e9 : r2 .x9 = ptr := by rw [k9, f9, hptr]
    have hc : 0 < cap := by omega
    have hneq : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ≠ ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ :=
      fun e => hbn _ (hblk hc) (by rw [e, hpos hn0]; exact List.mem_cons_self ..)
    have hbm := (List.mem_erase_of_ne hneq).2 (hperm.mem_iff.2 (List.mem_append_left _ (hblk hc)))
    obtain ⟨b1, b2, -⟩ := hM1.blk hbm
    simp only at b1 b2
    have hle16 := le_alignSize (16 * cap)
    have hW0 := hM.2.2.2.2.1
    have hsl := hW0.stackLimit_ge
    obtain ⟨a1, a2, a3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hW0
    have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
    have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
    have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
    have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
    have kp : ∀ y : Word, ptr.toNat ≤ y.toNat → y.toNat < ptr.toNat + 16 * cap → M2.getMem y = M'.getMem y := by
      intro y y1 y2
      have ns : ¬ StepW env (lv'.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩)
          (top + 18446744073709551040#64) y := by
        rintro (⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩)
        · omega
        · exact h
        · omega
        · exact hp ⟨_, hbm, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
      rw [hF2 y ns (by omega) (by omega) (by omega) (by omega) (by omega), hF1 y ns]
      unfold spill3
      rw [MachineState.getMem_setMem_ne fun e => by subst e; omega,
        MachineState.getMem_setMem_ne fun e => by subst e; omega,
        MachineState.getMem_setMem_ne fun e => by subst e; omega]
    refine hk pp r2 M1 M2 hn0 k2 (k8.trans f8) (k9.trans f9) (k19.trans (f19.trans hcap.symm)) (k21.trans f21)
      (k22.trans f22) (k26.trans f26) (by rw [k10, f9]) k11 k18 qa qb qt m072 m112 hM2 hF1 hF2
      ⟨cap, k19.trans f19, hlc, by omega, ?_, ?_, ?_, fun j hj => ?_⟩
    · rw [e9]; exact hbm
    · rw [e9]; exact fun h => hbn _ (hblk hc) (hl _ h)
    · rw [hbe1 hc] at hperm; rw [e9]; exact hperm
    · rw [e9]
      have hv := (hel j (by simp only [List.length_map]; omega) (by omega)).1
      simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map,
        BitVec.add_zero] at hv
      have e0 : (ptr + BitVec.ofNat 64 (16 * j)).toNat = ptr.toNat + 16 * j := toNat_off (by omega)
      have e8 : (ptr + BitVec.ofNat 64 (16 * j) + 8#64).toNat = ptr.toNat + 16 * j + 8 := toNat_off8 (by omega)
      exact ⟨(kp _ (by omega) (by omega)).trans hv.1, (kp _ (by omega) (by omega)).trans hv.2⟩

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_ok

/-- **`sumcheck`'s `Ok` words** in its result at the frame's `0x198`: the challenges' length and the claim's limbs. -/
theorem sc_words {t : Model.TState} {bs : List Hole} {target : E} {eqs : List (Option E)} {trp : Word}
    {lv lv' : List Hole} {M0 M' : MachineState} {ch : List E} {c : E} {t₁ : Model.TState}
    (hrun : (Model.TM.sumcheck target 4 eqs).run t = some ((ch, c), t₁))
    (hpost : ScPost env t bs target eqs (top + 18446744073709551448#64) trp lv lv' M0 M') :
    M'.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 ch.length ∧
      M'.getMem (top + 18446744073709551472#64) = (Model.limbs c).1 ∧
      M'.getMem (top + 18446744073709551480#64) = (Model.limbs c).2 := by
  unfold ScPost at hpost
  rw [hrun] at hpost
  obtain ⟨_, -, -, hvec, ⟨hc0, hc1⟩, -⟩ := hpost
  obtain ⟨_, _, _, _, -, -, hlen, -⟩ := hvec
  have elen : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0 +
      BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551464#64 := by
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.len]; bv_omega
  have e0 : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1 +
      BitVec.ofNat 64 GenF.Layouts.E.c0 = top + 18446744073709551472#64 := by
    simp only [GenF.Layouts.VecEE.f1, GenF.Layouts.E.c0]; bv_omega
  have e1 : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1 +
      BitVec.ofNat 64 GenF.Layouts.E.c1 = top + 18446744073709551480#64 := by
    simp only [GenF.Layouts.VecEE.f1, GenF.Layouts.E.c1]; bv_omega
  rw [elen, List.length_map] at hlen
  rw [e0] at hc0
  rw [e1] at hc1
  exact ⟨hlen, hc0, hc1⟩

/-- **The blocks in use, by count**: a list holding the duplicate-free `l'` and no longer is a permutation of it. -/
theorem perm_of_sub {l l' : List Hole} (hn' : l'.Nodup) (hs : ∀ b ∈ l', b ∈ l)
    (hlen : l.length ≤ l'.length) : l.Perm l' :=
  ((List.subperm_of_subset hn' hs).perm_of_length_le hlen).symm

end Rv64mc.ProofF.Bus.TableSumcheck
