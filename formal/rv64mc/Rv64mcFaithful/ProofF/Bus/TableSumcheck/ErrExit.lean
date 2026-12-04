/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrExit

  **`table_sumcheck` after `sumcheck`'s `Err`, to `TableSumcheckPost`** (labels 93 to 137, 1515 to 1535): from
  `front_call`'s continuation with `sumcheck`'s `none`, `Mx` across the call, then `sc_err_path` with the live set as
  at the entry, the error copied to the output slot, and `tableSumcheckRust`'s `none`.

  ## Main results

  * `TrOut`, `tsc_none`, `out_safe`, `call_mx`, `call_err`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.FrontCall
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrPath
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`sumcheck`'s `none` is `tableSumcheckRust`'s.** -/
theorem tsc_none {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState}
    (h : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = none) :
    (Model.tableSumcheckRust tables heights busForms cps fps eqp target).run t = none := by
  unfold Model.tableSumcheckRust
  simp only [StateT.run_bind]
  rw [show heights.foldl max 0 = maxHeight heights from rfl, h]
  rfl

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tsc_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsc_none

/-- **The transcript's bytes**, what the code after `sumcheck` writes besides its stack and the heap until an exit
writes the output slot. -/
def TrOut (regs : Reg → Word) (m : MachineState) (a : Word) : Prop :=
  (trAddr regs m).toNat ≤ a.toNat ∧ a.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize

/-- **The output slot and the transcript lie above the frame or inside blocks in use at the entry**
(`TranscSlotPre`). -/
theorem out_safe {regs : Reg → Word} {m : MachineState} {live : List Hole} {t : Model.TState} {bs : List Hole}
    {trp sl : Word} (hpre : TranscSlotPre env live bs top trp sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hsl0 : regs .x10 = sl) (htrA : trAddr regs m = trp) :
    ∀ y, TableSumcheckOut regs m y → top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat := by
  obtain ⟨-, ⟨-, hdT, -, -⟩, hoT, -, hdS, -, hoS, -⟩ := hpre
  simp only [DstOk, OffFree, GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize]
    at hdT hoT hdS hoS
  intro y hy
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hsl0] at h1 h2
    simp only [GenF.Layouts.ResultTableEvaluations.byteSize] at h2
    rcases hdS with h | h | h
    · omega
    · exact .inl (by omega)
    · rcases hoS with h' | h' | ⟨b, hb, hb1, hb2⟩
      · omega
      · omega
      · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · rw [htrA] at h1 h2
    simp only [GenF.Layouts.Transcript.byteSize] at h2
    rcases hdT with h | h | h
    · omega
    · exact .inl (by omega)
    · rcases hoT with h' | h' | ⟨b, hb, hb1, hb2⟩
      · omega
      · omega
      · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **`Mx` across the `sumcheck` call**, for an `Out` holding the transcript and lying above the frame or inside
blocks in use at the entry (so it meets `Mx.call`'s and the exits' conditions); the call writes the slot at
`0x198`, below the saves, and the transcript. -/
theorem call_mx (hae : env.alloc = AllocEnv.image) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {live lv lv' : List Hole} {τ' : Nat} {g' : LHeap}
    {trp : Word} {M0 M' : MachineState} (hM : Mx env (fun _ => False) live lv τ' top ret regs m M0)
    (hl : ∀ b ∈ live, b ∈ lv)
    (hfr : FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trp.toNat ≤ a.toNat ∧ a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize)) M0 M')
    (hA' : AllocAt env.alloc M' g' lv') (hs : env.Static M') (hc : M'.code = M0.code) {Out : Word → Prop}
    (hOt : ∀ a : Word, trp.toNat ≤ a.toNat → a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize → Out a)
    (hOut : ∀ y, Out y → top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) :
    (∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat)) ∧
    Mx env Out live lv' g'.list.hi top ret regs m M' := by
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hW := hM.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  obtain ⟨f1, -, f3, -⟩ := allocFacts env hW
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have b1 : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have b2 : (top + 18446744073709551040#64).toNat ≤ top.toNat - 104 := by omega
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM.blk (hl b hb)
  have hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat) := by
    intro y hy
    rcases hOut y hy with h | ⟨b, hb, hm⟩
    · exact ⟨by omega, by omega, .inl (by omega)⟩
    · have := hblk b hb
      have hm' := hm
      simp only [Hole.Mem, Hole.stop] at hm'
      have c1 : ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) := by omega
      have c2 : ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) := by omega
      exact ⟨c1, c2, .inr ⟨b, hb, hm⟩⟩
  refine ⟨hOs, (hM.mono fun _ h => h.elim).call hx2 b1 hl b2 (fun a ha => ?_) (fun y hy => (hOs y hy).1) hfr hA'
    le_rfl hs hc⟩
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [GenF.Layouts.ResultVecEE.byteSize] at h2
    exact .inl ⟨by omega, by omega⟩
  · exact .inr (hOt a h1 h2)

/-- **`sumcheck`'s `Err`, to the return**: from `front_call`'s continuation with `sumcheck`'s `none` (the memory
`M0` before the call, `M'` after), `Mx` with `TableSumcheckOut` across the call, `sc_err_path` with the output slot
`sl` read from the frame's spill, and `TableSumcheckPost`'s `none` arm at the live set the entry's. -/
theorem call_err (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ D : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole} {trp sl : Word}
    (hpre : TranscSlotPre env live bs top trp sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hsl0 : regs .x10 = sl) (htrA : trAddr regs m = trp) (hn : maxHeight heights ≤ 0x0555555555555555)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {r' : Reg → Word} {M0 M' : MachineState} {lv lv' : List Hole} {g' : LHeap} {τ' : Nat} {q : Word}
    (e2 : r' .x2 = top + 18446744073709551040#64) (e18 : r' .x18 = BitVec.ofNat 64 (maxHeight heights))
    (e26 : r' .x26 = q) (hM : Mx env (fun _ => False) live lv τ' top ret regs m M0)
    (hfr0 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 128 →
      M0.getMem y = (mem1 m top ret regs).getMem y)
    (h0 : maxHeight heights = 0 → lv = live)
    (hpos : 0 < maxHeight heights → lv = ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ :: live)
    (hfr : FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trp.toNat ≤ a.toNat ∧ a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize)) M0 M')
    (hA' : AllocAt env.alloc M' g' lv') (hs : env.Static M') (hc : M'.code = M0.code)
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = none)
    (hpost : ScPost env t bs target (List.replicate (maxHeight heights) none) (top + 18446744073709551448#64) trp lv
      lv' M0 M') :
    At p i Q ret top rest 186 r' M' := by
  unfold ScPost at hpost
  rw [hrun] at hpost
  obtain ⟨hperm, htag, herr, hnf⟩ := hpost
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hW := hM.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  obtain ⟨f1, -, f3, -⟩ := allocFacts env hW
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t080 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := toNat_neg rfl (by omega)
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · rw [h0 hn0]; exact hb
    · rw [hpos hn0]; exact List.mem_cons_of_mem _ hb
  obtain ⟨hOs, hM'⟩ := call_mx hae hx2 (by omega) hM hl hfr hA' hs hc (Out := TableSumcheckOut regs m)
    (fun a h1 h2 => .inr ⟨by rw [htrA]; exact h1, by rw [htrA]; exact h2⟩) (out_safe hpre hsl0 htrA)
  obtain ⟨-, ⟨-, hdT, -, -⟩, -, -, hdS, hal, hoS, -⟩ := hpre
  simp only [DstOk, OffFree, GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize]
    at hdT hdS hoS
  have hl' : ∀ b ∈ live, b ∈ lv' := fun b hb => hperm.mem_iff.2 (hl b hb)
  -- the output slot: above the frame or inside one block in use, in a window
  -- under `True →`, so that `omega` does not read its existential
  have hst : True → top.toNat ≤ sl.toNat ∨ ∃ b ∈ live, b.addr ≤ sl.toNat ∧ sl.toNat + 24 ≤ b.addr + b.size := by
    intro _
    rcases hdS with h | h | h
    · omega
    · exact .inl (by omega)
    · rcases hoS with h' | h' | ⟨b, hb, hb1, hb2⟩
      · omega
      · omega
      · exact .inr ⟨b, hb, hb1, hb2⟩
  have hSR : (top.toNat ≤ sl.toNat ∧ sl.toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ sl.toNat ∧ sl.toNat + 24 ≤ env.alloc.top) := by
    rcases hdS with h | h | h
    · omega
    · exact .inl (by omega)
    · exact .inr (by omega)
  clear hoS hdS
  -- the output slot's address, spilled at the frame's `0x38`
  have hslw : M'.getMem (top + 18446744073709551080#64) = sl := by
    rw [hfr _ fun hw => ?_, hfr0 _ (by omega) (by omega), (mem1_read m top ret regs).2.2.2.2.2.2.2.2.1, hsl0]
    rcases hw with h | h | h | h
    · omega
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [GenF.Layouts.ResultVecEE.byteSize] at h2; omega
      · simp only [GenF.Layouts.Transcript.byteSize] at h2
        rcases hdT with h | h | h
        · omega
        · omega
        · omega
    · omega
    · omega
  have hsw : sl.toNat + 24 ≤ 2 ^ 64 := by omega
  have s8 : (sl + 8#64).toNat = sl.toNat + 8 := by bv_omega
  have s16 : (sl + 16#64).toNat = sl.toNat + 16 := by bv_omega
  have hwin : ∀ x : Word, sl.toNat ≤ x.toNat → x.toNat + 8 ≤ sl.toNat + 24 → inWindow x 8 = true := by
    intro x h1 h2
    rcases hSR with h | h
    · exact hW.stackObj (by omega) (by omega)
    · exact hW.heap (by omega) (by omega)
  have hOo : ∀ x : Word, sl.toNat ≤ x.toNat → x.toNat < sl.toNat + 24 → TableSumcheckOut regs m x :=
    fun x h1 h2 => .inl ⟨by rw [hsl0]; exact h1, by rw [hsl0]; exact h2⟩
  have hbO : 0 < maxHeight heights → (⟨q.toNat, alignSize (24 * maxHeight heights)⟩ : Hole) ∈ lv' ∧
      (⟨q.toNat, alignSize (24 * maxHeight heights)⟩ : Hole) ∉ live := by
    intro hn0
    have hnd := hM.nodup
    rw [hpos hn0] at hnd
    exact ⟨hperm.mem_iff.2 (by rw [hpos hn0]; exact List.mem_cons_self ..), (List.nodup_cons.1 hnd).1⟩
  have htag' : M'.getMem (top + 18446744073709551448#64) = 18446744073709551615#64 := by
    rw [show top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset =
      top + 18446744073709551448#64 from BitVec.add_zero _] at htag
    exact htag
  have e456 : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0 =
      top + 18446744073709551456#64 := by
    simp only [GenF.Layouts.ResultVecEE.Err.f0]; bv_omega
  refine sc_err_path hp hL hae hDA hDA8 hDe hroom h16 (Out := TableSumcheckOut)
    (spec := fun r' m' lv => TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m
      r' m' lv) hM' hx2 hl' hOs hn hbO hslw (hst trivial) hsw hal (hwin _ (by omega) (by omega))
    (hwin _ (by omega) (by omega)) (hwin _ (by omega) (by omega)) (hOo _ (by omega) (by omega))
    (hOo _ (by omega) (by omega)) (hOo _ (by omega) (by omega)) htag' e2 e18 e26 (fun r' m' h => hk r' m' h)
    fun lv'' M'' f0 fp _ e0 e8 _ => ?_
  have hpl : lv''.Perm live := by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with hn0 | hn0
    · rw [f0 hn0, ← h0 hn0]; exact hperm
    · have := hperm.erase ⟨q.toNat, alignSize (24 * maxHeight heights)⟩
      rw [hpos hn0, List.erase_cons_head] at this
      rw [fp hn0]; exact this
  refine ⟨⟨fun b hb _ => hpl.mem_iff.2 hb, fun b hb hbl => absurd (hpl.mem_iff.1 hb) hbl⟩, fun r'' => ?_⟩
  unfold TableSumcheckPost
  rw [tsc_none hrun]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨ch, c, t₁, h, -⟩)
    · exact hnf h
    · rw [hrun] at h; exact absurd h (by simp)
  · refine ⟨hpl, ?_, ?_⟩
    · rw [hsl0, show sl + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.tagOffset = sl from BitVec.add_zero _]
      exact e0
    · unfold ErrWordOk at herr ⊢
      rw [e456] at herr
      rw [hsl0, show sl + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.f0 = sl + 8#64 from rfl, e8]
      exact herr

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.call_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_err

end Rv64mc.ProofF.Bus.TableSumcheck
