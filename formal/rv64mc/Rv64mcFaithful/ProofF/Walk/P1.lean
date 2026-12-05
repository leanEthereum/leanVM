/-
  Rv64mcFaithful.ProofF.Walk.P1

  **P1** (labels 0 to 150): `next_scalars(8)` on the transcript `Transcript::new` left (labels 146 to 150, `seg3`),
  its post read into `C1` by cases on the Model (the announced scalars' `Vec` in the frame and the heap past entry 1 of
  `walkCosts`, or the `Err` tag), and `g1`, the segments of `P1Front`, `P1Tr`, `P1Tr2` and `seg3` composed.

  ## Main results

  * `room_ns`, `seg3`, `g1`
-/

import Rv64mcFaithful.ProofF.Walk.P1Tr2

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (C1)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`next_scalars(8)`'s room**: entry `1` of `walkCosts`, from the entry's budget (`Cut.budget_call` at `j = 1`,
nothing allocated yet). -/
theorem room_ns (V : Ent) : V.τ + collectP 8 ≤ V.τ + walkP V.bc V.pi V.pf := by
  have := Cut.budget_call (τ := V.τ) (τ0 := V.τ) (own := 0) (j := 1) (bc := V.bc) (pi := V.pi) (pf := V.pf)
    (by simp [Cut.spentTo, walkCosts]) (Nat.zero_le _) (by simp [walkCosts])
  simpa [walkCosts] using this

set_option maxHeartbeats 272000 in -- one executor run over `next_scalars`' call, then `C1`'s two Model cases
set_option rv_sym.heap true in
/-- **Labels 146 to 150**: `next_scalars(8)` from `S146`, its stop discharged (`room_ns`, `walkT0`'s ground), its
post read into `C1`. -/
theorem seg3 (hO : Ok V L need) (hK : K1 V) (r : Reg → Word) (M : MachineState)
    (hS : S146 V r M) : At V 292 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.frn
  obtain ⟨nN, hns, hnN⟩ := hO.callees.nextScalars
  obtain ⟨h2, h18, h23, h19, h20, h22, h24, hT, hq, hsv, hsw, hcd⟩ := hS
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hcd
  have hst : V.env.Static M := V.env.static_frameW hO.pre.1.2.2.1 hsw fun a hw => by
    have := V.env.layout; omega
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.pbs, b ∈ V.live ∧ InHeapB V.env b := fun b hb =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b hb).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [302] with [hL, hnN] using [hns (walkT0 V.bc V.pi V.pf) V.pbs V.live [] V.τ]
  · exact fun b hb => (hblk b hb).1
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [hq]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · exact fun b hb => .inl (by have := hab b hb; rw [e1048]; omega)
  · obtain ⟨g, hA, -, hτ⟩ := hO.pre.1.2.2.2.1.2
    exact ⟨g, allocAt_keep hA hsw fun a h => ⟨by omega, by omega⟩, by simp, hτ⟩
  · intro fr st r' m' hs hacc
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x12, show (8#64).toNat = 8 from rfl] at hs
    refine hO.hstop fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · -- Budget note: `next_scalars`' `HeapStop` goes to `¬ Room` for `walkP`, by `Cut.budget_call` at `j = 1`
      -- (`room_ns`).
      exact .inl fun hR => h (by have := room_ns V; unfold Room at hR ⊢; omega)
    · -- Budget note: `next_scalars`' `Fail` cannot hold at `walkT0` (`not_nextScalarsFail_walkT0`).
      exact absurd h (not_nextScalarsFail_walkT0 _ _ _ _)
  obtain ⟨g', lv', hA', hP', hpost⟩ := hret1_16
  simp only [show (8#64).toNat = 8 from rfl] at hP' hpost
  obtain ⟨g, hA, -, hτ⟩ := hO.pre.1.2.2.2.1.2
  have hout : ∀ a : Word, ((V.sp + 1048#64).toNat ≤ a.toNat ∧
      a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize) →
      V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by
    simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize, e248, e1048] at ha; omega
  have hc := hret1_14
  simp only [Tactic.rf_set_x1] at hc
  have hfw := hO.hw_call (hO.hw_of_sw hsw) hc (by rw [Tactic.rf_get_x2]; omega) (fun a ha => by
      simp only [Tactic.rf_get_x10, Tactic.rf_get_x11] at ha
      exact ⟨(hout a ha).1, by have := (hout a ha).2; omega⟩)
    fun b hb => ⟨hb, List.not_mem_nil⟩
  have hsv1 := hO.saved_call hc (by rw [Tactic.rf_get_x2]) (fun a ha => by
    simp only [Tactic.rf_get_x10, Tactic.rf_get_x11] at ha
    exact (hout a ha).2) hsv
  have hhi : g'.list.hi ≤ V.τ + collectP 8 := post_hi hA.1 hτ hA'.1 hP' V.env.alloc_ok.2.1
  have hsp2 : Cut.spentTo V.bc V.pi V.pf 2 = walkOwnP V.bc V.pi V.pf + collectP 8 := by
    simp [Cut.spentTo, walkCosts]
  refine hK lv' _ m1 ⟨⟨hpre, (Tactic.rf_get_x2 ..).trans hO.sp_eq.symm, hfw, hret1_15, hret1_17.trans hcd, hsv1,
    hO.bytecode_of hfw⟩,
    (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x23 ..).trans h23,
    ⟨(Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x22 ..).trans h22, (Tactic.rf_get_x20 ..).trans h20,
      (Tactic.rf_get_x19 ..).trans h19⟩, not_nextScalarsFail_walkT0 _ _ _ _, ?_⟩
  simp only [hO.sl_eq]
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  -- the heap at `C1`: the entry's budget past entry `1` of `walkCosts` (`next_scalars`' drift)
  have hbud : V.τ + collectP 8 + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 2 + 0 := by
    rw [hsp2]; omega
  split
  · rename_i ann t1 hrun
    rw [hrun] at hpost
    obtain ⟨bufs, hperm, hnew, hvec, hcap, htr, hpa⟩ := hpost
    have hnd := canon_nodup hA'.1.2.2.1
    refine ⟨bufs, hvec, ?_, ⟨etA ▸ htr, ?_⟩, ⟨hperm, fun b hb => ⟨hnew b hb, ?_⟩, ?_,
      ⟨_, ⟨g', hA', by simp, hhi⟩, hbud⟩,
      Nat.zero_le _⟩⟩
    · rw [show collectCap 8 = 8 by decide] at hcap; simpa [GenF.Layouts.Vec.cap] using hcap
    · rw [etA, hpa]; unfold proofAddr; rw [addK_addK]; exact hq
    · have hb' : b ∈ lv' := hperm.symm.subset (List.mem_append_left _ hb)
      have := hA'.1.2.2.1.block b hb'
      rw [hA'.1.1, hA'.1.2.1] at this
      unfold InHeapB; simp only [Hole.stop] at this; omega
    · exact (List.nodup_append.1 (hperm.nodup_iff.1 hnd)).1
  · rename_i hrun
    rw [hrun] at hpost
    obtain ⟨hperm, ⟨-, htag⟩, -, -⟩ := hpost
    refine ⟨by simpa using htag, ⟨by simpa using hperm, fun b hb => absurd hb List.not_mem_nil, List.nodup_nil,
      ⟨_, ⟨g', hA', by simp, hhi⟩, hbud⟩, Nat.zero_le _⟩⟩

/-- **P1** (labels 0 to 150): the prologue, the inlined `Transcript::new`, `next_scalars(8)`, to `C1`. -/
theorem g1 : G1 := fun _ _ _ hO hK =>
  seg0 hO fun _ _ h0 => seg1 hO (fun _ _ h1 => seg2 hO (fun _ _ h2 => seg3 hO hK _ _ h2) _ _ h1) _ _ h0

/-- info: 'Rv64mc.ProofF.Walk.room_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room_ns

/-- info: 'Rv64mc.ProofF.Walk.seg3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg3

/-- info: 'Rv64mc.ProofF.Walk.g1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g1

end Rv64mc.ProofF.Walk
