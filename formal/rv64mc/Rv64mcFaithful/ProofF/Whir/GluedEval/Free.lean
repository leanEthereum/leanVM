/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Free

  **What the frees share**: a callee's step at the frame's base keeps the frame's slots and, with the blocks it must
  keep in use, the query loop's frame (`qf_keep`); `deallocate`'s frame with the store to `used`.

  ## Main results

  * `step_at`, `step_wr`, `qf0_keep`, `qf_keep`, `free_frame`, `perm_free`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Heap (StepW allocAt_keep)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

/-! ## The allocator's static -/

/-- The allocator's static's address as a word. -/
theorem heap_toNat : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by
  have := env.stat_le_stack; have := env.stackLimit.isLt
  rw [BitVec.toNat_ofNat]; omega

/-- The static holds `used`. -/
theorem stat_ge : 8 ≤ env.alloc.statSize :=
  (env.alloc_fields.2.2.1 env.alloc.usedOff (by simp)).2.trans' (by omega)

/-- The `HoleList`'s address as a number. -/
theorem list_toNat : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by
  have := env.stat_le_stack; have := env.stackLimit.isLt; have := stat_ge (env := env)
  rw [BitVec.toNat_add, heap_toNat, BitVec.toNat_ofNat]; omega

/-- `used` is in a window. -/
theorem used_win {top : Word} {m : MachineState} (hW : WindowsH env top m) (hs : env.stackLimit.toNat ≤ top.toNat) :
    inWindow (BitVec.ofNat 64 env.alloc.heap) 8 = true :=
  hW.alloc hs (by rw [heap_toNat]) (by rw [heap_toNat]; exact Nat.add_le_add_left stat_ge _)

/-- `used` is aligned. -/
theorem used_al : (BitVec.ofNat 64 env.alloc.heap).toNat % 8 = 0 := by
  rw [heap_toNat]; exact env.alloc_fields.1

/-- `used` holds no code. -/
theorem used_code {top : Word} {m m1 : MachineState} (hW : WindowsH env top m) (hs : env.stackLimit.toNat ≤ top.toNat)
    (hc : m1.code = m.code) : noCodeAt m1 (BitVec.ofNat 64 env.alloc.heap) 8 = true :=
  (hW.after hc).noCodeAt (used_win hW hs) (by decide)

/-! ## A callee's step -/

/-- **A frame slot is outside a step's set at the frame's base.** -/
theorem step_at (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} {o : Nat} (ho : o < 0x1c0) :
    ¬ StepW X.env lv X.sp (X.at_ o) := by
  have e := hH.at_toNat ho
  have := hH.sp_toNat
  have := hH.room
  have := X.env.stat_le_stack
  have := X.env.layout
  have hwf := hH.wf
  unfold WinFacts at hwf
  rintro (h | h | h | h)
  · omega
  · exact h
  · omega
  · omega

/-- **A step's set at the frame's base within the call's**, its blocks in use the caller's among them. -/
theorem step_wr (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} (hl : ∀ b ∈ X.live, b ∈ lv) {a : Word}
    (h : StepW X.env lv X.sp a) : X.Wr a := by
  have := hH.sp_toNat
  have := hH.x2
  exact StepW.heapW h (fun b hb _ => hl b hb) (by rw [hH.x2]; omega)

/-- **The subspace built, kept** by a step at the frame's base whose blocks in use hold the subspace's and the
caller's. -/
theorem qf0_keep (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {bR bI : List Hole} {lv : List Hole} {r R : Reg → Word} {M M' : MachineState}
    (hQ : QF0 X ml qs qw s bR bI r M) (hF : FrameW (StepW X.env lv X.sp) M M')
    (hl : ∀ b ∈ bR ++ bI ++ X.live, b ∈ lv) (hbh : ∀ b ∈ bR ++ bI, InHeapB X.env b) (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) : QF0 X ml qs qw s bR bI R M' := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have := X.env.stat_le_stack
  have := X.env.layout
  have hao := X.env.alloc_ok.2.2.1
  obtain ⟨hFr, hWt, hg, hml, hnew, hSl, hSub, h128, h8⟩ := hQ
  have hgb := hH.gb_heap hFr hWt hg
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩ := hFr
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hl b (List.mem_append_right _ hb)
  have kA : ∀ o, o < 0x1c0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hF _ (step_at hH ho)
  have kW : ∀ c, c < 56 → M'.getMem (X.regs .x11 + BitVec.ofNat 64 c) =
      M.getMem (X.regs .x11 + BitVec.ofNat 64 c) := fun c hc => hF _ fun h => (hH.hdr_out hc).2.1 (step_wr hH hlv h)
  -- a block of the heap that stays in use
  have kB : ∀ b, b ∈ lv → InHeapB X.env b → ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
      ¬ StepW X.env lv X.sp x := fun b hbl hbh x h1 h2' hw => by
    unfold InHeapB at hbh
    rcases hw with h | h | h | ⟨-, -, h3⟩
    · omega
    · exact h
    · omega
    · exact h3 ⟨b, hbl, List.not_mem_nil, h1, h2'⟩
  have kH : ∀ o c, o + c < 0x1c0 → ¬ StepW X.env lv X.sp (X.at_ o + BitVec.ofNat 64 c) := fun o c ho => by
    rw [at_add]; exact step_at hH ho
  refine ⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hg, hml, hnew, ?_, ?_, ?_, ?_⟩
  · rw [kA _ (by decide)]; exact f1
  · rw [kA _ (by decide)]; exact f2
  · rw [kA _ (by decide)]; exact f3
  · rw [kA _ (by decide)]; exact f4
  · rw [kA _ (by decide)]; exact f5
  · rw [kA _ (by decide)]; exact f6
  · rw [kA _ (by decide)]; exact f7
  · rw [kA _ (by decide)]; exact f8
  · rw [kA _ (by decide)]; exact f9
  · rw [kA _ (by decide)]; exact f10
  · rw [kA _ (by decide)]; exact f11
  · rw [kA _ (by decide)]; exact f12
  · rw [kA _ (by decide)]; exact f13
  · exact FrameW.trans hFW hF fun a ha => step_wr hH hlv ha
  · exact EnvH.static_frameW hSt hF fun a ha => StepW.static_apart ha
  · exact hc.trans hcode
  · obtain ⟨hW, hX⟩ := hWt
    show GluedWeightAtH M' (X.regs .x11) X.g X.gb ∧ EListAtH M' (X.regs .x12) (X.x.map Model.limbs)
    rw [hg] at hW ⊢
    obtain ⟨-, -, -, -, ⟨gb', hgw, hgb'⟩, -⟩ := hH.pre
    refine ⟨gw_keep hW hF (fun c hc hw => (hH.hdr_out hc).2.1 (step_wr hH hlv hw))
      fun b hb x h1 h2' => kB b ?_ (hgb b hb) x h1 h2', ?_⟩
    · have hFW' : FrameW X.Wr X.m M := hFW
      rw [hg] at hgw
      have := gw_blocks_eq hgw hW fun c hc => hFW' _ (hH.hdr_out hc).2.1
      subst this
      exact hlv b (hgb' b hb).1
    · obtain ⟨-, -, -, -, -, -, hK, -, -⟩ := hH.pre
      refine elist_keep hX fun a h1 h2' => hF a fun hw => ?_
      simp only [List.length_map] at h2'
      exact hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2')
        (StepW.mono hw hlv (by rw [hx2]; omega))
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hSl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA _ (by decide)]; exact s1
    · rw [kA _ (by decide), kW _ (by decide)]; exact s2
    · rw [kA _ (by decide), kW _ (by decide)]; exact s3
    · rw [kA _ (by decide)]; exact s4
    · rw [kA _ (by decide)]; exact s5
    · rw [kA _ (by decide)]; exact s6
  · obtain ⟨b1, b2, hr, hi, he⟩ := hSub
    refine ⟨b1, b2, KVecAtH.keep hr hF ⟨?_, ?_, ?_⟩ (fun b hb => kB b (hl b (by simp [he, hb]))
      (hbh b (by simp [he, hb]))),
      KVecAtH.keep hi hF ⟨?_, ?_, ?_⟩ (fun b hb => kB b (hl b (by simp [he, hb])) (hbh b (by simp [he, hb]))), he⟩ <;>
    · simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
        GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_assoc]
      exact kH _ _ (by decide)
  · rw [kA _ (by decide)]; exact h128
  · rw [kA _ (by decide), kA _ (by decide)]; exact h8

/-- **The query loop's frame, kept** by such a step. -/
theorem qf_keep (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {bR bI : List Hole} {lv : List Hole} {r R : Reg → Word} {M M' : MachineState}
    (hQ : QF X ml qs qw s bR bI r M) (hF : FrameW (StepW X.env lv X.sp) M M')
    (hl : ∀ b ∈ bR ++ bI ++ X.live, b ∈ lv) (hbh : ∀ b ∈ bR ++ bI, InHeapB X.env b) (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) : QF X ml qs qw s bR bI R M' := by
  have kA : ∀ o, o < 0x1c0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hF _ (step_at hH ho)
  obtain ⟨hQ0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := hQ
  exact ⟨qf0_keep hH hQ0 hF hl hbh hc h2, (kA _ (by decide)).trans m1, (kA _ (by decide)).trans m2,
    (kA _ (by decide)).trans m3, (kA _ (by decide)).trans m4, (kA _ (by decide)).trans m5,
    (kA _ (by decide)).trans m6, (kA _ (by decide)).trans m7, (kA _ (by decide)).trans m8,
    (kA _ (by decide)).trans m9, (kA _ (by decide)).trans m10, (kA _ (by decide)).trans m11,
    (kA _ (by decide)).trans m12, (kA _ (by decide)).trans m13⟩

/-- **`deallocate`'s frame with the store to `used`**: a step's set at the frame's base. -/
theorem free_frame {lv : List Hole} {M m1 : MachineState} {w : Word} (h : FrameW (StepW X.env lv X.sp) M m1) :
    FrameW (StepW X.env lv X.sp) M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) := by
  have := X.env.stat_le_stack
  have := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by
    have := (X.env.alloc_fields.2.2.1 X.env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  exact h.setMem (StepW.static (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))

/-- The blocks in use after freeing `b` from the function's own. -/
theorem perm_free {lv own live : List Hole} {b : Hole} (h : lv.Perm (own ++ [b] ++ live)) :
    (lv.erase b).Perm (own ++ live) :=
  (h.erase b).trans (List.perm_iff_count.2 fun a => by
    simp only [List.count_erase, List.count_append, List.count_cons, List.count_nil]
    split_ifs <;> omega)

end Rv64mc.ProofF.Whir.GluedEval
