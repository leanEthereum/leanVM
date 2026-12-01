/-
  Rv64mcFaithful.ProofF.RingSwitch.Err

  `ring_switch` on `grind_check`'s error (label 27, index 54): the error into the slot, the niche `-1` at its offset
  `16`, the point's buffer freed where it has one (`deallocate`, then `used` lowered: the inlined `dealloc`), the
  epilogue and the return, with the contract's postcondition at drift `0`. `deallocate` is taken at its corrected
  contract (`DeallocSpecTC`) on the image's allocator, through `deallocH_of_specTC`.

  ## Main results

  * `err`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Entry

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

-- measured 267k (`#count_heartbeats`, `Elab.async false`): one executor run, the error path with a free
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The error path**, from label 27 to the return. -/
theorem err (env : EnvH) (Tr : Word → MachineState → Prop) (hTL : TrLocal env Tr) (hO : Offs env.alloc)
    (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : (L.d_ALLOCATOR.addr).toNat = env.alloc.heap) {need needD : Nat} (hnD : 656 + needD ≤ need)
    (hae : env.alloc = AllocEnv.image) (hdea : Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    {live own : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => RsPre env Tr own regs m ∧ HeapPre env.alloc live own τ m) ret top
      regs m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live own τ rsD (RsPost Tr live own τ regs m r' m') m')
      (HeapW env live own RsOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    ∀ R M, Regs37 L top regs R ∧ R .x11 = 18446744073709551615#64 ∧
      Kept env Tr live own ret top regs m M ∧ HeapPre env.alloc live own τ M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h11, hK, hH⟩
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH0⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  have hlim : env.stackLimit.toNat + 656 ≤ (regs .x2).toNat := by omega
  obtain ⟨h5, h6, h7, h8, h9, h10, aST, aHT, aSH, ⟨h14, h15, -⟩, -, hV, hcap, -⟩ := id hP
  simp only [trSize] at h15
  have hly := env.layout
  obtain ⟨hS, hF, hst', hc, hT⟩ := hK
  obtain ⟨hl, hA, ho, hτ⟩ := hH
  have hdl := deallocH_of_specTC hae hdea hl.list
  rv_introT hR
  rv_symT hp stop [4920] with [hL, hlim]
  all_goals try rs_nocode hW
  rotate_left
  · -- no buffer: the return
    have hFS : FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64) M
        ((M.setMem (regs .x10) (R .x10)).setMem (regs .x10 + 16#64) (R .x11)) := by
      rv_frameW
      all_goals first
        | exact ⟨le_refl _, by omega⟩
        | exact ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
            by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
    have hS' := hS
    simp only [Rv64mc.Proof.Runtime.SavedT.Saved] at hS'
    obtain ⟨-, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, -⟩ := hS'
    have hapA : ∀ a : Word, (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64 →
        ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
          ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => by
      have := env.stat_le_stack; omega
    refine ⟨⟨⟨rfl, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩,
      hF.trans hFS fun a ha => HeapW.out (.inl ha), ?_, ?_⟩, ?_⟩
    · rv_staticH <;> exact .inr (by
        first | omega | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    · refine ⟨hl, live, allocAt_keep hA hFS hapA, PostRel.refl live own τ rsD, ?_, fun hne => ?_⟩
      · refine tr_keep hTL hT hFS fun a ha => ⟨by unfold Apart at aST; simp only [trSize] at aST ⊢; omega,
          above_input (.inl (by omega))⟩
      · refine absurd ?_ hne
        rw [memNat_setMem_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), h11]
        rfl
    · simp only [MachineState.code_setMem]; exact hc_1
  -- the point's buffer: `deallocate`, `used` lowered, the return
  have hkeep : ∀ k : Nat, k < 24 →
      M.getMem (regs .x11 + BitVec.ofNat 64 k) = m.getMem (regs .x11 + BitVec.ofNat 64 k) :=
    fun k hk => hF _ fun hw => by
      have := env.stat_le_stack
      have e : (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      unfold Apart at aSH aHT
      simp only [trSize] at aHT
      rcases hw with hw | hw | hw | hw
      · omega
      · rcases hw with hw | hw <;> unfold TrOut at * <;> simp only [trSize] at * <;> omega
      · omega
      · omega
  have k0 := hkeep 0 (by omega)
  have k8 := hkeep 8 (by omega)
  simp only [BitVec.add_zero] at k0 k8
  have hm0 : memNat m (regs .x11).toNat = (M.getMem (regs .x11)).toNat := by
    rw [k0]; unfold memNat; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm8 : memNat m ((regs .x11).toNat + 8) = (M.getMem (regs .x11 + 8#64)).toNat := by
    rw [k8]; unfold memNat
    rw [show BitVec.ofNat 64 ((regs .x11).toNat + 8) = regs .x11 + 8#64 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat])]
  set b : Hole := ⟨(M.getMem (regs .x11 + 8#64)).toNat, alignSize (16 * (M.getMem (regs .x11)).toNat)⟩ with hbd
  have hbo : b ∈ own := by
    rcases hV with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [← hm0, h0]; rfl)) hc
    · rw [hm0, hm8] at h0; exact h0
  have hd := hdl (live.erase b)
  have hag := hW.alloc_ge
  have hss := env.stat_le_stack
  have ha8 := env.alloc_fields.1
  have hu8 : 8 ≤ env.alloc.statSize := by
    have := env.alloc_fields.2.2.1 env.alloc.usedOff (by simp); omega
  have hFS : FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64) M
      ((M.setMem (regs .x10) (R .x10)).setMem (regs .x10 + 16#64) (R .x11)) := by
    rv_frameW
    all_goals first
      | exact ⟨le_refl _, by omega⟩
      | exact ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
  have hapA : ∀ a : Word, (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64 →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => by omega
  have hA' := allocAt_keep hA hFS hapA
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  have e8 : (L.d_ALLOCATOR.addr + 8#64).toNat = env.alloc.heap + 8 := by
    rw [BitVec.toNat_add, hD, BitVec.toNat_ofNat]; omega
  have hstS : env.Static ((M.setMem (regs .x10) (R .x10)).setMem (regs .x10 + 16#64) (R .x11)) := by
    rv_staticH <;> exact .inr (by first | omega | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  rv_symT hp stop [4922] with [hL, hlim] using [hd]
  all_goals try (exact hstS)
  all_goals try omega
  · exact ⟨1, rfl⟩
  · have hsh : (M.getMem (regs .x11) <<< 4).toNat = 16 * (M.getMem (regs .x11)).toNat := by
      rw [BitVec.toNat_shiftLeft, ← hm0]; simp only [Nat.shiftLeft_eq]; omega
    refine ⟨hl, live, rfl, hA', ?_⟩
    simp only [Alloc.Hyps.freed, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsh]
    exact ⟨ho b hbo, rfl⟩
  · refine (hW.callee ?_).after (by simp only [MachineState.code_setMem]; exact hc_1)
    show (regs .x2 + 18446744073709550960#64).toNat ≤ (regs .x2).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- after `deallocate`: its frame, the slots, the allocator
  obtain ⟨l', hd', hH', hx11⟩ := hret1_16
  have hsf := env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)
  have hDW : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 656) ∨
      a.toNat = env.alloc.heap + 16 ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ live.erase b, ¬ c.Mem a.toNat))
      ((M.setMem (regs .x10) (R .x10)).setMem (regs .x10 + 16#64) (R .x11)) m1 := fun a ha =>
    hret1_14 a fun hw => ha (by
      simp only [DeallocW, StackW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hw
      have e : (regs .x2 + 18446744073709550960#64).toNat = (regs .x2).toNat - 656 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rcases hw with (⟨h1, h2⟩ | h1) | h1
      · exact .inl ⟨h1, by rw [e] at h2; exact h2⟩
      · exact .inr (.inl (by rw [e8] at h1; exact h1))
      · exact .inr (.inr h1))
  have hS1 := saved_frame (saved_frame hS hFS fun c hc hw => by
    have := slot_toNat (top := regs .x2) (by omega) hc; omega) hDW fun c hc hw => by
      have := slot_toNat (top := regs .x2) (by omega) hc
      rcases hw with h | h | ⟨h1, h2, -⟩
      · omega
      · omega
      · omega
  simp only [Rv64mc.Proof.Runtime.SavedT.Saved] at hS1
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, -⟩ := hS1
  have hc1 : m1.code = m.code := by rw [hret1_17]; simp only [MachineState.code_setMem]; exact hc_1
  have hwa : inWindow L.d_ALLOCATOR.addr 8 = true := hW.alloc (by omega) (by omega) (by omega)
  have hA8 : env.alloc.heap + 8 ≤ env.alloc.heap + env.alloc.statSize := by omega
  have hsa : (L.d_ALLOCATOR.addr).toNat = env.alloc.heap := hD
  rv_symT hp with [hL, hlim]
  all_goals try (exact hwa)
  all_goals try omega
  all_goals try (exact noCodeAt_of_windowsH hW hc1 hwa (by decide))
  -- the frame
  · refine FrameW.setMem (FrameW.trans (FrameW.trans hF hFS fun a ha => HeapW.out (.inl ha)) hDW fun a ha => ?_)
      (HeapW.static (by omega) (by omega))
    rcases ha with h | h | ⟨h1, h2, h3⟩
    · exact HeapW.stack h.1 (by omega)
    · exact HeapW.static (by omega) (by omega)
    · refine HeapW.owned h1 h2 fun c hc hm => ?_
      by_cases hcb : c = b
      · exact hcb ▸ hbo
      · exact absurd hm (h3 c ((List.mem_erase_of_ne hcb).2 hc))
  -- the static data
  · refine env.static_setMem hret1_15 ?_
    have := env.alloc_ok.2.2.2.2; omega
  -- the heap
  · have hsh : (M.getMem (regs .x11) <<< 4).toNat = 16 * (M.getMem (regs .x11)).toNat := by
      rw [BitVec.toNat_shiftLeft, ← hm0]; simp only [Nat.shiftLeft_eq]; omega
    have haa : alignSize b.size = b.size := alignSize_eq (alignSize_spec _).2 (alignSize_spec _).1
    have hd2 : hl.list.deallocate b.addr (alignSize b.size) = some l' := by rw [haa]; rw [hsh] at hd'; exact hd'
    have hH2 : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
        l'.holes := by
      rw [hOs, hOn, hOfn]; rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega] at hH'; exact hH'
    have hok := env.alloc_ok.2.2.1
    have hfo := env.alloc_fields.2.2.1
    have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
        memNat m1 (env.alloc.heap + o) =
          memNat ((M.setMem (regs .x10) (R .x10)).setMem (regs .x10 + 16#64) (R .x11)) (env.alloc.heap + o) :=
      fun o ho' => memNat_keep hDW fun hw => by
        have h8 := hfo o (by simp at ho' ⊢; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
        rcases hw with h | h | ⟨h1, h2, -⟩ <;> omega
    have hu0 := hA'.2.2.2.2.2.1
    rw [hOu, Nat.add_zero] at hu0
    have hu1 : (m1.getMem L.d_ALLOCATOR.addr).toNat = hl.used := by
      have := memNat_keep (x := env.alloc.heap) hDW fun hw => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
        rcases hw with h | h | ⟨h1, h2, -⟩ <;> omega
      rw [← hu0, ← this]; unfold memNat; rw [← hsa, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hbl : b.size ≤ hl.used := by
      rw [hA'.1.2.2.2]
      exact List.le_sum_of_mem (List.mem_map_of_mem (ho b hbo))
    have hx : (r1 .x11).toNat = b.size := by rw [hx11, hsh]
    have hv : (m1.getMem L.d_ALLOCATOR.addr - r1 .x11).toNat = hl.used - b.size := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hx, hu1]; exact hbl)), hx, hu1]
    obtain ⟨hA3, hPR⟩ := dealloc_step (τ := τ) hA' hbo ho hd2 hH2 hkeep hOu hsa hv
    refine ⟨_, _, hA3, hPR.mono (fun _ h => h) (by unfold rsD; omega), ?_, fun hne => absurd ?_ hne⟩
    · have hall : FrameW (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64) ∨
          ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 656) ∨
            a.toNat = env.alloc.heap + 16 ∨
            (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ live.erase b, ¬ c.Mem a.toNat)) ∨
          a.toNat = env.alloc.heap) M
          (m1.setMem L.d_ALLOCATOR.addr (m1.getMem L.d_ALLOCATOR.addr - r1 .x11)) :=
        FrameW.setMem (FrameW.trans (hFS.mono fun a h => .inl h) hDW fun a h => .inr (.inl h)) (.inr (.inr hsa))
      refine tr_keep hTL hT hall fun a ha => ?_
      unfold Apart at aST
      simp only [trSize] at aST ⊢
      have := env.stat_le_stack
      have := env.alloc_ok.2.1
      rcases ha with h | (h | h | ⟨h1, h2, -⟩) | h <;> omega
    · rw [memNat_setMem_ne (by omega) (by rw [hsa]; omega)]
      rw [memNat_keep hDW fun hw => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
        rcases hw with h | h | ⟨h1, h2, -⟩ <;> omega]
      rw [memNat_setMem_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), h11]
      rfl

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.err
