/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkExit

  **`table_sumcheck`'s `Ok` exit** (labels 1413 to 1438, 1513 to 1520): the rows' `Vec` (the frame's `0x1c0` to
  `0x1d0`) stored to the output slot, the weights' block freed when the table count (`0x40`) is not zero, then the
  point's block freed when its length (`0x18`) is not zero, to the epilogue (label 1521).

  ## Main results

  * `pt_free`, `ok_out`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScErr

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The point's block: its pointer at the frame's `0x20`, `16` times its length (`0x18`) bytes. -/
def ptBlk (top : Word) (M : MachineState) : Hole :=
  ⟨(M.getMem (top + 18446744073709551072#64)).toNat, alignSize (M.getMem (top + 18446744073709551064#64) <<< 4).toNat⟩

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1433 to 1438, 1513 to 1520**: the point's block `ptBlk` freed when its length is not zero; to the
epilogue with `Mx` without it and every word from `top` up kept. -/
theorem pt_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    (hb : M.getMem (top + 18446744073709551064#64) ≠ 0#64 → ptBlk top M ∈ lv ∧ ptBlk top M ∉ live)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 →
      (M.getMem (top + 18446744073709551064#64) = 0#64 → lv' = lv) →
      (M.getMem (top + 18446744073709551064#64) ≠ 0#64 → lv' = lv.erase (ptBlk top M)) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ lv', b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2866 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e8 : (L.d_ALLOCATOR_14.hi + L.d_ALLOCATOR_14.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_14.trans hDA, i1]; rfl
  have e16 : (L.d_c48_17b0761f_at8_1.hi + L.d_c48_17b0761f_at8_1.lo).toNat = env.alloc.heap + 8 := by
    rw [hL.d_c48_17b0761f_at8_1.trans hDA8, i1]; rfl
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hlimS : env.stackLimit.toNat ≤ top.toNat := by omega
  have hspS : (top + 18446744073709551040#64).toNat ≤ top.toNat := by rw [t040]; omega
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (top + 18446744073709551064#64) = 0#64
  · rv_symTH hp stop [3042] with [hL] using []
    all_goals try (exfalso; exact hc hn0)
    exact hk _ _ lv rfl (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ => rfl
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd e8
    have hl' : ∀ b ∈ live, b ∈ lv.erase (ptBlk top M) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [3042] with [hL] using [ha]
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    have hnS : ∀ y : Word, top.toNat ≤ y.toNat →
        ¬ StepW env (lv.erase (ptBlk top M)) (top + 18446744073709551040#64) y := by
      intro y hy
      rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
    have hAy : ∀ y : Word, top.toNat ≤ y.toNat → y ≠ L.d_ALLOCATOR_14.hi + L.d_ALLOCATOR_14.lo :=
      fun y hy e => by rw [e, e8] at hy; omega
    refine hk _ _ _ rfl (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 e8 hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy => ?_
    have hs := hM.safeL (fun b hb => List.mem_of_mem_erase hb) (sp := top + 18446744073709551040#64) hlimS hspS
      e8 hy
    rw [MachineState.getMem_setMem_ne hs.1, hret1_14 _ hs.2]

/-- The weights' block: its pointer at the frame's `0x38`, `a` bytes. -/
def wtBlk (top : Word) (M : MachineState) (a : Word) : Hole :=
  ⟨(M.getMem (top + 18446744073709551096#64)).toNat, alignSize a.toNat⟩

set_option maxHeartbeats 290000 in -- one executor run per case of the table count, over the stores and the free
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1413 to 1432**: the rows' `Vec` (the frame's `0x1c0`, `0x1c8`, `0x1d0`) stored to the output slot (the
frame's `0x28`), the weights' block `wtBlk` (`s5` bytes) freed when the table count (`0x40`) is not zero; to label
1433 with `Mx` without it, the slot's three words, and the frame below the saves kept. -/
theorem ok_out (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_10.addr = 0xa0002008#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {slot : Word} (hsl : M.getMem (top + 18446744073709551080#64) = slot)
    (hst : top.toNat ≤ slot.toNat ∨ ∃ b ∈ live, b.addr ≤ slot.toNat ∧ slot.toNat + 24 ≤ b.addr + b.size)
    (hsw : slot.toNat + 24 ≤ 2 ^ 64) (hsa : slot.toNat % 8 = 0) (w0 : inWindow slot 8 = true)
    (w8 : inWindow (slot + 8#64) 8 = true) (w16 : inWindow (slot + 16#64) 8 = true)
    (hO0 : Out slot) (hO8 : Out (slot + 8#64)) (hO16 : Out (slot + 16#64))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hb : M.getMem (top + 18446744073709551104#64) ≠ 0#64 → wtBlk top M (r .x21) ∈ lv ∧ wtBlk top M (r .x21) ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 →
      (M.getMem (top + 18446744073709551104#64) = 0#64 → lv' = lv) →
      (M.getMem (top + 18446744073709551104#64) ≠ 0#64 → lv' = lv.erase (wtBlk top M (r .x21))) →
      Mx env Out live lv' τ' top ret regs m M' →
      M'.getMem slot = M.getMem (top + 18446744073709551488#64) →
      M'.getMem (slot + 8#64) = M.getMem (top + 18446744073709551496#64) →
      M'.getMem (slot + 16#64) = M.getMem (top + 18446744073709551504#64) →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 → M'.getMem y = M.getMem y) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ lv', b.Mem y.toNat) → y ≠ slot → y ≠ slot + 8#64 →
        y ≠ slot + 16#64 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2866 r' M') :
    At p i Q ret top rest 2826 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hspF : (top + 18446744073709551040#64).toNat ≤ top.toNat - 104 := by
    have : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
    omega
  have e8 : (L.d_ALLOCATOR_10.hi + L.d_ALLOCATOR_10.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_10.trans hDA, i1]; rfl
  have s8 : (slot + 8#64).toNat = slot.toNat + 8 := by bv_omega
  have s16 : (slot + 16#64).toNat = slot.toNat + 16 := by bv_omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have n08 : slot ≠ slot + 8#64 := Tactic.ne_of_toNat (by omega)
  have n016 : slot ≠ slot + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : slot + 8#64 ≠ slot + 16#64 := Tactic.ne_of_toNat (by omega)
  have hso : ∀ o, o < 24 → top.toNat ≤ slot.toNat + o ∨ ∃ b ∈ live, b.Mem (slot.toNat + o) := by
    intro o ho
    rcases hst with h | ⟨b, hb, h1, h2⟩
    · exact .inl (by omega)
    · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hsoN : ∀ o, o < 24 → ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      y.toNat ≠ slot.toNat + o := by
    intro o ho y h1 h2
    rcases hso o ho with h | ⟨b, hb, hm⟩
    · omega
    · have := hM.blk (hl b hb)
      simp only [Hole.Mem, Hole.stop] at hm
      omega
  have q0 := hso 0 (by omega)
  have q8 : top.toNat ≤ (slot + 8#64).toNat ∨ ∃ b ∈ live, b.Mem (slot + 8#64).toNat := s8 ▸ hso 8 (by omega)
  have q16 : top.toNat ≤ (slot + 16#64).toNat ∨ ∃ b ∈ live, b.Mem (slot + 16#64).toNat :=
    s16 ▸ hso 16 (by omega)
  simp only [Nat.add_zero] at q0
  have hsS : ∀ o, o < 24 → slot.toNat + o < env.staticLo.toNat ∨ env.staticHi.toNat ≤ slot.toNat + o := by
    intro o ho
    rcases hso o ho with h | ⟨b, hb, hm⟩
    · have := env.alloc_ok.2.2.2.2
      have := env.layout
      omega
    · have := hM.blk (hl b hb)
      simp only [Hole.Mem, Hole.stop] at hm
      have := env.layout
      have := env.alloc_ok.2.2.2.2
      omega
  have sS0 : slot.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ slot.toNat := hsS 0 (by omega)
  have sS8 : (slot + 8#64).toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ (slot + 8#64).toNat :=
    s8 ▸ hsS 8 (by omega)
  have sS16 : (slot + 16#64).toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ (slot + 16#64).toNat :=
    s16 ▸ hsS 16 (by omega)
  have hM3 : ∀ a b c : Word, Mx env Out live lv τ' top ret regs m
      (((M.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c) := fun a b c =>
    ((hM.out hx2 hlim hl hOs hO0 q0).out hx2 hlim hl hOs hO8 q8).out hx2 hlim hl hOs hO16 q16
  have r0 : ∀ M' : MachineState, ∀ a b c : Word,
      (((M'.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem slot = a := fun _ _ _ _ => by
    rw [MachineState.getMem_setMem_ne n016, MachineState.getMem_setMem_ne n08, MachineState.getMem_setMem_eq]
  have r8 : ∀ M' : MachineState, ∀ a b c : Word,
      (((M'.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem (slot + 8#64) = b :=
    fun _ _ _ _ => by rw [MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
  have r16 : ∀ M' : MachineState, ∀ a b c : Word,
      (((M'.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem (slot + 16#64) = c :=
    fun _ _ _ _ => MachineState.getMem_setMem_eq ..
  have rF : ∀ a b c : Word, ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      (((M.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem y = M.getMem y :=
    fun a b c y hy hy' => by
      have e0 := hsoN 0 (by omega) y hy hy'
      have e8 := hsoN 8 (by omega) y hy hy'
      have e16 := hsoN 16 (by omega) y hy hy'
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have rS : ∀ a b c y : Word, y ≠ slot → y ≠ slot + 8#64 → y ≠ slot + 16#64 →
      (((M.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem y = M.getMem y :=
    fun a b c y n0 n8 n16 => by
      rw [MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n0]
  have t104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have b104 : top.toNat - 576 ≤ (top + 18446744073709551104#64).toNat := by omega
  have b104' : (top + 18446744073709551104#64).toNat < top.toNat := by omega
  have t096 : (top + 18446744073709551096#64).toNat = top.toNat - 520 := toNat_neg rfl (by omega)
  have b096 : top.toNat - 576 ≤ (top + 18446744073709551096#64).toNat := by omega
  have b096' : (top + 18446744073709551096#64).toNat < top.toNat := by omega
  have hlimS : env.stackLimit.toNat ≤ top.toNat := by omega
  have hspS : (top + 18446744073709551040#64).toNat ≤ top.toNat := by rw [t040]; omega
  have hnS : ∀ y : Word, top.toNat - 576 ≤ y.toNat →
      ¬ StepW env (lv.erase (wtBlk top M (r .x21))) (top + 18446744073709551040#64) y := by
    intro y hy
    rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
  have hAy : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y ≠ L.d_ALLOCATOR_10.hi + L.d_ALLOCATOR_10.lo :=
    fun y hy e => by rw [e, e8] at hy; omega
  subst hsl
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (top + 18446744073709551104#64) = 0#64
  · rv_symTH hp stop [2866] with [hL] using []
    all_goals try first
      | exact w0
      | exact w8
      | exact w16
      | exact hWn.noCodeAt w0 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
    all_goals try (rw [rF _ _ _ _ b104 b104'] at hc; exact absurd hn0 hc)
    exact hk _ _ lv rfl (fun _ => rfl) (fun h => absurd hn0 h) (hM3 _ _ _) (r0 ..) (r8 ..) (r16 ..)
      (fun y h1 h2 => rF _ _ _ y h1 (Nat.lt_of_lt_of_le h2 (Nat.sub_le _ _))) fun y _ => rS _ _ _ y
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := (hM3 (M.getMem (top + 18446744073709551488#64)) (M.getMem (top + 18446744073709551496#64))
      (M.getMem (top + 18446744073709551504#64))).1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd e8
    have hl' : ∀ b ∈ live, b ∈ lv.erase (wtBlk top M (r .x21)) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [2866] with [hL] using [ha]
    · exact w0
    · exact hWn.noCodeAt w0 (by decide)
    · exact w8
    · exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
    · exact w16
    · exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
    · rw [rF _ _ _ _ b104 b104'] at hc; exact absurd hc hn0
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11, rF _ _ _ _ b096 b096']; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    have hsf : ∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) →
        y ≠ L.d_ALLOCATOR_10.hi + L.d_ALLOCATOR_10.lo ∧
          ¬ StepW env (lv.erase (wtBlk top M (r .x21))) (top + 18446744073709551040#64) y :=
      fun y hy => hM.safe hl hl' hlimS hspS e8 hy
    refine hk _ _ _ rfl (fun h => absurd h hn0) (fun _ => rfl)
      ((hM3 _ _ _).free hx2 hlim hl' hspF (fun y hy => (hOs y hy).1) hret1_14 e8 hret1_18.get
        ((free_hi hA.1 hbm hd).trans hτ) hret1_15 hret1_19) ?_ ?_ ?_ (fun y h1 h2 => ?_) fun y hy n0 n8 n16 => ?_
    · rw [MachineState.getMem_setMem_ne (hsf _ q0).1, hret1_14 _ (hsf _ q0).2]; exact r0 ..
    · rw [MachineState.getMem_setMem_ne (hsf _ q8).1, hret1_14 _ (hsf _ q8).2]; exact r8 ..
    · rw [MachineState.getMem_setMem_ne (hsf _ q16).1, hret1_14 _ (hsf _ q16).2]; exact r16 ..
    · rw [MachineState.getMem_setMem_ne (hAy _ h1), hret1_14 _ (hnS _ h1)]
      exact rF _ _ _ y h1 (Nat.lt_of_lt_of_le h2 (Nat.sub_le _ _))
    · have hs := hM.safeL (fun b hb => List.mem_of_mem_erase hb) (sp := top + 18446744073709551040#64) hlimS hspS
        e8 hy
      rw [MachineState.getMem_setMem_ne hs.1, hret1_14 _ hs.2]
      exact rS _ _ _ y n0 n8 n16

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.pt_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pt_free

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ok_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_out

end Rv64mc.ProofF.Bus.TableSumcheck
