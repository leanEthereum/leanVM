/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrOut

  **`table_sumcheck`'s error exit from the row loop** (labels 1378 to 1397): `Err` stored to the output slot, the
  block in flight freed, to the drop loop or the frees.

  ## Main results

  * `err_out`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TailFree

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 320000 in -- one executor run per case of `s2`, over the stores, the free and two exits
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1378 to 1397**, an error in the row loop: `Err` (tag `-1`, `s9`, `s1`) stored to the output slot (the
frame's `0x28`), the block `⟨s4, alignSize s3⟩` freed when `s2` is not zero (the allocator at `s6`); to the drop
loop (label 1446) when `s0` (the rows' count) is not zero, else to the frees (label 1480), with `a3 = s0`, `s1` the
rows' pointer (`0x1c8`), `s5` the frame's `0x30`, `Mx` without the block, the slot's three words, and the frame below
the saves kept. -/
theorem err_out (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    {nD : Nat}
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
    (h22 : (r .x22).toNat = env.alloc.heap)
    (hb : r .x18 ≠ 0#64 → (⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ : Hole) ∈ lv ∧
      (⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ : Hole) ∉ live)
    (hk : ∀ pc r' M' lv', (r .x8 = 0#64 → pc = 2960) → (r .x8 ≠ 0#64 → pc = 2892) →
      r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x13 = r .x8 →
      r' .x9 = M.getMem (top + 18446744073709551496#64) → r' .x21 = M.getMem (top + 18446744073709551088#64) →
      (r .x18 = 0#64 → lv' = lv) → (r .x18 ≠ 0#64 → lv' = lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩) →
      Mx env Out live lv' τ' top ret regs m M' →
      M'.getMem slot = 18446744073709551615#64 → M'.getMem (slot + 8#64) = r .x25 →
      M'.getMem (slot + 16#64) = r .x9 →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 → M'.getMem y = M.getMem y) →
      (∀ y : Word, (∃ b ∈ lv', b.Mem y.toNat) → y ≠ slot → y ≠ slot + 8#64 → y ≠ slot + 16#64 →
        M'.getMem y = M.getMem y) →
      At p i Q ret top rest pc r' M') :
    At p i Q ret top rest 2756 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  have hspF : (top + 18446744073709551040#64).toNat ≤ top.toNat - 104 := by
    have : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
    omega
  have s8 : (slot + 8#64).toNat = slot.toNat + 8 := by bv_omega
  have s16 : (slot + 16#64).toNat = slot.toNat + 16 := by bv_omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hlimS : env.stackLimit.toNat ≤ top.toNat := by omega
  have hspS : (top + 18446744073709551040#64).toNat ≤ top.toNat := by rw [t040]; omega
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
  have qq : ∀ P : Word → Prop, (∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) → P y) →
      P slot ∧ P (slot + 8#64) ∧ P (slot + 16#64) := fun _ f => ⟨f _ q0, f _ q8, f _ q16⟩
  clear q0 q8 q16 hst
  have t496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have t088 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := toNat_neg rfl (by omega)
  have b496 : top.toNat - 576 ≤ (top + 18446744073709551496#64).toNat := by omega
  have b496' : (top + 18446744073709551496#64).toNat < top.toNat := by omega
  have b088 : top.toNat - 576 ≤ (top + 18446744073709551088#64).toNat := by omega
  have b088' : (top + 18446744073709551088#64).toNat < top.toNat := by omega
  subst hsl
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : r .x18 = 0#64
  · rv_symTH hp stop [2892, 2960] with [hL] using []
    all_goals try first
      | exact w0
      | exact w8
      | exact w16
      | exact hWn.noCodeAt w0 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
    all_goals try (exfalso; exact hc hn0)
    · refine hk _ _ _ lv (fun h => absurd h hc) (fun _ => rfl) rfl rfl rfl ?_ ?_ (fun _ => rfl)
        (fun h => absurd hn0 h) (hM3 _ _ _) (r0 ..) (r8 ..) (r16 ..) (fun y h1 h2 => rF _ _ _ y h1 (by omega))
        fun y _ n0 n8 n16 => by
          rw [MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n0]
      · rw [Tactic.rf_get_x9]; exact rF _ _ _ _ b496 b496'
      · rw [Tactic.rf_get_x21]; exact rF _ _ _ _ b088 b088'
    · refine hk _ _ _ lv (fun _ => rfl) (fun h => absurd hc h) rfl rfl rfl ?_ ?_ (fun _ => rfl)
        (fun h => absurd hn0 h) (hM3 _ _ _) (r0 ..) (r8 ..) (r16 ..) (fun y h1 h2 => rF _ _ _ y h1 (by omega))
        fun y _ n0 n8 n16 => by
          rw [MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n0]
      · rw [Tactic.rf_get_x9]; exact rF _ _ _ _ b496 b496'
      · rw [Tactic.rf_get_x21]; exact rF _ _ _ _ b088 b088'
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := (hM3 18446744073709551615#64 (r .x25) (r .x9)).1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd h22
    have hl' : ∀ b ∈ live, b ∈ lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [2892, 2960] with [hL] using [ha]
    all_goals try first
      | exact w0
      | exact w8
      | exact w16
      | exact hWn.noCodeAt w0 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
    all_goals try (exfalso; exact hn0 hc_1)
    all_goals
      have hnS : ∀ y : Word, top.toNat - 576 ≤ y.toNat →
          ¬ StepW env (lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩) (top + 18446744073709551040#64) y := by
        intro y hy
        rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
      have hAy : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y ≠ r .x22 :=
        fun y hy e => by rw [e, h22] at hy; omega
      have hMf := (hM3 _ _ _).free hx2 hlim hl' hspF (fun y hy => (hOs y hy).1) hret1_14 h22 hret1_18.get
        ((free_hi hA.1 hbm hd).trans hτ) hret1_15 hret1_19
      have hkp : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
          m1.getMem y = M.getMem y := fun y h1 h2 => by rw [hret1_14 _ (hnS _ h1)]; exact rF _ _ _ y h1 h2
      have hkq : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
          (m1.setMem (r .x22) (m1.getMem (r .x22) - r1 .x11)).getMem y = M.getMem y := fun y h1 h2 => by
        rw [MachineState.getMem_setMem_ne (hAy _ h1)]; exact hkp y h1 h2
      have hsf : ∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) →
          y ≠ r .x22 ∧
            ¬ StepW env (lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩) (top + 18446744073709551040#64) y :=
        fun y hy => hM.safe hl hl' hlimS hspS h22 hy
      have hks : ∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) →
          (m1.setMem (r .x22) (m1.getMem (r .x22) - r1 .x11)).getMem y =
            (((M.setMem (M.getMem (top + 18446744073709551080#64)) 18446744073709551615#64).setMem
              (M.getMem (top + 18446744073709551080#64) + 8#64) (r .x25)).setMem
                (M.getMem (top + 18446744073709551080#64) + 16#64) (r .x9)).getMem y := fun y h1 => by
        rw [MachineState.getMem_setMem_ne (hsf _ h1).1, hret1_14 _ (hsf _ h1).2]
      have hkb : ∀ y : Word, (∃ b ∈ lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩, b.Mem y.toNat) →
          y ≠ M.getMem (top + 18446744073709551080#64) → y ≠ M.getMem (top + 18446744073709551080#64) + 8#64 →
          y ≠ M.getMem (top + 18446744073709551080#64) + 16#64 →
          (m1.setMem (r .x22) (m1.getMem (r .x22) - r1 .x11)).getMem y = M.getMem y := by
        rintro y ⟨b, hb, hm⟩ n0 n8 n16
        have hbb := hMf.blk hb
        simp only [Hole.Mem, Hole.stop] at hm
        rw [MachineState.getMem_setMem_ne (fun e => by rw [e, h22] at hm; omega), hret1_14 _ ?_,
          MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n0]
        rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩)
        · omega
        · exact h
        · omega
        · exact hp ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
      first
        | (refine hk _ _ _ _ (fun h => absurd h hc) (fun _ => rfl) rfl rfl rfl ?_ ?_ (fun h => absurd h hn0)
            (fun _ => rfl) hMf ?_ ?_ ?_ (fun y h1 h2 => hkq y h1 (by omega)) hkb
           all_goals first
             | (rw [Tactic.rf_get_x9]; exact hkp _ (by omega) (by omega))
             | (rw [Tactic.rf_get_x21]; exact hkp _ (by omega) (by omega))
             | (rw [(qq _ hks).1]; exact r0 ..)
             | (rw [(qq _ hks).2.1]; exact r8 ..)
             | (rw [(qq _ hks).2.2]; exact r16 ..))
        | (refine hk _ _ _ _ (fun _ => rfl) (fun h => absurd hc h) rfl rfl rfl ?_ ?_ (fun h => absurd h hn0)
            (fun _ => rfl) hMf ?_ ?_ ?_ (fun y h1 h2 => hkq y h1 (by omega)) hkb
           all_goals first
             | (rw [Tactic.rf_get_x9]; exact hkp _ (by omega) (by omega))
             | (rw [Tactic.rf_get_x21]; exact hkp _ (by omega) (by omega))
             | (rw [(qq _ hks).1]; exact r0 ..)
             | (rw [(qq _ hks).2.1]; exact r8 ..)
             | (rw [(qq _ hks).2.2]; exact r16 ..))

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.err_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms err_out

end Rv64mc.ProofF.Bus.TableSumcheck
