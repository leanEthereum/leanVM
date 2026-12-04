/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScErr

  **`table_sumcheck` after `sumcheck`'s `Err`** (labels 124 to 137, 1515 to 1520): the error's three words stored
  to the output slot, the options' buffer freed (`DeallocSpecTC.site`, `used` lowered; none for `n = 0`), to the
  epilogue (label 1521).

  ## Main results

  * `Mx.out`, `sc_err`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Epi

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.ProofF.Bus.FromElemForms (mul24)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`Mx` survives a store into `Out`.** -/
theorem Mx.out {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (h : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {a v : Word} (ha : Out a) (hat : top.toNat ≤ a.toNat ∨ ∃ b ∈ live, b.Mem a.toNat) :
    Mx env Out live lv τ' top ret regs m (M.setMem a v) := by
  refine h.write hx2 hlim hl hOs (W := (· = a)) (fun y hy => .inr (.inl (hy ▸ ha)))
    (fun y hy => MachineState.getMem_setMem_ne hy) ?_ MachineState.code_setMem
  rcases hat with hat | ⟨b, hb, hm⟩
  · exact EnvH.static_setMem_stack h.2.2.2.1 (by omega)
  · have := h.blk (hl b hb)
    simp only [Hole.Mem, Hole.stop] at hm
    exact EnvH.static_setMem h.2.2.2.1 (BusLayout.static_heap (by omega))

set_option maxHeartbeats 250000 in -- one executor run per case of `n`, over the stores and the free
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 124 to 137, 1515 to 1520**, `sumcheck`'s `Err`: its words `a0`, `s1`, `a1` stored to the output slot
(the frame's `0x28`), the options' block `⟨q, alignSize (24 n)⟩` freed when `n > 0`; to the epilogue with `Mx`
without that block and the slot's three words. -/
theorem sc_err (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {n : Nat} {q : Word} (hn : n ≤ 0x0555555555555555)
    (hbO : 0 < n → (⟨q.toNat, alignSize (24 * n)⟩ : Hole) ∈ lv ∧
      (⟨q.toNat, alignSize (24 * n)⟩ : Hole) ∉ live)
    {slot : Word} (hsl : M.getMem (top + 18446744073709551080#64) = slot)
    (hst : top.toNat ≤ slot.toNat ∨ ∃ b ∈ live, b.addr ≤ slot.toNat ∧ slot.toNat + 24 ≤ b.addr + b.size)
    (hsw : slot.toNat + 24 ≤ 2 ^ 64) (hsa : slot.toNat % 8 = 0) (w0 : inWindow slot 8 = true)
    (w8 : inWindow (slot + 8#64) 8 = true) (w16 : inWindow (slot + 16#64) 8 = true)
    (hO0 : Out slot) (hO8 : Out (slot + 8#64)) (hO16 : Out (slot + 16#64))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h18 : r .x18 = BitVec.ofNat 64 n)
    (h26 : r .x26 = q)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 → (n = 0 → lv' = lv) →
      (0 < n → lv' = lv.erase ⟨q.toNat, alignSize (24 * n)⟩) → Mx env Out live lv' τ' top ret regs m M' →
      M'.getMem slot = r .x10 → M'.getMem (slot + 8#64) = r .x9 → M'.getMem (slot + 16#64) = r .x11 →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 248 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hspF : (top + 18446744073709551040#64).toNat ≤ top.toNat - 104 := by
    have : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
    omega
  have e8 : (L.d_ALLOCATOR_14.hi + L.d_ALLOCATOR_14.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_14.trans hDA, i1]; rfl
  have e16 : (L.d_c48_17b0761f_at8.hi + L.d_c48_17b0761f_at8.lo).toNat = env.alloc.heap + 8 := by
    rw [hL.d_c48_17b0761f_at8.trans hDA8, i1]; rfl
  have s8 : (slot + 8#64).toNat = slot.toNat + 8 := by bv_omega
  have s16 : (slot + 16#64).toNat = slot.toNat + 16 := by bv_omega
  have hso : ∀ o, o < 24 → top.toNat ≤ slot.toNat + o ∨ ∃ b ∈ live, b.Mem (slot.toNat + o) := by
    intro o ho
    rcases hst with h | ⟨b, hb, h1, h2⟩
    · exact .inl (by omega)
    · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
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
  have hM3 : Mx env Out live lv τ' top ret regs m
      (((M.setMem slot (r .x10)).setMem (slot + 8#64) (r .x9)).setMem (slot + 16#64) (r .x11)) :=
    ((hM.out hx2 hlim hl hOs hO0 q0).out hx2 hlim hl hOs hO8 q8).out hx2 hlim hl hOs hO16 q16
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hlimS : env.stackLimit.toNat ≤ top.toNat := by omega
  have hspS : (top + 18446744073709551040#64).toNat ≤ top.toNat := by rw [t040]; omega
  have n08 : slot ≠ slot + 8#64 := Tactic.ne_of_toNat (by omega)
  have n016 : slot ≠ slot + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : slot + 8#64 ≠ slot + 16#64 := Tactic.ne_of_toNat (by omega)
  have r0 : ∀ M' : MachineState, ∀ a b c : Word,
      (((M'.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem slot = a := fun _ _ _ _ => by
    rw [MachineState.getMem_setMem_ne n016, MachineState.getMem_setMem_ne n08, MachineState.getMem_setMem_eq]
  have r8 : ∀ M' : MachineState, ∀ a b c : Word,
      (((M'.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem (slot + 8#64) = b :=
    fun _ _ _ _ => by rw [MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
  have r16 : ∀ M' : MachineState, ∀ a b c : Word,
      (((M'.setMem slot a).setMem (slot + 8#64) b).setMem (slot + 16#64) c).getMem (slot + 16#64) = c :=
    fun _ _ _ _ => MachineState.getMem_setMem_eq ..
  subst hsl
  have hR := And.intro h2 (And.intro h18 h26)
  unfold At
  rv_introT hR
  by_cases hn0 : n = 0
  · subst hn0
    rv_symTH hp stop [3042] with [hL] using []
    all_goals try first
      | exact w0
      | exact w8
      | exact w16
      | exact hWn.noCodeAt w0 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
    refine hk _ _ lv rfl (fun _ => rfl) (fun h => absurd h (by omega)) hM3 (r0 ..) (r8 ..) (r16 ..)
  · have hnp : 0 < n := by omega
    obtain ⟨hbm, hbn⟩ := hbO hnp
    obtain ⟨g, hA, hτ⟩ := hM3.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd e8
    have h24 : (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3).toNat = 24 * n := by
      rw [mul24 (by rw [BitVec.toNat_ofNat]; omega)]; simp only [BitVec.toNat_ofNat]; omega
    have hl' : ∀ b ∈ live, b ∈ lv.erase ⟨q.toNat, alignSize (24 * n)⟩ := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [3042] with [hL] using [ha]
    all_goals try first
      | exact w0
      | exact w8
      | exact w16
      | exact hWn.noCodeAt w0 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
      | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
      | (change alignSize (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3).toNat = _; rw [h24])
    all_goals try (exfalso; bv_omega)
    have hsf : ∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) →
        y ≠ L.d_ALLOCATOR_14.hi + L.d_ALLOCATOR_14.lo ∧
          ¬ StepW env (lv.erase ⟨q.toNat, alignSize (24 * n)⟩) (top + 18446744073709551040#64) y :=
      fun y hy => hM.safe hl hl' hlimS hspS e8 hy
    refine hk _ _ _ rfl (fun h => absurd h hn0) (fun _ => rfl)
      (hM3.free hx2 hlim hl' hspF (fun y hy => (hOs y hy).1) hret1_14 e8 hret1_18.get
        ((free_hi hA.1 hbm hd).trans hτ) hret1_15 hret1_19) ?_ ?_ ?_
    · rw [MachineState.getMem_setMem_ne (hsf _ q0).1, hret1_14 _ (hsf _ q0).2]; exact r0 ..
    · rw [MachineState.getMem_setMem_ne (hsf _ q8).1, hret1_14 _ (hsf _ q8).2]; exact r8 ..
    · rw [MachineState.getMem_setMem_ne (hsf _ q16).1, hret1_14 _ (hsf _ q16).2]; exact r16 ..

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.sc_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sc_err

end Rv64mc.ProofF.Bus.TableSumcheck
