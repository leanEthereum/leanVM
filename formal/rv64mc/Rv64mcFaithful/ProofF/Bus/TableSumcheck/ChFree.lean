/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ChFree

  **`table_sumcheck`'s challenges freed** (labels 171 to 182): after the reversal, the challenges' buffer of `16 cap`
  bytes at `s1` freed (`DeallocSpecTC.site`, `used` lowered; none for `cap = 0`), to the weights (label 183).

  ## Main results

  * `ch_body`, `ch_free`
  * `pt_zero`: labels 221 to 226, to `ch_body` or the weights.
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScOk

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 20000 in -- one executor run over the free
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 172 to 182**: the challenges' block `⟨ch, alignSize (16 cap)⟩`, `cap > 0`, freed; to label 183 with
`Mx` without it and the words outside the free's write set kept. -/
theorem ch_body (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_3.addr = 0xa0002008#64) {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {cap : Nat} {ch : Word} (hcl : cap < 2 ^ 60) (hcp : 0 < cap)
    (hbm : (⟨ch.toNat, alignSize (16 * cap)⟩ : Hole) ∈ lv)
    (hbn : (⟨ch.toNat, alignSize (16 * cap)⟩ : Hole) ∉ live)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h19 : r .x19 = BitVec.ofNat 64 cap)
    (h9 : r .x9 = ch)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = ch →
      r' .x19 = BitVec.ofNat 64 cap → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      Mx env Out live (lv.erase ⟨ch.toNat, alignSize (16 * cap)⟩) τ' top ret regs m M' →
      (∀ y, ¬ StepW env (lv.erase ⟨ch.toNat, alignSize (16 * cap)⟩) (top + 18446744073709551040#64) y →
        M'.getMem y = M.getMem y) →
      At p i Q ret top rest 366 r' M') :
    At p i Q ret top rest 344 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -, -, hst, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl := hWn.stackLimit_ge
  have hA8 : L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo = 0xa0002008#64 := hL.d_ALLOCATOR_3.trans hDA
  have eA : (L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hA' := AllocAtS.intro hA
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
  have ha := hDe.site hae hbm rfl hd eA
  have h16c : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hl' : ∀ b ∈ live, b ∈ lv.erase ⟨ch.toNat, alignSize (16 * cap)⟩ := fun b hb =>
    (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
  have hR := And.intro h2 (And.intro h19 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [366] with [hL] using [ha]
  all_goals try (change alignSize (BitVec.ofNat 64 cap <<< 4).toNat = _; rw [h16c])
  refine hk _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hM.free hx2 hlim hl' (by omega) hOs hret1_14 eA hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
      hret1_19) fun y hy => ?_
  rw [MachineState.getMem_setMem_ne fun e => hy (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩)))]
  exact hret1_14 y hy

set_option maxHeartbeats 12000 in -- one executor run per case of `cap`
set_option rv_sym.heap true in
/-- **Labels 171 to 182**: the challenges' capacity `cap` in `s3`, their pointer `ch` in `s1`, their block
`⟨ch, alignSize (16 cap)⟩` freed when `cap > 0` (`ch_body`); to label 183 with `Mx` without it and the words outside
the free's write set kept. -/
theorem ch_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_3.addr = 0xa0002008#64) {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {cap : Nat} {ch : Word} (hcl : cap < 2 ^ 60)
    (hbC : 0 < cap → (⟨ch.toNat, alignSize (16 * cap)⟩ : Hole) ∈ lv ∧
      (⟨ch.toNat, alignSize (16 * cap)⟩ : Hole) ∉ live)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h19 : r .x19 = BitVec.ofNat 64 cap)
    (h9 : r .x9 = ch)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = ch →
      r' .x19 = BitVec.ofNat 64 cap → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      (cap = 0 → lv' = lv) → (0 < cap → lv' = lv.erase ⟨ch.toNat, alignSize (16 * cap)⟩) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 366 r' M') :
    At p i Q ret top rest 342 r M := by
  by_cases hc0 : cap = 0
  · subst hc0
    have hR := And.intro h2 (And.intro h19 h9)
    unfold At
    rv_introT hR
    rv_symTH hp stop [366] with [hL] using []
    exact hk _ _ lv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun h => absurd h (by omega))
      hM fun _ _ => rfl
  · obtain ⟨hbm, hbn⟩ := hbC (by omega)
    have hR := And.intro h2 (And.intro h19 h9)
    unfold At
    rv_introT hR
    rv_symTH hp stop [344] with [hL] using []
    all_goals try (exfalso; bv_omega)
    refine ch_body hp hL hae hDA hDe hroom h16 hM hx2 hl hOs hcl (by omega) hbm hbn rfl rfl rfl
      fun r' M' e2 e8 e9 e19 e20 e21 e22 e23 e24 e25 e26 e27 hM' hf => ?_
    exact hk r' M' _ e2 e8 e9 e19 e20 e21 e22 e23 e24 e25 e26 e27 (fun h => absurd h hc0) (fun _ => rfl) hM' hf

set_option maxHeartbeats 62000 in -- one short executor stretch, three frame stores
set_option rv_sym.heap true in
/-- **Labels 221 to 226**, no coordinate: the point's length `0` at `0x18`, `0` at `0x48`, the empty point's
dangling `8` at `0x20`; to the challenges' free (label 172) or, with no capacity, to the weights (label 183). -/
theorem pt_zero (hp : p[i]? = some (tmpl L)) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) {cap : Nat}
    (hcl : cap < 2 ^ 60) {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (h19 : r .x19 = BitVec.ofNat 64 cap)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x19 = BitVec.ofNat 64 cap → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      M'.getMem (top + 18446744073709551064#64) = 0#64 → M'.getMem (top + 18446744073709551112#64) = 0#64 →
      M'.getMem (top + 18446744073709551072#64) = 8#64 → Mx env Out live lv τ' top ret regs m M' →
      (∀ y, y.toNat ≠ top.toNat - 552 → y.toNat ≠ top.toNat - 504 → y.toNat ≠ top.toNat - 544 →
        M'.getMem y = M.getMem y) →
      (cap = 0 → At p i Q ret top rest 366 r' M') ∧ (cap ≠ 0 → At p i Q ret top rest 344 r' M')) :
    At p i Q ret top rest 442 r M := by
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have e112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have e072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have n1 : top + 18446744073709551064#64 ≠ top + 18446744073709551112#64 := Tactic.ne_of_toNat (by omega)
  have n2 : top + 18446744073709551064#64 ≠ top + 18446744073709551072#64 := Tactic.ne_of_toNat (by omega)
  have n3 : top + 18446744073709551112#64 ≠ top + 18446744073709551072#64 := Tactic.ne_of_toNat (by omega)
  have hM3 := ((hM.stk hx2 hlim (a := top + 18446744073709551064#64) (v := 0#64) (by omega) (by omega)).stk hx2
    hlim (a := top + 18446744073709551112#64) (v := 0#64) (by omega) (by omega)).stk hx2 hlim
    (a := top + 18446744073709551072#64) (v := 8#64) (by omega) (by omega)
  have hR := And.intro h2 h19
  unfold At
  rv_introT hR
  rv_symTH hp stop [366, 344]
  · refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ MachineState.getMem_setMem_eq hM3 ?_).2
      fun e => hc (by rw [e])
    all_goals try first
      | rw [Tactic.rf_get_x2]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
    · rw [MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
    · intro y q1 q2 q3
      rw [MachineState.getMem_setMem_ne fun e => q3 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => q2 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => q1 (by subst e; omega)]
  · refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ MachineState.getMem_setMem_eq hM3 ?_).1 (by bv_omega)
    all_goals try first
      | rw [Tactic.rf_get_x2]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
    · rw [MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
    · intro y q1 q2 q3
      rw [MachineState.getMem_setMem_ne fun e => q3 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => q2 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => q1 (by subst e; omega)]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ch_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_free

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ch_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_body

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.pt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pt_zero

end Rv64mc.ProofF.Bus.TableSumcheck
