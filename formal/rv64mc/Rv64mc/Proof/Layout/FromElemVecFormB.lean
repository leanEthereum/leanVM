/-
  Rv64mc.Proof.Layout.FromElemVecFormB

  `<Vec<Form> as SpecFromElem>::from_elem` (`vec![v; n]`, function 160) never aborts where the heap at entry holds
  `fevBudget`: its second total contract's postcondition (`FromElemVecFormFreshT.PostT`, the elements' buffers at or
  above `NEXT` at the call or the argument's) with no stopping set, under `Fits`. The budget is read at entry: the
  result's block `24 n + 7` (`alloc`'s `allocBudget`) and, per slot, one clone of the element
  (`ExtendTrustedBParts.srcB` of `a1`, `cloneFormsBudget` of its buffer and length); the code clones `n - 1` times.

  The proof is `FromElemVecFormFreshT`'s, each callee by its no-abort contract with its heap use: `alloc` by
  `StateDerivedB.AllocW` (its size below `2 ^ 63` from `PreT`, its `Fits` from the budget, its null branch refuted by
  its post), the clone by `ExtendTrustedB.CloneFormsW` (`FromElemVecFormB.loopB`, its charge the entry's), the drop
  by `DropT.DropSpecT`.

  ## Main definitions

  * `fevBudget`, `PreB`, `SpecB`

  ## Main results

  * `total`, `preB_lower`, `within`, `fev_lt`, `srcB_empty3`
-/

import Rv64mc.Proof.Layout.FromElemVecFormB.Parts

namespace Rv64mc.Proof.Layout.FromElemVecFormB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.DropT (DropSpecT)
open Rv64mc.Proof.Layout.StateDerivedB (AllocW)
open Rv64mc.Proof.Layout.FromElemVecFormT (PreT call_ok)
open Rv64mc.Proof.Layout.FromElemVecFormFreshT (PostT fin move)
open Rv64mc.Proof.Layout.ExtendTrustedB (CloneFormsW)
open Rv64mc.Proof.Layout.ExtendTrustedBParts (srcB)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **`from_elem`'s budget**: the result's block of `n = a2` headers with `alloc`'s rounding, and one clone of the
    element `a1` per slot. -/
def fevBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  24 * (regs .x12).toNat + 7 + (regs .x12).toNat * srcB m (regs .x11)

/-- **The precondition with no abort**: `FromElemVecFormT.PreT`, and the heap at entry holding `fevBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env fevBudget regs m

/-- **`<Vec<Form> as SpecFromElem>::from_elem` with no abort**, with the second total contract's postcondition. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

/-- `Fits` of `fevBudget`, sealed for the executor. -/
@[irreducible] def FitsS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Fits env fevBudget regs m

/-- `PreB` with `Fits` sealed. -/
def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ FitsS env regs m

theorem preBS_eq {env : Env} : PreBS env = PreB env := by
  unfold PreBS PreB FitsS; rfl

/-- The room for the loop's clones, from the entry's: `alloc`'s block taken, `k + 1 ≤ n` clones left. -/
theorem init_room {a b c S n k H : Nat} (hb : b ≤ a + c) (hF : a + (c + n * S) ≤ H) (hk : k + 1 ≤ n) :
    b + (k + 1) * S ≤ H := by
  have := Nat.mul_le_mul_right S hk
  omega

set_option rv_sym.heap true in
/-- **`<Vec<Form> as SpecFromElem>::from_elem` never aborts** where the heap holds `fevBudget`, with 96 bytes of
    stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needD needH : Nat} (hnA : 96 + needA ≤ need) (hnC : 96 + needC ≤ need)
    (hnD : 96 + needD ≤ need) (hnH : 96 + needH ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hcl : CloneFormsW env p L.clone.idx needC)
    (hdr : DropSpecT env p L.dropGlueVecForm.idx needD) (hhe : Aborts env p L.handleError.idx needH) :
    SpecB env p i need := by
  suffices h : HoldsT env p i need (PreBS env) (PostT env) SretVecOut by rwa [preBS_eq] at h
  rv_autoT hp stop [60, 86, 114] with [hL] using [hal, hdr, hhe]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, ⟨hpre_11, hpre_12⟩,
      ⟨⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩, hpre_19⟩, hpre_20⟩
    have s24 : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
    have hF := hpre_21
    unfold FitsS Fits fevBudget at hF
  · -- no elements: the element dropped, the empty vector
    have hM1 := call_ok hlim hpre_5 hret1_14 hret1_15 hret1_16 keep1_1
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact fin hp hL hk hlim hpre_23 hpre_22 hpre hpre_2 0#64 8#64 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM1
      (.inl ⟨by rw [hc]; rfl, rfl, rfl⟩) fun i hi => by omega
  · rw [s24]; omega
  · simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [s24]
    omega
  · -- one element: the move
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_20 keep2_1
    have hn1 : (regs .x12).toNat = 1 := by rw [hc]; rfl
    rw [s24] at hret2_18
    exact move hp hL hk hlim hpre_23 hpre_22 hpre hpre_2 (r2 .x10) 0 _ m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by simp only [Tactic.rf]; omega) (by omega) hM2 ⟨hret2_16, by omega, hret2_17⟩
      ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
  · -- into the loop
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_20 keep2_1
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    have hn1 : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [s24] at hret2_18
    have hb := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb
    rw [s24] at hb
    refine loopB hp hL hnC hcl hk hpre_3 hpre_23 hpre_22 hpre hpre_2 (D := r2 .x10) ((regs .x12).toNat - 2) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, 0, by omega, by simp only [Tactic.rf]; omega,
        hM2, ⟨hret2_16, by omega, hret2_17⟩,
        ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩⟩,
        init_room hb hF (by omega)⟩
    simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s24]
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The heap use -/

/-- **`PreB` at the heap end `NEXT + fevBudget`**: the result's slot and the element `Owned` (below `NEXT` or on
    the stack), so `Placed`; the element's buffer and its `Form`s below `NEXT`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + fevBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hsr, htop, hw, ha, ho, hV, hn24⟩, hf⟩, -⟩, -⟩ := h
  have hs' : env.stackLimit.toNat ≤ top.toNat := by omega
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have pl : ∀ a n, env.Owned m (regs .x2) a n → Runtime.WinB.Placed env m a n := fun a n h =>
    h.1.imp id fun h1 => by rw [ht] at h1; omega
  refine ⟨⟨hsr, htop, Runtime.WinB.InWin.lower hw (pl _ _ hsr) hn hge, ha, ho,
    StateDerivedB.vecFormT_lower hV (pl _ _ ho) hn hge, hn24⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`from_elem`'s heap use**: `NEXT` at most `fevBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + fevBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

/-- **The budget is satisfiable** at `verify_bus_balance`'s call (`n` the tables, at most `6`; the element three empty
    `Form`s, `srcB_empty3`), indeed for any clone of at most `2 ^ 26` bytes. -/
theorem fev_lt {n S : Nat} (hn : n ≤ 6) (hS : S ≤ 2 ^ 26) : 24 * n + 7 + n * S < 2 ^ 30 := by
  have : n * S ≤ 6 * 2 ^ 26 := Nat.mul_le_mul hn hS
  have h : (2 : Nat) ^ 26 = 67108864 := by norm_num
  have h' : (2 : Nat) ^ 30 = 1073741824 := by norm_num
  omega

/-- **The clone of three empty `Form`s** charges `100`: the block of three headers and `alloc`'s rounding, and per
    `Form` an empty terms' block. -/
theorem srcB_empty3 {m : MachineState} {s : Word} (h3 : vecLen m s = 3#64)
    (h0 : ∀ i, i < 3 → vecLen m (vecPtr m s + BitVec.ofNat 64 (24 * i)) = 0#64) : srcB m s = 100 := by
  have hf : ∀ i, i < 3 → FormSizeB.formBudget m (vecPtr m s + BitVec.ofNat 64 (24 * i)) = 7 := by
    intro i hi
    simp [FormSizeB.formBudget, FormSizeB.termsBudget, h0 i hi]
  simp only [srcB, FormSizeB.formsBudget, h3, BitVec.toNat_ofNat]
  have h00 := hf 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at h00
  simp [List.range_succ, h00, hf 1 (by omega), hf 2 (by omega)]

end Rv64mc.Proof.Layout.FromElemVecFormB

/-- info: 'Rv64mc.Proof.Layout.FromElemVecFormB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemVecFormB.total

/-- info: 'Rv64mc.Proof.Layout.FromElemVecFormB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemVecFormB.within
