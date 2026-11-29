/-
  Rv64mc.Proof.Bus.OnStackW

  `ColumnClaim::on_stack` writes `Model.onStackRust`'s answer, windowed (`specW`): from `OnStackT.PreT`,
  `OnStack.Pre`, every placement's `variables` at most `stack_log` (`Bound`) and `Windows`, it returns with
  `OnStack.Post` and `OnStackT.PostT`, the code map kept, writing at most the slot. `stack_point` is taken through its
  windowed contract (`StackPointW.specW`), whose precondition adds `variables ≤ stack_log` to the first
  `StackPoint.spec`'s, which is too strong (`Proof/Multilinear/StackPointW`).

  The partial proof is `OnStack.ok_at`'s (`ok_atW`), with `stack_point`'s precondition now `StackPointW.PreF` and
  `Windows` at its entry (`Windows.after` over the prologue's three saves, then `Windows.callee`); the code map and
  `PostT` come from the total contract (`OnStackT.specT`) by `HoldsT.holds_and_out`.

  ## Main definitions

  * `Bound`, `ExtraW`, `PreW`, `PostW`, `specW`

  ## Main results

  * `ok_atW`, `okW`, `ofT`
-/

import Rv64mc.Proof.Bus.OnStack
import Rv64mc.Proof.Bus.OnStackT
import Rv64mc.Proof.Multilinear.StackPointW
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.OnStackW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Bus Rv64mc.Spec.Bus.OnStack Rv64mc.Spec.Layout
open Rv64mc.Proof.Bus.OnStack
open Rv64mc.Gen.Verifier.Bus.ColumnClaim.OnStack (Link tmpl)

/-- Every placement's `variables` at most `stack_log`. -/
def Bound (l : Model.LayoutRust) : Prop :=
  ∀ q ∈ l.placements, ∀ pl, q = some pl → pl.variableCount ≤ l.stackLog

/-- What the windowed proof adds to `OnStack.Pre`, sealed for the executor: `OnStackT.PreT`, `Bound`, `Windows`. -/
@[irreducible] def ExtraW (env : Env) (l : Model.LayoutRust) (regs : Reg → Word) (m : MachineState) : Prop :=
  OnStackT.PreT env regs m ∧ Bound l ∧ Windows env (regs .x2) m

theorem extraW {env : Env} {l : Model.LayoutRust} {regs : Reg → Word} {m : MachineState} :
    ExtraW env l regs m ↔ OnStackT.PreT env regs m ∧ Bound l ∧ Windows env (regs .x2) m := by
  unfold ExtraW; rfl

/-- The windowed precondition: `OnStack.Pre` and `ExtraW`. -/
def PreW (env : Env) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Pre env l c regs m ∧ ExtraW env l regs m

/-- The windowed contract for one claim, `stack_point`'s windowed one at the claim's point. -/
theorem ok_atW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {sp need : Nat} (hn : 32 + sp ≤ need) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim)
    (hsp : HoldsW env p L.stackPoint.idx sp (Multilinear.StackPointW.PreF env c.point)
      (Multilinear.StackPointW.PostF env c.point) (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hpanic : Spec.Runtime.NoReturn env p L.panicBoundsCheck.idx 0) :
    Holds env p i need (PreW env l c) (Post env l c) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) := by
  rv_auto hp stop [8] with [hL] using [hsp, hpanic]
  replace hpre_3 : env.stackLimit.toNat + (32 + sp) ≤ top.toNat := by omega
  have hstk : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
  rw [hpre_2] at hpre_6 hpre_8 hpre_10
  obtain ⟨⟨w10, a10, -, -, -, -, -, -, -, -, -, hos⟩, hB, hWin⟩ := extraW.mp hpre_25
  obtain ⟨s0, s0', s0''⟩ := slots_ne hstk (by simpa using owned_at (k := 0) ⟨hpre_6, hpre_7⟩ hpre_5 (by decide))
  obtain ⟨s64, s64', s64''⟩ := slots_ne hstk (owned_at (k := 64) ⟨hpre_6, hpre_7⟩ hpre_5 (by decide))
  obtain ⟨s72, s72', s72''⟩ := slots_ne hstk (owned_at (k := 72) ⟨hpre_6, hpre_7⟩ hpre_5 (by decide))
  obtain ⟨a24, a24', a24''⟩ := slots_ne hstk (owned_at (k := 24) ⟨hpre_8, hpre_9⟩ hpre_5 (by decide))
  obtain ⟨a8, a8', a8''⟩ := slots_ne hstk (owned_at (k := 8) ⟨hpre_8, hpre_9⟩ hpre_5 (by decide))
  obtain ⟨a16, a16', a16''⟩ := slots_ne hstk (owned_at (k := 16) ⟨hpre_8, hpre_9⟩ hpre_5 (by decide))
  obtain ⟨b104, b104', b104''⟩ := slots_ne hstk (owned_at (k := 104) ⟨hpre_10, hpre_11⟩ hpre_5 (by decide))
  obtain ⟨b112, b112', b112''⟩ := slots_ne hstk (owned_at (k := 112) ⟨hpre_10, hpre_11⟩ hpre_5 (by decide))
  obtain ⟨b168, b168', b168''⟩ := slots_ne hstk (owned_at (k := 168) ⟨hpre_10, hpre_11⟩ hpre_5 (by decide))
  obtain ⟨pcap, hpv⟩ := hpre_15
  simp only [Layouts.ColumnClaim.column, Layouts.ColumnClaim.point, Layouts.ColumnClaim.value, vecPtr, vecLen,
    Layouts.Vec.ptr, Layouts.Vec.len, Layouts.Layout.placements, Layouts.Layout.stack_log, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    at hpre_13 hpv hpre_16 hpre_17 hpre_18 hpre_19 hpre_20 hpre_21 hpre_22
  obtain ⟨hS1, hS2, hS3⟩ := saved_facts (a := ret) (b := regs .x8) (c := regs .x9) hstk hpre_4 hpre_5
  obtain ⟨_, _⟩ := room0 hpre_3
  rv_sym hp stop [14] with [hL] using [hsp, hpanic]
  all_goals try first | exact hS1 | (rw [hS2]; exact hpre_5)
  -- the column is in range: the element's three words are apart from the slots
  have hlenb : l.placements.length < 2 ^ 64 := by
    have := hpre_18; simp only [Layouts.OptionPlacement.byteSize] at this; omega
  have hk : c.column < l.placements.length := by
    rw [hpre_13, hpre_20, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc; omega
  have helt := Proof.Layout.Committed.elem_addr (m.getMem (regs .x12 + 104#64)) (m.getMem (regs .x11 + 24#64))
  have hcolN : (m.getMem (regs .x11 + 24#64)).toNat = c.column := by
    rw [hpre_13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpre_14]
  rw [hcolN] at helt
  have hq : (m.getMem (regs .x12 + 104#64)).toNat + 24 * l.placements.length ≤ env.heapEnd.toNat := by
    have := hpre_21; unfold Env.Live at this; simp only [Layouts.OptionPlacement.byteSize] at this; omega
  have hE : ∀ k, k ≤ 16 → ((m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
      m.getMem (regs .x11 + 24#64) <<< 3)) + BitVec.ofNat 64 k).toNat < env.heapEnd.toNat := fun k hk' => by
    have hb := env.heapEnd.isLt
    have h1 : (m.getMem (regs .x12 + 104#64) + BitVec.ofNat 64 (24 * c.column)).toNat =
        (m.getMem (regs .x12 + 104#64)).toNat + 24 * c.column := toNat_add_ofNat (by omega)
    rw [helt, toNat_add_ofNat (by rw [h1]; omega), h1]; omega
  obtain ⟨e0, e0', e0''⟩ := slots_ne hstk (Or.inl (by
    have := hE 0 (by omega); simp only [BitVec.add_zero] at this; exact this))
  obtain ⟨e8, e8', e8''⟩ := slots_ne hstk (Or.inl (hE 8 (by omega)))
  obtain ⟨e16, e16', e16''⟩ := slots_ne hstk (Or.inl (hE 16 (by omega)))
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hown : env.Owned m top (regs .x10) 80 := ⟨hpre_6, hpre_7⟩
  have hb80 : (regs .x10).toNat + 80 < 2 ^ 64 := hpre_7
  have o0 := Proof.Layout.owned_slot0 hown hpre_5 hlim (by decide)
  have o64 := Proof.Layout.owned_slot (k := 64) hown hpre_5 hlim (by decide)
  have o72 := Proof.Layout.owned_slot (k := 72) hown hpre_5 hlim (by decide)
  have h32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := top_sub _ rfl (by omega)
  have hlim32 : env.stackLimit.toNat ≤ (top + 18446744073709551584#64).toNat := by omega
  obtain ⟨c32, c32', c32''⟩ := slots_ne hstk (owned_at (k := 32) ⟨hpre_8, hpre_9⟩ hpre_5 (by decide))
  obtain ⟨c40, c40', c40''⟩ := slots_ne hstk (owned_at (k := 40) ⟨hpre_8, hpre_9⟩ hpre_5 (by decide))
  have hel := hpre_19 c.column hk
  simp only [Layouts.OptionPlacement.byteSize] at hel
  rw [← helt] at hel
  have hgetD : l.placements.getD c.column none = l.placements[c.column] := List.getD_eq_getElem _ _ hk
  rv_sym hp with [hL] using [hsp, hpanic]
  -- the element `None`: `None` at `sret`
  · exact Proof.Layout.frame_setMem_out (Tactic.frame_weaken hS3) o0.1 o0.2.1
  · exact Env.static_setMem hS1 o0.2.2
  · have hnone : l.placements[c.column] = none := by
      cases h : l.placements[c.column] with
      | none => rfl
      | some pl =>
        rw [h] at hel
        simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.tag,
          BitVec.add_zero] at hel
        rw [hel.1] at hc; exact absurd hc (by decide)
    have hon : Model.onStackRust l c = none := by simp only [Model.onStackRust, hgetD, hnone, Option.map_none]
    rw [hon]
    simp only [Layouts.OptionStackClaim.tagOffset, Layouts.OptionStackClaim.None.tag, BitVec.add_zero]
    exact MachineState.getMem_setMem_eq
  -- `stack_point`'s precondition
  · exact hS1
  · rw [hS2]; exact hpre_5
  · rw [hS2, toNat_add_ofNat (by omega), h32]; simp only [Layouts.Vec.byteSize]
    rcases hpre_6 with h | h <;> [exact Or.inl (by simp only [Layouts.OptionStackClaim.byteSize] at h; omega);
      exact Or.inr (by omega)]
  · rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  · unfold Runtime.MemsetT.InWin at w10; rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [hpre_2] at hos
    exact Multilinear.OwnSliceT.OwnSlice.frame hos hS3 (by omega)
  · have := hpv.len_eq; simp only [vecLen, Layouts.Vec.len] at this; exact this
  · exact hpv.elems.keep (Env.Frame.keeps_live hS3 hpre_5 (by simpa using hpre_16) fun _ _ h => h)
  · obtain ⟨pl, hpl⟩ : ∃ pl, l.placements[c.column] = some pl := by
      cases h : l.placements[c.column] with
      | none =>
        rw [h] at hel
        simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.None.tag,
          BitVec.add_zero] at hel
        rw [hel] at hc; exact absurd hc (by decide)
      | some pl => exact ⟨pl, rfl⟩
    have hvb := hB _ (List.getElem_mem hk) pl hpl
    rw [hpl] at hel
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.tag,
      Layouts.OptionPlacement.Some.f0, Layouts.Placement.variables, Layouts.Placement.index, BitVec.add_zero,
      Nat.reduceAdd] at hel
    have hvc := hpre_24 pl (by rw [hgetD, hpl])
    rw [hel.2.1, hpre_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc, Nat.mod_eq_of_lt hpre_23]
    exact hvb
  · rw [hpre_2] at hWin
    exact (hWin.after (by simp only [MachineState.code_setMem]) (by rw [hS2])).callee (by omega)
  -- after `stack_point`: the saved registers
  · rw [Env.Frame.getMem_above hret1_14 hlim32
      (slot_ge (k := 8) 18446744073709551608#64 rfl (by omega) (by omega) (by omega))
      (sret8_not_slot hown hpre_5 hstk (k := 8) 18446744073709551608#64 rfl (by omega) (by omega))]
    simp
  · rw [Env.Frame.getMem_above hret1_14 hlim32
      (slot_ge (k := 16) 18446744073709551600#64 rfl (by omega) (by omega) (by omega))
      (sret8_not_slot hown hpre_5 hstk (k := 16) 18446744073709551600#64 rfl (by omega) (by omega))]
    simp
  · rw [Env.Frame.getMem_above hret1_14 hlim32
      (slot_ge (k := 24) 18446744073709551592#64 rfl (by omega) (by omega) (by omega))
      (sret8_not_slot hown hpre_5 hstk (k := 24) 18446744073709551592#64 rfl (by omega) (by omega))]
    simp
  · exact Proof.Layout.frame_setMem_out (Proof.Layout.frame_setMem_out (Proof.Layout.frame_setMem_out
      ((Tactic.frame_weaken hS3).trans hret1_14 (by omega)
        fun b h => Or.inr (Or.inr (Or.inr (sret8_sub hb80 h)))) o64.1 o64.2.1) o72.1 o72.2.1) o0.1 o0.2.1
  · exact Env.static_setMem (Env.static_setMem (Env.static_setMem hret1_15 o64.2.2) o72.2.2) o0.2.2
  · obtain ⟨pl, hpl⟩ : ∃ pl, l.placements[c.column] = some pl := by
      cases h : l.placements[c.column] with
      | none =>
        rw [h] at hel
        simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.None.tag,
          BitVec.add_zero] at hel
        rw [hel] at hc; exact absurd hc (by decide)
      | some pl => exact ⟨pl, rfl⟩
    rw [hpl] at hel
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.tag,
      Layouts.OptionPlacement.Some.f0, Layouts.Placement.variables, Layouts.Placement.index, BitVec.add_zero,
      Nat.reduceAdd] at hel
    have hvc := hpre_24 pl (by rw [hgetD, hpl])
    have hon : Model.onStackRust l c = some (.eq (pl.stackPoint c.point l.stackLog), c.value) := by
      simp only [Model.onStackRust, hgetD, hpl, Option.map_some]
    rw [hon]
    obtain ⟨ptr, cap, hv, hfr⟩ := hret1_24
    simp only [Spec.Multilinear.StackPoint.placement, Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x12,
      hel.2.1, hel.2.2, hpre_22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc,
      Nat.mod_eq_of_lt hpre_23] at hv
    rw [show (⟨pl.variableCount, pl.index⟩ : Model.PlacementRust) = pl from rfl] at hv
    have hd := hdr_apart hb80
    have hnxM : ∀ (M : MachineState) (A B : Word),
        env.next (((M.setMem (regs .x10 + 64#64) A).setMem (regs .x10 + 72#64) B).setMem (regs .x10)
          9223372036854775808#64) = env.next M := fun M A B => by
      simp only [Env.next]
      rw [MachineState.getMem_setMem_ne (Ne.symm o0.2.1), MachineState.getMem_setMem_ne (Ne.symm o72.2.1),
        MachineState.getMem_setMem_ne (Ne.symm o64.2.1)]
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
    -- the claim's value, kept by `stack_point` and the stores
    have hx11 : ∀ k, k < 48 → ((regs .x11 + BitVec.ofNat 64 k).toNat < (env.next m).toNat ∨
        top.toNat ≤ (regs .x11 + BitVec.ofNat 64 k).toNat) := fun k hk => by
      have := hpre_9; simp only [Layouts.ColumnClaim.byteSize] at this hpre_8
      rw [toNat_add_ofNat (by omega)]; rcases hpre_8 with h | h <;> omega
    have hnot : ∀ k, k < 48 → ¬ InRange (regs .x10 + 8#64) 24 (regs .x11 + BitVec.ofNat 64 k) := fun k hk h =>
      hpre_12 _ (sret8_sub hb80 h) (by
        have := hpre_9; simp only [Layouts.ColumnClaim.byteSize] at this ⊢; unfold InRange
        rw [toNat_add_ofNat (by omega)]; omega)
    have v0 : m1.getMem (regs .x11 + 32#64) = (Model.limbs c.value).1 := by
      rw [callee_keep hS2 hpre_5 hret1_14 hlim32 h32 (hx11 32 (by omega)) (hnot 32 (by omega)),
        MachineState.getMem_setMem_ne c32'', MachineState.getMem_setMem_ne c32', MachineState.getMem_setMem_ne c32]
      have := hpre_17.1; simp only [Layouts.E.c0, BitVec.add_zero] at this; exact this
    have v1 : m1.getMem (regs .x11 + 40#64) = (Model.limbs c.value).2 := by
      rw [callee_keep hS2 hpre_5 hret1_14 hlim32 h32 (hx11 40 (by omega)) (hnot 40 (by omega)),
        MachineState.getMem_setMem_ne c40'', MachineState.getMem_setMem_ne c40', MachineState.getMem_setMem_ne c40]
      have := hpre_17.2; simp only [Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at this
      exact this
    have k64 : regs .x10 + 64#64 ≠ regs .x10 := Tactic.add_ne (by decide)
    have k72 : regs .x10 + 72#64 ≠ regs .x10 := Tactic.add_ne (by decide)
    have k6472 : regs .x10 + 64#64 ≠ regs .x10 + 72#64 := Tactic.add_ne_add (by decide)
    refine ⟨?_, ⟨ptr, cap, ?_, ?_⟩, ?_⟩
    · simp only [Layouts.StackClaim.f0, Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.tag, Nat.reduceAdd,
        BitVec.add_zero]
      exact MachineState.getMem_setMem_eq
    · simp only [Layouts.StackClaim.f0, Layouts.StackWeight.Eq.f0, Nat.reduceAdd]
      refine hv.keep (by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega)
        (by simp only [Layouts.Vec.byteSize]
            exact ((Keeps.setMem hd.1).trans (Keeps.setMem hd.2.1)).trans (Keeps.setMem hd.2.2)) fun he => ?_
      rcases hfr with h0 | hf
      · have : (List.map Model.limbs (pl.stackPoint c.point l.stackLog)).length = 0 := by
          have := hv.len_le; omega
        exact he.keep (fun b hb => by simp only [this, Nat.mul_zero] at hb; exact absurd hb (by unfold InRange; omega))
      · have hl := hv.len_le
        have hlo : (env.next m).toNat ≤ ptr.toNat := by have := hf.1; rw [hS2] at this; exact this
        have hhi : ptr.toNat + Layouts.E.byteSize *
            (List.map Model.limbs (pl.stackPoint c.point l.stackLog)).length ≤ env.heapEnd.toNat := by
          have := hf.2; simp only [Layouts.E.byteSize] at this ⊢; omega
        have f64 := fresh_apart hown hlim hlo hhi (k := 64) (by omega)
        have f72 := fresh_apart hown hlim hlo hhi (k := 72) (by omega)
        have f0 := fresh_apart hown hlim hlo hhi (k := 0) (by omega)
        simp only [BitVec.add_zero] at f0
        exact he.keep (((Keeps.setMem f64).trans (Keeps.setMem f72)).trans (Keeps.setMem f0))
    · rcases hfr with h0 | hf
      · exact Or.inl h0
      · exact Or.inr ⟨by rw [← hS2]; exact hf.1, by rw [hnxM]; exact hf.2⟩
    · simp only [EAt, Layouts.StackClaim.f1, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
        BitVec.ofNat_add_ofNat, Nat.reduceAdd]
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne k64, MachineState.getMem_setMem_ne k6472, MachineState.getMem_setMem_eq, v0]
      · rw [MachineState.getMem_setMem_ne k72, MachineState.getMem_setMem_eq, v1]

/-- The windowed postcondition: `OnStack.Post` and `OnStackT.PostT`. -/
def PostW (env : Env) (l : Model.LayoutRust) (c : LeanVM.Protocol.Verifier.ColumnClaim) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Post env l c regs m r' m' ∧ OnStackT.PostT env regs m r' m'

/-- **`on_stack`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l c, HoldsW env p i need (PreW env l c) (PostW env l c) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)

/-- The windowed contract for every claim, from `stack_point`'s windowed one. -/
theorem okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {sp need : Nat} (hn : 32 + sp ≤ need) (hsp : Multilinear.StackPointW.specW env p L.stackPoint.idx sp)
    (hpanic : Spec.Runtime.NoReturn env p L.panicBoundsCheck.idx 0) (l : Model.LayoutRust)
    (c : LeanVM.Protocol.Verifier.ColumnClaim) :
    Holds env p i need (PreW env l c) (Post env l c) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) :=
  ok_atW env p i L hp hL hn l c (hsp c.point) hpanic

/-- **The windowed partial contract**, from the total one (`OnStackT.specT`: `PostT`, the code map) and `okW`. -/
theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : OnStackT.specT env p i need)
    (hp : ∀ l c, Holds env p i need (PreW env l c) (Post env l c)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)) : specW env p i need := fun l c =>
  (ht.holds_and_out (hp l c) fun _ _ r' _ _ (h2 : r' .x10 = 2) => by rw [h2]; decide).mono
    (fun _ _ h => ⟨⟨(extraW.mp h.1.2).1, h.1⟩, h.2⟩) (fun _ _ _ _ _ h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
    fun _ _ _ _ h => h

end Rv64mc.Proof.Bus.OnStackW

/-- info: 'Rv64mc.Proof.Bus.OnStackW.ok_atW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.OnStackW.ok_atW
