/-
  Rv64mc.Proof.Bus.BusBalW.Side.V0

  What side `k`'s body before its block loop (template labels 477 to 674) carries of its tables' values: a table
  `t` of the `E`s' limbs `es` below `NEXT` (`TabV`), kept by a memory agreeing with it there (`TabV.low`): a store
  into the frame (`TabV.slot`), a call's frame (`TabV.call`), `reserve` at the temporary header (`TabV.rs`), a store
  at or above its end (`TabV.past`), stores into the frame (`TabV.frame`, `lowS`); and every word at or above `top`
  kept (`Hi`), as the body writes none.

  ## Main definitions

  * `TabV`, `Hi`

  ## Main results

  * `TabV.nil`, `TabV.low`, `TabV.slot`, `TabV.call`, `TabV.rs`, `TabV.past`
-/

import Rv64mc.Proof.Bus.BusBalT.SideD

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT

/-- **The table `t` holds the limbs `es`**, below `NEXT`. -/
def TabV (env : Env) (M : MachineState) (t : Word) (es : List (Word × Word)) : Prop :=
  EListAt M t es ∧ t.toNat + 16 * es.length ≤ (env.next M).toNat

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

theorem TabV.nil {M : MachineState} {t : Word} (h : t.toNat ≤ (env.next M).toNat) : TabV env M t [] :=
  ⟨⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact t.isLt, fun _ h => absurd h (by simp)⟩,
    by simpa using h⟩

/-- **`TabV` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem TabV.low {M X : MachineState} {t : Word} {es : List (Word × Word)} (h : TabV env M t es)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat → X.getMem c = M.getMem c) : TabV env X t es := by
  refine ⟨h.1.keep fun b hb => hk b ?_, by have := h.2; omega⟩
  simp only [Layouts.E.byteSize] at hb
  unfold InRange at hb
  have := h.2
  omega

/-- **`TabV` across a store into the frame.** -/
theorem TabV.slot {M : MachineState} {t c v : Word} {es : List (Word × Word)} (h : TabV env M t es)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hc1 : 18446744073709550464 ≤ c.toNat) : TabV env (M.setMem (top + c) v) t es := by
  have hlay := env.layout
  refine h.low (by rw [next_slot hlim hc1]) fun a ha => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  have := c.isLt
  rw [BitVec.toNat_add]; omega

/-- **`TabV` across a call** keeping every word below `NEXT`. -/
theorem TabV.call {M X : MachineState} {t : Word} {es : List (Word × Word)} (h : TabV env M t es)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (kk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a) :
    TabV env X t es :=
  h.low hn fun c hc => kk c (.inl hc)

/-- **`TabV` across `reserve`** at the temporary header. -/
theorem TabV.rs {M X : MachineState} {t : Word} {es : List (Word × Word)} {r r' : Reg → Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (h : TabV env M t es) (hP : RsPost env ret top regs m r M r' X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : TabV env X t es := by
  unfold RsPost at hP
  obtain ⟨hB', -, hH, -, -⟩ := hP
  refine h.low hn fun c hc => ?_
  by_cases h1 : (env.next m).toNat ≤ c.toNat
  · exact hH c h1 hc
  · exact base_low hC hlim hB hB' (by omega)

/-- **`TabV` across a store at or above the table's end**, `NEXT` kept. -/
theorem TabV.past {M : MachineState} {t a v : Word} {es : List (Word × Word)} (h : TabV env M t es)
    (ha : t.toNat + 16 * es.length ≤ a.toNat) (hn : env.next (M.setMem a v) = env.next M) :
    TabV env (M.setMem a v) t es := by
  refine ⟨h.1.keep fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_), by rw [hn]; exact h.2⟩
  simp only [Layouts.E.byteSize] at hb
  unfold InRange at hb
  omega

/-- A word below the heap's end is not a frame slot. -/
theorem lowS {X : MachineState} {c d v : Word} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hc : c.toNat < env.heapEnd.toNat) (hd : 18446744073709550464 ≤ d.toNat) :
    (X.setMem (top + d) v).getMem c = X.getMem c := by
  have hlay := env.layout
  have := d.isLt
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [BitVec.toNat_add]; omega

/-- **`TabV` across stores into the frame**: a memory agreeing below the heap's end, `NEXT` kept. -/
theorem TabV.frame {M X : MachineState} {t : Word} {es : List (Word × Word)} (h : TabV env M t es)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hn : env.next X = env.next M)
    (hk : ∀ c : Word, c.toNat < env.heapEnd.toNat → X.getMem c = M.getMem c) : TabV env X t es :=
  h.low (by rw [hn]) fun c hc => hk c (by omega)

/-- **Every word at or above `top` as at `M1`.** -/
def Hi (top : Word) (M1 M : MachineState) : Prop := ∀ c : Word, top.toNat ≤ c.toNat → M.getMem c = M1.getMem c

theorem Hi.refl {M : MachineState} : Hi top M M := fun _ _ => rfl

theorem Hi.keep {M1 M X : MachineState} (h : Hi top M1 M)
    (hk : ∀ c : Word, top.toNat ≤ c.toNat → X.getMem c = M.getMem c) : Hi top M1 X :=
  fun c hc => (hk c hc).trans (h c hc)

/-- A word at or above `top` is not a frame slot. -/
theorem hiS {X : MachineState} {c d v : Word} (hlim : 1152 ≤ top.toNat) (hc : top.toNat ≤ c.toNat)
    (hd : 18446744073709550464 ≤ d.toNat) : (X.setMem (top + d) v).getMem c = X.getMem c := by
  have := d.isLt
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [BitVec.toNat_add]; omega

/-- **`Hi` across a store below `top`.** -/
theorem Hi.low {M1 M : MachineState} {a v : Word} (h : Hi top M1 M) (ha : a.toNat + 8 ≤ top.toNat) :
    Hi top M1 (M.setMem a v) :=
  h.keep fun c hc => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`Hi` across a call** keeping every word at or above its frame. -/
theorem Hi.call {M1 M X : MachineState} (h : Hi top M1 M)
    (kk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a) :
    Hi top M1 X :=
  h.keep fun c hc => kk c (.inr (by omega))

/-- **`Hi` across `reserve`** at the temporary header (`sp + 0x3d0`), from its frame. -/
theorem Hi.rs {M1 M X : MachineState} {r : Reg → Word} (h : Hi top M1 M)
    (hf : env.Frame (top + 18446744073709550464#64) (GrowOut r M) M X)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h10 : r .x10 = top + 18446744073709551440#64) :
    Hi top M1 X := by
  have e : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine h.keep fun c hc => hf.getMem_above (by omega) (by omega) fun ho => ?_
  unfold GrowOut at ho
  rw [h10] at ho
  simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr] at ho
  rcases ho with rfl | rfl <;> (repeat rw [BitVec.toNat_add] at hc) <;> simp at hc <;> omega

end Rv64mc.Proof.Bus.BusBalW.Side
