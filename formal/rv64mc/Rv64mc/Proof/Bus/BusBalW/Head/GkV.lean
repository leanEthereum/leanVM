/-
  Rv64mc.Proof.Bus.BusBalW.Head.GkV

  What the head of `verify_bus_balance`'s functional proof carries from the GKR's return (instruction 100) on: a
  vector of `E`s at a header by its words, its buffer none or allocated (`VE`), kept by a memory agreeing on the
  header and on the heap below `NEXT` (`HB`, `VE.keep`); the transcript's states through the grind, the weights and
  `beta` (`gcS`, `saS`, `smS`), with the whole run from them (`g_r3`, `g_gc_none`); the join `GF` at the GKR's
  return.

  ## Main definitions

  * `HB`, `VE`, `gcS`, `saS`, `smS`, `GF`

  ## Main results

  * `HB.refl`, `HB.trans`, `HB.set`, `VE.keep`, `ve_of_fresh`, `bgb_le`, `g_r3`, `g_gc_none`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.GkCalls
import Rv64mc.Model.Extra.Samples

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (GInv)
open Rv64mc.Proof.Bus.BusBalW.Mid (LiveE)

variable {env : Env} {M X Y : MachineState}

/-- **The heap below `NEXT` in `M` kept** in `X`, `NEXT` no lower. -/
def HB (env : Env) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧ ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b

theorem HB.refl : HB env M M := ⟨le_refl _, fun _ _ => rfl⟩

theorem HB.trans (h1 : HB env M X) (h2 : HB env X Y) : HB env M Y :=
  ⟨h1.1.trans h2.1, fun b hb => (h2.2 b (by have := h1.1; omega)).trans (h1.2 b hb)⟩

/-- `HB` across a store at or above `NEXT` that keeps `NEXT`. -/
theorem HB.set (h : HB env M X) {a v : Word} (ha : (env.next X).toNat ≤ a.toNat)
    (hn : env.next (X.setMem a v) = env.next X) : HB env M (X.setMem a v) := by
  refine ⟨by rw [hn]; exact h.1, fun b hb => ?_⟩
  have := h.1
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact h.2 b hb

/-- **A vector of `E`s at the header `S`**: its pointer and length words holding `xs`, its buffer none or
    allocated. -/
def VE (env : Env) (M : MachineState) (S : Word) (xs : List E) : Prop :=
  SliceArgs EListAt M (vecPtr M S) (vecLen M S) (xs.map Model.limbs) ∧ LiveE env M (vecPtr M S) (16 * xs.length)

/-- **`VE` kept** by a memory agreeing on the header and the heap below `NEXT`. -/
theorem VE.keep {S : Word} {xs : List E} (h : VE env M S xs) (hS : S.toNat + 24 < 2 ^ 64)
    (hk : ∀ x : Word, S.toNat ≤ x.toNat → x.toNat < S.toNat + 24 → X.getMem x = M.getMem x) (hh : HB env M X) :
    VE env X S xs := by
  obtain ⟨⟨hl, hE⟩, hL⟩ := h
  have e8 : vecPtr X S = vecPtr M S := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e16 : vecLen X S = vecLen M S := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [VE, e8, e16]
  refine ⟨⟨hl, hE.keep fun b hb => ?_⟩, hL.imp id fun h => by have := hh.1; unfold Env.Live at h ⊢; omega⟩
  unfold InRange at hb
  simp only [List.length_map, Layouts.E.byteSize] at hb
  rcases hL with h0 | h0
  · omega
  · unfold Env.Live at h0; exact hh.2 b (by omega)

/-- **A fresh vector is `VE`.** -/
theorem ve_of_fresh {S : Word} {xs : List E} (h : Spec.Multilinear.FreshVecE env M X S xs) : VE env X S xs := by
  obtain ⟨ptr, cap, hv, hc⟩ := h
  refine ⟨⟨by rw [hv.len_eq, List.length_map], by rw [hv.ptr_eq]; exact hv.elems⟩, ?_⟩
  rw [hv.ptr_eq]
  have := hv.len_le
  simp only [List.length_map] at this
  rcases hc with h0 | h0
  · exact .inl (by omega)
  · exact .inr (by unfold Env.Fresh at h0; unfold Env.Live; simp only [Layouts.E.byteSize] at h0; omega)

/-- `bus_grinding_bits`' count is at most `128`. -/
theorem bgb_le (mu : Nat) : Model.busGrindingBitsRust mu ≤ 128 := by
  unfold Model.busGrindingBitsRust Model.grindingBitsRust
  dsimp only
  split <;> omega

/-- The transcript after the grind (the entry's when it fails). -/
def gcS (l : Model.LayoutRust) (t : Model.TState) : Model.TState :=
  match (Model.TM.grindCheck (Model.busGrindingBitsRust (pl l).depth)).run t with
  | some (_, t') => t'
  | none => t

/-- The weights and the transcript after them. -/
def saS (t : Model.TState) : List E × Model.TState := ((Model.TM.samples 16).run t).getD ([], t)

/-- The transcript after `beta`'s sample. -/
def smS (t : Model.TState) : Model.TState := { t with sponge := t.sponge.sample.2 }

theorem saS_run (t : Model.TState) : (Model.TM.samples 16).run t = some (saS t) := by
  obtain ⟨xs, t', h, -⟩ := Model.samples_some 16 t
  rw [saS, h]; rfl

/-- **The run from the grind's success**: from `beta`'s sample on, the GKR first. -/
theorem g_r3 {a : Arg} {t1 : Model.TState}
    (h : (Model.TM.grindCheck (Model.busGrindingBitsRust (pl a.l).depth)).run a.t = some ((), t1)) :
    (r1 a.l a.bc).run a.t = (r3 a.l a.bc (saS t1).1 (saS t1).2.sponge.sample.1).run (smS (saS t1).2) := by
  rw [r1_run, h, Option.bind_some, saS_run, Option.bind_some, r2_run, smS]

theorem g_gc_none {a : Arg}
    (h : (Model.TM.grindCheck (Model.busGrindingBitsRust (pl a.l).depth)).run a.t = none) :
    (r1 a.l a.bc).run a.t = none := by
  rw [r1_run, h]; rfl

theorem gcS_some {l : Model.LayoutRust} {t t1 : Model.TState}
    (h : (Model.TM.grindCheck (Model.busGrindingBitsRust (pl l).depth)).run t = some ((), t1)) : gcS l t = t1 := by
  rw [gcS, h]

/-- **At the GKR's return with values** (instruction 100): `GInv`, `B3`, the weights `w` at `sp + 0x1c8`, `beta`'s
    limbs at `sp + 0x100`, `sp + 0xf8`, the run from the GKR's state `tg` (`r3`), and the GKR's outcome at
    `sp + 0x2c8`: on the mirror's `some`, the point, the count root's limbs at `+ 24`, the tree values at `+ 40`, the
    tag word not `Err`'s niche, the transcript after it, the point's buffer allocated; on `none`, `Err`'s niche. -/
def GF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  GInv env ret top regs m R M ∧ B3 env a top M ∧ ∃ w beta tg,
    a.G = (r3 a.l a.bc w beta).run tg ∧ VE env M (top + 18446744073709550920#64) w ∧
    M.getMem (top + 18446744073709550720#64) = (Model.limbs beta).1 ∧
    M.getMem (top + 18446744073709550712#64) = (Model.limbs beta).2 ∧
    match (Model.verifyGkrRust (pl a.l).depth).run tg with
    | some ((cr, pt, tv), t') => VE env M (top + 18446744073709551176#64) pt ∧
        EAt M (top + 18446744073709551200#64) (Model.limbs cr) ∧ VE env M (top + 18446744073709551216#64) tv ∧
        M.getMem (top + 18446744073709551176#64) ≠ 18446744073709551615#64 ∧ TrF env a regs M t' ∧
        env.Live M (vecPtr M (top + 18446744073709551176#64)) (16 * pt.length)
    | none => M.getMem (top + 18446744073709551176#64) = 18446744073709551615#64

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.VE.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.VE.keep
