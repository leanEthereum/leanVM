/-
  Rv64mc.Proof.Keccak.VerifyLayerW.RunC

  `afterSc1` (`VerifyLayerW/RunB`) cut where `verify_layer`'s functional proof cuts it from the second `sumcheck` on:
  `afterSc2` (from `t = next_scalars(3)`), `afterT` (the checked layer check), `afterLocal` (the second grind to the
  result). Each piece is the model's own text (`afterSc1_eq`, `afterSc2_eq`, `afterT_eq`, by `rfl`); the run lemmas
  step the run past one call. `at_local`'s
  sum is `ESumLaneW.lacc`'s over `25` chunks, for `1600` weights (`atLocal_lacc`). The static `&[None; 11]` of
  `.rodata`, all zero words, is eleven `None`s (`optionsAt_nones`). `V696`: the values at the second grind, where
  `PartsC` hands over to `PartsD`.

  ## Main definitions

  * `afterLocal`, `afterT`, `afterSc2`, `RetKW`, `V696`

  ## Main results

  * `afterSc1_eq`, `afterSc2_eq`, `run_sc2_none`, `run_sc2_some`, `run_ns_none`, `run_ns_some`,
    `afterT_unchecked`, `afterT_checked`, `atLocal_lacc`, `optionsAt_nones`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsB2
import Rv64mc.Proof.Field.ESumLaneW

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Model

/-! ### The model from the second `sumcheck` on -/

/-- `verify_layer` after `eq_z` and `eq_lane`, the layer check passed: the second grind, `beta`, the result. -/
def afterLocal (mu point eqZ eqLane t : List E) : TM KeccakClaim := do
  TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 2))
  let beta ← TM.sample
  let weights ← TM.ofOption (linearTransposeRust (nextWeightsRust eqZ eqLane beta))
  Pure.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), mu, point, weights⟩

/-- `verify_layer` after `t = next_scalars(3)`: the layer check where the transcript is checked, then
    `afterLocal`. -/
def afterT (claim : KeccakClaim) (mu point localPt : List E) (value : E) (t : List E) : TM KeccakClaim := do
  TM.whenChecked (do
    let atLocal ← TM.ofOption (atLocalRust claim.weights (eqKernelRust (localPt.take 6))
      (eqKernelRust (localPt.drop 6)))
    TM.require (atLocal * (sumRust mu * t.getD 0 0 + (sumRust mu + t.getD 1 0) * t.getD 2 0) = value))
  afterLocal mu point (eqKernelRust (localPt.take 6)) (eqKernelRust (localPt.drop 6)) t

/-- `verify_layer` after the second `sumcheck` (its point `localPt` and value). -/
def afterSc2 (claim : KeccakClaim) (mu point localPt : List E) (value : E) : TM KeccakClaim := do
  let t ← TM.nextScalars 3
  afterT claim mu point localPt value t

theorem afterSc1_eq (claim : KeccakClaim) (mu point : List E) (value : E) :
    afterSc1 claim mu (sumRust mu) point value =
      (TM.sumcheck value 4 (List.replicate 11 none) >>= fun r ↦ afterSc2 claim mu point r.1 r.2) := rfl

theorem afterSc2_eq (claim : KeccakClaim) (mu point localPt : List E) (value : E) :
    afterSc2 claim mu point localPt value = (TM.nextScalars 3 >>= afterT claim mu point localPt value) := rfl

theorem run_sc2_none {claim : KeccakClaim} {mu point : List E} {value : E} {t : TState}
    (h : (TM.sumcheck value 4 (List.replicate 11 none)).run t = none) :
    (afterSc1 claim mu (sumRust mu) point value).run t = none := by
  rw [afterSc1_eq, StateT.run_bind, h]; rfl

theorem run_sc2_some {claim : KeccakClaim} {mu point : List E} {value : E} {t t' : TState} {localPt : List E}
    {value' : E} (h : (TM.sumcheck value 4 (List.replicate 11 none)).run t = some ((localPt, value'), t')) :
    (afterSc1 claim mu (sumRust mu) point value).run t = (afterSc2 claim mu point localPt value').run t' := by
  rw [afterSc1_eq, StateT.run_bind, h]; rfl

theorem run_ns_none {claim : KeccakClaim} {mu point localPt : List E} {value : E} {t : TState}
    (h : (TM.nextScalars 3).run t = none) : (afterSc2 claim mu point localPt value).run t = none := by
  rw [afterSc2_eq, StateT.run_bind, h]; rfl

theorem run_ns_some {claim : KeccakClaim} {mu point localPt : List E} {value : E} {t t' : TState} {tv : List E}
    (h : (TM.nextScalars 3).run t = some (tv, t')) :
    (afterSc2 claim mu point localPt value).run t = (afterT claim mu point localPt value tv).run t' := by
  rw [afterSc2_eq, StateT.run_bind, h]; rfl

theorem afterT_unchecked {claim : KeccakClaim} {mu point localPt : List E} {value : E} {tv : List E} {t : TState}
    (h : t.checked = false) :
    (afterT claim mu point localPt value tv).run t =
      (afterLocal mu point (eqKernelRust (localPt.take 6)) (eqKernelRust (localPt.drop 6)) tv).run t := by
  simp only [afterT, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  simp [h]

theorem afterT_checked {claim : KeccakClaim} {mu point localPt : List E} {value : E} {tv : List E} {t : TState}
    {a : E} (h : t.checked = true)
    (ha : atLocalRust claim.weights (eqKernelRust (localPt.take 6)) (eqKernelRust (localPt.drop 6)) = some a) :
    (afterT claim mu point localPt value tv).run t =
      if a * (sumRust mu * tv.getD 0 0 + (sumRust mu + tv.getD 1 0) * tv.getD 2 0) = value then
        (afterLocal mu point (eqKernelRust (localPt.take 6)) (eqKernelRust (localPt.drop 6)) tv).run t
      else none := by
  simp only [afterT, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  simp only [h, ha, TM.ofOption]
  by_cases hc : a * (sumRust mu * tv.getD 0 0 + (sumRust mu + tv.getD 1 0) * tv.getD 2 0) = value <;>
    simp only [List.getD_eq_getElem?_getD] at hc <;> simp [hc, TM.require, StateT.run]

/-! ### `at_local` as `E::sum` over the chunks computes it -/

open Rv64mc.Proof.Field.ESumLaneW (lacc lterm chunk)

private theorem lacc_terms (vs zs bs : List E) (ts : List E)
    (hts : ∀ j < ts.length, lterm 64 vs zs bs j = some (ts.getD j 0)) :
    ∀ n ≤ ts.length, lacc 64 vs zs bs n = some (eSum ((ts.take n).map limbs)) := by
  intro n
  induction n with
  | zero => intro _; simp [lacc, eSum]
  | succ n ih =>
    intro hn
    rw [lacc, ih (by omega), Option.bind_some, hts n (by omega), Option.map_some]
    congr 1
    rw [List.take_add_one, List.getElem?_eq_getElem (show n < ts.length by omega), Option.toList_some,
      List.map_append, eSum, eSum, List.foldl_append, List.getD_eq_getElem _ _ (show n < ts.length by omega)]
    rfl

/-- **`at_local` is `E::sum`'s over `25` chunks**, for `1600` weights, `eq_z` of `64` and `eq_lane` of `32`. -/
theorem atLocal_lacc {w zs bs : List E} (hw : w.length = 1600) (hz : zs.length = 64) (hb : bs.length = 32) :
    ∃ a, atLocalRust w zs bs = some a ∧ lacc 64 w zs bs 25 = some (limbs a) := by
  have hch : chunksRust 64 w = (List.range 25).map fun j ↦ chunk 64 w j := by
    rw [chunksRust, hw]; rfl
  have hzip : (chunksRust 64 w).zip bs = (List.range 25).map fun j ↦ (chunk 64 w j, bs.getD j 0) := by
    rw [hch]
    apply List.ext_getElem
    · simp [hb]
    · intro j h1 h2
      simp only [List.length_zip, List.length_map, List.length_range, hb] at h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < bs.length by omega)]
  have hd : ∀ j < 25, Model.dotRust zs (chunk 64 w j) = some (dot zs (chunk 64 w j)) := fun j hj ↦
    dotRust_eq (by rw [hz, Rv64mc.Proof.Field.ESumLaneW.chunk_length, hw]; omega)
  set ts := (List.range 25).map fun j ↦ bs.getD j 0 * dot zs (chunk 64 w j) with hts
  have hm : ((chunksRust 64 w).zip bs).mapM (fun (le : List E × E) ↦ (dotRust zs le.1).map (le.2 * ·)) =
      some ts := by
    rw [hzip, List.mapM_map]
    have : ∀ l : List ℕ, (∀ j ∈ l, j < 25) → l.mapM (fun j ↦ (dotRust zs (chunk 64 w j)).map
        (bs.getD j 0 * ·)) = some (l.map fun j ↦ bs.getD j 0 * dot zs (chunk 64 w j)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.mapM_cons, hd j (hl j List.mem_cons_self), ih fun k hk ↦ hl k (List.mem_cons_of_mem _ hk)]
        rfl
    exact this _ fun j hj ↦ List.mem_range.1 hj
  refine ⟨sumRust ts, by simp only [atLocalRust, hm]; rfl, ?_⟩
  rw [lacc_terms w zs bs ts (fun j hj ↦ ?_) 25 (by simp [hts])]
  · rw [show ts.take 25 = ts by simp [hts], sumRust, limbs_ofLimbsW]
  · have hj' : j < 25 := by simpa [hts] using hj
    simp [lterm, hd j hj', hts, List.getD_eq_getElem?_getD, hj']

/-! ### The static `&[None; 11]` -/

/-- **`n` `None`s** at a table of zero words of the static data (`3 n` of them), in a memory where the static data
    hold: the `&[None; n]` slices of `.rodata` (`verify_layer` 224 with `n = 11`; `verify_bus_balance` 288 and
    `verify_keccak` 450 with `n = 4`). -/
theorem optionsAt_nones {env : Env} {d : DataRef} {ws : List Word} {M : MachineState} {n : Nat}
    (hw : DataRef.Words env d ws) (hs : env.Static M) (hl : 3 * n ≤ ws.length) (hz : ∀ k < 3 * n, ws.getD k 0 = 0#64)
    (hn : (d.hi + d.lo).toNat + 24 * n < 2 ^ 64) :
    Sumcheck.OptionsAt M (d.hi + d.lo) (List.replicate n none) := by
  refine ⟨by simp only [List.length_replicate, Layouts.OptionE.byteSize]; omega, fun k hk ↦ ?_⟩
  simp only [List.length_replicate] at hk
  simp only [List.getElem_replicate, OptionEAt, Layouts.OptionE.byteSize, Layouts.OptionE.tagOffset,
    Layouts.OptionE.None.tag, BitVec.add_zero]
  have := hw.get hs (3 * k) (by omega)
  rw [show 8 * (3 * k) = 24 * k by omega] at this
  rw [this, ← List.getD_eq_getElem _ 0 (by omega), hz _ (by omega)]

/-! ### The values at the second grind -/

open Rv64mc.Proof.Keccak.VerifyLayerT in
/-- The return's continuation with values (instruction 433): `RetK`'s state and `VerifyLayer.Post`. -/
abbrev RetKW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (t : TState) (c : KeccakClaim) : Prop :=
  ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩

/-- **The values at the second grind** (instruction 348, `G6`'s state): the rest `afterLocal` from `tk`, `mu` at
    `sp + 0x40`, the first `sumcheck`'s point (capacity `s10`, pointer `s2`, its length at `sp`), `t` (pointer
    `s11`, length `s8`, allocated), `eq_z` and `eq_lane` of the second `sumcheck`'s point at `sp + 0x70`,
    `sp + 0x88`. -/
def V696 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point localPt tv : List E) (tk : TState), Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c
      (afterLocal mu point (eqKernelRust (localPt.take 6)) (eqKernelRust (localPt.drop 6)) tv) tk ∧
    MuW env M (top + 18446744073709550960#64) mu ∧
    PtW env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) point ∧ point.length = c.point.length ∧
    EListAt M (R .x27) (tv.map limbs) ∧ R .x24 = BitVec.ofNat 64 tv.length ∧ tv.length = 3 ∧
    MuW env M (top + 18446744073709551008#64) (eqKernelRust (localPt.take 6)) ∧
    MuW env M (top + 18446744073709551032#64) (eqKernelRust (localPt.drop 6)) ∧ localPt.length = 11 ∧
    env.Live M (R .x27) (16 * tv.length)

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.atLocal_lacc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.atLocal_lacc

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.afterSc1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.afterSc1_eq

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.afterSc2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.afterSc2_eq

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.run_sc2_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.run_sc2_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.run_sc2_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.run_sc2_some

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.run_ns_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.run_ns_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.run_ns_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.run_ns_some

/--
info: 'Rv64mc.Proof.Keccak.VerifyLayerW.afterT_unchecked' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.afterT_unchecked

/--
info: 'Rv64mc.Proof.Keccak.VerifyLayerW.afterT_checked' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.afterT_checked

/--
info: 'Rv64mc.Proof.Keccak.VerifyLayerW.optionsAt_nones' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.optionsAt_nones
