/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpModel

  `inputsOf` (`VerifyKeccakW.Model`) cut where `verify_keccak`'s functional proof of the inputs (`InpSc` to `Inp`)
  cuts it: after the inputs' `sumcheck` (`afterSc`), after their `open` (`afterOp`), each piece the model's own text
  (by `rfl`), and `tailOf` run on each branch the code takes: unchecked (`tail_unchecked`), `multilinear_eval`
  refused (`tail_ml_none`), the product compared (`tail_cmp`). `SlW`: a slice of `E`s, allocated, read from a pointer
  and a length; `claimAtK`: a claim in the frame kept.

  ## Main definitions

  * `afterSc`, `afterOp`, `SlW`

  ## Main results

  * `inputsOf_sc`, `afterSc_none`, `afterSc_some`, `afterOp_none`, `afterOp_some`
  * `tail_unchecked`, `tail_ml_none`, `tail_cmp`, `open_row_len`, `ns_len`
  * `SlW.keep`, `slW_of_muW`, `claimAtK`, `fresh_muW`, `muW_ne`, `eAt_words`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.Defs
import Rv64mc.Proof.Keccak.OpenW.Model

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Model

/-- After the inputs' `open`: the slices, then `tailOf`. -/
def afterOp (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) (low slot row : List E)
    (value : E) : TM KeccakOpenings :=
  TM.nextScalars 64 >>= fun slices ↦ tailOf sh claim outputs low slot row value slices

/-- After the inputs' `sumcheck` (`low`, `value`): their `open`, then `afterOp`. -/
def afterSc (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) (low : List E) (value : E) :
    TM KeccakOpenings :=
  openRust sh claim 0 sh.segments value >>= fun o ↦ afterOp sh claim outputs low o.1 o.2.1 o.2.2

theorem inputsOf_sc (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) :
    inputsOf sh claim outputs =
      (TM.sumcheck claim.value 3 (List.replicate 4 none) >>= fun r ↦ afterSc sh claim outputs r.1 r.2) := rfl

theorem afterSc_none {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)} {low : List E}
    {v : E} {tk : TState} (hr : (openRust sh claim 0 sh.segments v).run tk = none) :
    (afterSc sh claim outputs low v).run tk = none := by
  unfold afterSc; exact run_bind_none hr

theorem afterSc_some {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)} {low slot row : List E}
    {v v' : E} {tk t' : TState} (hr : (openRust sh claim 0 sh.segments v).run tk = some ((slot, row, v'), t')) :
    (afterSc sh claim outputs low v).run tk = (afterOp sh claim outputs low slot row v').run t' := by
  rw [afterSc, StateT.run_bind, hr]
  rfl

theorem afterOp_none {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)} {low slot row : List E}
    {v : E} {tk : TState} (hr : (TM.nextScalars 64).run tk = none) :
    (afterOp sh claim outputs low slot row v).run tk = none := by
  unfold afterOp; exact run_bind_none hr

theorem afterOp_some {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)} {low slot row : List E}
    {v : E} {tk t' : TState} {xs : List E} (hr : (TM.nextScalars 64).run tk = some (xs, t')) :
    (afterOp sh claim outputs low slot row v).run tk = (tailOf sh claim outputs low slot row v xs).run t' := by
  rw [afterOp, StateT.run_bind, hr]
  rfl

/-- The openings `tailOf` returns. -/
abbrev opsOf (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) (low slot slices : List E) :
    KeccakOpenings :=
  ⟨outputs, (low ++ claim.point.take sh.packBits ++ slot, slices)⟩

theorem tail_unchecked {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)}
    {low slot row slices : List E} {value : E} {t : TState} (h : t.checked = false) :
    (tailOf sh claim outputs low slot row value slices).run t = some (opsOf sh claim outputs low slot slices, t) := by
  simp only [tailOf, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  simp [h]

theorem tail_ml_none {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)}
    {low slot row slices : List E} {value : E} {t : TState} (h : t.checked = true)
    (hm : multilinearEvalRust claim.mu low = none) :
    (tailOf sh claim outputs low slot row value slices).run t = none := by
  simp only [tailOf, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  simp only [h, hm, TM.ofOption]
  rfl

theorem tail_cmp {sh : KeccakShape} {claim : KeccakClaim} {outputs : Option (List E × E)}
    {low slot row slices : List E} {value a d : E} {t : TState} (h : t.checked = true)
    (hm : multilinearEvalRust claim.mu low = some a) (hd : dotRust row slices = some d) :
    (tailOf sh claim outputs low slot row value slices).run t =
      if a * d = value then some (opsOf sh claim outputs low slot slices, t) else none := by
  simp only [tailOf, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  have hr : StateT.run (TM.require (a * d = value)) t = if a * d = value then some ((), t) else none := rfl
  by_cases hc : a * d = value <;> simp [h, hm, hd, TM.ofOption, hr, hc]

/-- **`open`'s row has `64` elements.** -/
theorem open_row_len {sh : KeccakShape} {claim : KeccakClaim} {f n : ℕ} {v : E} {t t' : TState}
    {o : List E × List E × E} (h : (openRust sh claim f n v).run t = some (o, t')) : o.2.1.length = 64 := by
  unfold openRust at h
  simp only [StateT.run_bind] at h
  rcases hr : (TM.sumcheck v 3 (List.replicate sh.slotBits none)).run t with _ | ⟨⟨slot, v'⟩, t1⟩ <;>
    rw [hr] at h
  · cases h
  · simp at h
    rw [← h.1]
    exact OpenW.length_openRow _ _ _ _ _

/-- **`next_scalars(n)` returns `n` scalars.** -/
theorem ns_len {n : ℕ} {t t' : TState} {xs : List E} (h : (TM.nextScalars n).run t = some (xs, t')) :
    xs.length = n :=
  Returns.nextScalars n t xs t' h

/-- **A slice of `E`s** at `q`, `l` long, allocated. -/
def SlW (env : Env) (M : MachineState) (q l : Word) (xs : List E) : Prop :=
  EListAt M q (xs.map limbs) ∧ l = BitVec.ofNat 64 xs.length ∧ env.Live M q (16 * xs.length)

/-- **`SlW` kept** by a memory agreeing below `NEXT`, `NEXT` not lower. -/
theorem SlW.keep {env : Env} {M X : MachineState} {q l : Word} {xs : List E} (h : SlW env M q l xs)
    (hh : HeapKept env M X) : SlW env X q l xs := by
  obtain ⟨he, hl, hL⟩ := h
  refine ⟨he.keep fun b hb => hh.2 b ?_, hl, ?_⟩
  · unfold InRange at hb; unfold Env.Live at hL; simp only [List.length_map, Layouts.E.byteSize] at hb; omega
  · unfold Env.Live at hL ⊢; have := hh.1; omega

/-- **A `Vec` of `E`s read as a `SlW`** from its pointer and length words. -/
theorem slW_of_muW {env : Env} {M : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs) :
    SlW env M (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) xs := by
  obtain ⟨q, cap, hv, hl⟩ := h
  have hp := hv.ptr_eq
  have hn := hv.len_eq
  rw [Runtime.VecHdrT.vecPtr_eq] at hp
  rw [Runtime.VecHdrT.vecLen_eq] at hn
  rw [hp, hn]
  exact ⟨hv.elems, by simp only [List.length_map], by simpa only [List.length_map, Layouts.E.byteSize] using hl⟩

/-- **A claim at `a` kept** by a memory agreeing below `NEXT` and on its `88` bytes, `NEXT` not lower. -/
theorem claimAtK {env : Env} {M X : MachineState} {a : Word} {c : KeccakClaim} (h : ClaimAt env M a c)
    (ha : a.toNat + 88 < 2 ^ 64) (hh : HeapKept env M X)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 88 → X.getMem b = M.getMem b) :
    ClaimAt env X a c := by
  obtain ⟨h0, h24, h48, hv⟩ := h
  have e : ∀ k, k ≤ 72 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have mk : ∀ {k : Nat} {xs : List E}, k ≤ 64 → MuW env M (a + BitVec.ofNat 64 k) xs →
      MuW env X (a + BitVec.ofNat 64 k) xs := fun {k xs} h64 hm =>
    muW_keep hm (by rw [e k (by omega)]; omega) hh.1 fun b hb => by
      rcases hb with hb | hb
      · exact hh.2 b hb
      · rw [e k (by omega)] at hb; exact hk b (by omega) (by omega)
  refine ⟨mk (by simp only [Layouts.KeccakClaim.mu]; omega) h0,
    mk (by simp only [Layouts.KeccakClaim.point]; omega) h24,
    mk (by simp only [Layouts.KeccakClaim.weights]; omega) h48,
    hv.keep (by simp only [Layouts.KeccakClaim.value, Layouts.E.byteSize]; rw [e 72 (by omega)]; omega)
      fun b hb => ?_⟩
  unfold InRange at hb
  simp only [Layouts.KeccakClaim.value, Layouts.E.byteSize] at hb
  rw [e 72 (by omega)] at hb
  exact hk b (by omega) (by omega)

/-- **A fresh vector of `E`s, not empty, is allocated.** -/
theorem fresh_muW {env : Env} {M' X : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env M' X a xs) (hl : xs ≠ []) : MuW env X a xs := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have := hv.len_le
  have h0 : 0 < xs.length := List.length_pos_iff.2 hl
  rcases hf with h0' | hf
  · simp only [List.length_map] at this; omega
  · refine ⟨ptr, cap, hv, ?_⟩
    unfold Env.Fresh at hf; unfold Env.Live
    simp only [List.length_map, Layouts.E.byteSize] at this hf ⊢; omega

/-- **A vector's capacity word is not the niche `-1`.** -/
theorem muW_ne {env : Env} {X : MachineState} {a : Word} {xs : List E} (h : MuW env X a xs) :
    X.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have h1 := hv.cap_eq
  have h2 := hv.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq] at h1
  rw [h1]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **The value of an `EAt` as two words.** -/
theorem eAt_words {X : MachineState} {a : Word} {e : Word × Word} (h : EAt X a e) :
    X.getMem a = e.1 ∧ X.getMem (a + 8#64) = e.2 := by
  unfold EAt at h
  simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] at h
  exact h

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.inputsOf_sc' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.inputsOf_sc

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterSc_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterSc_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterSc_some' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterSc_some

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterOp_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterOp_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterOp_some' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.afterOp_some

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.tail_unchecked' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.tail_unchecked

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.tail_ml_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.tail_ml_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.tail_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.tail_cmp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.open_row_len' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.open_row_len

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.ns_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.ns_len

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.SlW.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.SlW.keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slW_of_muW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slW_of_muW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.claimAtK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.claimAtK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.fresh_muW' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.fresh_muW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.muW_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.muW_ne

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.eAt_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.eAt_words
