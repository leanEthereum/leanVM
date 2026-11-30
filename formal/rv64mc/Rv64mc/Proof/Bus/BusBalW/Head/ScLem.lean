/-
  Rv64mc.Proof.Bus.BusBalW.Head.ScLem

  What `Head.sc_okF` reads besides the calls: the run from the GKR's state through the count root's checked test, the
  scalars and `fromShare` (`r3_none` to `r7_some`), the code's tests against the mirror's (`ck_ok`, `ck_err`: the
  `checked` byte and the count root's limbs), a fresh vector's tag not `Err`'s niche (`fresh_ne`), the values' slices
  kept and moved (`SE.keep`, `VE.toSE`, `VE.move`), the heap kept across frame stores (`hb_st2` to `hb_st4`).

  ## Main results

  * `gS_some`, `r3_none`, `r3_some`, `r4_ok`, `r4_err`, `r5_none`, `r5_some`, `r6_none`, `r6_some`, `r7_none`,
    `r7_some`, `cr_zero`, `ck_ok`, `ck_err`, `fresh_ne`, `SE.keep`, `VE.toSE`, `VE.move`, `hb_st2`, `hb_st3`,
    `hb_st4`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.ScCalls

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalW.Mid (LiveE)

variable {env : Env} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {w : List E} {beta cr : E}
  {pt tv : List E} {t t' : Model.TState}

theorem gS_some {x : E × List E × List E} (h : (Model.verifyGkrRust (pl l).depth).run t = some (x, t')) :
    gS l t = t' := by rw [gS, h]

theorem r3_none (h : (Model.verifyGkrRust (pl l).depth).run t = none) : (r3 l bc w beta).run t = none := by
  rw [r3_run, h]; rfl

theorem r3_some (h : (Model.verifyGkrRust (pl l).depth).run t = some ((cr, pt, tv), t')) :
    (r3 l bc w beta).run t = (r4 l bc w beta cr pt tv).run t' := by
  rw [r3_run, h]; rfl

theorem r4_ok (h : ¬ (t.checked = true ∧ cr = 0)) : (r4 l bc w beta cr pt tv).run t = (r5 l bc w beta pt tv).run t := by
  rw [r4_run, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem r4_err (h : t.checked = true ∧ cr = 0) : (r4 l bc w beta cr pt tv).run t = none := by
  rw [r4_run, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem r5_none (h : (Model.TM.nextScalars 2).run t = none) : (r5 l bc w beta pt tv).run t = none := by
  rw [r5_run, h]; rfl

theorem r5_some {mem : List E} (h : (Model.TM.nextScalars 2).run t = some (mem, t')) :
    (r5 l bc w beta pt tv).run t = (r6 l bc w beta pt tv mem).run t' := by
  rw [r5_run, h]; rfl

theorem r6_none {mem : List E} (h : Model.TM.nextScalar.run t = none) : (r6 l bc w beta pt tv mem).run t = none := by
  rw [r6_run, h]; rfl

theorem r6_some {mem : List E} {mf : E} (h : Model.TM.nextScalar.run t = some (mf, t')) :
    (r6 l bc w beta pt tv mem).run t = (r7 l bc w beta pt tv mem mf).run t' := by
  rw [r6_run, h]; rfl

theorem r7_none {mem : List E} {mf : E} (h : Model.TM.nextScalar.run t = none) :
    (r7 l bc w beta pt tv mem mf).run t = none := by
  rw [r7_run, h]; rfl

theorem r7_some {mem : List E} {mf bf : E} (h : Model.TM.nextScalar.run t = some (bf, t')) :
    (r7 l bc w beta pt tv mem mf).run t = (fromShare l bc ⟨w, beta, pt, tv, mem, mf, bf⟩).run t' := by
  rw [r7_run, h]; rfl

/-- The count root's limbs or-ed are zero exactly when it is. -/
theorem cr_zero {M : MachineState} {top : Word} (hE : EAt M (top + 18446744073709551200#64) (Model.limbs cr)) :
    (M.getMem (top + 18446744073709551200#64) ||| M.getMem (top + 18446744073709551208#64) = 0#64) ↔ cr = 0 := by
  obtain ⟨e0, e1⟩ := hE
  simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at e0 e1
  rw [e0, e1, BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have e : Model.limbs cr = Model.limbs 0 := by rw [Model.limbs_zero]; exact Prod.ext h0 h1
    rw [← Model.ofLimbsW_limbs cr, e, Model.ofLimbsW_limbs]
  · rintro rfl
    rw [Model.limbs_zero]
    exact ⟨rfl, rfl⟩

/-- **The checked test passed or was not made**: the `checked` byte `0` or the count root nonzero. -/
theorem ck_ok {M : MachineState} {top q : Word} (hT : TranscriptAt env M q t)
    (hE : EAt M (top + 18446744073709551200#64) (Model.limbs cr))
    (h : BitVec.zeroExtend 64 (M.getByte (q + 352#64)) = 0#64 ∨
      ¬ M.getMem (top + 18446744073709551200#64) ||| M.getMem (top + 18446744073709551208#64) = 0#64) :
    ¬ (t.checked = true ∧ cr = 0) := by
  have hck : M.getByte (q + 352#64) = boolByte t.checked := by
    simpa only [Layouts.Transcript.checked] using hT.checked
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · rw [hck, h1] at h
    exact absurd h (by decide)
  · exact h ((cr_zero hE).2 h2)

/-- **The checked test failed**: the `checked` byte nonzero and the count root zero. -/
theorem ck_err {M : MachineState} {top q : Word} (hT : TranscriptAt env M q t)
    (hE : EAt M (top + 18446744073709551200#64) (Model.limbs cr))
    (h1 : ¬ BitVec.zeroExtend 64 (M.getByte (q + 352#64)) = 0#64)
    (h2 : M.getMem (top + 18446744073709551200#64) ||| M.getMem (top + 18446744073709551208#64) = 0#64) :
    t.checked = true ∧ cr = 0 := by
  have hck : M.getByte (q + 352#64) = boolByte t.checked := by
    simpa only [Layouts.Transcript.checked] using hT.checked
  rw [hck] at h1
  refine ⟨?_, (cr_zero hE).1 h2⟩
  cases hb : t.checked
  · rw [hb] at h1; exact absurd (by decide) h1
  · rfl

/-- **A fresh vector's capacity is not `Err`'s niche.** -/
theorem fresh_ne {M' m' : MachineState} {S : Word} {xs : List E} (h : Spec.Multilinear.FreshVecE env M' m' S xs) :
    m'.getMem S ≠ 18446744073709551615#64 := by
  unfold Spec.Multilinear.FreshVecE at h
  obtain ⟨ptr, cap, hv, -⟩ := h
  have hc := hv.cap_eq
  have hl := hv.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq] at hc
  rw [hc]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
  omega

theorem SE.keep {M X : MachineState} {q n : Word} {xs : List E} (h : SE env M q n xs) (hh : HB env M X) :
    SE env X q n xs := by
  obtain ⟨⟨hl, hE⟩, hL⟩ := h
  refine ⟨⟨hl, hE.keep fun b hb => ?_⟩, hL.imp id fun h => by have := hh.1; unfold Env.Live at h ⊢; omega⟩
  unfold InRange at hb
  simp only [List.length_map, Layouts.E.byteSize] at hb
  rcases hL with h0 | h0
  · omega
  · unfold Env.Live at h0; exact hh.2 b (by omega)

theorem VE.toSE {M : MachineState} {S : Word} {xs : List E} (h : VE env M S xs) :
    SE env M (vecPtr M S) (vecLen M S) xs := h

/-- **A vector moved**: its pointer and length words copied to the header `D`, the heap below `NEXT` kept. -/
theorem VE.move {M X : MachineState} {S D : Word} {xs : List E} (h : VE env M S xs)
    (h8 : X.getMem (D + 8#64) = M.getMem (S + 8#64)) (h16 : X.getMem (D + 16#64) = M.getMem (S + 16#64))
    (hh : HB env M X) : VE env X D xs := by
  have e1 : vecPtr X D = vecPtr M S := h8
  have e2 : vecLen X D = vecLen M S := h16
  unfold VE
  rw [e1, e2]
  exact SE.keep h.toSE hh

section St

variable {top : Word} {X : MachineState} {c1 c2 c3 c4 v1 v2 v3 v4 : Word}

/-- `HB` across two frame stores. -/
theorem hb_st2 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hn : (env.next X).toNat ≤ env.heapEnd.toNat)
    (h1 : 18446744073709550464 ≤ c1.toNat) (h2 : 18446744073709550464 ≤ c2.toNat) :
    HB env X ((X.setMem (top + c1) v1).setMem (top + c2) v2) :=
  (HB.refl.slot hlim h1 hn).slot hlim h2 (by rw [BusBalT.next_slot hlim h1]; exact hn)

/-- `HB` across three frame stores. -/
theorem hb_st3 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hn : (env.next X).toNat ≤ env.heapEnd.toNat)
    (h1 : 18446744073709550464 ≤ c1.toNat) (h2 : 18446744073709550464 ≤ c2.toNat)
    (h3 : 18446744073709550464 ≤ c3.toNat) :
    HB env X (((X.setMem (top + c1) v1).setMem (top + c2) v2).setMem (top + c3) v3) :=
  (hb_st2 hlim hn h1 h2).slot hlim h3 (by rw [BusBalT.next_slot hlim h2, BusBalT.next_slot hlim h1]; exact hn)

/-- `HB` across four frame stores. -/
theorem hb_st4 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hn : (env.next X).toNat ≤ env.heapEnd.toNat)
    (h1 : 18446744073709550464 ≤ c1.toNat) (h2 : 18446744073709550464 ≤ c2.toNat)
    (h3 : 18446744073709550464 ≤ c3.toNat) (h4 : 18446744073709550464 ≤ c4.toNat) :
    HB env X ((((X.setMem (top + c1) v1).setMem (top + c2) v2).setMem (top + c3) v3).setMem (top + c4) v4) :=
  (hb_st3 hlim hn h1 h2 h3).slot hlim h4
    (by rw [BusBalT.next_slot hlim h3, BusBalT.next_slot hlim h2, BusBalT.next_slot hlim h1]; exact hn)

end St

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.ck_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.ck_ok
