/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P1

  **Part P1 of `RingWeight::evaluate`** (labels 120 to 250): from I0 at `(k, j)`, the iteration's cursors and
  operands stored, `s = 1 + value + challenge`, the first product's low classes and the reversed operands: I1.

  ## Main results

  * `p1_proof`: `P1Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

-- one executor run over the iteration's start, then the cut I1 named term by term
set_option maxHeartbeats 360000 in
set_option rv_sym.heap true in
theorem p1_proof : P1Goal env p i L n need := by
  intro X Q ret top rest k j hH k1 r M hI
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, h8, h9, h10, h11, ⟨m6, m7, m25, m26, m27, m31⟩⟩ := hI
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  obtain ⟨hl, hn, hk, hj, ⟨bB, hB⟩, -⟩ := id hK
  have hbt := bf_top hB hn
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have h2 : r .x2 = X.sp := hFr.1
  have hsp := hs.2.1
  -- the values read
  have hxv := x_val hE hFr (j := j) (by omega)
  have hbv := buf_val hK
  have hxw := x_win hE hl hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, k58, _, _, _, kc0, _, _, _, _, ke8, kf0⟩ := id hK
  replace kc0 : M.getMem (X.sp + 192#64) = 0xff000000#64 := kc0
  replace ke8 : M.getMem (X.sp + 232#64) = 0xff00#64 := ke8
  replace kf0 : M.getMem (X.sp + 240#64) = 0x2222222222222222#64 := kf0
  replace k58 : M.getMem (X.sp + 88#64) = 0x55555555#64 := k58
  -- names for the operands
  rw [off8] at h10 h11
  obtain ⟨bu, hbu⟩ : ∃ bu, M.getMem (X.at_ 0x8) = bu := ⟨_, rfl⟩
  rw [hbu] at h10 hbt hbv
  simp only [GenF.Layouts.E.byteSize] at h10 h11 hxv hbv
  obtain ⟨xv, hxv'⟩ : ∃ xv, X.xp + BitVec.ofNat 64 (16 * j) = xv := ⟨_, rfl⟩
  obtain ⟨bv, hbv'⟩ : ∃ bv, bu + BitVec.ofNat 64 (16 * j) = bv := ⟨_, rfl⟩
  rw [hbv'] at h10 hbv
  rw [hxv'] at h11 hxv
  have hj16 : GenF.Layouts.E.byteSize * j + 16 ≤ GenF.Layouts.E.byteSize * X.n := by
    simp only [GenF.Layouts.E.byteSize]; omega
  simp only [GenF.Layouts.E.byteSize] at hj16 hbt
  have hxvN : xv.toNat = X.xp.toNat + 16 * j := by rw [← hxv', toNat_add_ofNat (by omega)]
  have hbvN : bv.toNat = bu.toNat + 16 * j := by rw [← hbv', toNat_add_ofNat (by omega)]
  have hxv8 : (xv + 8#64).toNat = X.xp.toNat + 16 * j + 8 := by rw [toNat_add_ofNat (by omega), hxvN]
  have hbv8 : (bv + 8#64).toNat = bu.toNat + 16 * j + 8 := by rw [toNat_add_ofNat (by omega), hbvN]
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hxv hbv
  obtain ⟨hv0, hv1⟩ := hbv
  obtain ⟨hc0, hc1⟩ := hxv
  generalize hv0e : (Model.limbs (X.valAt k j)).1 = v0 at hv0
  generalize hv1e : (Model.limbs (X.valAt k j)).2 = v1 at hv1
  generalize hc0e : (Model.limbs (X.chAt j)).1 = c0 at hc0
  generalize hc1e : (Model.limbs (X.chAt j)).2 = c1 at hc1
  simp only [e0, e1] at h8 h9
  generalize hp0 : (Model.limbs (X.prodAt k j)).1 = p0 at h8
  generalize hp1 : (Model.limbs (X.prodAt k j)).2 = p1 at h9
  have hlay := X.env.layout
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro m6 (And.intro m7
    (And.intro m25 (And.intro m26 (And.intro m27 m31)))))))))
  clear h8 h9 h10 h11 m6 m7 m25 m26 m27 m31
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [502]
  have c5 : (0x55555555#64 + 0x55555555#64 <<< 32 : Word) = 0x5555555555555555#64 := by decide
  refine k1 _ _ ?_
  unfold I1At
  simp only [sAt_limbs, e0, e1, hv0e, hv1e, hc0e, hc1e, hp0, hp1]
  simp only [hv0, hv1, hc0, hc1, kf0, kc0, ke8, k58, c5]
  rw [show 1#64 ^^^ v0 ^^^ c0 = v0 ^^^ c0 ^^^ 1#64 by ac_rfl]
  generalize v0 ^^^ c0 = w
  simp only [shr_xor1 w (k := 8) (by decide), shr_xor1 w (k := 24) (by decide), shr_xor1 w (k := 40) (by decide),
    shr_xor1 w (k := 56) (by decide), and_xor1 w 0x2222222222222222#64 (by decide),
    and_xor1 w 0x4444444444444444#64 (by decide), and_xor1 w 0x8888888888888888#64 (by decide)]
  generalize w ^^^ 1#64 = s0
  refine fk_intro hs (le_refl _) (le_refl _) hFr hK (by tmpw) (by simp only [MachineState.code_setMem]) rfl
    ⟨?cur, ?r8, ?r9, ?r10, ?r13, ?r18, ?r20, ?r22, ?r19, ?r24, ?r31, ?m88, ?m90, ?m98⟩
  case cur =>
    unfold Cur
    simp only [e0, e1, hv0e, hv1e, Ctx.at_]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rv_mem
    rotate_left 2
    · rfl
    · rfl
    · rw [off8]; simp only [GenF.Layouts.E.byteSize]; rw [hxv']
    · rw [off8]; simp only [GenF.Layouts.E.byteSize]
      rw [show X.sp + 8#64 = X.at_ 0x8 from rfl, hbu, hbv']
  case r10 =>
    rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  case r13 =>
    rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  case r18 | r20 | r22 | r19 | m90 =>
    try simp only [Ctx.at_]
    rv_mem
    simp only [zc, zq, pm, List.foldl, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  all_goals
    try simp only [Ctx.at_]
    rv_mem
    rfl

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p1_proof
