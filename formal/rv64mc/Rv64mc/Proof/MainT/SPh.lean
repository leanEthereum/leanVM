/-
  Rv64mc.Proof.MainT.SPh

  `main`'s part `SPh` (labels 131 to 168 or 117): phase `k`'s number of paths `n` read (the input exhausted halts),
  the reader stored back, the paths' buffer by `try_allocate_in` (`n` paths of 56 bytes; its error to
  `handle_error`), its capacity and `k` stored at `sp + 0x38`, `sp + 0x40`, its pointer `Q` in `s0`; then `IPe k`
  when `n = 0` (`Q` the alignment, no path to build), else `IPa k 0`. In both, the phases `< k` stay built in the
  memory at the phase's entry (`Ph`'s `Mh`), the paths' buffer allocated after it.

  ## Main definitions

  * `st2`

  ## Main results

  * `sph_core`, `sph_ipe`, `sph_ipa`, `sPh`
-/

import Rv64mc.Proof.MainT.S93

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- The two stores at `sp + 0x38` (the paths' capacity) and `sp + 0x40` (`k`). -/
abbrev st2 (X : MachineState) (top c v : Word) : MachineState :=
  (X.setMem (top + 18446744073709551256#64) c).setMem (top + 18446744073709551264#64) v

/-- **After phase `k`'s stores**: `Fr`, `PL`, `k` and `ph` in the frame, the phases `< k` built in `M`, the frame
    words `P` and `ph` as in `M`. -/
theorem sph_core {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState} {R R1 R' : Reg → Word}
    {c : Word} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hPL : PL env top M0 M) (h8 : (R .x8).toNat = k)
    (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b) :
    Fr env ret top regs m M0 R' (st2 X top c (R .x8)) ∧ PL env top M0 (st2 X top c (R .x8)) ∧
      ((st2 X top c (R .x8)).getMem (top + 18446744073709551264#64)).toNat = k ∧
      (st2 X top c (R .x8)).getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) ∧
      (st2 X top c (R .x8)).getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64) ∧
      Grow env M (st2 X top c (R .x8)) := by
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551264 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨F1, n1⟩ := K93.fr_slot c hFX hR' hlim (b := top + 18446744073709551256#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F2, n2⟩ := K93.fr_slot (R .x8) F1 hR' hlim (b := top + 18446744073709551264#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hG.1.trans hFX.2.1.1.2.1
  have hG2 : Grow env M (st2 X top c (R .x8)) :=
    (hG.setMem_stack hnx (by rw [ad _ (by omega) (by omega)]; omega)).setMem_stack hnx
      (by rw [ad _ (by omega) (by omega)]; omega)
  have r : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat →
      (st2 X top c (R .x8)).getMem b = M.getMem b := fun b h1 h2 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ad _ (by omega) (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ad _ (by omega) (by omega)]; omega)),
      hrd b h1 h2]
  refine ⟨F2, ⟨?_, ?_⟩, by rw [MachineState.getMem_setMem_eq, h8], r _ (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega), r _ (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega), hG2⟩
  · rw [r (top + 18446744073709551216#64) (by rw [ad _ (by omega) (by omega)]; omega)
      (by rw [ad _ (by omega) (by omega)]; omega), r (top + 18446744073709551232#64)
      (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)]
    exact hPL.1.grow hG2.1
  · rw [r (top + 18446744073709551248#64) (by rw [ad _ (by omega) (by omega)]; omega)
      (by rw [ad _ (by omega) (by omega)]; omega), r (top + 18446744073709551240#64)
      (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)]
    exact hPL.2.grow hG2.1

/-- **`IPe k`** when phase `k` has no paths. -/
theorem sph_ipe {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState} {R R1 R' : Reg → Word}
    {c : Word} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hPL : PL env top M0 M) (h8 : (R .x8).toNat = k)
    (hkph : k < (M.getMem (top + 18446744073709551240#64)).toNat)
    (hD : Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k)
    (hG0 : (env.next M0).toNat ≤ (env.next M).toNat) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (h20 : R' .x20 = 0#64) : IPe k env ret top regs m R' (st2 X top c (R .x8)) := by
  obtain ⟨F, L, hk, e240, e248, G⟩ := sph_core (c := c) hFX hR' hlim hPL h8 hG hrd
  obtain hP | ⟨-, hP2, -⟩ := hPL.2
  · omega
  refine ⟨M0, M, st2 X top c (R .x8), F, L, hk, by rw [e240]; exact hkph, ?_⟩
  rw [e240, e248, h20]
  exact ⟨hD, G, hG0, hP2, fun j hj => absurd hj (Nat.not_lt_zero _), Grow.refl _, .inl rfl⟩

/-- **`IPa k 0`** when phase `k` has `n` paths, not none, their buffer `Q` allocated after `M`. -/
theorem sph_ipa {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState} {R R1 R' : Reg → Word}
    {c Q n : Word} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hPL : PL env top M0 M) (h8 : (R .x8).toNat = k)
    (hkph : k < (M.getMem (top + 18446744073709551240#64)).toNat)
    (hD : Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k)
    (hG0 : (env.next M0).toNat ≤ (env.next M).toNat) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (hn : n ≠ 0#64) (hQ : MBuf env M X Q (n.toNat * 56)) (hR8 : R' .x8 = Q) (h9 : R' .x9 = 0#64)
    (h20 : R' .x20 = n) : IPa k 0 env ret top regs m R' (st2 X top c (R .x8)) := by
  obtain ⟨F, L, hk, e240, e248, G⟩ := sph_core (c := c) hFX hR' hlim hPL h8 hG hrd
  obtain hP | ⟨-, hP2, -⟩ := hPL.2
  · omega
  have hn0 : n.toNat ≠ 0 := fun h => hn (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  obtain hQ | ⟨hq1, hq2, hq3⟩ := hQ
  · exact absurd hQ (by rw [Nat.mul_comm]; omega)
  refine ⟨M0, M, st2 X top c (R .x8), F, L, hk, by rw [e240]; exact hkph, by rw [h9]; rfl,
    by rw [h20]; omega, ?_⟩
  rw [e240, e248, h20, hR8]
  have hX : (env.next X).toNat ≤ (env.next (st2 X top c (R .x8))).toNat :=
    (Nat.le_refl _).trans_eq (by rw [Tactic.next_setMem (Tactic.ne_of_toNat ?_), Tactic.next_setMem
      (Tactic.ne_of_toNat ?_)] <;> (have := env.layout; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  exact ⟨hD, G, hG0, hP2, fun j hj => absurd hj (Nat.not_lt_zero _), Grow.refl _,
    .inr ⟨hq1, by rw [Nat.mul_comm] at hq2; omega, hq3⟩⟩

/-- **`SPh`**: from `IPh k`, phase `k`'s number of paths, their `try_allocate_in`, then `IPa k 0` or `IPe k`, or
    the abort. -/
theorem sPh (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hhalt : Aborts env p L.halt.idx 0) : SPh env p i need := by
  intro k Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 336 (IPa k 0) := houts (336, IPa k 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 234 (IPe k) := houts (234, IPe k) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, hFr, hPL, h8, hkph, hD⟩ := hI
  obtain ⟨-, -, hend⟩ := hC
  have hR : R .x2 = top + 18446744073709551200#64 := hFr.1
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hhe8 : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a272 := K93.e272 (by omega : 416 ≤ top.toNat)
  have a280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hp1, hp2, hp3⟩ := hFr.2.2.1
  rw [e1] at hp1 hp2; rw [e1, e2] at hp3
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  have hG0 := hFr.2.2.2.2.1
  rv_introT hR
  rv_symT hp stop [336, 234] with [hL, hlim] using [hta, hhe, hhalt]
  all_goals try (first | omega | (simp only [tryAllocBytes, BitVec.toNat_ofNat]; omega))
  · exact hret2_14.2.1
  all_goals
    have hl0 : (M.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h =>
      hc_1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hq8 : (M.getMem (top + 18446744073709551272#64) + 8#64).toNat =
        (M.getMem (top + 18446744073709551272#64)).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hl1 : (M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64).toNat =
        (M.getMem (top + 18446744073709551280#64)).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hF2, hn2⟩ := K93.fr_reader2 hFr hFr.1 hlim (q := M.getMem (top + 18446744073709551272#64) + 8#64)
      (l := M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64)
      (readerB_of (by omega) (by omega) (by omega)
        (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
        (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
    have hF1 := K93.fr_call hF2 hFr.1 hlim hret2_14
      (fun a ha => by have := K93.ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret2_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret2_18 hret2_15
    have hG : Grow env M m2 := ((((Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM
      (by omega)).frame hret2_14 hnxM fun a ha => by
        have := K93.ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
    have hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → m2.getMem b = M.getMem b :=
      fun b h1 h2 => by
        rw [hret2_14.getMem_above (by omega) (by rw [esp]; omega)
          (fun ho => by have := K93.ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · refine g2 _ _ (sph_ipe hF1 ?_ hlim hPL h8 hkph hD hG0.1 hG hrd ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x20]; exact hc
  · have hQ := K93.mbuf_of hret2_16 hc_2 (B := M) (by rw [hn2])
    rw [show (56#64 : Word).toNat = 56 from rfl,
      show top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hQ
    refine g1 _ _ (sph_ipa hF1 ?_ hlim hPL h8 hkph hD hG0.1 hG hrd hc hQ ?_ ?_ ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x20]

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sPh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sPh
