/-
  Rv64mc.Proof.MainB.SPh

  `main`'s part `SPhB` (labels 131 to 168 or 117) with no abort, on an input that decodes: `MainT.sPh`'s run with the
  decoder. At phase `k` the decoder is at `.phase h n acc` with `n + k = ph`, so `n ≥ 1`: the input exhausted would be
  the decoder's abort, refuted. The paths' count `q` is the input's word at the reader (`DecodeAt.read_paths`); their
  `try_allocate_in` (`q` paths of 56 bytes) fits, since the budget at `.path _` pays `56 q` (`Tracks.owe_le`), and
  returns `Ok`, so its error branch to `handle_error` is refuted. Then `IPeB k` when `q = 0`, else `IPaB k 0`.

  ## Main results

  * `SPh.st2_get`, `SPh.ipeB`, `SPh.ipaB`, `sPhB`
-/

import Rv64mc.Proof.MainB.S93
import Rv64mc.Proof.MainT.SPh

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL MBuf Done Grow readerB_of st2 sph_core)
open Rv64mc.Proof.MainT.K93 (e272 fr_reader2 fr_call ta_out mbuf_of)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace SPh

/-- A read of the frame apart from `st2`'s two words. -/
theorem st2_get {X : MachineState} {top c v b : Word} (h1 : b ≠ top + 18446744073709551256#64)
    (h2 : b ≠ top + 18446744073709551264#64) : (st2 X top c v).getMem b = X.getMem b := by
  rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]

theorem st2_next {X : MachineState} {top c v : Word} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    env.next (st2 X top c v) = env.next X := by
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551264 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [S93.next_stack (by rw [ad _ (by omega) (by omega)]; omega),
    S93.next_stack (by rw [ad _ (by omega) (by omega)]; omega)]

/-- The decoder's reader in memory across `st2`. -/
theorem st2_db {words : List Word} {s : St} {X : MachineState} {top c v : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (h : DB env words s (X.getMem (top + 18446744073709551272#64)) (X.getMem (top + 18446744073709551280#64)) X) :
    DB env words s ((st2 X top c v).getMem (top + 18446744073709551272#64))
      ((st2 X top c v).getMem (top + 18446744073709551280#64)) (st2 X top c v) := by
  have n1 : top + 18446744073709551272#64 ≠ top + 18446744073709551256#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  have n2 : top + 18446744073709551272#64 ≠ top + 18446744073709551264#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  have n3 : top + 18446744073709551280#64 ≠ top + 18446744073709551256#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  have n4 : top + 18446744073709551280#64 ≠ top + 18446744073709551264#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  rw [st2_get n1 n2, st2_get n3 n4]
  exact S93.db_mono h (by rw [st2_next hlim])

/-- **`IPeB k`** when phase `k` has no paths: `MainT.sph_ipe` with `BcW` and the decoder. -/
theorem ipeB {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState}
    {R R1 R' : Reg → Word} {c : Word} {q : Loop} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hPL : PL env top M0 M) (h8 : (R .x8).toNat = k)
    (hkph : k < (M.getMem (top + 18446744073709551240#64)).toNat)
    (hD : Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k)
    (hG0 : (env.next M0).toNat ≤ (env.next M).toNat) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (h20 : R' .x20 = 0#64) (hBc : BcW env M0 (top + 18446744073709551288#64))
    (hDB : DB env words (.path q) (X.getMem (top + 18446744073709551272#64))
      (X.getMem (top + 18446744073709551280#64)) X)
    (hq1 : q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat) (hq0 : q.paths = 0) :
    IPeB words k env ret top regs m R' (st2 X top c (R .x8)) := by
  obtain ⟨F, L, hk, e240, e248, G⟩ := sph_core (c := c) hFX hR' hlim hPL h8 hG hrd
  obtain hP | ⟨-, hP2, -⟩ := hPL.2
  · omega
  refine ⟨M0, M, st2 X top c (R .x8), ⟨F, L, hk, by rw [e240]; exact hkph, ?_⟩, hBc, q, st2_db hlim hDB,
    by rw [e240]; exact hq1, hq0⟩
  rw [e240, e248, h20]
  exact ⟨hD, G, hG0, hP2, fun j hj => absurd hj (Nat.not_lt_zero _), Grow.refl _, .inl rfl⟩

/-- **`IPaB k 0`** when phase `k` has `n` paths, not none: `MainT.sph_ipa` with `BcW` and the decoder. -/
theorem ipaB {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState}
    {R R1 R' : Reg → Word} {c Q n : Word} {q : Loop} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hPL : PL env top M0 M) (h8 : (R .x8).toNat = k)
    (hkph : k < (M.getMem (top + 18446744073709551240#64)).toNat)
    (hD : Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k)
    (hG0 : (env.next M0).toNat ≤ (env.next M).toNat) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (hn : n ≠ 0#64) (hQ : MBuf env M X Q (n.toNat * 56)) (hR8 : R' .x8 = Q) (h9 : R' .x9 = 0#64)
    (h20 : R' .x20 = n) (hBc : BcW env M0 (top + 18446744073709551288#64))
    (hDB : DB env words (.path q) (X.getMem (top + 18446744073709551272#64))
      (X.getMem (top + 18446744073709551280#64)) X)
    (hq1 : q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat) (hq2 : q.paths = n.toNat) :
    IPaB words k 0 env ret top regs m R' (st2 X top c (R .x8)) := by
  obtain ⟨F, L, hk, e240, e248, G⟩ := sph_core (c := c) hFX hR' hlim hPL h8 hG hrd
  obtain hP | ⟨-, hP2, -⟩ := hPL.2
  · omega
  have hn0 : n.toNat ≠ 0 := fun h => hn (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  obtain hQ | ⟨hq1', hq2', hq3'⟩ := hQ
  · exact absurd hQ (by rw [Nat.mul_comm]; omega)
  refine ⟨M0, M, st2 X top c (R .x8), ⟨F, L, hk, by rw [e240]; exact hkph, by rw [h9]; rfl,
    by rw [h20]; omega, ?_⟩, hBc, q, st2_db hlim hDB, by rw [e240]; exact hq1, by rw [h20, hq2]; rfl⟩
  have hX : (env.next X).toNat ≤ (env.next (st2 X top c (R .x8))).toNat := by rw [st2_next hlim]
  rw [e240, e248, h20, hR8]
  exact ⟨hD, G, hG0, hP2, fun j hj => absurd hj (Nat.not_lt_zero _), Grow.refl _,
    .inr ⟨hq1', by rw [Nat.mul_comm] at hq2'; omega, hq3'⟩⟩

end SPh

/-- **`SPhB`**: from `IPhB k`, phase `k`'s number of paths, their `try_allocate_in` (no error), then `IPaB k 0` or
    `IPeB k`. -/
theorem sPhB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need)
    (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA) (words : List Word) : SPhB env words p i need := by
  intro k Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 336 (IPaB words k 0) := houts (336, IPaB words k 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 234 (IPeB words k) := houts (234, IPeB words k) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, ⟨hFr, hPL, h8, hkph, hD⟩, hBc, hh, n, acc, ⟨pos, hDA, hbud⟩, hnk⟩ := hI
  obtain ⟨hpre, hw, hd, hend⟩ := hC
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
  have a272 := e272 (by omega : 416 ≤ top.toNat)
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
  -- the decoder: a phase is left, so a word is; the paths' count read, its budget
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hlen0 : M.getMem (top + 18446744073709551280#64) ≠ 0#64 := fun h =>
    hd (hDA.abort (by rw [hDA.len_eq_zero.1 h]; rfl))
  have hpl : pos < words.length := by
    have := hDA.len_toNat
    have : (M.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h =>
      hlen0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    omega
  have hrw : M.getMem (M.getMem (top + 18446744073709551272#64)) = words[pos] := by
    have := hDA.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl)
    simpa using this
  have D1 : DecodeAt words (.path ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      (pos + 1) (M.getMem (top + 18446744073709551272#64) + 8#64)
      (M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64) := by
    rw [hrw, show M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 =
      M.getMem (top + 18446744073709551280#64) - 1#64 by bv_omega]
    exact hDA.read_paths hpl
  have hown : 24 * n + 56 * (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat ≤
      24 * (words.length - (pos + 1)) := by
    have := Tracks.owe_le D1.2.2.2.2 hd
    rwa [List.length_drop] at this
  have hwl : words.length < 2 ^ 16 := hw
  have hbud' : (env.next M).toNat + 64 * (words.length - pos) ≤ Tb + 24 * (n + 1) := hbud
  have hTb : Tb = 681065216 := Tb_val
  clear hDA hbud
  have hl0 : (M.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h =>
    hlen0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hq8 : (M.getMem (top + 18446744073709551272#64) + 8#64).toNat =
      (M.getMem (top + 18446744073709551272#64)).toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl1 : (M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64).toNat =
      (M.getMem (top + 18446744073709551280#64)).toNat - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hF2, hn2⟩ := fr_reader2 hFr hFr.1 hlim (q := M.getMem (top + 18446744073709551272#64) + 8#64)
    (l := M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64)
    (readerB_of (by omega) (by omega) (by omega)
      (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
  rv_introT hR
  rv_symT hp stop [336, 234, 554, 568] with [hL, hlim] using [hta]
  all_goals try (first | omega | (simp only [tryAllocBytes, BitVec.toNat_ofNat]; omega))
  · exact absurd hc hlen0
  · unfold Runtime.TryAllocateInB.taBudgetRv64
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, hn2, hhe8,
      show (56#64 : Word).toNat = 56 from rfl]
    omega
  · exact absurd hret1_18 hc
  all_goals
    unfold Runtime.TryAllocateInB.taBudgetRv64 at hret1_19
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, hn2, show (56#64 : Word).toNat = 56 from rfl]
      at hret1_19
    have hF1 := fr_call hF2 hFr.1 hlim hret1_14
      (fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_20 hret1_15
    have hG : Grow env M m1 := ((((Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM
      (by omega)).frame hret1_14 hnxM fun a ha => by
        have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
    have hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → m1.getMem b = M.getMem b :=
      fun b h1 h2 => by
        rw [hret1_14.getMem_above (by omega) (by rw [esp]; omega)
          (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have r272 : m1.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 8#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a272]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    have r280 : m1.getMem (top + 18446744073709551280#64) =
        M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
    have hDB : DB env words
        (.path ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
        (m1.getMem (top + 18446744073709551272#64)) (m1.getMem (top + 18446744073709551280#64)) m1 := by
      rw [r272, r280]
      refine ⟨pos + 1, D1, ?_⟩
      rw [show owe (.path ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩) =
        24 * n + 56 * (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat from rfl]
      omega
  · refine g2 _ _ (SPh.ipeB hF1 ?_ hlim hPL h8 hkph hD hG0.1 hG hrd ?_ hBc hDB hnk ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x20]; exact hc
    · show (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat = 0
      rw [hc]; rfl
  · have hQ := mbuf_of hret1_16 hc_2 (B := M) (by rw [hn2])
    rw [show (56#64 : Word).toNat = 56 from rfl,
      show top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hQ
    refine g1 _ _ (SPh.ipaB hF1 ?_ hlim hPL h8 hkph hD hG0.1 hG hrd hc hQ ?_ ?_ ?_ hBc hDB hnk rfl)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x20]

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sPhB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sPhB
