/-
  Rv64mc.Proof.MainW.SPh

  `main`'s part `SPhW` (labels 131 to 168 or 117), functionally: `MainT.sPh`'s run (`halt` on an exhausted input and
  `handle_error` stops) with `MainB.sPhB`'s decoder and the content read. Phase `k`'s number of paths `n` is the
  input's word at the reader (`DecodeAt.read_paths`, the decoder at `.path ⟨h, n', acc, n, []⟩`); the paths' buffer
  `Q` by `try_allocate_in`, its capacity at `sp + 0x38`. The cuts' snapshots are `MainT`'s: `Mh` the memory at the
  phase's entry, where the stream (`StF`) and the phases built (`PhW`) stay stated, and `Mp` the memory after the two
  stores, where no path is built yet.

  ## Main results

  * `SPhW.st2_get`, `SPhW.ipeW`, `SPhW.ipaW`, `sPhW`
-/

import Rv64mc.Proof.MainW.PhBase
import Rv64mc.Proof.MainB.Cuts
import Rv64mc.Proof.MainT.SPh

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr MBuf Done PL Grow readerB_of st2 sph_core)
open Rv64mc.Proof.MainT.K93 (e272 fr_reader2 fr_call ta_out mbuf_of fr_slot)
open Rv64mc.Proof.MainB (DecodeAt input_kept)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace SPhW

/-- A read of the frame apart from `st2`'s two words. -/
theorem st2_get {X : MachineState} {top c v b : Word} (h1 : b ≠ top + 18446744073709551256#64)
    (h2 : b ≠ top + 18446744073709551264#64) : (st2 X top c v).getMem b = X.getMem b := by
  rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]

/-- What `ipeW` and `ipaW` share: the content after `st2`, stated at the phase's entry `M` (`Mh`). -/
theorem content {top : Word} {M0 M X : MachineState} {c v Q : Word} {nq : Nat} {q : Loop} {words : List Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (hHd : HdW env top M0 X q.head.bytecode q.head.publicInput)
    (hDW : DW words (.path q) (X.getMem (top + 18446744073709551272#64)) (X.getMem (top + 18446744073709551280#64)))
    (hSF : StF env top M M q.head.stream)
    (hPh : PhW env M (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc) (hOut : OutW env top M)
    (hc : nq ≤ c.toNat) (hc63 : c.toNat < 2 ^ 63) (hQl : Q.toNat + 56 * nq ≤ (env.next X).toNat) :
    HdW env top M0 (st2 X top c v) q.head.bytecode q.head.publicInput ∧
      DW words (.path q) ((st2 X top c v).getMem (top + 18446744073709551272#64))
        ((st2 X top c v).getMem (top + 18446744073709551280#64)) ∧
      (st2 X top c v).getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) ∧
      StF env top M (st2 X top c v) q.head.stream ∧
      PhW env M ((st2 X top c v).getMem (top + 18446744073709551248#64)) (loP top (st2 X top c v)) q.acc ∧
      OutW env top (st2 X top c v) ∧
      nq ≤ ((st2 X top c v).getMem (top + 18446744073709551256#64)).toNat ∧
      ((st2 X top c v).getMem (top + 18446744073709551256#64)).toNat < 2 ^ 63 ∧
      env.Live (st2 X top c v) Q (56 * nq) := by
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551264 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlay := env.layout
  have hn : env.next (st2 X top c v) = env.next X := by
    rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [ad _ (by omega) (by omega)]; omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by rw [ad _ (by omega) (by omega)]; omega))]
  have r : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat →
      (st2 X top c v).getMem b = M.getMem b := fun b h1 h2 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ad _ (by omega) (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ad _ (by omega) (by omega)]; omega)),
      hrd b h1 h2]
  have r208 := r (top + 18446744073709551208#64) (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega)
  have r216 := r (top + 18446744073709551216#64) (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega)
  have r224 := r (top + 18446744073709551224#64) (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega)
  have r232 := r (top + 18446744073709551232#64) (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega)
  have r240 := r (top + 18446744073709551240#64) (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega)
  have r248 := r (top + 18446744073709551248#64) (by rw [ad _ (by omega) (by omega)]; omega)
    (by rw [ad _ (by omega) (by omega)]; omega)
  have r256 : (st2 X top c v).getMem (top + 18446744073709551256#64) = c := by
    rw [MachineState.getMem_setMem_ne (by rw [ne_eq, BitVec.add_right_inj]; decide), MachineState.getMem_setMem_eq]
  have hGn := hG.1
  refine ⟨hdW_store (hdW_store hHd (by omega) hal (by rw [ad _ (by omega) (by omega)]; omega)) (by omega) hal
    (by rw [ad _ (by omega) (by omega)]; omega), ?_, r240, ?_, ?_, ?_, by rw [r256]; exact hc,
    by rw [r256]; exact hc63, by unfold Env.Live; rw [hn]; exact hQl⟩
  · rw [st2_get (by rw [ne_eq, BitVec.add_right_inj]; decide) (by rw [ne_eq, BitVec.add_right_inj]; decide),
      st2_get (by rw [ne_eq, BitVec.add_right_inj]; decide) (by rw [ne_eq, BitVec.add_right_inj]; decide)]
    exact hDW
  · unfold StF; rw [r216, r224, r232, r248]; exact hSF
  · simp only [loP]; rw [r248, r240]; exact hPh
  · obtain ⟨o1, o2, o3⟩ := hOut
    unfold Env.Live at o3
    refine ⟨by rw [r240, r208]; exact o1, by rw [r208]; exact o2, ?_⟩
    unfold Env.Live; rw [r248, r240, hn]; omega

/-- **`IPeW k`** when phase `k` has no paths. -/
theorem ipeW {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState}
    {R R1 R' : Reg → Word} {c : Word} {q : Loop} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hPL : PL env top M0 M)
    (h8 : (R .x8).toNat = k) (hkph : k < (M.getMem (top + 18446744073709551240#64)).toNat)
    (hD : Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k)
    (hG0 : (env.next M0).toNat ≤ (env.next M).toNat) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (h20 : R' .x20 = 0#64) (hHd : HdW env top M0 X q.head.bytecode q.head.publicInput)
    (hDW : DW words (.path q) (X.getMem (top + 18446744073709551272#64)) (X.getMem (top + 18446744073709551280#64)))
    (hq1 : q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat) (hq0 : q.paths = 0)
    (hacc : q.acc.length = k) (hpacc : q.pacc = []) (hSF : StF env top M M q.head.stream)
    (hPh : PhW env M (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc) (hOut : OutW env top M)
    (hc63 : c.toNat < 2 ^ 63) (hQl : (R' .x8).toNat ≤ (env.next X).toNat) :
    IPeW words k env ret top regs m R' (st2 X top c (R .x8)) := by
  obtain ⟨F, L, hk, e240, e248, G⟩ := sph_core (c := c) hFX hR' hlim hPL h8 hG hrd
  obtain hP | ⟨-, hP2, -⟩ := hPL.2
  · omega
  obtain ⟨c1, c2, c3, c4, c5, c6, -, c8, c9⟩ := content (v := R .x8) (Q := R' .x8) (nq := 0) hlim hal hG hrd hHd hDW
    hSF hPh hOut (Nat.zero_le _) hc63 (by omega)
  refine ⟨M0, M, st2 X top c (R .x8), ⟨F, L, hk, by rw [e240]; exact hkph, ?_⟩, q, c1, c2, by rw [c3]; exact hq1,
    hq0, hacc, by rw [hpacc, h20]; rfl, c4, c5, c6, by rw [hpacc]; exact fun j hj => absurd hj (Nat.not_lt_zero _),
    by rw [h20]; exact Nat.zero_le _, c8, by rw [h20]; exact c9⟩
  rw [e240, e248, h20]
  exact ⟨hD, G, hG0, hP2, fun j hj => absurd hj (Nat.not_lt_zero _), Grow.refl _, .inl rfl⟩

/-- **`IPaW k 0`** when phase `k` has `n` paths, not none, their buffer `Q` allocated after `M`. -/
theorem ipaW {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState}
    {R R1 R' : Reg → Word} {c Q n : Word} {q : Loop} (hFX : Fr env ret top regs m M0 R1 X) (hR' : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hPL : PL env top M0 M)
    (h8 : (R .x8).toNat = k) (hkph : k < (M.getMem (top + 18446744073709551240#64)).toNat)
    (hD : Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k)
    (hG0 : (env.next M0).toNat ≤ (env.next M).toNat) (hG : Grow env M X)
    (hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → X.getMem b = M.getMem b)
    (hn : n ≠ 0#64) (hQ : MBuf env M X Q (n.toNat * 56)) (hR8 : R' .x8 = Q) (h9 : R' .x9 = 0#64)
    (h20 : R' .x20 = n) (hHd : HdW env top M0 X q.head.bytecode q.head.publicInput)
    (hDW : DW words (.path q) (X.getMem (top + 18446744073709551272#64)) (X.getMem (top + 18446744073709551280#64)))
    (hq1 : q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat) (hq2 : q.paths = n.toNat)
    (hacc : q.acc.length = k) (hpacc : q.pacc = []) (hSF : StF env top M M q.head.stream)
    (hPh : PhW env M (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc) (hOut : OutW env top M)
    (hc : n.toNat ≤ c.toNat) (hc63 : c.toNat < 2 ^ 63) :
    IPaW words k 0 env ret top regs m R' (st2 X top c (R .x8)) := by
  obtain ⟨F, L, hk, e240, e248, G⟩ := sph_core (c := c) hFX hR' hlim hPL h8 hG hrd
  obtain hP | ⟨-, hP2, -⟩ := hPL.2
  · omega
  have hn0 : n.toNat ≠ 0 := fun h => hn (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  obtain hQ | ⟨hq1', hq2', hq3'⟩ := hQ
  · exact absurd hQ (by rw [Nat.mul_comm]; omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := content (v := R .x8) (Q := Q) (nq := n.toNat) hlim hal hG hrd hHd
    hDW hSF hPh hOut hc hc63 (by rw [Nat.mul_comm] at hq2'; omega)
  have hX : (env.next X).toNat ≤ (env.next (st2 X top c (R .x8))).toNat := by
    rw [Tactic.next_setMem (Tactic.ne_of_toNat ?_), Tactic.next_setMem (Tactic.ne_of_toNat ?_)] <;>
      (have := env.layout; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨M0, M, st2 X top c (R .x8), ⟨F, L, hk, by rw [e240]; exact hkph, by rw [h9]; rfl,
    by rw [h20]; omega, ?_⟩, q, c1, c2, by rw [c3]; exact hq1, by rw [h20, hq2]; rfl, hacc, by rw [hpacc]; rfl,
    c4, c5, c6, by rw [hpacc]; exact fun j hj => absurd hj (Nat.not_lt_zero _), by rw [h20]; exact c7, c8,
    by rw [hR8, h20]; exact c9⟩
  rw [e240, e248, h20, hR8]
  exact ⟨hD, G, hG0, hP2, fun j hj => absurd hj (Nat.not_lt_zero _), Grow.refl _,
    .inr ⟨hq1', by rw [Nat.mul_comm] at hq2'; omega, hq3'⟩⟩

end SPhW

/-- **`SPhW`**: from `IPhW k`, phase `k`'s number of paths, their `try_allocate_in`, then `IPaW k 0` or `IPeW k`,
    or the abort. -/
theorem sPhW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hhalt : Aborts env p L.halt.idx 0) (words : List Word) :
    SPhW env words p i need := by
  intro k Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 336 (IPaW words k 0) := houts (336, IPaW words k 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 234 (IPeW words k) := houts (234, IPeW words k) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, ⟨hFr, hPL, h8, hkph, hD⟩, hh, n, acc, hHd, ⟨pos, hDA⟩, hnk, hacc, hSF, hPh, hOut⟩ := hI
  obtain ⟨hpre, hend⟩ := hC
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
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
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
    have hpl : pos < words.length := by have := hDA.len_toNat; omega
    have hrw : M.getMem (M.getMem (top + 18446744073709551272#64)) = words[pos] := by
      have := hDA.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl)
      simpa using this
    have D1 : DecodeAt words (.path ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
        (pos + 1) (M.getMem (top + 18446744073709551272#64) + 8#64)
        (M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64) := by
      rw [hrw, show M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 =
        M.getMem (top + 18446744073709551280#64) - 1#64 by bv_omega]
      exact hDA.read_paths hpl
    obtain ⟨hF2, hn2⟩ := fr_reader2 hFr hFr.1 hlim (q := M.getMem (top + 18446744073709551272#64) + 8#64)
      (l := M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64)
      (readerB_of (by omega) (by omega) (by omega)
        (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
        (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
    have hF1 := fr_call hF2 hFr.1 hlim hret2_14
      (fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret2_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret2_18 hret2_15
    have hG : Grow env M m2 := ((((MainT.Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM
      (by omega)).frame hret2_14 hnxM fun a ha => by
        have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
    have hrd : ∀ b : Word, top.toNat - 416 ≤ b.toNat → b.toNat + 368 ≤ top.toNat → m2.getMem b = M.getMem b :=
      fun b h1 h2 => by
        rw [hret2_14.getMem_above (by omega) (by rw [esp]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
          (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hk1 : ∀ c : Word, top.toNat - 264 ≤ c.toNat → c.toNat < top.toNat - 232 → m2.getMem c = M.getMem c :=
      fun c h1 h2 => by
        rw [hret2_14.getMem_above (by omega) (by rw [esp]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
          (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hHd1 := hdW_keep hHd (by omega) hal hk1
    have r272 : m2.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 8#64 := by
      rw [hret2_14.getMem_above (by omega) (by rw [a272]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    have r280 : m2.getMem (top + 18446744073709551280#64) =
        M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 := by
      rw [hret2_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
    have hDW : DW words (.path ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
        (m2.getMem (top + 18446744073709551272#64)) (m2.getMem (top + 18446744073709551280#64)) := by
      rw [r272, r280]; exact ⟨pos + 1, D1⟩
    have e440 : top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 := by
      rw [BitVec.add_assoc]; rfl
    have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
      rw [BitVec.add_assoc]; rfl
  · obtain ⟨z1, z2⟩ := ta_zero hret2_16 hc_2 hc
    rw [e440] at z1
    rw [e448] at z2
    have h0M := hFr.2.2.2.2.2.2
    have hGn := hG.1
    refine g2 _ _ (SPhW.ipeW (q := ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      hF1 ?_ hlim hal hPL h8 hkph hD hG0.1 hG hrd ?_ hHd1 hDW hnk ?_ hacc rfl hSF hPh hOut
      (by rw [z1]; decide) ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x20]; exact hc
    · show (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat = 0
      rw [hc]; rfl
    · have := hG0.1
      rw [Tactic.rf_get_x8, z2]; simp only [BitVec.toNat_ofNat]; omega
  · obtain ⟨z1, z2, -, -, -⟩ := ta_pos hret2_16 hc_2 hc (by decide)
    rw [e440] at z1
    rw [show (56#64 : Word).toNat = 56 from rfl] at z2
    have hQ := mbuf_of hret2_16 hc_2 (B := M) (by rw [hn2])
    rw [show (56#64 : Word).toNat = 56 from rfl, e448] at hQ
    refine g1 _ _ (SPhW.ipaW (q := ⟨hh, n, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      hF1 ?_ hlim hal hPL h8 hkph hD hG0.1 hG hrd hc hQ ?_ ?_ ?_ hHd1 hDW hnk rfl hacc rfl
      hSF hPh hOut (by rw [z1]) (by rw [z1]; omega))
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x20]

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sPhW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sPhW
