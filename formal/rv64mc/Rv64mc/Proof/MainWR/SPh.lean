/-
  Rv64mc.Proof.MainWR.SPh

  `main`'s combined part `SPhWR` (labels 131 to 168 and 117): `MainB.sPhB`'s run (the `halt` on no word left and the
  `Err` branch of `try_allocate_in` refuted, the call by `MainB.TaW`), each end cut closing the `MainW` half as
  `MainW.sPhW` does (`SPhW.ipeW`, `SPhW.ipaW`) and the `MainB` half as `MainB.sPhB` does (`SPh.ipeB`, `SPh.ipaB`).

  ## Main results

  * `sPhWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SPh
import Rv64mc.Proof.MainB.SPh

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr MBuf Done PL Grow readerB_of st2 sph_core)
open Rv64mc.Proof.MainT.K93 (e272 fr_reader2 fr_call ta_out mbuf_of fr_slot)
open Rv64mc.Proof.MainB (DecodeAt DB input_kept TaW owe Tb Tb_val)
open Rv64mc.Proof.MainW (DW hdW_keep ta_zero ta_pos)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`SPhWR`**: phase `k`'s paths' count, their buffer, then `IPaWR k 0` or, with none, `IPeWR k`; no abort. -/
theorem sPhWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need)
    (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA) (words : List Word) : SPhWR env words p i need := by
  intro k Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 336 (IPaWR words k 0) := houts (336, IPaWR words k 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 234 (IPeWR words k) := houts (234, IPeWR words k) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨M0, ⟨hFr, hPL, h8, hkph, hD⟩, hh, nW, acc, hHd, ⟨pos, hDA⟩, hnk, hacc, hSF, hPh, hOut⟩,
    ⟨M0', ⟨hFr', hPL', -, -, -⟩, hBc, hh', nB, acc', ⟨pos', hDA', hbud⟩, hnk'⟩⟩ := hI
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
  have hG0' := hFr'.2.2.2.2.1
  -- a phase is left in both halves, so a word is
  obtain ⟨nW, rfl⟩ : ∃ n', nW = n' + 1 := ⟨nW - 1, by omega⟩
  obtain ⟨nB, rfl⟩ : ∃ n', nB = n' + 1 := ⟨nB - 1, by omega⟩
  have hlen0 : M.getMem (top + 18446744073709551280#64) ≠ 0#64 := fun h =>
    hd (hDA'.abort (by rw [hDA'.len_eq_zero.1 h]; rfl))
  have hl0 : (M.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h =>
    hlen0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  -- the `MainW` half's decoder: the paths' count read
  have hpl : pos < words.length := by have := hDA.len_toNat; omega
  have hrw : M.getMem (M.getMem (top + 18446744073709551272#64)) = words[pos] := by
    have := hDA.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl)
    simpa using this
  have D1 : DecodeAt words (.path ⟨hh, nW, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      (pos + 1) (M.getMem (top + 18446744073709551272#64) + 8#64)
      (M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64) := by
    rw [hrw, show M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 =
      M.getMem (top + 18446744073709551280#64) - 1#64 by bv_omega]
    exact hDA.read_paths hpl
  -- the `MainB` half's decoder and its budget
  have hpl' : pos' < words.length := by have := hDA'.len_toNat; omega
  have hrw' : M.getMem (M.getMem (top + 18446744073709551272#64)) = words[pos'] := by
    have := hDA'.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl')
    simpa using this
  have D1' : DecodeAt words
      (.path ⟨hh', nB, acc', (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      (pos' + 1) (M.getMem (top + 18446744073709551272#64) + 8#64)
      (M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64) := by
    rw [hrw', show M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 =
      M.getMem (top + 18446744073709551280#64) - 1#64 by bv_omega]
    exact hDA'.read_paths hpl'
  have hown : 24 * nB + 56 * (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat ≤
      24 * (words.length - (pos' + 1)) := by
    have := MainB.Tracks.owe_le D1'.2.2.2.2 hd
    rwa [List.length_drop] at this
  have hwl : words.length < 2 ^ 16 := hw
  have hbud' : (env.next M).toNat + 64 * (words.length - pos') ≤ Tb + 24 * (nB + 1) := hbud
  have hTb : Tb = 681065216 := Tb_val
  clear hDA hDA' hbud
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
  obtain ⟨hF2', -⟩ := fr_reader2 hFr' hFr.1 hlim (q := M.getMem (top + 18446744073709551272#64) + 8#64)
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
    have hF1' := fr_call hF2' hFr.1 hlim hret1_14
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
    have hk1 : ∀ c : Word, top.toNat - 264 ≤ c.toNat → c.toNat < top.toNat - 232 → m1.getMem c = M.getMem c :=
      fun c h1 h2 => by
        rw [hret1_14.getMem_above (by omega) (by rw [esp]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
          (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hHd1 := hdW_keep hHd (by omega) hal hk1
    have r272 : m1.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 8#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a272]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    have r280 : m1.getMem (top + 18446744073709551280#64) =
        M.getMem (top + 18446744073709551280#64) + 18446744073709551615#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
    have hDW : DW words (.path ⟨hh, nW, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
        (m1.getMem (top + 18446744073709551272#64)) (m1.getMem (top + 18446744073709551280#64)) := by
      rw [r272, r280]; exact ⟨pos + 1, D1⟩
    have hDB : DB env words
        (.path ⟨hh', nB, acc', (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
        (m1.getMem (top + 18446744073709551272#64)) (m1.getMem (top + 18446744073709551280#64)) m1 := by
      rw [r272, r280]
      refine ⟨pos' + 1, D1', ?_⟩
      rw [show owe (.path ⟨hh', nB, acc', (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩) =
        24 * nB + 56 * (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat from rfl]
      omega
    have e440 : top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 := by
      rw [BitVec.add_assoc]; rfl
    have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
      rw [BitVec.add_assoc]; rfl
  · obtain ⟨z1, z2⟩ := ta_zero hret1_16 hc_2 hc
    rw [e440] at z1
    rw [e448] at z2
    have h0M := hFr.2.2.2.2.2.2
    have hGn := hG.1
    refine g2 _ _ ⟨MainW.SPhW.ipeW
      (q := ⟨hh, nW, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      hF1 ?_ hlim hal hPL h8 hkph hD hG0.1 hG hrd ?_ hHd1 hDW hnk ?_ hacc rfl hSF hPh hOut
      (by rw [z1]; decide) ?_, MainB.SPh.ipeB hF1' ?_ hlim hPL' h8 hkph hD hG0'.1 hG hrd ?_ hBc hDB hnk' ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x20]; exact hc
    · show (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat = 0
      rw [hc]; rfl
    · have := hG0.1
      rw [Tactic.rf_get_x8, z2]; simp only [BitVec.toNat_ofNat]; omega
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x20]; exact hc
    · show (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat = 0
      rw [hc]; rfl
  · obtain ⟨z1, z2, -, -, -⟩ := ta_pos hret1_16 hc_2 hc (by decide)
    rw [e440] at z1
    rw [show (56#64 : Word).toNat = 56 from rfl] at z2
    have hQ := mbuf_of hret1_16 hc_2 (B := M) (by rw [hn2])
    rw [show (56#64 : Word).toNat = 56 from rfl, e448] at hQ
    refine g1 _ _ ⟨MainW.SPhW.ipaW
      (q := ⟨hh, nW, acc, (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat, []⟩)
      hF1 ?_ hlim hal hPL h8 hkph hD hG0.1 hG hrd hc hQ ?_ ?_ ?_ hHd1 hDW hnk rfl hacc rfl
      hSF hPh hOut (by rw [z1]) (by rw [z1]; omega),
      MainB.SPh.ipaB hF1' ?_ hlim hPL' h8 hkph hD hG0'.1 hG hrd hc hQ ?_ ?_ ?_ hBc hDB hnk' rfl⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x20]
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x20]

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sPhWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sPhWR
