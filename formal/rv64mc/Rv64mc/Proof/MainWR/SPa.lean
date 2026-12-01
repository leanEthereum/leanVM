/-
  Rv64mc.Proof.MainWR.SPa

  `main`'s combined part `SPaWR` (labels 168 to 193 and 198): `MainB.sPaB`'s run (the `halt`s on too few words and
  the `Err` branch of `try_allocate_in` refuted, the call by `MainB.TaW`), each end cut closing the `MainW` half as
  `MainW.sPaW` does (`leCore_of`, `LeCore.ile0`, `LeCore.ilf0`) and the `MainB` half as `MainB.sPaB` does
  (`ileB_of`, `ilfB_of`).

  ## Main results

  * `sPaWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SPa
import Rv64mc.Proof.MainB.SPa

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA PA.next_le keepR grow_call res_out taPtr_res mbuf_ta fw)
open Rv64mc.Proof.MainB (DecodeAt TaW spa_word spa_drop owe Tb_val ileB_of ilfB_of)
open Rv64mc.Proof.MainW (PC leCore_of)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`SPaWR`**: from `IPaWR k i`, `ILfWR k i` or `ILeWR k i`; no abort. -/
theorem sPaWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : SPaWR env words p i need := by
  intro k j Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gLf : Goes env p i Q ret top rest regs m 386 (ILfWR words k j) := houts (386, ILfWR words k j) (by simp)
  have gLe : Goes env p i Q ret top rest regs m 396 (ILeWR words k j) := houts (396, ILeWR words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts
  have hCW := hC.mctxW
  obtain ⟨⟨M0, Mh, Mp, ⟨hF, hP⟩, q, hHd, ⟨pos, hD⟩, hph, hpa, hacc, hpl, hSt, hPh, hO, hPa, hQ⟩,
    ⟨M0', Mh', Mp', ⟨hF', hP'⟩, hBc, q', ⟨pos', hD', hbud⟩, hph', hpa'⟩⟩ := hI
  have hPC : PC env top R M0 Mh M q k := ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩
  clear hHd hph hacc hSt hPh hO hQ
  obtain ⟨mm, hmm⟩ : ∃ mm, q.paths = mm + 1 := ⟨q.paths - 1, by have := hP.2.2.2.2.1; omega⟩
  have hpaW : mm + 1 + j = (R .x20).toNat := by omega
  clear hpa
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hq0, hq8, hql⟩ := hF.2.2.1
  simp only [e1, e2] at hq0 hq8 hql
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hC.2.2.2]; rfl
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  -- the `MainB` half's decoder: two header words, then a leaf of at most the words left
  have hdec := hC.2.2.1
  have hj : j < (R .x20).toNat := hP'.2.2.2.2.1
  obtain ⟨mm', hmm'⟩ : ∃ mm, q'.paths = mm + 1 := ⟨q'.paths - 1, by omega⟩
  have htr := hD'.2.2.2.2
  have hpl' := Tracks.path_le htr hdec
  have howe := MainB.Tracks.owe_le htr hdec
  rw [List.length_drop] at hpl' howe
  have hlen := hD'.len_toNat
  have h0 : pos' < words.length := by omega
  have h1 : pos' + 1 < words.length := by omega
  have ew0 := spa_word hD' hC.1 hM (k := 0) (by omega)
  have ew1 := spa_word hD' hC.1 hM (k := 1) (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, BitVec.add_zero] at ew0 ew1
  have hD2 := hD'.advance (k := 2) (s' := .leaf { q' with paths := mm' } words[pos'].toNat words[pos' + 1].toNat)
    (by omega) (by rw [spa_drop h0, spa_drop h1]; simp only [MainDecode.step, hmm'])
  have hll := Tracks.leaf_le hD2.2.2.2.2 hdec
  rw [List.length_drop] at hll
  have hwl := hC.2.1
  unfold maxInputWords at hwl
  rw [← ew1] at hD2 hll
  rw [← ew0] at hD2
  rw [show M.getMem (top + 18446744073709551272#64) + BitVec.ofNat 64 (8 * 2) =
    M.getMem (top + 18446744073709551272#64) + 16#64 from rfl,
    show M.getMem (top + 18446744073709551280#64) - BitVec.ofNat 64 2 =
      M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64 by bv_omega] at hD2
  simp only [owe, hmm'] at hbud howe
  have hTb := Tb_val
  have hcode : M.code = m.code := hM.2.1
  clear hdec htr hD'
  rv_introT hR
  rv_symT hp stop [386, 396, 538, 546, 554] with [hL, hlim] using [hta]
  · exfalso; have := congrArg BitVec.toNat hc; rw [hlen] at this; simp at this; omega
  · exfalso; have := congrArg BitVec.toNat hc; rw [hlen] at this; simp at this; omega
  · exfalso
    have hc' := BitVec.lt_def.1 hc
    rw [BitVec.toNat_add, hlen] at hc'
    simp only [BitVec.toNat_ofNat] at hc'
    omega
  · exact .inr (by rw [e432, esp]; omega)
  · simp only [tryAllocBytes]; omega
  · decide
  · decide
  · decide
  · decide
  · exact .inr ⟨by rw [e432]; omega, by rw [e432]; simp only [tryAllocBytes]; omega⟩
  · rw [e432]; omega
  · simp only [BitVec.toNat_ofNat]; omega
  · unfold Runtime.TryAllocateInB.taBudgetRv64
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, show (8#64 : Word).toNat = 8 from rfl]
    omega
  · exact absurd hret1_18 hc
  all_goals
    unfold Runtime.TryAllocateInB.taBudgetRv64 at hret1_19
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, show (8#64 : Word).toNat = 8 from rfl]
      at hret1_19
  · exact gLe _ _ ⟨MainW.LeCore.ile0 (M0 := M0) (Mh := Mh) (Mp := Mp) (q := { q with paths := mm })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) (pos := pos + 2)
      (leCore_of hlim htop hal hCW hF hP hPC hD hmm hpaW hpl hPa hret1_14 hret1_15 hret1_20 hret1_16
        hret1_18 hc_1 hc_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc_3) hc,
      ileB_of (words := words) (q := { q' with paths := mm' })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) hlim htop hF' hP' hBc
      ⟨pos' + 2, hD2, by simp only [owe]; omega⟩ hph' (by show mm' + 1 + j = _; omega) hret1_14 hret1_15 hret1_20
      hret1_16 hret1_18 hc_1 hc_2 hc_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · exact gLf _ _ ⟨MainW.LeCore.ilf0 (M0 := M0) (Mh := Mh) (Mp := Mp) (q := { q with paths := mm })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) (pos := pos + 2)
      (leCore_of hlim htop hal hCW hF hP hPC hD hmm hpaW hpl hPa hret1_14 hret1_15 hret1_20 hret1_16
        hret1_18 hc_1 hc_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc_3) hc rfl rfl rfl,
      ilfB_of (ileB_of (words := words) (q := { q' with paths := mm' })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) hlim htop hF' hP' hBc
      ⟨pos' + 2, hD2, by simp only [owe]; omega⟩ hph' (by show mm' + 1 + j = _; omega) hret1_14 hret1_15 hret1_20
      hret1_16 hret1_18 hc_1 hc_2 hc_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl rfl⟩

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sPaWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sPaWR
