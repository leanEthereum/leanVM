/-
  Rv64mc.Proof.MainWR.SLe

  `main`'s combined part `SLeWR` (labels 198 to 219 and 154): `MainB.sLeB`'s run (the `halt` on too few words and the
  `Err` branch of `try_allocate_in` refuted, the call by `MainB.TaW`), each end cut closing the `MainW` half as
  `MainW.sLeW` does (`leW_core`, `SibCore.ps`, `SibCore.sb`) and the `MainB` half as `MainB.sLeB` does (`lePostB`,
  `lePsB`, `leSbB`); the siblings' loop head of the two halves joined at the same count (`isbA_join`).

  ## Main results

  * `isbA_join`, `sLeWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SLe
import Rv64mc.Proof.MainB.SLe

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA MBuf PA.next_le keep grow_call res_out taPtr_res mbuf_ta fw left_toNat lt_of_ne'
  LeMem readerB_of)
open Rv64mc.Proof.MainB (DB TaW spa_word owe Tb_val lePostB lePsB leSbB ISbAB)
open Rv64mc.Proof.MainW (ISbAW leW_core SibCore.ps SibCore.sb)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The siblings' loop head of the two halves**, at the same count `s8` (`x24`). -/
theorem isbA_join {words : List Word} {k i : Nat} {R : Reg → Word} {M : MachineState}
    (hw : ISbAW words k i env ret top regs m R M) (hb : ISbAB words k i env ret top regs m R M) :
    ISbAWR words k i env ret top regs m R M := by
  obtain ⟨j, hw⟩ := hw
  obtain ⟨j', hb⟩ := hb
  have e : j = j' := by
    obtain ⟨_, _, _, ⟨_, _, _, _, h1, _⟩, _⟩ := hw
    obtain ⟨_, _, _, ⟨_, _, _, _, h2, _⟩, _⟩ := hb
    omega
  subst e
  exact ⟨j, hw, hb⟩

/-- **`SLeWR`**: the leaf read, the siblings' count, their buffer, then `ISbAWR k i` or, with none, `IPsWR k i`; no
    abort. -/
theorem sLeWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : SLeWR env words p i need := by
  intro k j Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gSb : Goes env p i Q ret top rest regs m 438 (ISbAWR words k j) := houts (438, ISbAWR words k j) (by simp)
  have gPs : Goes env p i Q ret top rest regs m 308 (IPsWR words k j) := houts (308, IPsWR words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts
  have hCW := hC.mctxW
  obtain ⟨hI0, hIB⟩ := hI
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, hBc, q, idx, ⟨pos, hD, hbud⟩, hph, hpa⟩ := hIB
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hC.2.2.2]; rfl
  obtain ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ := hRd
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  -- the `MainB` half's decoder: the leaf's words, then the siblings' count
  have hdec := hC.2.2.1
  have hneed := MainB.Tracks.need_le hD.2.2.2.2 hdec
  rw [List.length_drop] at hneed
  simp only [Rv64mc.Proof.MainB.need] at hneed
  have hlen := hD.len_toNat
  have hD1 := hD.read_leaf (by omega)
  have hpl : pos + (R .x22).toNat < words.length := by omega
  have ew := spa_word hD hC.1 hM hpl
  have e10 : R .x10 = BitVec.ofNat 64 (8 * (R .x22).toNat) := BitVec.eq_of_toNat_eq (by
    rw [hRd10, BitVec.toNat_ofNat]; have := (R .x22).isLt; omega)
  rw [← e10] at ew hD1
  have hD2 := hD1.read_sibCount hpl
  rw [← ew] at hD2
  have hsl := Tracks.sib_le hD2.2.2.2.2 hdec
  have howe := MainB.Tracks.owe_le hD2.2.2.2.2 hdec
  rw [List.length_drop] at hsl howe
  simp only [owe] at hbud howe
  have hwl := hC.2.1
  unfold maxInputWords at hwl
  have hTb := Tb_val
  have hcode : M.code = m.code := hM.2.1
  clear hdec hD hD1
  rv_introT hR
  rv_symT hp stop [438, 308, 538, 546, 554] with [hL, hlim] using [hta]
  · exfalso; have := congrArg BitVec.toNat hc; rw [hlen] at this; omega
  all_goals
    have hlt : (R .x22).toNat < (R .x25).toNat := by
      first | exact lt_of_ne' hRd22 hc | exact lt_of_ne' hRd22 hc_1
    have e : (R .x24 + R .x10).toNat = (R .x24).toNat + 8 * (R .x22).toNat := by
      rw [BitVec.toNat_add, hRd10]; omega
  · rw [inWindow_iff, e]; omega
  · rw [e]; omega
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
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, show (32#64 : Word).toNat = 32 from rfl,
      Tactic.next_setMem (Tactic.ne_of_toNat (by rw [fw (by omega) (by omega) (by omega)]; omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by rw [fw (by omega) (by omega) (by omega)]; omega))]
    omega
  · exact absurd hret1_18 hc
  all_goals
    unfold Runtime.TryAllocateInB.taBudgetRv64 at hret1_19
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, show (32#64 : Word).toNat = 32 from rfl,
      Tactic.next_setMem (Tactic.ne_of_toNat (by rw [fw (by omega) (by omega) (by omega)]; omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by rw [fw (by omega) (by omega) (by omega)]; omega))]
      at hret1_19
    have eL : R .x25 - BitVec.ofNat 64 (R .x22).toNat - 1#64 = R .x25 + (R .x22 ^^^ 18446744073709551615#64) :=
      BitVec.eq_of_toNat_eq (by rw [hD2.len_toNat, left_toNat _ _ hlt, hlen]; omega)
    rw [eL] at hD2
    have hDBn := (⟨pos + (R .x22).toNat + 1, hD2, by simp only [owe]; omega⟩ : DB env words _ _ _ m1)
  · exact gPs _ _ ⟨SibCore.ps (leW_core hlim htop hal hCW hI0 hc_1 hret1_14 hret1_15 hret1_20 hret1_16 hret1_18
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hc,
      lePsB (lePostB hlim htop hal hF hP hB ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ hBc hDBn hph hpa hc_1
        hret1_14 hret1_15 hret1_20 hret1_16 hret1_18 rfl rfl rfl rfl rfl rfl rfl rfl) hc⟩
  · exact gSb _ _ (isbA_join (SibCore.sb (leW_core hlim htop hal hCW hI0 hc_1 hret1_14 hret1_15 hret1_20 hret1_16
        hret1_18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl)
      (leSbB (lePostB hlim htop hal hF hP hB ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ hBc hDBn hph hpa hc_1
        hret1_14 hret1_15 hret1_20 hret1_16 hret1_18 rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl rfl))

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.isbA_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.isbA_join

/-- info: 'Rv64mc.Proof.MainWR.sLeWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sLeWR
