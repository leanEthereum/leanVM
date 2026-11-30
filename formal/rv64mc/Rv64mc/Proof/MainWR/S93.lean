/-
  Rv64mc.Proof.MainWR.S93

  `main`'s combined part `S93WR` (labels 93 to 131 and 237): `MainB.s93B`'s run, the outer `try_allocate_in` called by
  its no-abort contract `MainB.TaW` (whose postcondition holds `MainW.s93W`'s, `TryAllocRv64Post` and `OkBuf`), its
  `Err` branch refuted by the tag; each end cut closing the `MainW` half as `MainW.s93W` does (`S93W.i237W`,
  `S93W.iphW`) and the `MainB` half as `MainB.s93B` does (`S93.i237B`, `S93.iphB`).

  ## Main results

  * `s93WR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.S93
import Rv64mc.Proof.MainB.S93

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr MBuf Done readerB_of)
open Rv64mc.Proof.MainT.K93 (e272 fr_reader2 fr_call ta_out mbuf_of fr_slot)
open Rv64mc.Proof.MainB (DecodeAt input_kept TaW count_lt owe Tb Tb_val)
open Rv64mc.Proof.MainW (hdW_keep ta_zero ta_pos)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`S93WR`**: the phases' count, their buffer, then `IPhWR 0` or, with none, `I237WR`; no abort. -/
theorem s93WR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need)
    (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA) (words : List Word) : S93WR env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPhWR words 0) := houts (262, IPhWR words 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 (I237WR words) := houts (474, I237WR words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨M0, ⟨hFr, hMB, h10, hq1, hq2, hq3⟩, hh, hHd, ⟨pos, hDA⟩, hSt⟩,
    ⟨M0', ⟨hFr', hMB', -, -, -, -⟩, hBc, hh', pos', hDA', hbud⟩⟩ := hI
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
  have h10' : (R .x10).toNat ≠ 0 := fun h => h10 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hq8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl1 : (R .x10 + 18446744073709551615#64).toNat = (R .x10).toNat - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  -- the decoder of the `MainW` half: the phases' count read
  have hpl : pos < words.length := by have := hDA.len_toNat; omega
  have hrw : M.getMem (R .x11) = words[pos] := by
    have := hDA.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl)
    simpa using this
  have D1 : DecodeAt words (.phase hh (M.getMem (R .x11)).toNat []) (pos + 1) (R .x11 + 8#64)
      (R .x10 + 18446744073709551615#64) := by
    rw [hrw, show R .x10 + 18446744073709551615#64 = R .x10 - 1#64 by bv_omega]
    exact hDA.read_phaseCount hpl
  -- the decoder of the `MainB` half: the phases' count read, its budget
  have hpl' : pos' < words.length := by have := hDA'.len_toNat; omega
  have hrw' : M.getMem (R .x11) = words[pos'] := by
    have := hDA'.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl')
    simpa using this
  have D1' : DecodeAt words (.phase hh' (M.getMem (R .x11)).toNat []) (pos' + 1) (R .x11 + 8#64)
      (R .x10 + 18446744073709551615#64) := by
    rw [hrw', show R .x10 + 18446744073709551615#64 = R .x10 - 1#64 by bv_omega]
    exact hDA'.read_phaseCount hpl'
  have hown : 24 * (M.getMem (R .x11)).toNat ≤ 24 * (words.length - (pos' + 1)) := by
    have := MainB.Tracks.owe_le D1'.2.2.2.2 hd
    rwa [List.length_drop] at this
  have h16 : (M.getMem (R .x11)).toNat < 2 ^ 16 := count_lt hw (Tracks.phase_le D1'.2.2.2.2 hd)
  have hbud' : (env.next M).toNat + 64 * (words.length - pos') ≤ Tb := by
    rw [show owe (.phaseCount hh') = 0 from rfl, Nat.add_zero] at hbud; exact hbud
  have hTb : Tb = 681065216 := Tb_val
  clear hDA hDA' hbud
  obtain ⟨hF2, hn2⟩ := fr_reader2 hFr hFr.1 hlim (q := R .x11 + 8#64) (l := R .x10 + 18446744073709551615#64)
    (readerB_of (by omega) (by omega) (by omega)
      (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨hF2', -⟩ := fr_reader2 hFr' hFr.1 hlim (q := R .x11 + 8#64) (l := R .x10 + 18446744073709551615#64)
    (readerB_of (by omega) (by omega) (by omega)
      (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
  have hG2 := hF2.2.2.2.2.1
  have hG2' := hF2'.2.2.2.2.1
  rv_introT hR
  rv_symT hp stop [262, 474, 566] with [hL, hlim] using [hta]
  all_goals try (first | omega | (simp only [tryAllocBytes, BitVec.toNat_ofNat]; omega))
  · unfold Runtime.TryAllocateInB.taBudgetRv64
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, hn2, hhe8,
      show (24#64 : Word).toNat = 24 from rfl]
    omega
  · exact absurd hret1_18 hc
  all_goals
    unfold Runtime.TryAllocateInB.taBudgetRv64 at hret1_19
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, hn2, show (24#64 : Word).toNat = 24 from rfl]
      at hret1_19
    have hF1 := fr_call hF2 hFr.1 hlim hret1_14
      (fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_20 hret1_15
    have hF1' := fr_call hF2' hFr.1 hlim hret1_14
      (fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_20 hret1_15
    have hG : MainT.Grow env M m1 :=
      (((MainT.Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM (by omega)).frame hret1_14 hnxM
        fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega
    have hk1 : ∀ c : Word, top.toNat - 264 ≤ c.toNat → c.toNat < top.toNat - 232 → m1.getMem c = M.getMem c :=
      fun c h1 h2 => by
        rw [hret1_14.getMem_above (by omega) (by rw [esp]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
          (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hHd1 := hdW_keep hHd (by omega) hal hk1
    have hSt1 := hSt.grow hG
    have r272 : m1.getMem (top + 18446744073709551272#64) = R .x11 + 8#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a272]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    have r280 : m1.getMem (top + 18446744073709551280#64) = R .x10 + 18446744073709551615#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
    have e440 : top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 := by
      rw [BitVec.add_assoc]; rfl
    have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
      rw [BitVec.add_assoc]; rfl
    have h0M : (env.next M0).toNat ≤ (env.next M).toNat := by have := hG2.1; rwa [hn2] at this
    have hS := hSt.2.2.2.2
    unfold Env.Live at hS
  · obtain ⟨z1, z2⟩ := ta_zero hret1_16 hc_1 hc
    rw [e440] at z1
    rw [e448] at z2
    have h0 : (M.getMem (R .x11)).toNat = 0 := by rw [hc]; rfl
    refine g2 _ _ ⟨MainW.S93W.i237W (w := R .x10 + 18446744073709551615#64) (hh := hh) hF1 ?_ hlim hal r280
      (hMB.grow hG.1) ?_ ?_ ?_ ?_ ?_ ?_ hHd1 ?_ hSt1 ?_,
      MainB.S93.i237B (w := R .x10 + 18446744073709551615#64) (v := hh'.value []) hF1' ?_ hlim r280
      (hMB'.grow (by rw [← hn2]; exact hret1_14.1)) ?_ ?_ ?_ ?_ hBc ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]; exact hc
    · rw [Tactic.rf_get_x11]; exact z1
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x20]
    · rw [r272]
      rw [h0] at D1
      exact ⟨pos + 1, MainW.S93W.stay D1 rfl⟩
    · rw [z2]; have := hF1.2.2.2.2.2.2; have := hG2.1; have := hG.1; simp only [BitVec.toNat_ofNat]; omega
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]; exact hc
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x20]
    · rw [r272]
      rw [h0] at D1'
      refine ⟨pos' + 1, MainB.S93.stay D1' rfl, ?_⟩
      rw [show owe (.done (hh'.value [])) = 0 from rfl]
      omega
  · obtain ⟨z1, z2, z3, z4, z5⟩ := ta_pos hret1_16 hc_1 hc (by decide)
    rw [e440] at z1
    rw [e448] at z3 z4 z5
    have hP := mbuf_of hret1_16 hc_1 hG2.1
    rw [show (24#64 : Word).toNat = 24 from rfl, Nat.mul_comm, e448] at hP
    have hP' := mbuf_of hret1_16 hc_1 hG2'.1
    rw [show (24#64 : Word).toNat = 24 from rfl, Nat.mul_comm, e448] at hP'
    rw [show (24#64 : Word).toNat = 24 from rfl] at z2 z4
    refine g1 _ _ ⟨MainW.S93W.iphW (hh := hh) hF1 ?_ hlim hal (hMB.grow hG.1) hP hc ?_ hHd1 ?_ hSt1 ?_ ?_ ?_,
      MainB.S93.iphB hF1' ?_ hlim (hMB'.grow (by rw [← hn2]; exact hret1_14.1)) hP' hc ?_ hBc (h := hh') ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [r272, r280]; exact ⟨pos + 1, D1⟩
    · rw [hn2] at z3; omega
    · rw [z1]
    · rw [z1]; omega
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [r272, r280]
      refine ⟨pos' + 1, D1', ?_⟩
      rw [show owe (.phase hh' (M.getMem (R .x11)).toNat []) = 24 * (M.getMem (R .x11)).toNat from rfl]
      omega

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.s93WR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.s93WR
