/-
  Rv64mc.Proof.MainT.SSb

  `main`'s part `SSb` (labels 219 to 231): one sibling of path `i`, `Input::digest` (5) from the reader at `sp + 0x48`
  into the slot `sp + 0xe8`, `memcpy` of its `32` bytes to `s10` in the siblings' buffer, then the siblings loop's head
  with one sibling fewer (`ISb … j`) or, none left, path `i` read (`IPs`). The digest writes only the reader's two words
  and the slot (`sbDgOut`), and gives the reader back `ReaderB`; the copy writes `[s10, s10 + 32)`, inside the siblings'
  buffer (`ISb`'s destination equation `s10 + 32 (j + 1) = s11 + 32 s3`), above every buffer `Fr` and `Ph` read.

  ## Main results

  * `isb_next'`, `sSb`
-/

import Rv64mc.Proof.MainT.SSbCall

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB InputDigestBSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After one sibling**: from `ISb k i (j + 1)`, across a call (the digest) writing at most the reader's words and
    the slot and giving the reader back, and a call (the copy) writing at most `[s10, s10 + 32)`, with the counter
    `s8` one lower and `s10` past the copied digest: `ISb k i j` or, the counter `0`, `IPs k i`. -/
theorem isb_next' {k i j : Nat} {ret top : Word} {regs R R' : Reg → Word} {m M M1 M2 : MachineState}
    {out1 out2 : Word → Prop} (hI : ISb k i (j + 1) env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hC : MCtx env regs m)
    (hf1 : env.Frame (sp top) out1 M M1)
    (hd1 : ∀ a, out1 a → top.toNat ≤ a.toNat + 344 ∧ a.toNat + 152 < top.toNat ∧
      (a.toNat + 328 < top.toNat ∨ top.toNat ≤ a.toNat + 184))
    (hc1 : M1.code = M.code) (hs1 : env.Static M1) (hR1 : SbDgPost env top M1)
    (hf2 : env.Frame (sp top) out2 M1 M2) (hd2 : ∀ a, out2 a → (R .x26).toNat ≤ a.toNat ∧ a.toNat < (R .x26).toNat + 32)
    (hc2 : M2.code = M1.code) (hs2 : env.Static M2)
    (h2 : R' .x2 = sp top) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9) (h19 : R' .x19 = R .x19)
    (h20 : R' .x20 = R .x20) (h21 : R' .x21 = R .x21) (h22 : R' .x22 = R .x22)
    (h24 : R' .x24 = R .x24 + 18446744073709551615#64) (h26 : R' .x26 = R .x26 + 32#64) (h27 : R' .x27 = R .x27) :
    (R .x24 + 18446744073709551615#64 ≠ 0#64 → ISb k i j env ret top regs m R' M2) ∧
      (R .x24 + 18446744073709551615#64 = 0#64 → IPs k i env ret top regs m R' M2) := by
  obtain ⟨M0, Mh, Mp, hF, ⟨hPL, hk, hkph, hi, hin, hD, hGh, hN0h, hPh, hDP, hGp, hQ⟩, hb1, hb2, h24', -, hj, h26'⟩ :=
    hI
  obtain ⟨hnm, hheap⟩ := hC.numsS
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  have hMem := hF.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  obtain ⟨hs1', hs2', hs3'⟩ := hb2.resolve_left (by omega)
  obtain ⟨hM1, rd1⟩ := hMem.call_at slots (F := 416) (by decide) hlim esp hf1 (fun a ha => by have := hd1 a ha; omega)
    (fun a ha ho => hf1.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hc1 hs1
  have hn1 := hf1.1
  have hnxM1 : (env.next M1).toNat ≤ env.heapEnd.toNat := hf1.2.1
  have hn2 := hf2.1
  have below1 : ∀ b : Word, b.toNat < (env.next M).toNat → M1.getMem b = M.getMem b := fun b hb =>
    hf1.getMem_below_next hnxM hb fun ho => by have := hd1 b ho; omega
  have hM2 : Mem env ret top regs m M2 := hM1.call slots (by omega) (by omega) hf2 hc2 hs2
    (fun a ha => by have := hd2 a ha; exact .inr (.inl ⟨by omega, by omega⟩))
    fun a h1 h2 => hf2.getMem_above (by omega) (by omega) fun ho => by have := hd2 a ho; omega
  have above2 : ∀ b : Word, top.toNat ≤ b.toNat + 416 → M2.getMem b = M1.getMem b := fun b hb =>
    hf2.getMem_above (by omega) (by omega) fun ho => by have := hd2 b ho; omega
  have below2 : ∀ b : Word, b.toNat < (env.next Mp).toNat → M2.getMem b = M1.getMem b := fun b hb =>
    hf2.getMem_below_next hnxM1 (by omega) fun ho => by have := hd2 b ho; omega
  have frame : ∀ b : Word, top.toNat ≤ b.toNat + 416 → ¬ out1 b → M2.getMem b = M.getMem b := fun b h1 h2 =>
    (above2 b h1).trans (rd1 b (by omega) h2)
  have below : ∀ b : Word, b.toNat < (env.next Mp).toNat → M2.getMem b = M.getMem b := fun b hb =>
    (below2 b hb).trans (below1 b (by omega))
  have hR2 : ReaderB env (top + 18446744073709551272#64) M2 := by
    unfold SbDgPost at hR1
    exact hR1.of_eq (by rw [rdPtrS]; exact above2 _ (by tn)) (by rw [rdLenS]; exact above2 _ (by tn))
  have hF' : Fr env ret top regs m M0 R' M2 := hF.keepSR h2 hM2 (by omega) (by omega) hR2 fun b hb => by
    rcases hb with hb | hb
    · exact below b (by omega)
    · exact frame b (by omega) fun ho => by have := hd1 b ho; omega
  have hPL' : PL env top M0 M2 :=
    hPL.keepS (by omega) (by omega) fun b h1 h2 => frame b (by omega) fun ho => by have := hd1 b ho; omega
  have g240 : M2.getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) :=
    frame _ (by tn) fun ho => by have := hd1 _ ho; have : (top + 18446744073709551240#64).toNat = top.toNat - 376 := by tn
                                 omega
  have g248 : M2.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64) :=
    frame _ (by tn) fun ho => by have := hd1 _ ho; have : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
                                 omega
  have g264 : M2.getMem (top + 18446744073709551264#64) = M.getMem (top + 18446744073709551264#64) :=
    frame _ (by tn) fun ho => by have := hd1 _ ho; have : (top + 18446744073709551264#64).toNat = top.toNat - 352 := by tn
                                 omega
  have hGh' : Grow env Mh M2 := hGh.ofKeepS (by omega) fun b hb => below b (by omega)
  have hGp' : Grow env Mp M2 := hGp.ofKeepS (by omega) fun b hb => below b hb
  have hPA' : PA env top M0 Mh Mp k i R' M2 := by
    refine ⟨hPL', by rw [g264]; exact hk, by rw [g240]; exact hkph, by rw [h9]; exact hi, by rw [h20]; exact hin, ?_⟩
    rw [g240, g248, h8, h20]
    exact ⟨hD, hGh', hN0h, hPh, hDP, hGp', .inr ⟨hQ1, hQ2, hQ3⟩⟩
  have hb1' : MBuf env Mp M2 (R' .x21) (8 * (R' .x22).toNat) := by rw [h21, h22]; exact hb1.grow (by omega)
  have hb2' : MBuf env Mp M2 (R' .x27) (32 * (R' .x19).toNat) := by rw [h27, h19]; exact hb2.grow (by omega)
  refine ⟨fun hc => ⟨M0, Mh, Mp, hF', hPA', hb1', hb2', ?_, by rw [h24]; exact hc, by rw [h19]; omega, ?_⟩,
    fun _ => ⟨M0, Mh, Mp, hF', hPA', hb1', hb2'⟩⟩
  · rw [h24, BitVec.toNat_add, h24']; simp only [BitVec.toNat_ofNat]; omega
  · rw [h26, h27, h19, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- **`SSb`**: one sibling read and copied, then `ISb k i j` or `IPs k i`. -/
theorem sSb (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 416 + needD ≤ need) (hnM : 416 + needM ≤ need)
    (hdg : InputDigestBSpecT env p L.digest.idx needD) (hcp : MemcpySpecT env p L.memcpy.idx needM) :
    SSb env p i need := by
  intro k i' j Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gS : Goes env p i Q ret top rest regs m 438 (ISb k i' j) := houts (438, ISb k i' j) (by simp)
  have gP : Goes env p i Q ret top rest regs m 308 (IPs k i') := houts (308, IPs k i') (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hnm, hheap⟩ := hC.numsS
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨M0, Mh, Mp, hF, ⟨-, -, -, -, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, hb2, -, -, hj, h26⟩ := id hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hRB : ReaderB env (top + 18446744073709551272#64) M := hF.2.2.1
  have hMem := hF.2.1
  have hst : env.Static M := hMem.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hMem.2.1 hMem.1.1).callee (by omega)
  have hN0 := hF.2.2.2.2.2.2
  have hGpn := hGp.1
  obtain ⟨hq1, hq2, -⟩ := hQ.resolve_left (by omega)
  obtain ⟨hb1', hb2', hb3'⟩ := hb2.resolve_left (by omega)
  have ha1 : 0x10000000 ≤ (R .x26).toNat := by omega
  have ha2 : (R .x26).toNat + 32 ≤ env.heapEnd.toNat := by omega
  have ha8 : (R .x26).toNat % 8 = 0 := by omega
  have hdg' := sbDgSealed hdg hlim htop hal hheap
  have hcp' := sbCpSealed hcp (a := R .x26) hlim htop hal hW.nextAddr_ge ha1 ha2
  clear hF hN0h hGp hQ hb2 hj h26 hN0 hGpn hb1' hb2' hb3' hq1 hq2 hin ha1 ha2
  rv_introT hR
  rv_symT hp stop [438, 308] with [hL, hlim] using [hdg', hcp']
  · unfold SbDgPre; exact ⟨rfl, rfl, rfl, hRB⟩
  · exact hret1_14.2.1
  · unfold SbCpPre; exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hS, hP⟩ := isb_next' (R' := Tactic.rf (r2 .x0) (r2 .x1) (top + 18446744073709551200#64) (r2 .x3)
      (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (R .x8) (R .x9) (r2 .x10) (r2 .x11) (r2 .x12) (r2 .x13) (r2 .x14)
      (r2 .x15) (r2 .x16) (r2 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
      (R .x24 + 18446744073709551615#64) (R .x25) (R .x26 + 32#64) (R .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31))
      hI hlim hW hC hret1_14 (fun a ha => sbDgOut (by omega) hal rfl rfl ha) hret1_17 hret1_15 hret1_16 hret2_14
      (fun a ha => sbCpOut ha8 rfl rfl ha) hret2_16 hret2_15 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  · exact gS _ _ (hS hc)
  · exact gP _ _ (hP hc)

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sSb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sSb
