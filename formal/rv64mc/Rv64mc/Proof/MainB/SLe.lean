/-
  Rv64mc.Proof.MainB.SLe

  `main`'s part `SLeB` with no abort (labels 198 to 218): the leaf copied, the decoder reads its `l` words
  (`DecodeAt.read_leaf`) and the siblings' count `h` past them (`read_sibCount`). On an input that decodes a word is
  left after the leaf (`Tracks.need_le`), so the `halt` at label 198 is refuted. The reader stored back (labels 204,
  205) is the decoder's at `.sib q idx leaf h []`; the siblings' buffer (`h` digests of `32` bytes) by
  `try_allocate_in`'s no-abort contract (`TaW`) fits, as `owe` at the siblings is at most `24` a word left
  (`Tracks.owe_le`), and its `Err` (label 273) is refuted by the tag `0`. `lePostB` is `MainT.le_post` with the same
  `M0` and the decoder at the stored reader; then `IPsB` for no siblings (the decoder's step to the paths' loop,
  `lePsB`) or `ISbAB` (`leSbB`).

  ## Main results

  * `lePostB`, `lePsB`, `leSbB`, `sLeB`
-/

import Rv64mc.Proof.MainB.SPaBase
import Rv64mc.Proof.MainT.SLe

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA MBuf PA.next_le keep grow_call res_out taPtr_res mbuf_ta fw left_toNat lt_of_ne'
  LeMem readerB_of)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **After the siblings' `try_allocate_in`** at label 211, as `MainT.le_post` with the same `M0`: `MainT.IPs`'s
    facts, `BcW`, the decoder (in any state `s`) at the reader stored back at labels 204 and 205. -/
theorem lePostB {words : List Word} {k j : Nat} {M0 Mh Mp : MachineState} {R R' : Reg → Word} {M X : MachineState}
    {sw : Word} {q : Loop} {s : St} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hF : Fr env ret top regs m M0 R M) (hP : PA env top M0 Mh Mp k j R M)
    (hB : MBuf env Mp M (R .x21) (8 * (R .x22).toNat)) (hRd : MainT.RdR R)
    (hBc : BcW env M0 (top + 18446744073709551288#64))
    (hDB : DB env words s (R .x24 + R .x10 + 8#64) (R .x25 + (R .x22 ^^^ 18446744073709551615#64)) X)
    (hph : q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat)
    (hpa : q.paths + 1 + j = (R .x20).toNat) (hc1 : ¬R .x25 = R .x22)
    (hf : env.Frame (top + 18446744073709551200#64) (InRange (top + 18446744073709551432#64) tryAllocBytes)
      (LeMem top R M) X)
    (hst : env.Static X) (hcode : X.code = (LeMem top R M).code)
    (hpost : X.getMem (top + 18446744073709551432#64) = 0#64 →
      sw.toNat * (32#64).toNat < 2 ^ 63 ∧
      ((sw.toNat * (32#64).toNat = 0 ∧ X.getMem (taCapAt (top + 18446744073709551432#64)) = 0#64 ∧
        X.getMem (taPtrAt (top + 18446744073709551432#64)) = 1#64) ∨
      (sw.toNat * (32#64).toNat ≠ 0 ∧ X.getMem (taCapAt (top + 18446744073709551432#64)) = sw ∧
        env.Fresh (LeMem top R M) X (X.getMem (taPtrAt (top + 18446744073709551432#64)))
          (sw.toNat * (32#64).toNat) ∧
        (X.getMem (taPtrAt (top + 18446744073709551432#64))).toNat % 8 = 0)))
    (htag : X.getMem (top + 18446744073709551432#64) = 0#64)
    (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8) (r9 : R' .x9 = R .x9)
    (r20 : R' .x20 = R .x20) (r21 : R' .x21 = R .x21) (r22 : R' .x22 = R .x22) (r19 : R' .x19 = sw)
    (r27 : R' .x27 = X.getMem (top + 18446744073709551448#64)) :
    ∃ M0 Mh Mp, (Fr env ret top regs m M0 R' X ∧ PA env top M0 Mh Mp k j R' X ∧
      MBuf env Mp X (R' .x21) (8 * (R' .x22).toNat) ∧ MBuf env Mp X (R' .x27) (32 * (R' .x19).toNat)) ∧
      BcW env M0 (top + 18446744073709551288#64) ∧
      DB env words s (X.getMem (top + 18446744073709551272#64)) (X.getMem (top + 18446744073709551280#64)) X ∧
      q.phases + 1 + k = (X.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + j = (R' .x20).toNat := by
  obtain ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ := hRd
  have hlt := lt_of_ne' hRd22 hc1
  have hlay := env.layout
  have hM := hF.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have ht : 416 ≤ top.toNat := by omega
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eq : (R .x24 + R .x10 + 8#64).toNat = (R .x24).toNat + 8 * (R .x22).toNat + 8 := by
    rw [toNat_add_ofNat (by rw [BitVec.toNat_add, hRd10]; omega), BitVec.toNat_add, hRd10]; omega
  have el := left_toNat (R .x25) (R .x22) hlt
  obtain ⟨hM1, hn1⟩ := hM.slot slots (F := 416) (a := top + 18446744073709551272#64)
    (v := R .x24 + R .x10 + 8#64) hlim (by omega) (by omega)
  obtain ⟨hM2, hn2⟩ := hM1.slot slots (F := 416) (a := top + 18446744073709551280#64)
    (v := R .x25 + (R .x22 ^^^ 18446744073709551615#64)) hlim (by omega) (by omega)
  have hnS : env.next (LeMem top R M) = env.next M := hn2.trans hn1
  obtain ⟨hMX, rd⟩ := hM2.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := res_out hlim htop ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hcode hst
  have hG : MainT.Grow env M X := by
    refine MainT.Grow.trans ?_ (grow_call hf (by rw [hnS]; exact hnxM)
      fun a ha => by have := res_out hlim htop ha; omega)
    exact ((MainT.Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM (by omega)
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := Tactic.ne_of_toNat (by omega)
  have g272 : X.getMem (top + 18446744073709551272#64) = R .x24 + R .x10 + 8#64 := by
    rw [rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega,
      MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
  have g280 : X.getMem (top + 18446744073709551280#64) = R .x25 + (R .x22 ^^^ 18446744073709551615#64) := by
    rw [rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega, MachineState.getMem_setMem_eq]
  have hRB : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) X :=
    readerB_of (q := R .x24 + R .x10 + 8#64) (l := R .x25 + (R .x22 ^^^ 18446744073709551615#64))
      (by omega) (by omega) (by omega) g272
      (by rw [show top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 by
        rw [BitVec.add_assoc]; rfl]; exact g280)
      (by omega) (by omega) (by rw [el]; omega)
      (by have := hF.2.2.2.2.2.2; have := hF.2.2.2.2.1.1; omega)
  have hk : ∀ a : Word, (top.toNat - 400 ≤ a.toNat ∧ a.toNat < top.toNat - 344) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 264) → X.getMem a = M.getMem a := fun a ha => by
    rw [rd a (by omega) fun ho => by have := res_out hlim htop ho; omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have g240 : X.getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) :=
    hk _ (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  obtain ⟨hFr, hPA⟩ := keep hlim hF hP hMX hRB (fun B hB _ => hB.trans hG) hG.1 hk (r2.trans hF.1.symm) r8 r9 r20
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have hb := mbuf_ta (Mp := Mp) (by rw [hnS]; exact hnp) (hpost htag)
  rw [taPtr_res, ← r27, ← r19] at hb
  exact ⟨M0, Mh, Mp, ⟨hFr, hPA, by rw [r21, r22]; exact hB.grow hG.1, hb⟩, hBc, by rw [g272, g280]; exact hDB,
    by rw [g240]; exact hph, by rw [r20]; exact hpa⟩

/-- **No sibling**: `IPsB` from `lePostB`'s facts with the count `0`, the decoder's step to the paths' loop. -/
theorem lePsB {words : List Word} {k j : Nat} {R : Reg → Word} {X : MachineState} {q : Loop} {idx : Nat}
    {leaf : List K} {w : Word}
    (H : ∃ M0 Mh Mp, (Fr env ret top regs m M0 R X ∧ PA env top M0 Mh Mp k j R X ∧
      MBuf env Mp X (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp X (R .x27) (32 * (R .x19).toNat)) ∧
      BcW env M0 (top + 18446744073709551288#64) ∧
      DB env words (.sib q idx leaf w.toNat []) (X.getMem (top + 18446744073709551272#64))
        (X.getMem (top + 18446744073709551280#64)) X ∧
      q.phases + 1 + k = (X.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + j = (R .x20).toNat)
    (hw : w = 0#64) : IPsB words k j env ret top regs m R X := by
  obtain ⟨M0, Mh, Mp, hA, hBc, hDB, hph, hpa⟩ := H
  rw [hw] at hDB
  exact ⟨M0, Mh, Mp, hA, hBc, _, spa_sib0 hDB, hph, hpa⟩

/-- **Siblings**: `ISbAB` from `lePostB`'s facts with the count not `0`, the counter and the destination set. -/
theorem leSbB {words : List Word} {k j : Nat} {R : Reg → Word} {X : MachineState} {q : Loop} {idx : Nat}
    {leaf : List K} {w : Word}
    (H : ∃ M0 Mh Mp, (Fr env ret top regs m M0 R X ∧ PA env top M0 Mh Mp k j R X ∧
      MBuf env Mp X (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp X (R .x27) (32 * (R .x19).toNat)) ∧
      BcW env M0 (top + 18446744073709551288#64) ∧
      DB env words (.sib q idx leaf w.toNat []) (X.getMem (top + 18446744073709551272#64))
        (X.getMem (top + 18446744073709551280#64)) X ∧
      q.phases + 1 + k = (X.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + j = (R .x20).toNat)
    (hw : ¬w = 0#64) (h19 : R .x19 = w) (h24 : R .x24 = R .x19) (h26 : R .x26 = R .x27) :
    ISbAB words k j env ret top regs m R X := by
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hS⟩, hBc, hDB, hph, hpa⟩ := H
  refine ⟨(R .x19).toNat, M0, Mh, Mp, ⟨hF, hP, hB, hS, by rw [h24], by rw [h24, h19]; exact hw, Nat.le_refl _,
    by rw [h26]⟩, hBc, q, idx, leaf, [], by rw [h19]; exact hDB, hph, hpa⟩

/-- **`SLeB`**: from `ILeB k i`, `ISbAB k i` or `IPsB k i`; the aborts refuted. -/
theorem sLeB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : SLeB env words p i need := by
  intro k j Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gSb : Goes env p i Q ret top rest regs m 438 (ISbAB words k j) := houts (438, ISbAB words k j) (by simp)
  have gPs : Goes env p i Q ret top rest regs m 308 (IPsB words k j) := houts (308, IPsB words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, hBc, q, idx, ⟨pos, hD, hbud⟩, hph, hpa⟩ := hI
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
  -- the decoder: the leaf's words, then the siblings' count
  have hdec := hC.2.2.1
  have hneed := Tracks.need_le hD.2.2.2.2 hdec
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
  have howe := Tracks.owe_le hD2.2.2.2.2 hdec
  rw [List.length_drop] at hsl howe
  simp only [owe] at hbud howe
  have hwl := hC.2.1
  unfold maxInputWords at hwl
  have hTb := Tb_val
  have hcode : M.code = m.code := hM.2.1
  clear hC hdec hD hD1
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
  · exact gPs _ _ (lePsB (lePostB hlim htop hal hF hP hB ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ hBc hDBn hph hpa hc_1
      hret1_14 hret1_15 hret1_20 hret1_16 hret1_18 rfl rfl rfl rfl rfl rfl rfl rfl) hc)
  · exact gSb _ _ (leSbB (lePostB hlim htop hal hF hP hB ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ hBc hDBn hph hpa hc_1
      hret1_14 hret1_15 hret1_20 hret1_16 hret1_18 rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl rfl)

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sLeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sLeB
