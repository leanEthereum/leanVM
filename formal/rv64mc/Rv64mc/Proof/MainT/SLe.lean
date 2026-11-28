/-
  Rv64mc.Proof.MainT.SLe

  `main`'s part `SLe` (template labels 198 to 218): the leaf copied, the siblings' count read past it (unless no word
  is left, `halt`), the reader stored back (`LeMem`), the siblings' buffer by the guest crate's `try_allocate_in`
  (`Err` to `handle_error`), then `IPs` for no siblings or `ISbA` at the siblings loop's entry. The call is through
  `try_allocate_in`'s total contract (`TryAllocRv64SpecT`), a hypothesis; the new reader is `ReaderB` (`readerB_of`)
  and `Fr`, `PA` are kept by `keep`.

  ## Main definitions

  * `LeMem`

  ## Main results

  * `left_toNat`, `lt_of_ne'`, `le_post`, `isb_of`, `sLe`
-/

import Rv64mc.Proof.MainT.SPa
import Rv64mc.Proof.MainT.S14

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- The words left past the siblings' count, `l + !n`, as a number. -/
theorem left_toNat (l n : Word) (h : n.toNat < l.toNat) :
    (l + (n ^^^ 18446744073709551615#64)).toNat = l.toNat - n.toNat - 1 := by
  have e : n ^^^ 18446744073709551615#64 = ~~~n := by
    rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
  rw [e, BitVec.toNat_add, BitVec.toNat_not]; omega

/-- A word at most another and not equal to it is below it. -/
theorem lt_of_ne' {a b : Word} (h : a.toNat ≤ b.toNat) (hne : ¬b = a) : a.toNat < b.toNat :=
  Nat.lt_of_le_of_ne h fun e => hne (BitVec.eq_of_toNat_eq e.symm)

/-- The memory once the reader's two words are stored at labels 204 and 205: past the leaf and the siblings' count. -/
abbrev LeMem (top : Word) (R : Reg → Word) (M : MachineState) : MachineState :=
  (M.setMem (top + 18446744073709551272#64) (R .x24 + R .x10 + 8#64)).setMem (top + 18446744073709551280#64)
    (R .x25 + (R .x22 ^^^ 18446744073709551615#64))

/-- **`IPs` after the siblings' `try_allocate_in`** at label 211. -/
theorem le_post {k j : Nat} {R R' : Reg → Word} {M X : MachineState} {s : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (h : ILe k j env ret top regs m R M) (hc1 : ¬R .x25 = R .x22)
    (hf : env.Frame (top + 18446744073709551200#64) (InRange (top + 18446744073709551432#64) tryAllocBytes)
      (LeMem top R M) X)
    (hst : env.Static X) (hcode : X.code = (LeMem top R M).code)
    (hpost : X.getMem (top + 18446744073709551432#64) = 0#64 →
      s.toNat * (32#64).toNat < 2 ^ 63 ∧
      ((s.toNat * (32#64).toNat = 0 ∧ X.getMem (taCapAt (top + 18446744073709551432#64)) = 0#64 ∧
        X.getMem (taPtrAt (top + 18446744073709551432#64)) = 1#64) ∨
      (s.toNat * (32#64).toNat ≠ 0 ∧ X.getMem (taCapAt (top + 18446744073709551432#64)) = s ∧
        env.Fresh (LeMem top R M) X (X.getMem (taPtrAt (top + 18446744073709551432#64))) (s.toNat * (32#64).toNat) ∧
        (X.getMem (taPtrAt (top + 18446744073709551432#64))).toNat % 8 = 0)))
    (htag : X.getMem (top + 18446744073709551432#64) = 0#64)
    (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8) (r9 : R' .x9 = R .x9)
    (r20 : R' .x20 = R .x20) (r21 : R' .x21 = R .x21) (r22 : R' .x22 = R .x22) (r19 : R' .x19 = s)
    (r27 : R' .x27 = X.getMem (top + 18446744073709551448#64)) :
    IPs k j env ret top regs m R' X := by
  obtain ⟨M0, Mh, Mp, hF, hP, hB, hRd⟩ := h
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
  have hG : Grow env M X := by
    refine Grow.trans ?_ (grow_call hf (by rw [hnS]; exact hnxM)
      fun a ha => by have := res_out hlim htop ha; omega)
    exact ((Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM (by omega)
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := Tactic.ne_of_toNat (by omega)
  have hRB : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) X :=
    readerB_of (q := R .x24 + R .x10 + 8#64) (l := R .x25 + (R .x22 ^^^ 18446744073709551615#64))
      (by omega) (by omega) (by omega)
      (by rw [rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega,
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [show top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 by rw [BitVec.add_assoc]; rfl,
        rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega, MachineState.getMem_setMem_eq])
      (by omega) (by omega) (by rw [el]; omega)
      (by have := hF.2.2.2.2.2.2; have := hF.2.2.2.2.1.1; omega)
  have hk : ∀ a : Word, (top.toNat - 400 ≤ a.toNat ∧ a.toNat < top.toNat - 344) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 264) → X.getMem a = M.getMem a := fun a ha => by
    rw [rd a (by omega) fun ho => by have := res_out hlim htop ho; omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  obtain ⟨hFr, hPA⟩ := keep hlim hF hP hMX hRB (fun B hB _ => hB.trans hG) hG.1 hk (r2.trans hF.1.symm) r8 r9 r20
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have hb := mbuf_ta (Mp := Mp) (by rw [hnS]; exact hnp) (hpost htag)
  rw [taPtr_res, ← r27, ← r19] at hb
  exact ⟨M0, Mh, Mp, hFr, hPA, by rw [r21, r22]; exact hB.grow hG.1, hb⟩

/-- **`ISbA` at the siblings loop's entry** from `IPs` with siblings. -/
theorem isb_of {k j : Nat} {R : Reg → Word} {M : MachineState} (h : IPs k j env ret top regs m R M)
    (h19 : ¬R .x19 = 0#64) (h24 : R .x24 = R .x19) (h26 : R .x26 = R .x27) :
    ISbA k j env ret top regs m R M := by
  obtain ⟨M0, Mh, Mp, hF, hP, hB, hS⟩ := h
  exact ⟨(R .x19).toNat, M0, Mh, Mp, hF, hP, hB, hS, by rw [h24], by rw [h24]; exact h19, Nat.le_refl _,
    by rw [h26]⟩

/-- **`SLe`**: from `ILe k i`, `ISbA k i` or `IPs k i`, or the abort. -/
theorem sLe (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 416 + needT ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needT)
    (herr : Aborts env p L.handleError.idx 0) (hhalt : Aborts env p L.halt.idx 0) :
    SLe env p i need := by
  intro k j Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gSb : Goes env p i Q ret top rest regs m 438 (ISbA k j) := houts (438, ISbA k j) (by simp)
  have gPs : Goes env p i Q ret top rest regs m 308 (IPs k j) := houts (308, IPs k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts hC
  have hI0 := hI
  obtain ⟨M0, Mh, Mp, hF, hP, hB, hRd⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  obtain ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ := hRd
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  clear hF hP hB
  rv_introT hR
  rv_symT hp stop [438, 308] with [hL, hlim] using [hhalt, herr, hta]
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
  · exact hret2_14.2.1
  · exact gPs _ _ (le_post hlim htop hal hI0 hc_1 hret2_14 hret2_15 hret2_18 hret2_16 hc_2
      rfl rfl rfl rfl rfl rfl rfl rfl)
  · exact gSb _ _ (isb_of (le_post hlim htop hal hI0 hc_1 hret2_14 hret2_15 hret2_18 hret2_16 hc_2
      rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl)

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sLe
