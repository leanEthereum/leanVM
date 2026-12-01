/-
  Rv64mc.Proof.Bus.GkrT.ValuesLoop

  The values' loop in `verify_gkr_grand_products` (instructions 351 to 378): the shunt's `next` over the children
  (`se_sealed`, slot `sp + 0x120`, shunt `sp + 0x88`), then at the end the residual and niche checks to `TInv`, or
  the value pushed into the 64-byte block and back (`vl_loop`, measure `k - (t + 1)`); the capacity `4` is never
  reached, so `reserve`'s branch is refuted. `val_ok` assembles the values' part from instruction 287 with `va_ok`.

  ## Main results

  * `vl_loop`, `val_ok`
-/

import Rv64mc.Proof.Bus.GkrT.ValuesOk

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- Reads in the frame through stores into the frame and into the values' block `x21` (`hQ`), offsets by `omega`. -/
local macro "rdv" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := first | decide | omega) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off,
    rd_qf hQ hlim, rd_qf0 hQ hlim]))

set_option rv_sym.heap true in
/-- **The values' loop** (instruction 351), `t + 1` values collected: the shunt's `next`, then the end (through 373,
    to `TInv` at 378 or an error's stores) or the value pushed at `16 (t + 1)` and back with `t + 1`; the capacity
    `4` is never reached (`reserve`'s branch refuted). The measure is `k - (t + 1)`. -/
theorem vl_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 416 + needE ≤ need)
    (hse : Multilinear.ShuntEvalT.specT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (k : Nat) (q : Word)
    (hT : ∀ R M, TInv env ret top regs m layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ t, t + 1 + d = k ∧ VInv env ret top regs m layer k q t R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 702, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨t, htd, hI⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h20, h23, htk, hk3, hB, h30, h68, hVc, hVy, hs0, hs1, hs2, hs3, hBq, hCh,
    hv0, hv1, hv2, hBv, hqv⟩ := hI
  have hse' := se_sealed (ret := ret) hse hC.tO hlim hW.top_le h16 hW.next_ge (S := top + 18446744073709551488#64)
    (H := top + 18446744073709551336#64) 288 136 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) q k (t + 1)
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = BitVec.ofNat 64 (16 * t) ∧ R .x23 = BitVec.ofNat 64 (t + 1) :=
    ⟨h2, h8, h9, h18, h19, h20, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hb0 : 268435456 ≤ (R .x21).toNat := by have := hW.next_ge; have := hBv.1; omega
  have hhe := hW.heapEnd_le
  have e16 : (R .x21 + BitVec.ofNat 64 (16 * t) + 16#64).toNat = (R .x21).toNat + 16 * t + 16 := by
    have := hBv.2.1; rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e24 : (R .x21 + BitVec.ofNat 64 (16 * t) + 24#64).toNat = (R .x21).toNat + 16 * t + 24 := by
    have := hBv.2.1; rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hVy (And.intro hs0
    (And.intro hs1 (And.intro hs2 (And.intro hs3 (And.intro hBq (And.intro hCh (And.intro hv0 (And.intro hv1
    (And.intro hv2 (And.intro hBv hqv)))))))))))))))
  clear hB h2 h8 h9 h18 h19 h20 h23 h30 h68 hVc hVy hs0 hs1 hs2 hs3 hBq hCh hv0 hv1 hv2 hBv hqv
  rv_introT hR
  rv_symT hp stop [702, 756, 870, 872, 722] with [hL, hlim] using [hse']
  · obtain ⟨hB, -, -, -, hVy, hs0, hs1, hs2, hs3, hBq, hCh, -⟩ := hX.down
    unfold SePre
    refine ⟨rfl, rfl, rfl, hs0, ?_, ?_, ?_, hVy, .inr hBq, hCh, htk, hk3, hB⟩
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs1
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs2
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs3
  all_goals
    unfold SePost at hret1_16
    obtain ⟨b1, f1, kh1, hnone, hsome⟩ := hret1_16
    obtain ⟨-, h30, h68, hVc, hVy, hs0, hs1, hs2, hs3, hBq, hCh, hv0, hv1, hv2, hBv, hqv⟩ := hX.down
    have hn1 := hret1_14.1
    have r4 : MachineState.getMem m1 (top + 18446744073709551464#64) = 4#64 := by
      rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hv0
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 870 (by omega) _ _ ⟨rfl, rfl, b1⟩
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 872 (by omega) _ _ ⟨rfl, rfl, b1⟩
  · refine hT _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, b1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h30
    · rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h68
    · simp (disch := decide) only [fk_se f1 hlim]; exact hVc.mono hn1
    · simp (disch := decide) only [fk_se f1 hlim]; exact hVy.mono hn1
    · show VecOk env m1 (MachineState.getMem m1 _) (MachineState.getMem m1 _) _
      rw [r4, fk_se f1 hlim (by decide) (by decide) (by decide) (by decide), hv1]
      refine ⟨.inr ⟨by have := hW.next_ge; have := hBv.1; omega, ?_, hBv.2.2⟩,
        show (BitVec.ofNat 64 (t + 1)).toNat ≤ (4#64 : Word).toNat by simp only [BitVec.toNat_ofNat]; omega, by decide⟩
      unfold Env.Live; have := hBv.2.1; simp only [BitVec.toNat_ofNat]; omega
  · have hne : t + 1 ≠ k := fun h => hc_1 (hnone h)
    have hcur := hsome hne
    rv_symT hp stop [702] with [hlim]
    have ht1 : t ≤ 1 := by omega
    have hQ : (R .x21).toNat + 64 ≤ env.heapEnd.toNat := by have := hBv.2.1; omega
    have hQw : (R .x21).toNat + 64 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    have a16 : R .x21 + BitVec.ofNat 64 (16 * t) + 16#64 = R .x21 + BitVec.ofNat 64 (16 * t + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have a24 : R .x21 + BitVec.ofNat 64 (16 * t) + 24#64 = R .x21 + BitVec.ofNat 64 (16 * t + 24) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have x20 : BitVec.ofNat 64 (16 * t) + 16#64 = BitVec.ofNat 64 (16 * (t + 1)) := by
      rw [← BitVec.ofNat_add, show 16 * t + 16 = 16 * (t + 1) by omega]
    have x23 : BitVec.ofNat 64 (t + 1) + 1#64 = BitVec.ofNat 64 (t + 1 + 1) := by rw [← BitVec.ofNat_add]
    rw [a16, a24]
    have hq : BQ env ret top regs m (R .x21) 64 m1 := ⟨b1, hBv.1, by have := hBv.2.1; omega⟩
    have hnX : env.next (((m1.setMem (R .x21 + BitVec.ofNat 64 (16 * t + 16)) (m1.getMem (top +
        18446744073709551496#64))).setMem (R .x21 + BitVec.ofNat 64 (16 * t + 24)) (m1.getMem (top +
        18446744073709551504#64))).setMem (top + 18446744073709551480#64) (BitVec.ofNat 64 (t + 1) + 1#64)) =
        env.next m1 := by
      rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega)]
    refine ih (d - 1) _ _ (by omega) ⟨t + 1, by omega, rfl, rfl, rfl, hl0, rfl, rfl, x20, x23, by omega, hk3, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hBq.1, by rw [hnX]; have := hBq.2.1; omega, hBq.2.2⟩, ?_, ?_, ?_, ?_,
      ⟨hBv.1, show (R .x21).toNat + 64 ≤ _ by rw [hnX]; have := hBv.2.1; omega, hBv.2.2⟩, hqv⟩
    · refine bq_base (q := R .x21) (n := 64) ?_
      refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim (16 * t + 24) (by omega) ?_
      refine bq_fresh hC.tO hlim (16 * t + 16) (by omega) ?_
      exact hq
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h30
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h68
    · rdv; simp (disch := decide) only [fk_se f1 hlim]; exact hVc.mono (by rw [hnX]; exact hn1)
    · rdv; simp (disch := decide) only [fk_se f1 hlim]; exact hVy.mono (by rw [hnX]; exact hn1)
    · rdv; exact hcur
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hs1
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hs2
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hs3
    · refine (hCh.keep (fun j hj o ho _ => ?_) (by rw [hnX]; exact hn1))
      have hqj : (q + BitVec.ofNat 64 (24 * j + o)).toNat = q.toNat + (24 * j + o) := by
        have := hBq.2.1; rw [toNat_add_ofNat (by omega)]
      have ha : (q + BitVec.ofNat 64 (24 * j + o)).toNat < env.heapEnd.toNat := by have := hBq.2.1; omega
      have b16 : (R .x21 + BitVec.ofNat 64 (16 * t + 16)).toNat = (R .x21).toNat + (16 * t + 16) :=
        toNat_add_ofNat (by omega)
      have b24 : (R .x21 + BitVec.ofNat 64 (16 * t + 24)).toNat = (R .x21).toNat + (16 * t + 24) :=
        toNat_add_ofNat (by omega)
      rw [rd_lo ha hlim (by decide), rd_set (by rw [hqj, b24]; omega), rd_set (by rw [hqj, b16]; omega),
        kh1 _ (by have := hBq.1; omega)
        (by have := hBq.2.1; omega)]
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hv0
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hv1
    · rdv; rfl
  · exfalso
    rw [r4] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- **The values' part** (instructions 287 to 378): from the products checked to the values collected (`TInv`), or
    an error's stores. -/
theorem val_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needE needA needH : Nat} (hnB : 416 + needB ≤ need)
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnE : 416 + needE ≤ need) (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS)
    (hse : Multilinear.ShuntEvalT.specT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (k : Nat)
    (hT : ∀ R M, TInv env ret top regs m layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩ :=
  va_ok env p i L hp hL hnB hnG hnS hnE hnA hnH hgb hgc hsa hse hal hhe hstop hstk h16 hW hC hfin layer k hT
    fun q R M h => vl_loop env p i L hp hL hnE hse hstop hstk h16 hW hC hfin layer k q hT (k - 1) R M
      ⟨0, by have := h.2.2.2.2.2.2.2.2.1; omega, h⟩

end Rv64mc.Proof.Bus.GkrT
