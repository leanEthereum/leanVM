/-
  Rv64mc.Proof.Bus.GkrT.ValuesOk

  The values' first part in `verify_gkr_grand_products` (instructions 287 to 351 or 378): `grinding_bits`,
  `grind_check` (`gch_sealed`, which adds `HKeep` to `gc_sealed`), `samples` into `sp + 0xe0` (`sa_sealed`), the shunt
  over `multilinear_eval` set up at `sp + 0xb8` and its first `next` (`se_sealed`), then no values (the residual
  checked, `TInv` at 378) or `alloc(64)`, the first value stored and the shunt moved to `sp + 0x88` (`VInv` at 351).

  ## Main definitions

  * `TInv`: the values collected; `VInv`: the values' loop head; `TrhPost`

  ## Main results

  * `sh43`, `gch_sealed`, `fk_se`, `fk00`, `fk_sa`
  * `va_ok`
-/

import Rv64mc.Proof.Bus.GkrT.Values

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

/-- The values collected (instruction 378): the registers, `BaseM`, the allocation bound, the step, the challenges'
    words (pointer at `sp + 0x58`, length `x25`), the samples' header at `sp + 0xe0`, the values `(x21, x24, x23)`,
    each `VecOk`. -/
def TInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) ∧
    VecOk env M (M.getMem (top + 18446744073709551296#64)) (M.getMem (top + 18446744073709551288#64)) (R .x25) ∧
    VecOk env M (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64))
      (M.getMem (top + 18446744073709551440#64)) ∧ VecOk env M (R .x21) (R .x24) (R .x23)

/-- The values' loop head (instruction 351), `t + 1` values collected: the registers (`x20 = 16 t`, `x23 = t + 1`),
    `BaseM`, the frame words `TInv` reads, the shunt at `sp + 0x88` (cursor `q + 24 (t + 1)`, end `q + 24 k`, the
    samples' header, the residual), the children's `Blk` and `ChOk`, the values' header `(4, x21, t + 1)` at
    `sp + 0x108` with its block `Blk` of `64` bytes after the children's. -/
def VInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat) (q : Word)
    (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ R .x20 = BitVec.ofNat 64 (16 * t) ∧
    R .x23 = BitVec.ofNat 64 (t + 1) ∧ t + 1 ≤ k ∧ k ≤ 3 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) ∧
    VecOk env M (M.getMem (top + 18446744073709551296#64)) (M.getMem (top + 18446744073709551288#64)) (R .x25) ∧
    VecOk env M (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64))
      (M.getMem (top + 18446744073709551440#64)) ∧
    M.getMem (top + 18446744073709551336#64) = q + BitVec.ofNat 64 (24 * (t + 1)) ∧
    M.getMem (top + 18446744073709551344#64) = q + BitVec.ofNat 64 (24 * k) ∧
    M.getMem (top + 18446744073709551352#64) = top + 18446744073709551424#64 ∧
    M.getMem (top + 18446744073709551360#64) = top + 18446744073709551448#64 ∧
    Blk env m M q 96 ∧ ChOk env M q k ∧ M.getMem (top + 18446744073709551464#64) = 4#64 ∧
    M.getMem (top + 18446744073709551472#64) = R .x21 ∧ M.getMem (top + 18446744073709551480#64) = R .x23 ∧
    Blk env m M (R .x21) 64 ∧ q.toNat + 96 ≤ (R .x21).toNat

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- Frame reads in `va_ok` back to its entry memory, through the shunt's `next` (`f4`), the stores, `samples`
    (`f3`), `grind_check` (`f2`) and `grinding_bits` (`keep1_1`). -/
local macro "frd" : tactic => `(tactic| ((try simp (disch := decide) only [fk_se f4 hlim]) <;> rdf <;>
  try simp (disch := decide) only [fk_sa f3 hlim, fk00 f2 hlim, kp_above keep1_1 hlim]))

/-- `24 k` as the code computes it, `(k << 4) + (k << 3)`. -/
theorem sh43 (k : Nat) : BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- After a transcript call, sealed, with the function's heap kept: `TrPost` and `HKeep`. -/
@[irreducible] def TrhPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top 0 0 M' m' ∧ HKeep env m M' m'

/-- **`grind_check`'s contract at its call**, from `GcPre` to `TrhPost`. -/
theorem gch_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : Transcript.GrindCheckT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    HoldsT env p j needG (GcPre env ret top regs m) (TrhPost env ret top regs m) GrindCheck.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono (gc_sealed (ret := ret) hgc hO hlim) (fun _ _ _ _ h => h)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  have he := hpre.1.1
  have hcp := hpre.1.2.2.2.2.1
  unfold GcPre at hcp
  obtain ⟨e2, e10, hB⟩ := hcp
  have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
  subst e2'
  unfold TrPost at hP
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  unfold TrhPost
  exact ⟨hP.1, hP.2, hkeep_of hO hB hlim hf fun a h => .inr (by unfold GrindCheck.Out at h; rwa [e10] at h)⟩

/-- **A frame word kept by the shunt's `next` over the children**: `top + c` outside the slot `top + s`, the cursor's
    word `top + h` and the residual, each by `decide` on the literals. -/
theorem fk_se {M' m' : MachineState} {s h c : Word} (hf : FKeepP top (SeOut top (top + s) (top + h)) M' m')
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hs1 : 18446744073709551200 ≤ s.toNat)
    (hh1 : 18446744073709551200 ≤ h.toNat) (hc1 : 18446744073709551200 ≤ c.toNat)
    (hd : (c.toNat + 8 ≤ s.toNat ∨ s.toNat + 24 ≤ c.toNat) ∧ c.toNat ≠ h.toNat ∧
      (c.toNat + 8 ≤ 18446744073709551448 ∨ 18446744073709551464 ≤ c.toNat)) :
    m'.getMem (top + c) = M'.getMem (top + c) := by
  have := c.isLt
  have := s.isLt
  have := h.isLt
  have ec : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have es : (top + s).toNat = top.toNat - (2 ^ 64 - s.toNat) := by rw [BitVec.toNat_add]; omega
  have eh : (top + h).toNat = top.toNat - (2 ^ 64 - h.toNat) := by rw [BitVec.toNat_add]; omega
  refine hf _ (by omega) (by omega) fun hP => ?_
  unfold SeOut at hP
  rw [ec, es, eh] at hP
  omega

/-- A frame word kept by `FKeep top 0 0`. -/
theorem fk00 {M' m' : MachineState} {c : Word} (hf : FKeep top 0 0 M' m')
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) :
    m'.getMem (top + c) = M'.getMem (top + c) := by
  have := c.isLt
  have ec : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact hf.hi (by omega) (Nat.zero_le _) (by omega)

/-- A frame word kept by `samples`' `FKeep`, outside its slot. -/
theorem fk_sa {M' m' : MachineState} {c : Word} (hf : FKeep top (top.toNat - 192) (top.toNat - 168) M' m')
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat)
    (hd : c.toNat + 8 ≤ 18446744073709551424 ∨ 18446744073709551448 ≤ c.toNat) :
    m'.getMem (top + c) = M'.getMem (top + c) := by
  have := c.isLt
  have ec : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact hf _ (by omega) (by omega) (by omega)

set_option rv_sym.heap true in
/-- **The values' first part** (instruction 287): the grind, the samples, the shunt over `multilinear_eval` set up
    and its first `next`, to no values (378), the values' loop (351) with the first, or an error's stores. -/
theorem va_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩)
    (hV : ∀ q R M, VInv env ret top regs m layer k q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 702, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, h23, h24, hk3, hB, h30, h68, hVc, hBl, hCh⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gch_sealed (ret := ret) hgc hC.tO hlim
  have hsa' := sa_sealed (ret := ret) hsa hC.tO hlim hW.top_le h16
  have hse' := se_sealed (ret := ret) hse hC.tO hlim hW.top_le h16 hW.next_ge (S := top + 18446744073709551336#64)
    (H := top + 18446744073709551384#64) 136 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (R .x20) k 0
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x24 = BitVec.ofNat 64 k <<< 4 :=
    ⟨h2, h8, h9, h18, h19, h23, h24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have e4 := sh4 hk3
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hBl hCh)))))
  clear hB h2 h8 h9 h18 h19 h23 h24 h30 h68 hVc hBl hCh
  rv_introT hR
  rv_symT hp stop [840, 870, 756, 702] with [hL, hlim] using [hgb, hgc', hsa', hse', hac, hhe]
  all_goals obtain ⟨b1, k1⟩ := base_none hX.down.1 hlim hret1_14 hret1_17 hret1_15 keep1_1
  · unfold GcPre; exact ⟨rfl, rfl, b1⟩
  · unfold TrhPost at hret2_16
    exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 840 (by omega) _ _ ⟨rfl, rfl, hret2_16.1⟩
  · unfold TrhPost at hret2_16; unfold SaPre; exact ⟨rfl, rfl, rfl, hret2_16.1⟩
  all_goals
    unfold TrhPost at hret2_16
    obtain ⟨b2, f2, kh2⟩ := hret2_16
    unfold SaPost at hret3_16
    obtain ⟨b3, f3, kh3, vy⟩ := hret3_16
    obtain ⟨-, h30, h68, hVc, hBl, hCh⟩ := hX.down
    have hq1 := chOk_hk (fun a _ h2 => keep1_2 a (.inl h2)) hret1_14.1 hk3 hBl hCh
    have hq2 := chOk_hk kh2 hret2_14.1 hk3 hq1.1 hq1.2
    have hq3 := chOk_hk kh3 hret3_14.1 hk3 hq2.1 hq2.2
    have hn3 : (env.next M).toNat ≤ (env.next m3).toNat := by
      have := hret1_14.1; have := hret2_14.1; have := hret3_14.1; omega
  · unfold SePre
    refine ⟨rfl, rfl, rfl, by rdf; simp, by rdf; rw [sh43], by rdf, by rdf, ?_, ?_, ?_, Nat.zero_le _, hk3,
      by bmf; exact b3⟩
    · rdf; exact vy.mono (by nxf; exact le_refl _)
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2
  all_goals
    unfold SePost at hret4_16
    obtain ⟨b4, f4, kh4, hnone, hsome⟩ := hret4_16
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := by
      have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 870 (by omega) _ _ ⟨rfl, rfl, b4⟩
  · refine hT _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, b4, by frd; exact h30, by frd; exact h68, ?_, ?_,
      ⟨.inl rfl, Nat.zero_le _, show (0#64 : Word).toNat * 16 < 2 ^ 63 by decide⟩⟩
    · frd; exact hVc.mono hn4
    · frd; exact vy.mono (by have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega)
  · have hk0 : k ≠ 0 := fun h => hc_2 (hnone (by omega))
    have hcur := hsome (by omega)
    obtain ⟨b5, -⟩ := base_none b4 hlim hret5_14 hret5_19 hret5_15 keep5_1
    have hQ : (r5 .x10).toNat + 64 ≤ env.heapEnd.toNat := by
      have := hret5_14.2.1; simp only [BitVec.toNat_ofNat] at hret5_18; omega
    have hQw : (r5 .x10).toNat + 64 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    simp only [BitVec.toNat_ofNat] at hret5_18
    have hq : BQ env ret top regs m (r5 .x10) 64 m5 := ⟨b5, by omega, by omega⟩
    have hq4 := chOk_hk kh4 hret4_14.1 hk3
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1)
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2)
    have hB4 := hq4.1.resolve_left hk0
    have hn5 : (env.next m4).toNat ≤ (env.next m5).toNat := hret5_14.1
    refine hV (R .x20) _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by omega, hk3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ⟨show _ ≤ (r5 .x10).toNat by omega, ?_, hret5_17⟩,
      show _ ≤ (r5 .x10).toNat by have := hB4.2.1; omega⟩
    · refine bq_base (q := r5 .x10) (n := 64) ?_
      iterate 7 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h30
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h68
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact hVc.mono (by nxq; omega)
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact vy.mono (by nxq; have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega)
    · rdq; exact hcur
    · rdq; frd; rw [sh43]
    · rdq; frd
    · rdq; frd
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).1.resolve_left hk0
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).2
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · rdq
    · rdq; rfl
    · rdq; rfl
    · show (r5 .x10).toNat + 64 ≤ _
      nxq; omega

end Rv64mc.Proof.Bus.GkrT
