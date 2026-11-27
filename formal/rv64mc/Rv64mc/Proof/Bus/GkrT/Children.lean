/-
  Rv64mc.Proof.Bus.GkrT.Children

  The layer's children in `verify_gkr_grand_products` (instructions 123 to 202): the shunt over `next_scalars` set up
  in the frame, its first `next` (`ss_sealed`), then `None` (no children) or `alloc(96)` and the first child's header
  stored, and the collecting loop (`ch_loop`, from instruction 181, `k` children collected; the start word is `k`,
  the measure `3 - k`), to its end (`DInv`). The buffer's capacity `4` is never reached (at most three children), so
  `do_reserve_and_handle`'s branch is refuted.

  ## Main definitions

  * `Core`, `Blk`, `ChOk`, `CInv`, `DInv`

  ## Main results

  * `c1_ok`, `ch_loop`
-/

import Rv64mc.Proof.Bus.GkrT.Shunt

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

set_option hygiene false in
/-- `BQ` across a chain of stores into the frame below the slots or into the block. -/
local macro "bmq" : tactic => `(tactic| repeat (first
  | refine bq_slot hC.tO hlim (by decide) (by decide) ?_
  | refine bq_fresh hC.tO hlim _ (by decide) ?_
  | refine bq_fresh0 hC.tO hlim (by decide) ?_))

/-- What the layer's parts keep after `sumcheck`: `BaseM`, the allocation bound at `sp + 0x30`, the step at
    `sp + 0x68`, the challenges `(sp + 0x60, x21, x25)` a vector's words. -/
def Core (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) ∧
    VecOk env M (M.getMem (top + 18446744073709551296#64)) (R .x21) (R .x25)

/-- A block of `n` bytes at `q` the function allocated, 8-byte aligned. -/
def Blk (env : Env) (m M : MachineState) (q : Word) (n : Nat) : Prop :=
  (env.next m).toNat ≤ q.toNat ∧ q.toNat + n ≤ (env.next M).toNat ∧ q.toNat % 8 = 0

/-- The first `k` children's headers at `q` (24 bytes each): each a vector's words. -/
def ChOk (env : Env) (M : MachineState) (q : Word) (k : Nat) : Prop :=
  ∀ j : Nat, j < k → VecOk env M (M.getMem (q + BitVec.ofNat 64 (24 * j)))
    (M.getMem (q + BitVec.ofNat 64 (24 * j + 8))) (M.getMem (q + BitVec.ofNat 64 (24 * j + 16)))

/-- The children's loop head (instruction 181), `k` collected: the registers (`x23 = k`, `x20 = 24 k`, the buffer
    `x24`), `Core`, the header `(4, x24, k)` at `sp + 0xe0`, the shunt at `sp + 0x88` (the transcript, the size
    word's address, the start `k`, the end `3`, the residual's address), the buffer `Blk` of `96` bytes, `ChOk`. -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x20 = BitVec.ofNat 64 (24 * k) ∧ 1 ≤ k ∧ k ≤ 3 ∧ Core env ret top regs m layer R M ∧
    M.getMem (top + 18446744073709551424#64) = 4#64 ∧ M.getMem (top + 18446744073709551432#64) = R .x24 ∧
    M.getMem (top + 18446744073709551336#64) = regs .x12 ∧
    M.getMem (top + 18446744073709551344#64) = top + 18446744073709551304#64 ∧
    M.getMem (top + 18446744073709551352#64) = BitVec.ofNat 64 k ∧
    M.getMem (top + 18446744073709551360#64) = 3#64 ∧
    M.getMem (top + 18446744073709551368#64) = top + 18446744073709551448#64 ∧
    Blk env m M (R .x24) 96 ∧ ChOk env M (R .x24) k

/-- The children collected (instruction 202), `k` of them: the registers, `Core`, the header's capacity and buffer
    at `sp + 0xe0`, `sp + 0xe8` (`4` and a `Blk` unless `k = 0`), `ChOk`. -/
def DInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k ∧ k ≤ 3 ∧
    Core env ret top regs m layer R M ∧
    (k = 0 ∨ M.getMem (top + 18446744073709551424#64) = 4#64 ∧
      Blk env m M (M.getMem (top + 18446744073709551432#64)) 96) ∧
    ChOk env M (M.getMem (top + 18446744073709551432#64)) k

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option rv_sym.heap true in
/-- **The shunt set up, its first `next`**: from `sumcheck`'s `Ok` (instruction 123) to no children (202), the
    children's loop with the first one (181), or `alloc`'s abort. -/
theorem c1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA needH : Nat} (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need)
    (hss : ShuntScalarsT.specT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (layer : Word)
    (hD : ∀ R M, DInv env ret top regs m layer 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩)
    (hL1 : ∀ R M, CInv env ret top regs m layer 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInv env ret top regs m layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, hB, h30, h68, hV⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hss' := ss_sealed (ret := ret) hss hC.tO hlim hW.top_le h16 (S := top + 18446744073709551464#64)
    (H := top + 18446744073709551384#64) 264 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 := ⟨h2, h8, h9, h18, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 hV)))
  clear hB h2 h8 h9 h18 h19 h30 h68 hV
  rv_introT hR
  rv_symT hp stop [362, 404] with [hL, hlim] using [hss', hac, hhe]
  · unfold SsPre
    refine ⟨rfl, rfl, rfl, by rdf, by rdf, by rdf, ?_⟩
    bmf
    exact hX.down.1
  · unfold SsPost at hret1_16
    obtain ⟨b1, f1, -, -, -, -⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV⟩ := hX.down
    have g1 := hret1_14.1
    refine hD _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨?_, ?_, ?_, ?_⟩, .inl rfl,
      fun j hj => absurd hj (by omega)⟩
    · bmf; exact b1
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h30
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h68
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
      refine hV.mono ?_
      nxf
      simp (disch := decide) only [next_slot hlim] at g1
      exact g1
  · unfold SsPost at hret1_16
    obtain ⟨b1, f1, -, -, a2, v1⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV⟩ := hX.down
    obtain ⟨b2, -⟩ := base_none b1 hlim hret2_14 hret2_19 hret2_15 keep2_1
    simp only [BitVec.toNat_ofNat] at hret2_18
    have g1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at g1
    have gm1 := b1.1.1.1
    have g2 := hret2_14.1
    have hQ : (r2 .x10).toNat + 96 ≤ env.heapEnd.toNat := by have := hret2_14.2.1; omega
    have hQw : (r2 .x10).toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    have hq : BQ env ret top regs m (r2 .x10) 96 m2 := ⟨b2, by omega, by omega⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at a2 v1
    refine hL1 _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, le_refl _, by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ⟨Nat.le_trans gm1 hret2_16, ?_, hret2_17⟩, ?_⟩
    · refine bq_base (q := r2 .x10) (n := 96) ?_
      iterate 8 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 16 (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h30
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h68
    · show VecOk env _ (MachineState.getMem _ (top + 18446744073709551296#64)) (R .x21) (R .x25)
      rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss (c := 18446744073709551296#64) f1 hlim (by decide)
        (by decide) (by decide) (by decide) (by decide)]; rdf
      exact hV.mono (by nxq; omega)
    · rdq
    · rdq; rfl
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [a2 (by rdf; decide)]; rdf; decide
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · show (r2 .x10).toNat + 96 ≤ _
      nxq; omega
    · show ChOk env _ (r2 .x10) 1
      intro j hj
      obtain rfl : j = 0 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
      rdq
      exact (v1 hc_1).mono (by nxq; omega)

end Rv64mc.Proof.Bus.GkrT
