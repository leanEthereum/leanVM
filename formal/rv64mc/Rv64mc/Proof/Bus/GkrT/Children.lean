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

/-- A read in a block through a store at another offset of it. -/
theorem rd_qq {X : MachineState} {q v : Word} {a b n : Nat} (hq : q.toNat + n < 2 ^ 64) (ha : a + 8 ≤ n)
    (hb : b + 8 ≤ n) (hab : a ≠ b) :
    (X.setMem (q + BitVec.ofNat 64 b) v).getMem (q + BitVec.ofNat 64 a) = X.getMem (q + BitVec.ofNat 64 a) := by
  refine rd_set ?_
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
  omega

/-- `ChOk` kept by a memory agreeing on the headers, `NEXT` no lower. -/
theorem ChOk.keep {M' : MachineState} {q : Word} {k : Nat} (h : ChOk env M q k)
    (hk : ∀ j, j < k → ∀ o, o < 24 → o % 8 = 0 →
      M'.getMem (q + BitVec.ofNat 64 (24 * j + o)) = M.getMem (q + BitVec.ofNat 64 (24 * j + o)))
    (hn : (env.next M).toNat ≤ (env.next M').toNat) : ChOk env M' q k := fun j hj => by
  have h0 := hk j hj 0 (by omega) rfl
  simp only [Nat.add_zero] at h0
  rw [h0, hk j hj 8 (by omega) rfl, hk j hj 16 (by omega) rfl]
  exact (h j hj).mono hn

/-- **A child's header pushed**: the three stores at `24 k` and a store into the frame keep the earlier headers'
    `ChOk` and add the new one's. -/
theorem chOk_push {M1 : MachineState} {q c v0 v1 v2 w : Word} {k : Nat} (hq : q.toNat + 96 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) (hk : k < 3)
    (h : ChOk env M1 q k) (hN : VecOk env M1 v0 v1 v2) :
    ChOk env ((((M1.setMem (q + BitVec.ofNat 64 (24 * k + 16)) v2).setMem (q + BitVec.ofNat 64 (24 * k + 8)) v1).setMem
      (q + BitVec.ofNat 64 (24 * k)) v0).setMem (top + c) w) q (k + 1) := by
  have hqw : q.toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  have hn : env.next ((((M1.setMem (q + BitVec.ofNat 64 (24 * k + 16)) v2).setMem (q + BitVec.ofNat 64 (24 * k + 8))
      v1).setMem (q + BitVec.ofNat 64 (24 * k)) v0).setMem (top + c) w) = env.next M1 := by
    rw [next_slot hlim hc1, next_q hq (by omega), next_q hq (by omega), next_q hq (by omega)]
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · have e : ∀ o, o < 24 → o % 8 = 0 → ((((M1.setMem (q + BitVec.ofNat 64 (24 * k + 16)) v2).setMem
        (q + BitVec.ofNat 64 (24 * k + 8)) v1).setMem (q + BitVec.ofNat 64 (24 * k)) v0).setMem (top + c) w).getMem
        (q + BitVec.ofNat 64 (24 * j + o)) = M1.getMem (q + BitVec.ofNat 64 (24 * j + o)) := fun o ho h8 => by
      rw [rd_fq hq hlim (by omega) hc1, rd_qq hqw (by omega) (by omega) (by omega),
        rd_qq hqw (by omega) (by omega) (by omega), rd_qq hqw (by omega) (by omega) (by omega)]
    have h0 := e 0 (by omega) rfl
    simp only [Nat.add_zero] at h0
    rw [h0, e 8 (by omega) rfl, e 16 (by omega) rfl]
    exact (h j hj).mono (by rw [hn])
  · rw [rd_fq hq hlim (by omega) hc1, MachineState.getMem_setMem_eq, rd_fq hq hlim (by omega) hc1,
      rd_qq hqw (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq, rd_fq hq hlim (by omega) hc1,
      rd_qq hqw (by omega) (by omega) (by omega), rd_qq hqw (by omega) (by omega) (by omega),
      MachineState.getMem_setMem_eq]
    exact hN.mono (by rw [hn])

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

set_option hygiene false in
/-- Reads in the frame through stores into the frame and into the block at offsets `24 k + o` (`hk`, `hQ`). -/
local macro "rdk" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := first | decide | (clear * - hk; omega)) only [MachineState.getMem_setMem_eq,
    Transcript.getMem_setMem_off, rd_qf hQ hlim, rd_qf0 hQ hlim]))

set_option rv_sym.heap true in
/-- **A child's header pushed** (instruction 171), after the shunt's `next` returned `Some` with `k` collected:
    the three header words into the buffer at `24 k`, the length, back to the loop's head with `k + 1`. -/
theorem ch_push (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (layer : Word) (k : Nat)
    (hk : k < 3) {R0 : Reg → Word} {M0 : MachineState} (hI : CInv env ret top regs m layer k R0 M0)
    {m1 : MachineState} {r r' : Reg → Word}
    (hpost : SsPost env ret top regs m (top + 18446744073709551488#64) (top + 18446744073709551336#64) r M0 r' m1)
    (hS : m1.getMem (top + 18446744073709551488#64) ≠ 18446744073709551615#64)
    (hnx : (env.next M0).toNat ≤ (env.next m1).toNat)
    (hih : ∀ R M, CInv env ret top regs m layer (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩) :
    ∀ R1 : Reg → Word, R1 .x2 = top + 18446744073709551200#64 ∧ R1 .x8 = regs .x10 ∧ R1 .x9 = layer ∧
      R1 .x18 = regs .x12 ∧ R1 .x19 = 18446744073709551615#64 ∧ R1 .x20 = BitVec.ofNat 64 (24 * k) ∧
      R1 .x21 = R0 .x21 ∧ R1 .x23 = BitVec.ofNat 64 k ∧ R1 .x24 = R0 .x24 ∧ R1 .x25 = R0 .x25 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 342, ret, top⟩ :: rest, R1, m1⟩ := by
  intro R1 hR
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  unfold SsPost at hpost
  obtain ⟨b1, f1, k1, -, a2, v1⟩ := hpost
  have hc0 := b1.1.2.1
  have hn0 := b1.1.1.1
  have hs00 := b1.1.2.2.1
  have hnM := b1.1.1.2.1
  have hlay := env.layout
  have hQa : 268435456 ≤ (R0 .x24).toNat := by have := hW.next_ge; have := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1; omega
  have hQb : (R0 .x24).toNat + 96 ≤ env.heapEnd.toNat := by
    have := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1; have := hI.2.2.2.2.2.2.2.2.2.2.1.1.1.1.2.1; omega
  have hQc : (R0 .x24).toNat % 8 = 0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hx : (R0 .x24 + BitVec.ofNat 64 (24 * k)).toNat = (R0 .x24).toNat + 24 * k := by
    have := env.heapEnd.isLt; rw [toNat_add_ofNat (by omega)]
  have hX := PLift.up (And.intro hI (And.intro b1 (And.intro f1 (And.intro k1 (And.intro a2 v1)))))
  clear hI b1 f1 k1 a2 v1
  rv_introT hR
  rv_symT hp stop [362] through [342] with [hlim]
  · have := hW.heapEnd_le; rw [inWindow_iff]; left; rw [toNat_add_ofNat (by omega), hx]; omega
  · have := hW.heapEnd_le; rw [inWindow_iff]; left; rw [toNat_add_ofNat (by omega), hx]; omega
  obtain ⟨⟨-, -, -, hl0, -, -, -, -, -, -, ⟨-, h30, h68, hV⟩, he0, he8, hs0, hs1, hs2, hs3, hs4, hBlk, hCh⟩, b1, f1,
    k1, a2, v1⟩ := hX.down
  have hQ : (R0 .x24).toNat + 96 ≤ env.heapEnd.toNat := hQb
  have hQw : (R0 .x24).toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at a2 ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at v1
  have hq : BQ env ret top regs m (R0 .x24) 96 m1 := ⟨b1, hBlk.1, by have := hBlk.2.1; omega⟩
  have hsk : BitVec.ofNat 64 k < 3#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e24 : BitVec.ofNat 64 (24 * k + 24) = BitVec.ofNat 64 (24 * (k + 1)) := by
    rw [show 24 * k + 24 = 24 * (k + 1) by omega]
  refine hih _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, e24, by omega, by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ⟨hBlk.1, ?_, hBlk.2.2⟩, ?_⟩
  · refine bq_base (q := R0 .x24) (n := 96) ?_
    refine bq_slot hC.tO hlim (by decide) (by decide) ?_
    refine bq_fresh hC.tO hlim (24 * k) (by omega) ?_
    refine bq_fresh hC.tO hlim (24 * k + 8) (by omega) ?_
    refine bq_fresh hC.tO hlim (24 * k + 16) (by omega) ?_
    exact hq
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68
  · show VecOk env _ (MachineState.getMem _ (top + 18446744073709551296#64)) (R0 .x21) (R0 .x25)
    rdk; rw [fk_ss (c := 18446744073709551296#64) f1 hlim (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact hV.mono (by rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega),
      next_q hQ (by omega)]; omega)
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he0
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he8
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs1
  · rdk; rw [a2 (by rw [hs2, hs3]; exact hsk), hs2, BitVec.ofNat_add_ofNat]
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs3
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs4
  · show (R0 .x24).toNat + 96 ≤ _
    rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega), next_q hQ (by omega)]
    have := hBlk.2.1; omega
  · show ChOk env _ (R0 .x24) (k + 1)
    refine chOk_push hQ hlim (by decide) hk (hCh.keep (fun j hj o ho h8 => k1 _ ?_ ?_) hnx) (v1 hS)
    · rw [toNat_add_ofNat (by omega)]; have := hBlk.1; omega
    · rw [toNat_add_ofNat (by omega)]; have := hBlk.2.1; omega

set_option rv_sym.heap true in
/-- **The children's loop** (instruction 181), `k` collected: the shunt's `next`, then the end (202) or the child's
    header stored at `24 k` and back to the head with `k + 1`; `do_reserve_and_handle` is never reached (`k < 3 < 4`).
    The measure is `3 - k`. -/
theorem ch_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 416 + needN ≤ need)
    (hss : ShuntScalarsT.specT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (layer : Word)
    (hD : ∀ k R M, DInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, n ≤ 2 ∧ CInv env ret top regs m layer (3 - n) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hss' := ss_sealed (ret := ret) hss hC.tO hlim hW.top_le h16 (S := top + 18446744073709551488#64)
    (H := top + 18446744073709551336#64) 288 136 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine Total.loop (I := rvIsa) (fun n R M => n ≤ 2 ∧ CInv env ret top regs m layer (3 - n) R M)
    fun n R M ⟨hn, hI⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h23, h20, hk1, hk3, ⟨hB, h30, h68, hV⟩, he0, he8, hs0', hs1, hs2, hs3, hs4,
    hBlk, hCh⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 (3 - n) ∧ R .x20 = BitVec.ofNat 64 (24 * (3 - n)) :=
    ⟨h2, h8, h9, h18, h19, h23, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro he0 (And.intro he8
    (And.intro hs0' (And.intro hs1 (And.intro hs2 (And.intro hs3 (And.intro hs4 (And.intro hBlk hCh))))))))))))
  clear hB h2 h8 h9 h18 h19 h23 h20 h30 h68 hV he0 he8 hs0' hs1 hs2 hs3 hs4 hBlk hCh
  rv_introT hR
  rv_symT hp stop [362, 404] with [hL, hlim] using [hss']
  · unfold SsPre
    exact ⟨rfl, rfl, rfl, hX.down.2.2.2.2.2.2.1,
      by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hX.down.2.2.2.2.2.2.2.1,
      by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hX.down.2.2.2.2.2.2.2.2.2.2.1, hX.down.1⟩
  · unfold SsPost at hret1_16
    obtain ⟨b1, f1, k1, -, -, -⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, he0, he8, -, -, -, -, -, hBlk, hCh⟩ := hX.down
    have g1 := hret1_14.1
    refine hD _ _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨b1, ?_, ?_, ?_⟩, .inr ⟨?_, ?_⟩, ?_⟩
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68
    · rw [fk_ss (c := 18446744073709551296#64) f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hV.mono g1
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he0
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      exact ⟨hBlk.1, by have := hBlk.2.1; omega, hBlk.2.2⟩
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      refine hCh.keep (fun j hj o ho h8 => k1 _ ?_ ?_) g1
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.1; omega
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.2.1; omega
  · have hpost := hret1_16
    unfold SsPost at hret1_16
    obtain ⟨-, -, -, a1, -, -⟩ := hret1_16
    obtain ⟨-, -, s2, s3, -, -, -⟩ := hX.down.2.2.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at a1
    rw [s2, s3] at a1
    have hk : 3 - n < 3 := by
      by_contra h
      exact hc_1 (a1 fun hlt => h (by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt; omega))
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13⟩ := hX.down
    have hI : CInv env ret top regs m layer (3 - n) R M := ⟨hR_1, hR_2, hR_3, hl0, hR_4, hR_5, hR_6, hR_7, hk1, hk3,
      ⟨y1, y2, y3, y4⟩, y5, y6, y7, y8, y9, y10, y11, y12, y13⟩
    refine ch_push env p i L hp hstk (by omega) h16 hW hC layer (3 - n) hk hI hpost hc_1 hret1_14.1
      (fun R' M' h => ih (n - 1) R' M' (by omega) ⟨by omega, by rwa [show 3 - (n - 1) = 3 - n + 1 by omega]⟩) _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exfalso
    unfold SsPost at hret1_16
    obtain ⟨-, f1, -, -, -, -⟩ := hret1_16
    rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), hX.down.2.2.2.2.1] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega

end Rv64mc.Proof.Bus.GkrT
