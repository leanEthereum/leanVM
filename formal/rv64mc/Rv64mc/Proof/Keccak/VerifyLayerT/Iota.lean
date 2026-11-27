/-
  Rv64mc.Proof.Keccak.VerifyLayerT.Iota

  The checked branch's parts of `verify_layer`'s total proof (`VerifyLayerT`): the projected sum (`p68`, `E::sum`
  over the outer range), the segments' `eq_kernel` (`p86`), the segment count (`p112`), the loop over the segments
  (`loopA`, `loopB`), `kappa`'s sum (`p260`) and the product check (`p274`).

  ## Main definitions

  * `Saved1`, `K86`

  ## Main results

  * `p68`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Head

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl d_c192_f8e6964a_words)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- The projected sum (instructions 34 to 42): `E::sum` over the outer range, its iterator at `sp + 0xa0`. -/
theorem p68 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hsr : Field.ESumRangeT.SumSafeT env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hCl := claim_keep hB hC (by omega)
  have hmu := tabW_of_vec hCl.2.2.1 hnM
  have hpr := tabW_of_vec hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpr
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hCl (And.intro hmu hpr))))
  clear hB hV hCl hmu hpr
  rv_symT hp stop [86] with [hL, hlim] using [hsr]
  all_goals obtain ⟨hB, hV, -, hmu, hpr⟩ := hX.down
  · simp (disch := first | decide | omega | (apply claim_out hC hlim hnx; decide)) only [
      Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, getMem_setMem_frame]
    exact hmu
  · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    exact hpr
  have hB4 := base_slot' (v := 47#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709550936#64)
    (base_slot' (v := regs .x15) hB hC.tO hlim hnx (a := top + 18446744073709551056#64) (by tn) (by tn))
    hC.tO hlim hnx (a := top + 18446744073709551064#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551072#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551080#64)
    (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_none hB4 hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hn4
    (by kept rd) (by kept rd) (by kept rd)⟩

/-- The segments' vector (`eq_kernel`'s, `sp + 0x248`) a vector's. -/
def SegV (env : Env) (top : Word) (M : MachineState) : Prop := VecT env M (top + 18446744073709551480#64) 16

/-- **A suffix of a slice** `[k..]` (`k ≤ l`) a slice (`EqKernelT.SliceT`), at the code's `q + (k << 4)`. -/
theorem suffix_slice {env : Env} {q l k : Word}
    (hs : l.toNat = 0 ∨ (InWin env q (16 * l.toNat) ∧ q.toNat % 8 = 0)) (hk : k.toNat ≤ l.toNat) :
    Multilinear.EqKernelT.SliceT env (q + k <<< 4) (l - k).toNat := by
  have e : (l - k).toNat = l.toNat - k.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hk)]
  rw [e]
  rcases hs with h0 | ⟨hw, ha⟩
  · exact .inl (by omega)
  · by_cases hz : l.toNat - k.toNat = 0
    · exact .inl hz
    · have hlt := hw.lt
      have e4 : (k <<< 4).toNat = 16 * k.toNat := by
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
      have e2 : (q + k <<< 4).toNat = q.toNat + 16 * k.toNat := by rw [BitVec.toNat_add, e4]; omega
      refine .inr ⟨hw.sub (by omega) (by omega), by omega⟩

/-- The state before the point's pointer is read (instruction 49): `Kp`, the point's length in `a2`, the suffix's
    start `pack_bits` in `a0` at most the length, `BaseM`, `ProdV`. -/
def S98 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Kp top regs R ∧ R .x12 = m.getMem (regs .x15 + 40#64) ∧ R .x10 = regs .x12 + 18446744073709551612#64 ∧
    R .x10 ≤ R .x12 ∧ BaseM env ret top regs m M ∧ ProdV env top M

set_option rv_sym.heap true in
/-- The point's length against `pack_bits` (instructions 43 to 48; a short point is `slice_index_fail`), the
    projected value into the frame. -/
theorem p86 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S98 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h40 := claim_rdc hB hC (by omega) (c := 40#64) (by decide)
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  rv_introT hR
  have hX := PLift.up (And.intro hB hV)
  clear hB hV
  rv_symT hp stop [98] with [hL, hlim] using [hsf]
  obtain ⟨hB, hV⟩ := hX.down
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h40, rfl, hc,
    base_slot' (base_slot' hB hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn),
    vec_keep3 hV (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])⟩

set_option rv_sym.heap true in
/-- The segments' `eq_kernel` over `claim.point[pack_bits..]` (instructions 49 to 55) into `sp + 0x248`. -/
theorem p98 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ SegV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S98 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h12, h10, hle, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h32 := claim_rdc hB hC (by omega) (c := 32#64) (by decide)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpt := vec_slice hC.cC.2.2.2.1 hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
  have hsl := suffix_slice (q := m.getMem (regs .x15 + 32#64)) (l := m.getMem (regs .x15 + 40#64)) (k := R .x10)
    (hpt.imp_right fun h => h.2) (by rw [← h12]; exact BitVec.le_def.1 hle)
  rw [← h32, ← h12] at hsl
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hsl))
  clear hB hV hpt hsl h12 h10 hle h32
  rv_symT hp stop [112] with [hL, hlim] using [hek]
  all_goals obtain ⟨hB, hV, hsl⟩ := hX.down
  · exact hsl
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      rw [e] at ha
      exact .inl ⟨by omega, by omega⟩) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      rw [e] at ha
      exact .inl ⟨by omega, by omega⟩)
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hret1_14.1
    (by keptS rd) (by keptS rd) (by keptS rd),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

/-- The result and the transcript saved in the frame (`sp + 0x20`, `sp + 8`). -/
def Saved1 (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550928#64) = regs .x10 ∧ M.getMem (top + 18446744073709550904#64) = regs .x11

/-- `n` elements of `E` from `q`, `16 n` bytes in `l`: none, or in a window and 8-byte aligned. -/
def SegSl (env : Env) (q l : Word) : Prop :=
  l.toNat % 16 = 0 ∧ (l.toNat = 0 ∨ InWin env q l.toNat ∧ q.toNat % 8 = 0)

/-- The loop over the segments at its head (instruction 100), `k` segments left to take: the stack pointer, the
    claim, the depth and its bytes, the round constant's address for the index `s5`, the segments' cursor `s4` and
    bytes left `s5`, `BaseM`, `ProdV`, `Saved1`. -/
def LInv (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ R .x9 = regs .x13 ∧ R .x8 = regs .x13 <<< 3 ∧
    R .x19 = L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo + R .x22 <<< 3 ∧ (R .x27).toNat = k ∧ 1 ≤ k ∧
    SegSl env (R .x20) (R .x21) ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ Saved1 top regs M

/-- The state after the loop (instruction 130): the stack pointer, the claim, `BaseM`, `ProdV`, `Saved1`. -/
def G0 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧
    Saved1 top regs M

/-- The state at the segment count's join (instruction 87): the stack pointer, the claim, the depth, the step,
    the count `s11` at least `1`, the segments' length `s5`, `BaseM`, `ProdV`, `SegV`, `Saved1`. -/
def J87 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ R .x9 = regs .x13 ∧ R .x22 = regs .x14 ∧
    1 ≤ (R .x27).toNat ∧ R .x21 = M.getMem (top + 18446744073709551496#64) ∧ BaseM env ret top regs m M ∧
    ProdV env top M ∧ SegV env top M ∧ Saved1 top regs M

set_option rv_sym.heap true in
/-- The segment count from the depth (instructions 56 to 86): to its join (87), or past the loop (130) when the
    depth exceeds `24`. -/
theorem p112 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hj : ∀ R M, J87 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, G0 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ SegV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV, hS⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hB.1.1.2.1
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hS))
  clear hB hV hS
  rv_symT hp stop [174, 260] with [hlim]
  all_goals
    obtain ⟨hB, hV, hS⟩ := hX.down
    have b2 := base_slot' (a := top + 18446744073709550904#64) (v := regs .x11)
      (base_slot' (a := top + 18446744073709550928#64) (v := regs .x10) hB hC.tO hlim hnx (by tn) (by tn))
      hC.tO hlim hnx (by tn) (by tn)
    have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem
        (top + 18446744073709550904#64) (regs .x11))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    have hk : ∀ c : Word, c ≠ 18446744073709550928#64 → c ≠ 18446744073709550904#64 →
        ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem (top + 18446744073709550904#64)
          (regs .x11)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
      rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
    have hS1 : Saved1 top regs ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem
        (top + 18446744073709550904#64) (regs .x11)) := by
      simp (disch := decide) only [Saved1, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]
    have hV' := vec_keep3 hV hn2 (hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    have hS' := vec_keep3 hS hn2 (hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
  · exact hout _ _ ⟨rfl, rfl, b2, hV', hS1⟩
  all_goals exact hj _ _ ⟨rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; decide,
    (hk _ (by decide) (by decide)).symm, b2, hV', hS', hS1⟩

/-- The round constant's address at the first segment, as the code computes it. -/
theorem rc_addr (b s d : Word) :
    d <<< 3 - s <<< 3 + b + 18446744073709551608#64 = b + ((s ^^^ 18446744073709551615#64) + d) <<< 3 := by
  rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes,
    BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.shiftLeft_add_distrib,
    BitVec.shiftLeft_add_distrib, BitVec.shiftLeft_neg, BitVec.shiftLeft_neg,
    show -((1#64 : Word) <<< 3) = 18446744073709551608#64 by decide]
  ac_rfl

/-- The round constant's address at the next segment. -/
theorem rc_step (b x d : Word) : b + x <<< 3 + d <<< 3 = b + (x + d) <<< 3 := by
  rw [BitVec.shiftLeft_add_distrib, BitVec.add_assoc]

/-- A vector's length times `16`, by a shift, as `SegSl` wants it. -/
theorem segSl_of_vec {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    SegSl env (M.getMem (a + 8#64)) (M.getMem (a + 16#64) <<< 4) := by
  have hc := (Layout.FormReprT.vecT_buf h).2
  rw [Runtime.VecHdrT.vecLen_eq] at hc
  have e : (M.getMem (a + 16#64) <<< 4).toNat = 16 * (M.getMem (a + 16#64)).toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [SegSl, e]
  rcases vec_slice h hnx with h0 | ⟨-, hw, ha⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · exact ⟨by omega, .inr ⟨hw, ha⟩⟩

set_option rv_sym.heap true in
/-- The loop's registers (instructions 87 to 99): the segments' cursor and bytes, the round constant's index and
    address, to the loop's head (100). -/
theorem p174 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hloop : ∀ R M, LInv env L ret top regs m (R .x27).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J87 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h9, h22, hk, h21, hB, hV, hS, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hsl := segSl_of_vec hS hB.1.1.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsl
  rw [← h21] at hsl
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h22))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hsl hS1)))
  clear hB hV hS hsl hS1
  rv_symT hp stop [200] with [hlim]
  obtain ⟨hB, hV, hsl, hS1⟩ := hX.down
  exact hloop _ _ ⟨rfl, rfl, rfl, rfl, rc_addr _ _ _, rfl, hk, hsl, hB, hV, hS1⟩

/-- The round constants `KECCAK_RC` in the static data (`DataRef.InData`), at `verify_layer`'s link. -/
abbrev RcTab (env : Env) (L : Link) : Prop := DataRef.InData env [(L.d_c192_f8e6964a, d_c192_f8e6964a_words)]

/-- **Round constant `j`** (`j < 24`), as the code addresses it: in a window and 8-byte aligned. -/
theorem rc_win {env : Env} {L : Link} {top : Word} {m : MachineState} (hW : Windows env top m) (hd : RcTab env L)
    {j : Word}
    (hj : j.toNat < 24) :
    inWindow (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo + j <<< 3) 8 = true ∧
      (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo + j <<< 3).toNat % 8 = 0 := by
  have hl : d_c192_f8e6964a_words.length = 24 := rfl
  have h := hW.data_ok _ (hd _ (List.mem_singleton_self _) j.toNat (by rw [hl]; omega))
  have e : j <<< 3 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [e]; exact h

/-- One segment taken: the cursor `16` bytes on, `16` bytes fewer. -/
theorem seg_step {env : Env} {q l : Word} (h : SegSl env q l) (hl : l ≠ 0#64) :
    SegSl env (q + 16#64) (l - 16#64) := by
  obtain ⟨h16, h0 | ⟨hw, ha⟩⟩ := h
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hl
  · have hl' : 16 ≤ l.toNat := by
      have : l.toNat ≠ 0 := fun h => hl (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hlt := hw.lt
    have e1 : (l - 16#64).toNat = l.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (show (16#64 : Word).toNat ≤ l.toNat from hl'))]; rfl
    have e2 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
    rw [SegSl, e1, e2]
    by_cases hz : l.toNat - 16 = 0
    · exact ⟨by omega, .inl hz⟩
    · exact ⟨by omega, .inr ⟨hw.sub (by omega) (by omega), by omega⟩⟩

/-- A nonempty `SegSl`'s first element's two words in a window and aligned. -/
theorem seg_dw {env : Env} {q l top : Word} {m : MachineState} (hW : Windows env top m) (h : SegSl env q l)
    (hl : l ≠ 0#64) :
    (inWindow q 8 = true ∧ q.toNat % 8 = 0) ∧ (inWindow (q + 8#64) 8 = true ∧ (q + 8#64).toNat % 8 = 0) := by
  obtain ⟨h16, h0 | ⟨hw, ha⟩⟩ := h
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hl
  · have : l.toNat ≠ 0 := fun h => hl (BitVec.eq_of_toNat_eq (by simpa using h))
    have hlt := hw.lt
    exact ⟨hw.dword hW ha (o := 0) (by omega) (by omega) (by omega),
      hw.dword hW ha (toNat_add_ofNat (by omega)) (by omega) (by omega)⟩

/-- The loop's head with a segment to take and its round constant's index in range (instruction 103). -/
def LInvA (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env L ret top regs m k R M ∧ R .x21 ≠ 0#64 ∧ (R .x22).toNat ≤ 23

/-- After `E::sum` over the round constant's bits (instruction 118), `k - 1` segments left: the loop's registers,
    the segment's weight in `s9`, `s10`, the cursor on and `16` bytes still counted, `BaseM`, `ProdV`, `Saved1`. -/
def LInvB (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ R .x9 = regs .x13 ∧ R .x8 = regs .x13 <<< 3 ∧
    R .x19 = L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo + R .x22 <<< 3 ∧ (R .x27).toNat + 1 = k ∧
    SegSl env (R .x20) (R .x21 - 16#64) ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ Saved1 top regs M

set_option rv_sym.heap true in
/-- The loop's head (instruction 100): no segment left (to 130), the round constant's index out of range
    (`panic_bounds_check`), or on (103). -/
theorem l200 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {k : Nat}
    (hout : ∀ R M, G0 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, LInvA env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨h2, h18, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩ := hI
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hR := And.intro h2 h18
  rv_introT hR
  have hX := PLift.up (And.intro hsl (And.intro hB (And.intro hV hS1)))
  clear hsl hB hV hS1
  rv_symT hp stop [260, 206] with [hL, hlim] using [hpb]
  all_goals obtain ⟨hsl, hB, hV, hS1⟩ := hX.down
  · exact hout _ _ ⟨rfl, rfl, hB, hV, hS1⟩
  · exact hB.1.1.2.1
  · exact hok _ _ ⟨⟨rfl, rfl, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, hc_1, BitVec.le_def.1 hc⟩

/-- A counter decremented by one, as a number. -/
theorem dec_toNat {x : Word} {k : Nat} (hk : x.toNat = k) (h1 : 1 ≤ k) :
    (x + 18446744073709551615#64).toNat + 1 = k := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

set_option rv_sym.heap true in
/-- One segment's sum (instructions 103 to 117): the round constant into the frame (`sp + 0x230`), the segment's
    weight, and `E::sum` over the constant's bits of `claim.weights`, its iterator at `sp + 0xa0`. -/
theorem l206 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hrs : Field.ESumRcBitsT.SumSafeT env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needR) (hd : RcTab env L)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {k : Nat}
    (hok : ∀ R M, LInvB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvA env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, h21, h22⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  obtain ⟨wr, ar⟩ := rc_win hW hd (j := R .x22) (by omega)
  rw [← h19] at wr ar
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := seg_dw hW hsl h21
  have hsl' := seg_step hsl h21
  have hCl := claim_keep hB hC (by omega)
  have hwt := tabW_of_vec hCl.2.2.2.2 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwt
  have hcw : InWin env (regs .x15) 72 := hC.cC.1.sub (Nat.le_refl _) (by omega)
  have hca := hC.cC.2.1
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h8))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hsl' (And.intro hwt h19)))))
  clear hB hV hS1 hsl hsl' hCl hwt h19
  rv_symT hp stop [236] with [hL, hlim] using [hrs]
  · exact wr
  · exact w0
  · exact w8
  all_goals obtain ⟨hB, hV, hS1, hsl', hwt, h19⟩ := hX.down
  · simp (disch := first | decide | omega | (apply claim_out hC hlim hnx; decide)) only [BitVec.add_assoc,
      BitVec.reduceAdd, MachineState.getMem_setMem_eq, getMem_setMem_frame]
    exact hwt
  have hB5 := base_slot' (a := top + 18446744073709551080#64) (v := regs .x15)
    (base_slot' (a := top + 18446744073709551072#64) (v := 64#64)
    (base_slot' (a := top + 18446744073709551064#64) (v := 0#64)
    (base_slot' (a := top + 18446744073709551056#64) (v := top + 18446744073709551456#64)
    (base_slot' (a := top + 18446744073709551456#64) (v := M.getMem (R .x19)) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_none hB5 hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  exact hok _ _ ⟨rfl, rfl, rfl, rfl, h19, dec_toNat hk hk1, hsl', hB1,
    vec_keep3 hV hn1 (by kept rd) (by kept rd) (by kept rd), Eq.trans (by kept rd) hS1.1,
    Eq.trans (by kept rd) hS1.2⟩

set_option hygiene false in
/-- A frame word read as before a call (`rd`, from `top - 720`) with no store since. -/
local macro "kept0 " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact $rd:term _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- `16` bytes fewer, as the code subtracts. -/
theorem sub16 (x : Word) : x + 18446744073709551600#64 = x - 16#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

set_option rv_sym.heap true in
/-- The segment's weight times its sum (instructions 118 to 129), the cursors on: back to the loop's head with
    `k - 1` segments left, or past the loop (130). -/
theorem l236 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {k : Nat}
    (hloop : ∀ R M, LInv env L ret top regs m (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, G0 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h9, h8, h19, hk, hsl, hB, hV, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h8))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hsl h19))))
  clear hB hV hS1 hsl h19
  rv_symT hp stop [200, 260] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hB, hV, hS1, hsl, h19⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
    have hV1 := vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd)
    have hS2 : Saved1 top regs m1 := ⟨Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩
  · have h27 : (R .x27).toNat = k - 1 := by omega
    have hk1 : 1 ≤ k - 1 := by
      have : (R .x27).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    refine hloop _ _ ⟨rfl, rfl, rfl, rfl, ?_, h27, hk1, by rw [sub16]; exact hsl, hB1, hV1, hS2⟩
    rw [h19]; exact rc_step _ _ _
  · exact hout _ _ ⟨rfl, rfl, hB1, hV1, hS2⟩

set_option rv_sym.heap true in
/-- **The loop over the segments**, `k` left (`Total.loop` on `k`). -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP needR needM : Nat} (hnP : 720 + needP ≤ need) (hnR : 720 + needR ≤ need)
    (hnM : 720 + needM ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : Field.ESumRcBitsT.SumSafeT env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needR) (hd : RcTab env L)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hout : ∀ R M, G0 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => LInv env L ret top regs m k R M) fun k R M hI ih => ?_
  have hk1 := hI.2.2.2.2.2.2.1
  exact l200 env p i L hp hL hnP hpb hstop hstk hal hW hout
    (l206 env p i L hp hL hnR hrs hd hstop hstk hal hW hC
      (l236 env p i L hp hL hnM hmul hstk hal hW hC (fun R' M' h => ih (k - 1) R' M' (by omega) h) hout)) R M hI

/-- The state at `kappa`'s product (instruction 137): the stack pointer, the claim in `s2` and `s11`, `BaseM`,
    `ProdV`, `Saved1`. -/
def S274 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ R .x27 = regs .x15 ∧ BaseM env ret top regs m M ∧
    ProdV env top M ∧ Saved1 top regs M

/-- A vector's elements, as `E::sum` over a copied slice wants them. -/
theorem sum_vec' {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    M.getMem (a + 16#64) = 0#64 ∨ env.Live M (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧
      InWin env (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧ (M.getMem (a + 8#64)).toNat % 8 = 0 := by
  rcases vec_slice h hnx with h0 | h1
  · exact .inl (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  · exact .inr h1

/-- The state before `kappa`'s sum (instruction 133): `G0`'s, the claim in `s11`, `mu`'s length and pointer in
    `a1`, `a0` (the entry's claim words). -/
def S266 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ R .x27 = regs .x15 ∧
    R .x11 = m.getMem (regs .x15 + 16#64) ∧ R .x10 = m.getMem (regs .x15 + 8#64) ∧
    BaseM env ret top regs m M ∧ ProdV env top M ∧ Saved1 top regs M

set_option rv_sym.heap true in
/-- `claim.mu`'s length (instructions 130, 131). -/
theorem p260 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, (G0 env ret top regs m R M ∧ R .x27 = regs .x15) ∧ R .x11 = m.getMem (regs .x15 + 16#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G0 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, hB, hV, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e16 := claim_rdc hB hC (by omega) (c := 16#64) (by decide)
  obtain ⟨w16, a16⟩ := claim_dw hC hW (c := 16#64) (by decide) (by decide)
  have hR := And.intro h2 h18
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hS1))
  clear hB hV hS1
  rv_symT hp stop [264] with [hlim]
  obtain ⟨hB, hV, hS1⟩ := hX.down
  exact hok _ _ ⟨⟨⟨rfl, rfl, hB, hV, hS1⟩, rfl⟩, e16⟩

-- The claim word's window `omega` runs over the claim's disjunctive window (heap or stack) and the other parts'
-- facts in context; one load exceeds the default here.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- `claim.mu`'s pointer (instruction 132). -/
theorem p264 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S266 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (G0 env ret top regs m R M ∧ R .x27 = regs .x15) ∧ R .x11 = m.getMem (regs .x15 + 16#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h18, hB, hV, hS1⟩, h27⟩, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e8 := claim_rdc hB hC (by omega) (c := 8#64) (by decide)
  obtain ⟨w8, a8⟩ := claim_dw hC hW (c := 8#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 h11)))
  clear hB hV hS1 h11
  rv_symT hp stop [266] with [hlim]
  obtain ⟨hB, hV, hS1, h11⟩ := hX.down
  refine hok _ _ ⟨rfl, rfl, rfl, ?_, ?_, hB, hV, hS1⟩
  · simp only [Tactic.rf]; exact h11
  · simp only [Tactic.rf]; exact e8

set_option rv_sym.heap true in
/-- `kappa = E::sum(claim.mu)` (instructions 133 to 136). -/
theorem p266 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S274 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S266 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h27, h11, h10, hB, hV, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsv := sum_vec' hC.cC.2.2.1 (le_trans hn0 hnM)
  have hes' := hes (m.getMem (regs .x15 + 16#64))
  have hpre : m.getMem (regs .x15 + 16#64) = 0#64 ∨
      env.Live M (R .x10) (16 * (m.getMem (regs .x15 + 16#64)).toNat) ∧
      InWin env (R .x10) (16 * (m.getMem (regs .x15 + 16#64)).toNat) ∧ (R .x10).toNat % 8 = 0 := by
    rcases hsv with h0 | ⟨hl, hw, ha⟩
    · exact .inl h0
    · refine .inr ⟨?_, by rw [h10]; exact hw, by rw [h10]; exact ha⟩
      rw [h10]; unfold Env.Live at hl ⊢; omega
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hpre h11))))
  clear hB hV hS1 hsv h10 h11 hpre
  rv_symT hp stop [274] with [hL, hlim] using [hes']
  all_goals obtain ⟨hB, hV, hS1, hpre, h11⟩ := hX.down
  · rw [h11]
  · exact hpre
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨rfl, rfl, rfl, hB1, vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd),
    Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩

/-- `G0`'s frame facts at a state with the claim in `s2` and `s11`. -/
def S286 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x18 = regs .x15 ∧ R .x27 = regs .x15 ∧ BaseM env ret top regs m M ∧
    ProdV env top M ∧ Saved1 top regs M

set_option rv_sym.heap true in
/-- `iota * kappa` (instructions 137 to 142). -/
theorem p274 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S286 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 286, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S274 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h27, hB, hV, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hS1))
  clear hB hV hS1
  rv_symT hp stop [286] with [hL, hlim] using [hmul]
  obtain ⟨hB, hV, hS1⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨rfl, rfl, rfl, hB1, vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd),
    Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩

-- One load of the claim's words (see `p264`).
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- The product check's first limb against `claim.value` (instructions 143 to 146): `Err` (274) or on (147). -/
theorem p286 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S286 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 294, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S286 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 286, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h27, hB, hV, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  obtain ⟨w72, a72⟩ := claim_dw hC hW (c := 72#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hS1))
  clear hB hV hS1
  rv_symT hp stop [548, 294] with [hlim]
  all_goals obtain ⟨hB, hV, hS1⟩ := hX.down
  · exact herr _ _ ⟨rfl, hB, hS1⟩
  · exact hok _ _ ⟨rfl, rfl, rfl, hB, hV, hS1⟩

-- One load of the claim's words (see `p264`).
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- The product check's second limb (instructions 147 to 150): `Err` (274), or the result and the transcript back
    from the frame, to the grind (153). -/
theorem p294 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S286 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 294, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h27, hB, hV, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  obtain ⟨w80, a80⟩ := claim_dw hC hW (c := 80#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hS1))
  clear hB hV hS1
  rv_symT hp stop [548, 306] with [hlim]
  all_goals obtain ⟨hB, hV, hS1⟩ := hX.down
  · exact herr _ _ ⟨rfl, hB, hS1⟩
  · exact hok _ _ ⟨rfl, hS1.1, hS1.2, rfl, hB, hV⟩

set_option rv_sym.heap true in
/-- `Err(KeccakProduct)` into the result (instruction 274), to the return. -/
theorem e548 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hB, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  obtain ⟨w0, a0⟩ := hwS.dword hW haS (x := regs .x10) (o := 0) (by omega) (by omega) (by omega)
  obtain ⟨w8, a8⟩ := hwS.dword hW haS (x := regs .x10 + 8#64) (o := 8) (toNat_add_ofNat (by omega)) (by omega)
    (by omega)
  rw [← hS1.1] at w0 a0 w8 a8
  rv_introT h2
  rv_symT hp stop [866] with [hlim]
  rw [hS1.1]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _)
    (by omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10 + 8#64) (v := 22#64) b1 hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  exact hret _ _ ⟨rfl, b2, fun h => absurd (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega)
    (by omega)) h⟩

end Rv64mc.Proof.Keccak.VerifyLayerT
