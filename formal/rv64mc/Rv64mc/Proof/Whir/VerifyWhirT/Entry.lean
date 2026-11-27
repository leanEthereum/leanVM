/-
  Rv64mc.Proof.Whir.VerifyWhirT.Entry

  The entry of `verify_whir::<verify_stacked_opening::{closure#1}>` after the prologue (template steps 14 to 50,
  program counter 28): `derive_config` into the frame (`sp + 0x140`), its `Err` to the exit (step 625), the empty
  `alphas` and `glued` headers into the frame (`sp + 0x180`, `sp + 0x198`), no level to the exit (step 624, the
  error `WhirNoTerminalLevel`), else the level loop's head (step 51) with `VInv` at level `0`.

  `VInv` is the level loop's invariant: the registers the body reads (the level, the folds' and rates' buffers and
  their common length, the queries' slice, `log_n`, the root, the captures), `BaseM`, the transcript's address in the
  frame (`sp + 0xf8`), `alphas` a vector of `E`s with its pointer cached at `sp + 0x100`, and `glued` a vector of
  80-byte `GluedClaim`s each as `GluedWeight::evaluate` asks (`GluedT`).

  ## Main definitions

  * `GElemT`, `GluedT`, `FreshV`, `ApartV`, `ERegs`, `VInv`

  ## Main results

  * `ent_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.Defs
import Rv64mc.Proof.Whir.DeriveConfigT
import Rv64mc.Proof.Whir.InducedWeightT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **A glued claim at `g`** (80 bytes: the weight's 56, the scalar, the fold start), as `GluedWeight::evaluate`
    reads its weight: its bytes in a window, aligned; an `Ood` weight (tag the niche `-1`) its point `OwnSlice`, a
    `Queries` weight its queries' and weights' slices `SliceN`. -/
def GElemT (env : Env) (m : MachineState) (top g : Word) : Prop :=
  InWin env g 80 ∧ g.toNat % 8 = 0 ∧
    (m.getMem g = 18446744073709551615#64 →
      OwnSlice env m top (m.getMem (g + 16#64)) (m.getMem (g + 24#64)).toNat) ∧
    (m.getMem g ≠ 18446744073709551615#64 →
      InducedWeightT.SliceN env (m.getMem (g + 8#64)) (m.getMem (g + 16#64)) 8 ∧
        InducedWeightT.SliceN env (m.getMem (g + 32#64)) (m.getMem (g + 40#64)) 16)

/-- **The glued claims' vector at `h`**: a vector of 80-byte elements, each `GElemT`. -/
def GluedT (env : Env) (m : MachineState) (top h : Word) : Prop :=
  VecT env m h 80 ∧ ∀ k, k < (vecLen m h).toNat → GElemT env m top (vecPtr m h + BitVec.ofNat 64 (80 * k))

/-- A vector's buffer allocated since the entry `m`, unless it has no capacity. -/
def FreshV (env : Env) (m M : MachineState) (h : Word) : Prop :=
  vecCap M h = 0#64 ∨ (env.next m).toNat ≤ (vecPtr M h).toNat

/-- The buffers of the vectors at `h` (elements of `s` bytes) and `g` (of `t` bytes) apart, unless one has no
    capacity. -/
def ApartV (M : MachineState) (h : Word) (s : Nat) (g : Word) (t : Nat) : Prop :=
  vecCap M h = 0#64 ∨ vecCap M g = 0#64 ∨
    Apart (vecPtr M h) (s * (vecCap M h).toNat) (vecPtr M g) (t * (vecCap M g).toNat)

/-- The registers after the prologue (step 14): the stack pointer, the arguments. -/
def ERegs (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16

/-- **The level loop's head** (step 51), `lv` levels done: the stack pointer; the level `x21`; the root `x19`; the
    captures `x18`; `log_n` `x26`; `isize::MAX` rounded down to 8 bytes `x11`; the levels' count `x12` (the folds'
    and rates' common length, the queries' count), above `lv`; the folds' and rates' buffers `x6`, `x25` in windows,
    aligned; the queries' slice `(x24, x17)`; `BaseM`; the transcript's address at `sp + 0xf8`; `alphas`
    (`sp + 0x180`) a vector of `E`s of length `x27`, its pointer at `sp + 0x100`; `glued` (`sp + 0x198`) `GluedT`;
    both buffers allocated since the entry and apart unless empty. -/
def VInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x21 = BitVec.ofNat 64 lv ∧ R .x19 = regs .x15 ∧
    R .x18 = regs .x16 ∧ R .x26 = regs .x11 ∧ R .x11 = 9223372036854775800#64 ∧
    lv < (R .x12).toNat ∧ R .x12 = R .x17 ∧
    InWin env (R .x6) (8 * (R .x12).toNat) ∧ (R .x6).toNat % 8 = 0 ∧
    InWin env (R .x25) (8 * (R .x12).toNat) ∧ (R .x25).toNat % 8 = 0 ∧
    DeriveConfigT.QueriesOk env (regs .x11).toNat (regs .x12).toNat (R .x24) (R .x17) ∧
    BaseM env ret top regs m M ∧ M.getMem (top + 18446744073709551160#64) = regs .x10 ∧
    VecT env M (top + 18446744073709551296#64) 16 ∧ vecLen M (top + 18446744073709551296#64) = R .x27 ∧
    M.getMem (top + 18446744073709551168#64) = vecPtr M (top + 18446744073709551296#64) ∧
    GluedT env M top (top + 18446744073709551320#64) ∧
    FreshV env m M (top + 18446744073709551296#64) ∧ FreshV env m M (top + 18446744073709551320#64) ∧
    ApartV M (top + 18446744073709551296#64) 16 (top + 18446744073709551320#64) 80

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- An empty vector's header (capacity and length `0`) in the frame at `top + c`, below the slots: `VecT`. -/
theorem empty_hdr {env : Env} {M : MachineState} {top c : Word} {s : Nat}
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hlo : top.toNat - 704 ≤ (top + c).toNat) (hhi : (top + c).toNat + 24 ≤ top.toNat) (ha : (top + c).toNat % 8 = 0)
    (h0 : M.getMem (top + c) = 0#64) (h2 : M.getMem (top + (c + 16#64)) = 0#64) : VecT env M (top + c) s := by
  obtain ⟨e0, -, e2, -, e4⟩ := Runtime.SavedT.hdr_at top c M
  have hv : Layouts.Vec.byteSize = 24 := rfl
  refine ⟨.inr ⟨by omega, by omega⟩,
    Runtime.VecReprT.RawVecT.of_empty (.inr ⟨by omega, by omega⟩) ha (by rw [e0]; exact h0), ?_⟩
  rw [e2, e4, h0, h2]

/-- **The empty `alphas` and `glued` headers** (steps 33 to 38) and the two frame words (steps 48, 50) keep
    `BaseM` and give `VInv`'s memory facts. -/
theorem hdrs_ok {env : Env} {ret top v : Word} {regs : Reg → Word} {m M M' : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hM' : M' = (((((((M.setMem (top + 18446744073709551296#64) 0#64).setMem (top + 18446744073709551304#64)
      8#64).setMem (top + 18446744073709551312#64) 0#64).setMem (top + 18446744073709551320#64) 0#64).setMem
      (top + 18446744073709551328#64) 8#64).setMem (top + 18446744073709551336#64) 0#64).setMem
      (top + 18446744073709551168#64) 8#64).setMem (top + 18446744073709551160#64) v) :
    BaseM env ret top regs m M' ∧ M'.getMem (top + 18446744073709551160#64) = v ∧
      VecT env M' (top + 18446744073709551296#64) 16 ∧ vecLen M' (top + 18446744073709551296#64) = 0#64 ∧
      M'.getMem (top + 18446744073709551168#64) = vecPtr M' (top + 18446744073709551296#64) ∧
      GluedT env M' top (top + 18446744073709551320#64) ∧ vecCap M' (top + 18446744073709551296#64) = 0#64 ∧
      vecCap M' (top + 18446744073709551320#64) = 0#64 := by
  obtain ⟨b1, -⟩ := base_slot (a := top + 18446744073709551296#64) (v := 0#64) hB hO hlim hnx (by tn) (by tn)
  obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551304#64) (v := 8#64) b1 hO hlim hnx (by tn) (by tn)
  obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551312#64) (v := 0#64) b2 hO hlim hnx (by tn) (by tn)
  obtain ⟨b4, -⟩ := base_slot (a := top + 18446744073709551320#64) (v := 0#64) b3 hO hlim hnx (by tn) (by tn)
  obtain ⟨b5, -⟩ := base_slot (a := top + 18446744073709551328#64) (v := 8#64) b4 hO hlim hnx (by tn) (by tn)
  obtain ⟨b6, -⟩ := base_slot (a := top + 18446744073709551336#64) (v := 0#64) b5 hO hlim hnx (by tn) (by tn)
  obtain ⟨b7, -⟩ := base_slot (a := top + 18446744073709551168#64) (v := 8#64) b6 hO hlim hnx (by tn) (by tn)
  obtain ⟨b8, -⟩ := base_slot (a := top + 18446744073709551160#64) (v := v) b7 hO hlim hnx (by tn) (by tn)
  subst hM'
  obtain ⟨-, -, eC, eP, eL⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 (M := (((((((M.setMem
    (top + 18446744073709551296#64) 0#64).setMem (top + 18446744073709551304#64) 8#64).setMem
    (top + 18446744073709551312#64) 0#64).setMem (top + 18446744073709551320#64) 0#64).setMem
    (top + 18446744073709551328#64) 8#64).setMem (top + 18446744073709551336#64) 0#64).setMem
    (top + 18446744073709551168#64) 8#64).setMem (top + 18446744073709551160#64) v)
  obtain ⟨-, -, gC, -, gL⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 (M := (((((((M.setMem
    (top + 18446744073709551296#64) 0#64).setMem (top + 18446744073709551304#64) 8#64).setMem
    (top + 18446744073709551312#64) 0#64).setMem (top + 18446744073709551320#64) 0#64).setMem
    (top + 18446744073709551328#64) 8#64).setMem (top + 18446744073709551336#64) 0#64).setMem
    (top + 18446744073709551168#64) 8#64).setMem (top + 18446744073709551160#64) v)
  simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq] at eC eP eL gC gL
  refine ⟨b8, MachineState.getMem_setMem_eq, empty_hdr hlim htop (by tn) (by tn) (by tn) ?_ ?_, eL, ?_,
    ⟨empty_hdr hlim htop (by tn) (by tn) (by tn) ?_ ?_, fun k hk => absurd hk (by rw [gL]; simp)⟩, eC, gC⟩
  all_goals simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq, eP]

/-- The two empty headers alone (steps 33 to 38, before the exit at step 624) keep `BaseM`. -/
theorem hdrs6_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    BaseM env ret top regs m ((((((M.setMem (top + 18446744073709551296#64) 0#64).setMem
      (top + 18446744073709551304#64) 8#64).setMem (top + 18446744073709551312#64) 0#64).setMem
      (top + 18446744073709551320#64) 0#64).setMem (top + 18446744073709551328#64) 8#64).setMem
      (top + 18446744073709551336#64) 0#64) := by
  obtain ⟨b1, -⟩ := base_slot (a := top + 18446744073709551296#64) (v := 0#64) hB hO hlim hnx (by tn) (by tn)
  obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551304#64) (v := 8#64) b1 hO hlim hnx (by tn) (by tn)
  obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551312#64) (v := 0#64) b2 hO hlim hnx (by tn) (by tn)
  obtain ⟨b4, -⟩ := base_slot (a := top + 18446744073709551320#64) (v := 0#64) b3 hO hlim hnx (by tn) (by tn)
  obtain ⟨b5, -⟩ := base_slot (a := top + 18446744073709551328#64) (v := 8#64) b4 hO hlim hnx (by tn) (by tn)
  exact (base_slot (a := top + 18446744073709551336#64) (v := 0#64) b5 hO hlim hnx (by tn) (by tn)).1

/-- A window's prefix is in a window. -/
theorem inWin_mono {env : Env} {a : Word} {n k : Nat} (h : InWin env a n) (hk : k ≤ n) : InWin env a k := by
  unfold InWin at h ⊢; omega

/-- The folds' or rates' buffer, a vector's of `n ≥ 1` elements: `8 n` bytes in a window, aligned. -/
theorem buf_of_vecT {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 8)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hn : (vecLen M a).toNat ≠ 0) :
    InWin env (vecPtr M a) (8 * (vecLen M a).toNat) ∧ (vecPtr M a).toNat % 8 = 0 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  have hc : (vecCap M a).toNat ≠ 0 := by omega
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [e1] at hc hl
  rw [e2]
  rcases hb with hb | hb
  · exact absurd hb hc
  · refine ⟨?_, hb.2.2⟩
    rcases Runtime.VecReprT.BufT.inWin (.inr hb) hnx with h0 | hw
    · omega
    · exact inWin_mono hw (by omega)

set_option rv_sym.heap true in
/-- **The entry** (step 14): `derive_config`, its `Err` to the exit, the empty headers, no level to the exit, else
    the level loop's head at level `0`. -/
theorem ent_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD : Nat} (hnD : 704 + needD ≤ need)
    (hdc : DeriveConfigT.specT env p L.deriveConfig.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInv env ret top regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ERegs top regs R ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [1250, 102] with [hL, hlim] using [hdc]
  all_goals
    have hB := hX.down
    have hlay := env.layout
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have htop := hW.top_le
    obtain ⟨b0, -⟩ := base_slot (a := top + 18446744073709551208#64) (v := regs .x13) hB hO0 hlim hnx (by tn) (by tn)
    have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
    have hT1 := tr_frame b0 hO0 (by tn) (by omega) hret1_14 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultWhirConfig.byteSize] at ha
      rw [e384] at ha; exact ⟨by omega, by omega⟩)
    obtain ⟨b1, -⟩ := base_call b0 hlim htr hro hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultWhirConfig.byteSize] at ha
      rw [e384] at ha; exact .inl ⟨by omega, by omega⟩) keep1_1 hT1.1 hT1.2
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
    try first
      | exact hexit _ _ ⟨rfl, b1⟩
      | exact hexit _ _ ⟨rfl, hdrs6_ok b1 hO0 hlim hnx⟩
  all_goals
    obtain ⟨b8, e8, vA, lA, pA, gA, cA, cG⟩ := hdrs_ok (v := regs .x10) b1 hO0 hlim hnx htop h16 rfl
    have okc := hret1_16 hc_1
    simp only [DeriveConfigT.OkCfg, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd] at okc
    obtain ⟨vR, vF, -, -, lR, lF, qOk⟩ := okc
    obtain ⟨-, -, -, pRe, lRe⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m1
    obtain ⟨-, -, -, pFe, lFe⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m1
    simp only [BitVec.reduceAdd] at pRe lRe pFe lFe
    have q1 : m1.getMem (top + 18446744073709551248#64) = m1.getMem (top + 18446744073709551288#64) :=
      lRe.symm.trans lR
    have q2 : m1.getMem (top + 18446744073709551272#64) = m1.getMem (top + 18446744073709551288#64) :=
      lFe.symm.trans lF
    have hz : (m1.getMem (top + 18446744073709551288#64)).toNat ≠ 0 := by
      first
        | (rw [← q1]; exact fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
        | (rw [← q2]; exact fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
    have kF := buf_of_vecT vF hnx1 (by rw [lF]; exact hz)
    have kR := buf_of_vecT vR hnx1 (by rw [lR]; exact hz)
    rw [pFe, lF] at kF
    rw [pRe, lR] at kR
    refine hlv _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, kF.2, ?_, kR.2, qOk, b8, e8, vA, lA, pA, gA, .inl cA,
      .inl cG, .inl cA⟩
    all_goals simp only [Tactic.rf, q1, q2]
    · omega
    · exact kF.1
    · exact kR.1

end Rv64mc.Proof.Whir.VerifyWhirT
