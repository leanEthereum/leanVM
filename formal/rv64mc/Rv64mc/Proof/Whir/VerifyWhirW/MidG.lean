/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidG

  The query weights and the opening in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 325 to 351), the twins of `VerifyWhirB.pw_okB` and `mk_okB`: from `MidD.N6F` through `N7F` to
  `MidDefs.N8F`, `sample_queries`' `Err` exit to `XF`.

  `Sponge::sample` (`SaF`, at the transcript's sponge) draws `lambda`, the transcript following the sponge
  (`TranscriptAt.through`); `powers(lambda, q)`'s total contract (`PwW`, whose `PowersT.PostT` holds
  `Powers.Post`) gives the query weights `qwOf lambda qs`; `Transcript::merkle` (`MkF`: `MkW` with `Merkle.specAlN`
  and the open obligation `MkPay`) opens the queries against the level's root at the block length `x8` holds.
  `merkle`'s precondition asks the proof's leaves aligned (`TranscriptAl`), which `MerkleT.OpeningsT`, kept since
  the entry, gives of the proof the transcript reads (`md_tal_of`). The run steps through `mQ` and `mL` to `mW`.

  ## Main definitions

  * `MkS`, `MkQ`, `MkF`, `N7F`

  ## Main results

  * `mkF_of`, `md_tal_of`, `md_run_mQ`, `md_run_mL`, `md_run_mL_none`, `pw_okF`, `mk_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidD
import Rv64mc.Proof.Whir.VerifyWhirB.MidG

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB N6B N7B N8B RB GLen SaW PwW MkW RowsOkL muOf qOf leafN LOf FOf aOf
  rb_frame rb_st glen_word sp_base xb_fit q_pos kP kM kQ)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM fr_store nm_st nm_call tr_sample_m tr_frame sl_of_vecT pc_keep cap_ne_m
  HS OP WS ownSlice_mono base_openings)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `merkle`'s functional form -/

/-- `merkle`'s functional precondition, sealed for the executor. -/
@[irreducible] def MkS (env : Env) (t : Model.TState) (root : List (BitVec 8)) (qs : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Merkle.PreAlN env t root qs regs m

/-- `merkle`'s functional postcondition, sealed for the executor. -/
@[irreducible] def MkQ (env : Env) (t : Model.TState) (root : List (BitVec 8)) (qs : List Word) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Merkle.Post env t root qs regs m r' m'

/-- **`Transcript::merkle` with no abort and its values**: `MkW` with `Merkle.specAlN` and `MkPay`. -/
def MkF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root qs, HoldsT env p i need
    (fun regs m => (Transcript.MerkleB.PreBP env regs m ∧ MkS env t root qs regs m) ∧ MkS env t root qs regs m)
    (fun regs m r' m' => (((Transcript.MerkleT.PostT env regs m r' m' ∧ RowsOkL regs m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.MerkleB.merkleBudget regs m) ∧
      MkQ env t root qs regs m r' m') ∧ ErrPay m' (regs .x10))
    Merkle.Out

theorem mkF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : MkW env p i need)
    (hs : Merkle.specAlN env p i need) (hP : MkPay env p i need) : MkF env p i need := by
  intro t root qs; unfold MkS MkQ; exact (hB.of_holds (hs t root qs)).of_holds (hP t root qs)

/-! ## The invariant after `powers` -/

/-- **After the sample and `powers` with values** (step 343): `N7B` and its side facts; `KV`, `x25`, `x8` the block
    length, `nb`; `HighF`, `OodF`; the queries' capacity at `sp + 0x30`, pointer `x20`, length `x23`; `LamF`;
    `WtF`; the run `mL`'s. -/
def N7F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (N7B env ret top regs m fp N0 lv R M ∧ (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = VerifyWhirB.leafN lv (FOf (LOf regs) lv) ∧
    (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E),
    KV env top regs cfg lv s rate rest c al rs sub nb nr M ∧ R .x25 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧ nb ≤ (env.next M).toNat ∧
    HighF M top high ∧ OodF env M top nb op ov ∧
    SV env WordsAt 8 M (M.getMem (top + 18446744073709550960#64)) (R .x20) (R .x23) nb qs ∧ LamF M top lam ∧
    WtF env M top nb (qwOf lam qs) ∧
    RunAt env M (regs .x10) G (mL (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs lam)

/-! ## The proof's leaves aligned -/

/-- A vector's length word is its elements' count. -/
theorem md_vecAt_len {α : Type} {El : MachineState → Word → List α → Prop} {m : MachineState} {a ptr : Word}
    {cap : Nat} {xs : List α} (h : VecAt El m a ptr cap xs) : (m.getMem (a + 16#64)).toNat = xs.length := by
  have hl := h.len_eq
  have := h.len_le
  have := h.cap_lt
  rw [Runtime.VecHdrT.vecLen_eq] at hl
  rw [hl, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem md_add_ofNat (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- **The proof the transcript reads has its leaves aligned**: `MerkleT.OpeningsT` places every nonempty leaf at a
    multiple of 8. -/
theorem md_tal_of {env : Env} {M : MachineState} {a : Word} {t : Model.TState} (ht : TranscriptAt env M a t)
    (hO : Transcript.MerkleT.OpeningsT env M (M.getMem (a + 328#64))) : TranscriptAl M a t := by
  have hp := ht.proof
  unfold TranscriptAl ProofAl proofAddr
  change ProofAt env M (M.getMem (a + 328#64)) t.proof at hp
  change ArrayAt Layouts.Vec.byteSize PhaseAl M (vecPtr M (M.getMem (a + 328#64) + BitVec.ofNat 64 24))
    t.proof.openings
  generalize M.getMem (a + 328#64) = q at hp hO ⊢
  obtain ⟨-, -, ptr, cap, hv, -⟩ := hp
  have hpq : M.getMem (q + 32#64) = ptr := by
    rw [← hv.ptr_eq, Runtime.VecHdrT.vecPtr_eq, md_add_ofNat]
  have hlq : (M.getMem (q + 40#64)).toNat = t.proof.openings.length := by
    rw [← md_vecAt_len hv, md_add_ofNat]
  intro j hj
  obtain ⟨ptr2, cap2, hv2, -⟩ := hv.elems j hj
  rw [hv.ptr_eq]
  intro k hk
  rw [hv2.ptr_eq]
  obtain ⟨⟨lp, lc, lv, -⟩, -, -⟩ := hv2.elems k hk
  unfold LeafAl
  by_cases h0 : (Model.MerklePathRust.ofOpening t.proof.openings[j][k]).leaf = []
  · exact .inl h0
  right
  have hpos : 0 < (Model.MerklePathRust.ofOpening t.proof.openings[j][k]).leaf.length :=
    List.length_pos_iff.mpr h0
  rcases hO with hO | ⟨-, -, -, hO⟩
  · omega
  have hP := hO j (by omega)
  rw [hpq] at hP
  have hp2 : M.getMem (ptr + BitVec.ofNat 64 (24 * j) + 8#64) = ptr2 := by
    rw [← hv2.ptr_eq, Runtime.VecHdrT.vecPtr_eq]
  have hl2 : (M.getMem (ptr + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = t.proof.openings[j].length := by
    rw [← md_vecAt_len hv2]
  rcases hP with hP | ⟨-, -, -, hP⟩
  · omega
  have hT := (hP k (by omega)).1
  rw [hp2] at hT
  have hll := md_vecAt_len lv
  simp only [Layouts.MerklePath.leaf, Layouts.MerklePath.byteSize, BitVec.add_zero, md_add_ofNat] at hll ⊢
  rcases hT with hT | ⟨-, -, hT⟩
  · simp only [md_add_ofNat] at hT
    rw [show 56 * k + 8 + 8 = 56 * k + 16 by omega] at hT
    omega
  · rw [Runtime.VecHdrT.vecPtr_eq]; exact hT

/-! ## The run past the sample and `merkle` -/

section Run

variable (d : LvD) (nr : List (BitVec 8)) (high op : List E) (ov : E) (qs : List (BitVec 64)) (t : Model.TState)

theorem md_run_mQ : (mQ d nr high op ov qs).run t =
    (mL d nr high op ov qs t.sponge.sample.1).run { t with sponge := t.sponge.sample.2 } := rfl

theorem md_run_mL_none (lam : E)
    (h : (Model.TM.merkle d.s.currentRoot d.blockLength qs d.leafWords).run t = none) :
    (mL d nr high op ov qs lam).run t = none := by
  unfold mL; exact run_none h

theorem md_run_mL (lam : E) {words : List (List (BitVec 64))} {t' : Model.TState}
    (h : (Model.TM.merkle d.s.currentRoot d.blockLength qs d.leafWords).run t = some (words, t')) :
    (mL d nr high op ov qs lam).run t = (mW d nr high op ov qs lam words).run t' := by
  unfold mL; rw [run_some h]

end Run

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

-- Two executor runs (the `Err` exit, then the sample and `powers`) and the values' continuation.
set_option maxHeartbeats 380000 in
set_option rv_sym.heap true in
/-- **The query weights with values** (steps 325 to 342): `pw_okB` with the run: `sample_queries`' `Err` to the
    exit with its payload, the queries' capacity spilled, `Sponge::sample` (`SaF`) drawing `lambda` (`LamF`),
    `powers(lambda, q)` (`WtF` at `qwOf`), the run past the sample (`mL`'s). -/
theorem pw_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needW : Nat} (hnS : 704 + needS ≤ need) (hnW : 704 + needW ≤ need)
    (hsa : SaW env p L.sample.idx needS) (hsv : Sample.spec env p L.sample.idx needS)
    (hpw : PwW env p L.powers.idx needW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, N7F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, N6F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hOP, hV⟩, hRB, hF, hmu, hG, hsub, hlv, hGL⟩, hW4, hx9,
    hRl⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, hKV, h25, hx8, hnb, hHi, hOod, hErr, hOk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  by_cases hz : M.getMem (slTag top) = 18446744073709551615#64
  · -- `sample_queries`' `Err`: its payload to the exit
    obtain ⟨hGn, hPay⟩ := hErr hz
    subst hGn
    have hpay := hPay hz
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay hz
    clear hErr hOk hKV h25 hx8 hPay hHi hOod
    clear hpre
    have hR := And.intro h2 (And.intro h19 h18)
    rv_introT hR
    clear hRd h26 h22 h27 hS hOP hV hRB hF hmu hG hsub hlv hGL hW4 hRl
    rv_symT hp stop [1250, 658] with [hL, hlim]
    · exact hexit _ _ ⟨rfl, hB, hpay⟩
    · exact absurd hz hc
  obtain ⟨qs, hSq, tk, hGk, hTk⟩ := hOk hz
  clear hErr hOk
  have hsaF := saF_of hsa hsv tk.sponge tk.sponge
  clear hsa hsv
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hV (And.intro hRB (And.intro hF (And.intro hmu
    (And.intro hG (And.intro hsub (And.intro hlv (And.intro hGL (And.intro hW4 hRl))))))))))))))))
  have hVl := PLift.up (And.intro hKV (And.intro h25 (And.intro hx8 (And.intro hnb (And.intro hHi (And.intro hOod
    (And.intro hSq (And.intro hGk hTk))))))))
  clear hN hRd h26 h22 h27 hS hOP hV hRB hF hmu hG hsub hlv hGL hW4 hRl hKV h25 hx8 hnb hHi hOod hSq hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 686] with [hL, hlim] using [hsaF, hpw]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hV, hRB, hF, hmu, hG, hsub, hlv, hGL, hW4, hRl⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact absurd hc hz
  · have hfit := xb_fit hRB.2.2
    simp only [kP] at hfit
    rw [VerifyWhirB.pwN_eq (q := qOf regs lv) (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact (hG hz).2)]
    generalize kM regs m lv = K at hfit
    generalize VerifyWhirB.pwN (qOf regs lv) = P at hfit ⊢
    omega
  obtain ⟨n1, d1, x1⟩ := nm_st (c := 18446744073709550960#64) (v := M.getMem (top + 18446744073709551400#64)) hN
    hRd hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  have T1 := tr_sample_m n1.lv.base hlim htr (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_2
  obtain ⟨n2, d2, F2, rd2⟩ := nm_call n1 d1 hO0 hlim htr hrt hret1_14 hret1_23 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize] at ha
    simp only [InRange, Layouts.Transcript.byteSize]
    exact .inr ⟨by omega, by omega⟩) keep1_1 T1.1 T1.2
  obtain ⟨n3, d3, x3⟩ := nm_st (c := 18446744073709550952#64) (v := r1 Reg.x10) n2 d2 hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  obtain ⟨n4, d4, x4⟩ := nm_st (c := 18446744073709550944#64) (v := r1 Reg.x11) n3 d3 hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have hT2 := tr_frame n4.lv.base hO0 (by tn) (by omega) hret2_14 fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ha
    omega
  obtain ⟨n5, d5, F5, rd5⟩ := nm_call n4 d4 hO0 hlim htr hrt hret2_14 hret2_26 hret2_15 (fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ha
    exact .inl ⟨by omega, by omega⟩) keep2_1 hT2.1 hT2.2
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64 ∨ c = 18446744073709551200#64 ∨ c = 18446744073709551336#64) →
      m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        F2 _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have kv : ∀ c : Word, (c = 18446744073709550968#64 ∨ c = 18446744073709550984#64 ∨
      c = 18446744073709550976#64) → m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl) <;>
      rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        F2 _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have k30 : m2.getMem (top + 18446744073709550960#64) = M.getMem (top + 18446744073709551400#64) := by
    rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      F2 _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have k28 : m2.getMem (top + 18446744073709550952#64) = r1 Reg.x10 := by
    rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have k20 : m2.getMem (top + 18446744073709550944#64) = r1 Reg.x11 := by
    rw [F5 _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have hv := hV hz
  obtain ⟨hgr, hq0⟩ := hG hz
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hq := sl_of_vecT (by omega) hv hnM
  rw [pe, le] at hq
  have V : VecT env m2 (top + 18446744073709551488#64) 16 :=
    ⟨hret2_17, ⟨hret2_18, hret2_19, hret2_20, hret2_21⟩, hret2_22⟩
  have hw := sl_of_vecT (by omega) V hret2_14.2.1
  obtain ⟨-, -, -, pw, lw⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m2
  simp only [BitVec.reduceAdd] at pw lw
  rw [pw, lw] at hw
  have htop : 704 ≤ top.toNat := by omega
  have hmono : (env.next M).toNat ≤ (env.next m2).toNat := by
    have a1 := hret1_14.1
    have a2 := hret2_14.1
    rw [x1] at a1
    rw [x4, x3] at a2
    omega
  have hn1 : env.next (M.setMem (top + 18446744073709550960#64) (M.getMem (top + 18446744073709551400#64))) =
      env.next M := x1
  have R0 := rb_st (b := top + 18446744073709550960#64) (v := M.getMem (top + 18446744073709551400#64)) hRB
    hN.lv.g.1 hlim hnM (by tn) (by tn)
  have R1 := rb_frame (k' := kP regs m lv) R0 n1.lv.g.1 hret1_14 (fun b hb => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at hb; omega)
    (by rw [hn1]; omega) htop fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega
  have R2 := rb_st (b := top + 18446744073709550952#64) (v := r1 Reg.x10) R1 n2.lv.g.1 hlim n2.lv.base.1.1.2.1
    (by tn) (by tn)
  have R3 := rb_st (b := top + 18446744073709550944#64) (v := r1 Reg.x11) R2 n3.lv.g.1 hlim n3.lv.base.1.1.2.1
    (by tn) (by tn)
  have hb2 := hret2_25
  rw [VerifyWhirB.pwN_eq (q := qOf regs lv) (by
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hq0)] at hb2
  have R4 := rb_frame (k' := kM regs m lv) R3 n4.lv.g.1 hret2_14 (fun b hb => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e488] at hb; omega)
    (by
      rw [x4, x3]; simp only [kP]; generalize kM regs m lv = K
      generalize VerifyWhirB.pwN (qOf regs lv) = P at hb2 ⊢; omega) htop
    fun a h1 h2 _ => keep2_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e488] at ho; omega
  have gr : Ground m2 (regs .x10) false := by
    unfold Ground
    have n952 : (regs .x10).toNat ≠ (top + 18446744073709550952#64).toNat := by tn
    have n944 : (regs .x10).toNat ≠ (top + 18446744073709550944#64).toNat := by tn
    rw [keep2_1 _ (Tactic.le_of_toNat (by tn)) (fun ho => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e488] at ho; omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat n944),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat n952)]
    exact hret1_20
  have qlive : (M.getMem (top + 18446744073709551416#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551408#64)).toNat + 8 * (M.getMem (top + 18446744073709551416#64)).toNat ≤
        (env.next m2).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hv
    obtain ⟨-, -, cc, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq, pe] at hb
    rw [le] at hl
    rcases hb with h0 | ⟨-, hL, -⟩
    · left; omega
    · right; unfold Env.Live at hL; omega
  have wlive : (m2.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
      (m2.getMem (top + 18446744073709551496#64)).toNat + 16 * (m2.getMem (top + 18446744073709551504#64)).toNat ≤
        (env.next m2).toNat := by
    have hb := hret2_20
    have hl := hret2_22
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq, pw] at hb
    rw [lw] at hl
    rcases hb with h0 | ⟨-, hL, -⟩
    · left; omega
    · right; unfold Env.Live at hL; omega
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m2
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m2
  obtain ⟨-, -, -, -, lRM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, -, lRX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 _
  simp only [BitVec.reduceAdd] at l1M l1X l2M l2X lRM lRX
  -- the values: the sample and the transcript past it, the weights, what the calls and spills keep
  obtain ⟨hKV, h25, hx8, hnb, hHi, hOod, hSq, hGk, hTk⟩ := hVl.down
  have hPr := hP.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hPr.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hPr.2.2.2.2.2.1
  have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
    have := hPr.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
    simp only [Layouts.Transcript.byteSize] at *; omega
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have nS : ∀ b : Word, ¬ InRange (regs .x10) 328 b → ¬ Sample.Out (updReg (Tactic.rf (R Reg.x0) L.s19.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (regs Reg.x10) (R Reg.x11) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17)
      (regs Reg.x10) (18446744073709551615#64) (M.getMem (top + 18446744073709551408#64)) (R Reg.x21) (R Reg.x22)
      (M.getMem (top + 18446744073709551416#64)) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28)
      (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1332#64))
      (M.setMem (top + 18446744073709550960#64) (M.getMem (top + 18446744073709551400#64))) b :=
    fun b hb ho => hb (by simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      Layouts.Sponge.byteSize] using ho)
  have e1 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 656 ∨ top.toNat - 648 ≤ x.toNat →
      (M.setMem (top + 18446744073709550960#64) (M.getMem (top + 18446744073709551400#64))).getMem x = M.getMem x :=
    fun x hx => by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have e2 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 672 ∨ top.toNat - 656 ≤ x.toNat →
      ((MachineState.setMem m1 (top + 18446744073709550952#64) (r1 Reg.x10)).setMem (top + 18446744073709550944#64)
        (r1 Reg.x11)).getMem x = m1.getMem x :=
    fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have nP : ∀ b : Word, (b.toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 104 ≤ b.toNat) →
      ¬ SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (r1 Reg.x0) L.s20.hi (top + 18446744073709550912#64)
        (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (R Reg.x8) (R Reg.x9)
        (top + 18446744073709551488#64) (r1 Reg.x10) (r1 Reg.x11) (M.getMem (top + 18446744073709551416#64))
        (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (regs Reg.x10) (18446744073709551615#64)
        (M.getMem (top + 18446744073709551408#64)) (R Reg.x21) (R Reg.x22) (M.getMem (top + 18446744073709551416#64))
        (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (r1 Reg.x28) (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31))
        Reg.x1 (L.base + 1372#64))
        ((MachineState.setMem m1 (top + 18446744073709550952#64) (r1 Reg.x10)).setMem
          (top + 18446744073709550944#64) (r1 Reg.x11)) b := fun b hb ho => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ho
    omega
  have hn12 : (env.next m1).toNat ≤ (env.next m2).toNat := by
    have a2 := hret2_14.1; rw [x4, x3] at a2; exact a2
  -- the memory after both calls agrees with the one before at or above `sp + 0x38`, but for the weights' slot
  -- and the sponge, and below `NEXT`
  have hfa : ∀ b : Word, (top.toNat - 648 ≤ b.toNat ∧ b.toNat + 8 ≤ top.toNat - 128) ∨
      (top.toNat - 104 ≤ b.toNat ∧ ¬ InRange (regs .x10) 328 b) ∨ b.toNat < (env.next M).toNat →
      m2.getMem b = M.getMem b := fun b hb => by
    have hlo : b.toNat < (env.next M).toNat ∨ top.toNat - 704 ≤ b.toNat := by omega
    have nS' : ¬ InRange (regs .x10) 328 b := by
      rcases hb with h | h | h
      · intro hh; unfold InRange at hh; omega
      · exact h.2
      · intro hh; unfold InRange at hh; omega
    have hn1' : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rw [x1] at this; exact this
    rw [keep2_2 b (hlo.imp (fun h => by rw [x4, x3]; omega) fun h => by rw [e704]; exact h)
      (nP b (by omega)), e2 b (by omega),
      keep1_2 b (hlo.imp (fun h => by rw [x1]; exact h) fun h => by rw [e704]; exact h) (nS b nS'), e1 b (by omega)]
  have hHk : HeapKept env M m2 := ⟨hmono, fun b hb => hfa b (.inr (.inr hb))⟩
  have hfr : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 216 → m2.getMem a = M.getMem a :=
    fun a h1 h2 => hfa a (.inl ⟨(Nat.sub_le_sub_left (by decide) _).trans h1, by omega⟩)
  have hrk : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 →
      m2.getMem y = M.getMem y := fun y h1 h2 => hfa y (.inr (.inl ⟨by omega, fun hh => by
        unfold InRange at hh; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at hrT; omega⟩))
  have e70 : (rpSlot top).toNat = top.toNat - 592 := by tn
  have hKV1 := md_kv_keep hKV hN.lv.aV hN.lv.rV hN.lv.g.1 hHk htop hfr hrk hR8 (hfa _ (.inl ⟨by omega, by omega⟩))
  -- the sample
  have hTk1 := tr_keep hTk ha360 htr hN.lv.base.2.2.1.2.1 (by rw [x1]) fun b hb =>
    e1 b (hb.imp (fun h => by omega) fun h => by omega)
  have hfr0 : InFrame (top + 18446744073709550912#64) (regs .x10) Layouts.Sponge.byteSize :=
    ⟨by rw [e704]; omega, by
      simp only [Layouts.Transcript.byteSize] at ha360; simp only [Layouts.Sponge.byteSize]; omega⟩
  have q1 := saQ_one (a := regs .x10) (sp := top + 18446744073709550912#64) hret1_22
    (by simpa only [Layouts.Transcript.sponge, BitVec.add_zero] using hTk1.sponge) (by rg) (by rg) hfr0
  have T1' := hTk1.through (top := top) (s := tk.sponge.sample.2) (by rw [BitVec.add_zero]; exact q1.2.2) ha360
    htr n1.lv.base.2.2.1.2.1 hret1_14.1 n1.lv.base.1.1.2.1 (by omega) fun b hb hb' =>
      keep1_2 b (hb'.imp_right fun h => by rw [e704]; omega) (nS b hb)
  have T2' := tr_keep T1' ha360 htr n2.lv.base.2.2.1.2.1 hn12 fun b hb => by
    rw [keep2_2 b (hb.imp (fun h => by rw [x4, x3]; exact h) fun h => by rw [e704]; omega)
      (nP b (hb.imp (fun h => by omega) fun h => by omega)), e2 b (hb.imp (fun h => by omega) fun h => by omega)]
  -- the weights
  have hqlen : (M.getMem (top + 18446744073709551416#64)).toNat = qs.length := hSq.1
  have hqpos := q_pos hN.lv.w.2.2.2.2.2.2.2.1 (VerifyWhirB.xl_get hRB.1).2.2.1
  have hWt : WtF env m2 top nb (qwOf tk.sponge.sample.1 qs) := by
    obtain ⟨ptr, cap, hvw, hfw⟩ := hret2_16
    rw [q1.1, q1.2.1, Prod.mk.eta, hqlen] at hvw
    have hl := hvw.len_eq
    rw [hret2_23] at hl
    have hl' := congrArg BitVec.toNat hl
    have hle := hvw.len_le
    have hlt := hvw.cap_lt
    have hz64 : ((qwOf tk.sponge.sample.1 qs).map Model.limbs).length < 2 ^ 64 :=
      lt_of_le_of_lt hle (lt_trans hlt (by decide))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64, hqlen] at hl'
    have hpos : 0 < (List.map Model.limbs (List.map Model.ofLimbsW
        (Model.powersM (Model.limbs tk.sponge.sample.1) qs.length))).length := by
      have h0 : 0 < qs.length := by rw [← hqlen, hq0]; exact hqpos
      exact lt_of_lt_of_eq h0 hl'
    have := md_sv_of_fresh (sz := 16) hvw (by simpa only [Layouts.E.byteSize] using hfw) hpos (nb := nb)
      (by rw [x4, x3]; exact le_trans hnb (by have := hret1_14.1; rw [x1] at this; exact this))
    have e8 : top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 := by
      rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e8, e16] at this
    exact this
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hq, d5, n5, ?_, ?_, hw, ?_⟩, R4, gr,
    by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact hmu, hq0,
    by rw [← lw, hret2_23]; exact hq0,
    ⟨by rw [l1X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))), ← l1M]; exact hsub.1,
      by rw [l2X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))), ← l2M]; exact hsub.2⟩,
    by
      rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
      rcases hlv with h | h
      · exact .inl h
      · exact .inr (by omega),
    qlive, wlive,
    glen_word hGL (kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))⟩,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))]; exact hW4, hx9,
    by rw [lRX, kw _ (.inr (.inl rfl)), ← lRM]; exact hRl⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, tk.sponge.sample.1, hKV1, h25, hx8,
    le_trans hnb hmono, ?_, ?_, ?_, ⟨by rw [k28]; exact q1.1, by rw [k20]; exact q1.2.1⟩, hWt,
    ⟨_, hGk.trans (md_run_mQ _ _ _ _ _ _ _), T2'⟩⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    refine ownSlice_mono hOP ?_
    have h1 := hret1_14.1
    have h2 := hret2_14.1
    rw [x1] at h1
    rw [x4, x3] at h2
    omega
  · obtain ⟨-, -, cS, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      F2 _ (by decide) (by decide), MachineState.getMem_setMem_eq, ← cS]
    exact cap_ne_m hv (by omega)
  · obtain ⟨hl, hp⟩ := hHi
    refine ⟨by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hl, ?_⟩
    rw [kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    refine md_elist_below hp ?_ hHk
    rw [List.length_map, ← hl]
    rcases hlv with h | h
    · exact .inl h
    · exact .inr h
  · obtain ⟨hs, hv1, hv2⟩ := hOod
    refine ⟨?_, by rw [kv _ (.inr (.inl rfl))]; exact hv1, by rw [kv _ (.inr (.inr rfl))]; exact hv2⟩
    rw [kv _ (.inl rfl), kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    exact md_sv_keep hs hHk fun he hk => he.keep hk
  · rw [k30]
    exact md_sv_keep hSq hHk fun he hk => he.keep hk

/-- The block length is not zero. -/
theorem md_shl_ne (n : Nat) : (1#64 <<< (n % 64)) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft] at this
  simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.one_shiftLeft] at this
  have h1 : 2 ^ (n % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt h1] at this
  exact absurd this (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))

/-- **A leaf's words**, `leafN`, are the mirror's at a fold below 64. -/
theorem md_leafN_eq {lv F : Nat} (h : F < 64) :
    VerifyWhirB.leafN lv F = if lv = 0 then 2 ^ (F % 64) else 2 * 2 ^ (F % 64) := by
  rw [Nat.mod_eq_of_lt h]
  unfold VerifyWhirB.leafN
  split
  · rfl
  · rw [Nat.pow_succ, Nat.mul_comm]

theorem md_mkS_of {env : Env} {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {r : Reg → Word}
    {M : MachineState} (h : Merkle.PreAlN env t root qs r M) : MkS env t root qs r M := by
  unfold MkS; exact h

/-- **`merkle`'s postcondition read**: the `Err` tag where the mirror fails; where it returns, the rows a vector of
    slices and the transcript at its state. -/
theorem md_mkQ_read {env : Env} {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {r : Reg → Word}
    {M : MachineState} {r' : Reg → Word} {X : MachineState} {a T bl : Word} {W : Nat}
    (h : MkQ env t root qs r M r' X) (h10 : r .x10 = a) (h11 : r .x11 = T) (h13 : r .x13 = bl)
    (h16 : (r .x16).toNat = W) :
    ((Model.TM.merkle root bl qs W).run t = none → X.getMem a = 18446744073709551615#64) ∧
      ∀ rows t', (Model.TM.merkle root bl qs W).run t = some (rows, t') →
        (∃ ptr cap, VecAt (ArrayAt Layouts.SliceE.byteSize Merkle.SliceWordsAt) X a ptr cap rows) ∧
          TranscriptAt env X T t' := by
  unfold MkQ Merkle.Post at h
  rw [h13, h16, h10, h11] at h
  refine ⟨fun hn => ?_, fun rows t' hs => ?_⟩
  · rw [hn] at h
    simpa [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag] using h
  · rw [hs] at h
    obtain ⟨⟨ptr, cap, hv, -⟩, hT⟩ := h
    exact ⟨⟨ptr, cap, hv⟩, hT⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- **The opening with values** (steps 343 to 351): `mk_okB` with the run: `Transcript::merkle` (`MkF`) of the
    level's queries against the root at the block length in `x8`, the run past it (`mW`'s) or the `Err` tag and its
    payload. -/
theorem mk_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 704 + needK ≤ need) (hmk : MkF env p L.merkle.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R M, N8F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, N7F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 686, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hq, hRd, hN, hS, hOP, hWS, hT30⟩, hRB, hgr, hF, hmu, hx23, hwq,
    hsub, hlv, hql, hwl, hGL⟩, hW4, hx9, hRl⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, hKV,
    h25, hx8, hnb, hHi, hOod, hSq, hLam, hWt, tk, hGk, hTk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hOp := base_openings hB hpre hre hnx (by omega)
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hb8 : M.getMem (top + 18446744073709551096#64) = regs .x15 := hN.lv.w.2.2.2.2.2.2.2.2.2.1
  have hrw : InWin env (M.getMem (top + 18446744073709551096#64)) 32 := hb8 ▸ hpre.2.2.2.2.1
  have hmk' := hmk tk s.currentRoot qs
  have hAl := md_tal_of hTk hOp
  have hP := PLift.up hpre
  clear hpre
  unfold InducedWeightT.SliceN at hq
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hWS (And.intro hT30 (And.intro hRB (And.intro hgr (And.intro hF
    (And.intro hmu (And.intro hwq (And.intro hsub (And.intro hlv (And.intro hGL (And.intro hW4 hRl))))))))))))))))))
  have hVl := PLift.up (And.intro hKV (And.intro h25 (And.intro hx8 (And.intro hnb (And.intro hHi (And.intro hOod
    (And.intro hSq (And.intro hLam (And.intro hWt (And.intro hGk (And.intro hTk hAl)))))))))))
  clear hN hRd h26 h22 h27 hS hOP hWS hT30 hRB hgr hF hmu hwq hsub hlv hGL hW4 hRl hKV h25 hx8 hnb hHi hOod hSq
    hLam hWt hGk hTk hAl
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [704] with [hL, hlim] using [hmk']
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hWS, hT30, hRB, hgr, hF, hmu, hwq, hsub, hlv, hGL, hW4, hRl⟩ := hX.down
    have hlay := env.layout
  · unfold Transcript.MerkleT.OpeningsT at hOp; exact hOp
  · have hfit := xb_fit hRB.2.2
    simp only [kM] at hfit
    rw [VerifyWhirB.mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv))
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx23)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx9)]
    generalize kQ regs m lv = K at hfit
    generalize VerifyWhirB.mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hfit ⊢
    omega
  all_goals try
    obtain ⟨hKV, -, hx8, -, -, -, hSq, -, -, -, hTk, hAl⟩ := hVl.down
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
    have hz64 : qs.length < 2 ^ 64 := by have := hSq.2.2.1; have := hSq.2.1; omega
    refine md_mkS_of ⟨⟨⟨⟨by rg; exact hTk, md_slot_1e8 _ (n := 24) (by decide) hN.lv.base.2.2.1 hlim htr hnM (by rg)
      (by rg) (by rg), by rg; rw [hb8]; exact (wg_get hKV.1.1.2.2.2.2.2.1).2.2.2,
      by rg; exact .inr (by rw [e704, hb8]; omega),
      ⟨by rg; exact BitVec.eq_of_toNat_eq (by rw [hSq.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64]),
        by rg; exact hSq.2.2.2.1⟩, by rg; exact hSq.2.2.2.2.1⟩, by rg; rw [hb8]; exact hrT⟩,
      by rg; exact hAl⟩, by rg; rw [hx8]; exact md_shl_ne _⟩
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have hout : ∀ a, Merkle.Out (updReg (Tactic.rf (R Reg.x0) L.s21.hi (top + 18446744073709550912#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (top + 18446744073709551400#64) (regs Reg.x10)
      (M.getMem (top + 18446744073709551096#64)) (R Reg.x8) (R Reg.x20) (R Reg.x23) (R Reg.x9) (R Reg.x17)
      (regs Reg.x10) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24)
      (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1408#64))
      M a → (top.toNat - 216 ≤ a.toNat ∧ a.toNat + 192 ≤ top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.opening_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hrt hret1_14 hret1_35 hret1_15 (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr h) keep1_1 hT1 hret1_29
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64 ∨ c = 18446744073709551200#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact FH _ (by decide) (by decide)
  have h704 : 704 ≤ top.toNat := by omega
  have kx : ∀ c : Word, (c = 18446744073709551496#64 ∨ c = 18446744073709551504#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    intro c hc
    have ec : (top + c).toNat + 104 ≤ top.toNat ∧ top.toNat ≤ (top + c).toNat + 120 := by
      rcases hc with rfl | rfl <;> exact ⟨by tn, by tn⟩
    refine keep1_1 _ (Tactic.le_of_toNat (by tn)) fun h => ?_
    rcases hout _ h with h | h
    · omega
    · unfold InRange at h; omega
  have hmono : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  have hb1 := hret1_32
  rw [VerifyWhirB.mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv))
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx23)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx9)] at hb1
  have R1 := rb_frame (k' := kQ regs m lv) hRB hN.lv.g.1 hret1_14 (fun b hb => by
      rcases hout b hb with h | h
      · omega
      · unfold InRange at h; omega)
    (by
      simp only [kM]; generalize kQ regs m lv = K
      generalize VerifyWhirB.mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hb1 ⊢; omega)
    h704 fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      rcases hout a ho with h | h
      · omega
      · unfold InRange at h; omega
  have gr : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => ?_]
    · exact hgr
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.opening_offset, e400] at ho
    rcases ho with h | h
    · omega
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega)] at this
      omega
  have e16 : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
    rw [BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
    rw [BitVec.add_assoc]; rfl
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m1
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m1
  obtain ⟨-, -, -, -, lRM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, -, lRX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 _
  simp only [BitVec.reduceAdd] at l1M l1X l2M l2X lRM lRX
  -- the values: kept by the call; the rows from `merkle`'s contract
  obtain ⟨hKV, h25, hx8, hnb, hHi, hOod, hSq, hLam, hWt, hGk, hTk, -⟩ := hVl.down
  have hPr := hP.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hPr.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hPr.2.2.2.2.2.1
  have hHk : HeapKept env M m1 := HeapKept.of_frame hret1_14 hnM fun a ha => by
    rcases hout a ha with h | h
    · omega
    · unfold InRange at h; omega
  have hfr : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 216 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
      rcases hout a ha with h | h
      · omega
      · unfold InRange at h; omega
  have hrk : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 →
      m1.getMem y = M.getMem y := fun y h1 h2 => rd1 y ((Nat.sub_le _ _).trans (hrt.trans h1)) fun ha => by
    rcases hout y ha with h | h
    · omega
    · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega
  have h70 : ∀ a : Word, a.toNat = top.toNat - 592 → m1.getMem a = M.getMem a := fun a e =>
    rd1 a (by omega) fun ha => by
      rcases hout a ha with h | h
      · omega
      · unfold InRange at h; omega
  have hKV1 := md_kv_keep hKV hN.lv.aV hN.lv.rV hN.lv.g.1 hHk h704 hfr hrk hR8 (h70 _ (by tn))
  have kv : ∀ c : Word, (c = 18446744073709550968#64 ∨ c = 18446744073709550984#64 ∨
      c = 18446744073709550976#64 ∨ c = 18446744073709550960#64 ∨ c = 18446744073709550952#64 ∨
      c = 18446744073709550944#64) → m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact FH _ (by decide) (by decide)
  have k488 : m1.getMem (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64) := by
    have ec : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    refine keep1_1 _ (Tactic.le_of_toNat (by tn)) fun h => ?_
    rcases hout _ h with h | h
    · omega
    · unfold InRange at h; omega
  have hF64 : FOf (LOf regs) lv < 64 := by
    have := (VerifyWhirB.folds_le (LOf regs) lv (VerifyWhirB.xl_get hRB.1).2.2.1).2; omega
  have hQ := md_mkQ_read (a := top + 18446744073709551400#64) (T := regs .x10)
    (bl := (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength)
    (W := (lvd regs cfg basis lv rate rest' s c al rs sub).leafWords) hret1_33 (by rg) (by rg)
    (by rg; exact hx8) (by rg; rw [hx9, md_leafN_eq hF64])
  have hF1 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ words : List (List (BitVec 64)),
        (m1.getMem (slLen top)).toNat = words.length ∧
        ArrayAt 16 Merkle.SliceWordsAt m1 (m1.getMem (slPtr top)) words ∧
        RunAt env m1 (regs .x10) G (mW (lvd regs cfg basis lv rate rest' s c al rs sub) nr high op ov qs lam
          words)) := by
    rcases hrun : (Model.TM.merkle s.currentRoot (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength qs
      (lvd regs cfg basis lv rate rest' s c al rs sub).leafWords).run tk with _ | ⟨words, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (md_run_mL_none _ _ _ _ _ _ _ _ hrun), hret1_34⟩, fun h => absurd (hQ.1 hrun) h⟩
    obtain ⟨⟨ptr, cap, hv⟩, hT'⟩ := hQ.2 words t' hrun
    refine ⟨fun h => absurd h (md_vecAt_tag hv), fun _ => ⟨words, ?_, ?_, t',
      hGk.trans (md_run_mL _ _ _ _ _ _ _ _ hrun),
      hT'⟩⟩
    · rw [← md_vecAt_len hv, e16]
    · have hp := hv.ptr_eq
      rw [Runtime.VecHdrT.vecPtr_eq, e8] at hp
      rw [hp]; exact hv.elems
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, hq, hRd1, hN1, ?_, ?_, ?_, ?_, hret1_30⟩, R1, gr,
    by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact hmu, hx23,
    by rw [kx _ (.inr rfl)]; exact hwq,
    fun hc => ?_,
    ⟨by rw [l1X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))), ← l1M]; exact hsub.1,
      by rw [l2X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))), ← l2M]; exact hsub.2⟩,
    by
      rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
      rcases hlv with h | h
      · exact .inl h
      · exact .inr (by omega),
    by
      simp only [Tactic.rf]
      rcases hql with h | h
      · exact .inl h
      · exact .inr (by omega),
    by
      rw [kx _ (.inl rfl), kx _ (.inr rfl)]
      rcases hwl with h | h
      · exact .inl h
      · exact .inr (by omega),
    glen_word hGL (FH _ (by decide) (by decide))⟩,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))]; exact hW4,
    by rw [lRX, kw _ (.inr (.inl rfl)), ← lRM]; exact hRl⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, hKV1.1, hKV1.2.1, h25, hKV1.2.2, ?_, ?_, ?_,
    ⟨by rw [kv _ (.inr (.inr (.inr (.inr (.inl rfl)))))]; exact hLam.1,
      by rw [kv _ (.inr (.inr (.inr (.inr (.inr rfl)))))]; exact hLam.2⟩, ?_, hF1.1, hF1.2⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    exact ownSlice_mono hOP hret1_14.1
  · unfold WS at hWS ⊢
    rw [kx _ (.inl rfl), kx _ (.inr rfl)]
    exact hWS
  · rw [FH _ (by decide) (by decide)]; exact hT30
  · obtain ⟨hl, hr⟩ := hret1_31 hc
    rw [e16, e8] at *
    refine ⟨hl.trans hx23, fun j hj => ?_⟩
    rw [hr j (by omega)]
    exact hx9
  · obtain ⟨hl, hp⟩ := hHi
    refine ⟨by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hl, ?_⟩
    rw [kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    refine md_elist_below hp ?_ hHk
    rw [List.length_map, ← hl]
    rcases hlv with h | h
    · exact .inl h
    · exact .inr h
  · obtain ⟨hs, hv1, hv2⟩ := hOod
    refine ⟨?_, by rw [kv _ (.inr (.inl rfl))]; exact hv1, by rw [kv _ (.inr (.inr (.inl rfl)))]; exact hv2⟩
    rw [kv _ (.inl rfl), kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    exact md_sv_keep hs hHk fun he hk => he.keep hk
  · rw [kv _ (.inr (.inr (.inr (.inl rfl))))]
    exact md_sv_keep hSq hHk fun he hk => he.keep hk
  · unfold WtF
    rw [k488, kx _ (.inl rfl), kx _ (.inr rfl)]
    exact md_sv_keep hWt hHk fun he hk => he.keep hk

end Rv64mc.Proof.Whir.VerifyWhirW
