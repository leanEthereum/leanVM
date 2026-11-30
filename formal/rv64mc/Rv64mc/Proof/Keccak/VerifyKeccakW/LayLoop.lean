/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.LayLoop

  `verify_keccak`'s layers with values (template labels 264 to 326): `VerifyKeccakT/Layers.lean`'s `p264` and
  `ly_loop` re-run with the run's rest. The first layer's tag (`p264W`): `Err` where its run fails (`ly_e338W`), else
  its claim copied to `sp + 0xf0` (`claimAt_copy`) and the layers' loop head with step `1` (`L293W`), or, at depth at
  most `1`, label 370 with the rest `afterLayers` (`I326W`). The loop (`ly_loopW`, measure `depth - k`): each
  `verify_layer` through `VerifyLayerW.FnTP` (`vlW_sealed`), `Err` where its run fails (`ly_e346W`), its claim copied
  back, until `depth` (label 326, `I326W`, by `layersFrom_end`). Every claim the loop sees is `Sized`
  (`sized_vl`); the first claim at `sp + 0x98` and `committed` in `s9`, `s8` are kept for the outputs.

  ## Main definitions

  * `FO`, `L293W`, `I326W`

  ## Main results

  * `fo_set`, `tr_fo`, `claimAt_slot`, `muW_words_keep`, `claimAt_words`, `claim_fkW`, `muW_tag`, `claimAt_tag`,
    `err3_tag`, `post_none`
  * `ly_e338W`, `ly_e346W`, `p264W`, `ly_loopW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.LayCalls

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **Only the frame written**: every word below `top - 2544` or from `top` on kept. -/
def FO (top : Word) (M M' : MachineState) : Prop :=
  ∀ b : Word, b.toNat + 2544 < top.toNat ∨ top.toNat ≤ b.toNat → M'.getMem b = M.getMem b

theorem fo_refl : FO top M M := fun _ _ => rfl

/-- `FO` across a store into the frame. -/
theorem fo_set {X : MachineState} {d v : Word} (h : FO top M X) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hd : 18446744073709549072 ≤ d.toNat) : FO top M (X.setMem (top + d) v) := fun b hb => by
  have := slot_eq (env := env) hlim hd
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact h b hb

/-- **The transcript kept by stores into the frame.** -/
theorem tr_fo {M' : MachineState} {tk : Model.TState} (ht : TranscriptAt env M (regs .x11) tk)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hfo : FO top M M') : TranscriptAt env M' (regs .x11) tk :=
  ht.stack hB.2.2.1.1.2 hT (VerifyLayerW.proofSafe_of_owned hB.2.2.1) hB.1.1.2.1 fun b hb => hfo b (by omega)

/-- **A frame claim kept by a store into the frame** apart from it. -/
theorem claimAt_slot {X : MachineState} {c d v : Word} {cl : KeccakClaim} (h : ClaimAt env X (top + c) cl)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat + 88 < 18446744073709551616)
    (hd : 18446744073709549072 ≤ d.toNat) (hap : d.toNat + 8 ≤ c.toNat ∨ c.toNat + 88 ≤ d.toNat) :
    ClaimAt env (X.setMem (top + d) v) (top + c) cl := by
  have ec := slot_eq (env := env) hlim hc
  have ed := slot_eq (env := env) hlim hd
  have := env.layout
  exact claimAt_keepW h (by omega) (by rw [next_slot hlim hd]) fun b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **A vector kept by its three header words** and the heap below `NEXT`. -/
theorem muW_words_keep {X : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs) (hh : HeapKept env M X)
    (h0 : X.getMem a = M.getMem a) (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64))
    (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) : MuW env X a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep (hh.keeps hl)⟩, hh.live hl⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
  · rw [Runtime.VecHdrT.vecCap_eq, h0, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
  · rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq

/-- **A claim kept by its eleven words** and the heap below `NEXT`. -/
theorem claimAt_words {X : MachineState} {a : Word} {cl : KeccakClaim} (h : ClaimAt env M a cl)
    (hh : HeapKept env M X)
    (hw : ∀ j, j < 11 → X.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j))) :
    ClaimAt env X a cl := by
  have w : ∀ (k j : Nat), a + BitVec.ofNat 64 k + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (k + j) :=
    fun k j => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hv : ∀ {xs : List E} (k : Nat), k + 24 ≤ 88 → k % 8 = 0 → MuW env M (a + BitVec.ofNat 64 k) xs →
      MuW env X (a + BitVec.ofNat 64 k) xs := fun k hk h8 h' =>
    muW_words_keep h' hh (by have := hw (k / 8) (by omega); rwa [show 8 * (k / 8) = k by omega] at this)
      (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, w]; have := hw (k / 8 + 1) (by omega)
          rwa [show 8 * (k / 8 + 1) = k + 8 by omega] at this)
      (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, w]; have := hw (k / 8 + 2) (by omega)
          rwa [show 8 * (k / 8 + 2) = k + 16 by omega] at this)
  obtain ⟨h0, h24, h48, e0, e1⟩ := h
  refine ⟨hv 0 (by decide) (by decide) h0, hv 24 (by decide) (by decide) h24, hv 48 (by decide) (by decide) h48,
    ?_, ?_⟩
  · simp only [Layouts.KeccakClaim.value, Layouts.E.c0] at e0 ⊢
    rw [w] at e0 ⊢; rw [hw 9 (by decide)]; exact e0
  · simp only [Layouts.KeccakClaim.value, Layouts.E.c1] at e1 ⊢
    rw [w] at e1 ⊢; rw [hw 10 (by decide)]; exact e1

/-- **A frame claim kept by a call** writing the `n` bytes at `top + s` apart from it and keeping the heap. -/
theorem claim_fkW {X : MachineState} {s c : Word} {n : Nat} {cl : KeccakClaim} (h : ClaimAt env M (top + c) cl)
    (hf : FK top s n M X) (hh : HeapKept env M X) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hs : 18446744073709549072 ≤ s.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 < 18446744073709551616) (hd : c.toNat + 88 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) :
    ClaimAt env X (top + c) cl := by
  have ec := slot_eq (env := env) hlim hc
  refine claimAt_words h hh fun j hj => ?_
  have e : (top + c + BitVec.ofNat 64 (8 * j)).toNat = (top + c).toNat + 8 * j := toNat_add_ofNat (by omega)
  exact hf _ (by omega) (by omega) (by omega)

/-- **A vector's first word is not the niche**: its capacity is below `2^63`. -/
theorem muW_tag {a : Word} {xs : List E} (h : MuW env M a xs) : M.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have h1 := hv.cap_eq
  have h2 := hv.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq] at h1
  intro h
  rw [h] at h1
  have := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **A claim's first word is not the niche.** -/
theorem claimAt_tag {a : Word} {c : KeccakClaim} (h : ClaimAt env M a c) : M.getMem a ≠ 18446744073709551615#64 :=
  by simpa only [Layouts.KeccakClaim.mu, BitVec.add_zero] using muW_tag h.1

/-- An `Err`'s three stores leave the niche in the result's first word. -/
theorem err3_tag (hC : Ctx env top regs m) (u v : Word) :
    (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) u).setMem (regs .x10 + 16#64)
      v).getMem (regs .x10) = 18446744073709551615#64 := by
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- **`Post` where the run fails**: the niche in the result's first word. -/
theorem post_none {t : Model.TState} {inst output : List E} {r' : Reg → Word} {M' : MachineState}
    (hn : (Model.verifyKeccakRust (shOf regs) inst output).run t = none)
    (ht : M'.getMem (regs .x10) = 18446744073709551615#64) :
    Spec.Keccak.VerifyKeccak.Post env t inst output regs m r' M' := by
  unfold Spec.Keccak.VerifyKeccak.Post
  rw [hn]
  simpa only [Layouts.ResultKeccakOpenings.tagOffset, Layouts.ResultKeccakOpenings.Err.tag, BitVec.add_zero]
    using ht

set_option rv_sym.heap true in
/-- **`verify_layer`'s first `Err` with values** (label 338): the run fails, to the epilogue. -/
theorem ly_e338W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709549072#64 ∧ R .x11 = 18446744073709551615#64 ∧ R .x10 = regs .x10) ∧
      BaseM env ret top regs m M) ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hn⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨⟨rfl, ly_err3 hX.down hC hlim _ _⟩, post_none hn (err3_tag hC _ _)⟩

set_option rv_sym.heap true in
/-- **A later `verify_layer`'s `Err` with values** (label 346): the run fails, to the epilogue. -/
theorem ly_e346W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709549072#64 ∧ R .x12 = 18446744073709551615#64 ∧ R .x13 = regs .x10) ∧
      BaseM env ret top regs m M) ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 692, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hn⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨⟨rfl, ly_err3 hX.down hC hlim _ _⟩, post_none hn (err3_tag hC _ _)⟩

/-- **The layers' loop head with values** (label 293), `k` the step: `L293`, and what is left from step `k` with the
    claim `c` at `sp + 0xf0` (`Sized`), from the transcript `tk`; `committed` in `s9`, `s8`, the first claim at
    `sp + 0x98`. -/
def L293W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (k : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  L293 env ret top regs m k R M ∧ ∃ (first : KeccakClaim) (committed : E) (c : KeccakClaim) (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (layersFrom (shOf regs) inst first committed k.toNat c).run tk ∧
    TranscriptAt env M (regs .x11) tk ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 ∧
    ClaimAt env M (top + 18446744073709549224#64) first ∧ ClaimAt env M (top + 18446744073709549312#64) c ∧
    Sized c

/-- **After the layers with values** (label 326, and label 370 at depth at most `1`): `I326`, and what is left
    `afterLayers` with the last claim `c` at `sp + 0xf0`, from the transcript `tk`; `committed` in `s9`, `s8`, the
    first claim at `sp + 0x98`. -/
def I326W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I326 env ret top regs m R M ∧ ∃ (first : KeccakClaim) (committed : E) (c : KeccakClaim) (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (afterLayers (shOf regs) inst first committed c).run tk ∧
    TranscriptAt env M (regs .x11) tk ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 ∧
    ClaimAt env M (top + 18446744073709549224#64) first ∧ ClaimAt env M (top + 18446744073709549312#64) c

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- `FO` across a chain of stores into the frame. -/
local macro "foK" : tactic => `(tactic| ((repeat (refine fo_set ?_ hlim (by decide))); exact fo_refl))

set_option hygiene false in
/-- The claim copied from `sp + 0x560` to `sp + 0xf0` `ClaimT` (`hc1`: the source's at the copy's memory). -/
local macro "claimC" : tactic => `(tactic| (
  have hA := vecOk_of hc1.2.2.1
  have hB' := vecOk_of hc1.2.2.2.1
  have hC' := vecOk_of hc1.2.2.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hA hB' hC'
  simp only [VerifyLayerT.ClaimT, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨(ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).1,
    (ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).2,
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hA.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hB'.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hC'.mono (by nxf; exact le_refl _))⟩))

set_option hygiene false in
/-- The first claim kept through the eleven stores of a claim's copy into `sp + 0xf0`. -/
local macro "claimK" : tactic => `(tactic| (
  iterate 11 (refine ly_claim_slot ?_ hlim (by decide) (by decide) (by decide) (by decide))))

set_option hygiene false in
/-- A claim with values kept through the eleven stores of a claim's copy into `sp + 0xf0`. -/
local macro "claimKW" : tactic => `(tactic| (
  iterate 11 (refine claimAt_slot ?_ (by (try nxf); exact hnx1) hlim (by decide) (by decide) (by decide) (by decide))))

set_option hygiene false in
/-- The claim with values at `sp + 0x560` (`hm1`) copied to `sp + 0xf0`. -/
local macro "claimCW" : tactic => `(tactic| (
  refine claimAt_copy (a := top + 18446744073709550448#64) (by claimKW; exact hm1) (by rdf) (by rdf) (by rdf)
    (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf)))

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on. -/
local macro "f2K" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; exact g1, by rdf; exact g2, by rdf; exact g3, by rdf; exact g4⟩))

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on and through a call's `FK` (`f1`) at `sp + 0x560`. -/
local macro "f2KF" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1,
    by rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2,
    by rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3,
    by rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4⟩))

set_option rv_sym.heap true in
/-- **The first layer's result with values** (label 264): its `Err` where the run fails (`ly_e338W`), else its
    claim copied into `sp + 0xf0`, then the layers' loop head with step `1`, or at depth at most `1` label 370 with
    the rest `afterLayers`. -/
theorem p264W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstk : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, L293W env ret top regs m t inst output 1#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩)
    (hone : ∀ R M, I326W env ret top regs m t inst output R M ∧ (regs .x13).toNat ≤ 1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 740, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hc0, hcl, hB⟩, first, committed, tk, hrun, h25, h24, hfa, hsz, hmt⟩
  have hlim := hstk
  have htop := hW.top_le
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 :=
    ⟨h2, h19, h20, h27, h25, h24⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 hcl)))
  have hV := fun (_ : True) => And.intro hrun (And.intro hfa (And.intro hsz hmt))
  clear hB hF hc0 hcl h2 h19 h20 h27 h25 h24 hrun hfa hsz hmt
  rv_introT hR
  rv_symT hp stop [676, 586, 740] with [hlim]
  · obtain ⟨hB, hF, -, -⟩ := hX.down
    obtain ⟨hrun, -, -, hmt⟩ := hV trivial
    refine ly_e338W env p i L hp hlim hW hC hfin _ _ ⟨⟨⟨rfl, rfl, hF.1⟩, hB⟩, ?_⟩
    rcases hr : (Model.verifyLayerRust (shOf regs) 0 first).run tk with _ | ⟨c', t'⟩
    · rw [hrun, afterFirst_eq]; exact run_bind_none hr
    · rw [hr] at hmt; exact absurd hc (claimAt_tag hmt.1)
  all_goals
    obtain ⟨hB, hF, hc0, hcl⟩ := hX.down
    obtain ⟨hrun, hfa, hsz, hmt⟩ := hV trivial
    have hc1 := hcl hc_1
    have hnx1 := hnM
    rcases hr : (Model.verifyLayerRust (shOf regs) 0 first).run tk with _ | ⟨c', t'⟩ <;> rw [hr] at hmt
    on_goal 1 => exact absurd hmt hc_1
    obtain ⟨hm1, hT1⟩ := hmt
    have hrun' := hrun.trans ((congrArg (fun x => StateT.run x tk) (afterFirst_eq _ _ _ _)).trans
      (run_bind_some hr))
    have hsz' := sized_vl (shOf regs) 0 first hsz tk c' t' hr
  · have hd1 : (regs .x13).toNat ≤ 1 := by
      have := BitVec.le_def.1 hc
      simp only [BitVec.toNat_ofNat] at this
      exact this
    refine hone _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, h4, by f2K, by claimK; exact hc0, by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact hB⟩, first, committed, c', t', ?_, tr_fo hT1 hB hlim hT (by foK), rfl, rfl,
      by claimKW; exact hfa, by claimCW⟩, hd1⟩
    rw [hrun', layersFrom_end]
    exact hd1
  · refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.lt_def.mp hc, h4, by f2K,
      by claimK; exact hc0, by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact hB⟩,
      first, committed, c', t', hrun', tr_fo hT1 hB hlim hT (by foK), rfl, rfl, by claimKW; exact hfa, by claimCW,
      hsz'⟩

set_option rv_sym.heap true in
/-- **The layers' loop with values** (label 293), measure `depth - k`: `verify_layer(step k)` through
    `VerifyLayerW.FnTP` on the claim at `sp + 0xf0` into `sp + 0x560`, its `Err` where the run fails (`ly_e346W`),
    else its claim copied into `sp + 0xf0`, then the head with `k + 1` or, at `depth`, label 326 with the rest
    `afterLayers`. -/
theorem ly_loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 2544 + needV ≤ need)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hls : regs .x15 = regs .x12)
    (hd : (regs .x13).toNat ≤ 12)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, I326W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ k, (regs .x13).toNat - k.toNat = n ∧ L293W env ret top regs m t inst output k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  refine Total.loop (I := rvIsa) _ fun n R M ⟨k, hkn, hI, first, committed, c, tk, hrun, hTt, h25, h24, hfa, hca,
    hsz⟩ ih => ?_
  obtain ⟨h2, h19, h20, h27, h8, h18, h21, h26, hk, h4, hF, hc0, hcf, h23, h22, hB⟩ := hI
  have hvl' := vlW_sealed (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549312#64) hvl hC.tO
    hlim htop h16 hT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (shOf regs) k.toNat c
    tk
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x8 = top + 18446744073709549336#64 ∧ R .x18 = top + 18446744073709550472#64 ∧
    R .x21 = 18446744073709551615#64 ∧ R .x26 = k ∧ R .x25 = (Model.limbs committed).1 ∧
    R .x24 = (Model.limbs committed).2 := ⟨h2, h19, h20, h27, h8, h18, h21, h26, h25, h24⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hrun' : (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (Model.verifyLayerRust (shOf regs) k.toNat c >>= layersFrom (shOf regs) inst first committed
        (k.toNat + 1)).run tk := hrun.trans (by rw [layersFrom_step c hk])
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 hcf)))
  have hV := fun (_ : True) => And.intro hrun' (And.intro hTt (And.intro hfa (And.intro hca hsz)))
  clear hB hF hc0 hcf h2 h19 h20 h27 h8 h18 h21 h26 h23 h22 h25 h24 hrun hrun' hTt hfa hca hsz
  rv_introT hR
  rv_symT hp stop [692, 652] with [hL, hlim] using [hvl']
  · obtain ⟨hB, -, -, hcf⟩ := hX.down
    obtain ⟨-, hTt, -, hca, hsz⟩ := hV trivial
    unfold VlPreW
    refine ⟨by unfold VlPre; exact ⟨rfl, rfl, rfl, rfl, hcf, hB⟩, by rg; rw [hls], by rg, by omega, hTt, hca,
      hsz⟩
  all_goals
    unfold VlQW at hret1_16
    obtain ⟨hvp, hh1, hm⟩ := hret1_16
    unfold VlPost at hvp
    obtain ⟨b1, f1, hcl⟩ := hvp
    obtain ⟨-, hF, hc0, -⟩ := hX.down
    obtain ⟨hrun, -, hfa, -, hsz⟩ := hV trivial
    have hn1 := hret1_14.1
    have hfa1 := claim_fkW hfa f1 hh1 hlim (by decide) (by decide) (by decide) (by decide)
    have hnx1 := b1.1.1.2.1
  · refine ly_e346W env p i L hp hlim hW hC hfin _ _ ⟨⟨⟨rfl, rfl, ?_⟩, b1⟩, ?_⟩
    · rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]
      exact hF.1
    · rcases hr : (Model.verifyLayerRust (shOf regs) k.toNat c).run tk with _ | ⟨c', t'⟩
      · exact hrun.trans (run_bind_none hr)
      · rw [hr] at hm; exact absurd hc (claimAt_tag hm.1)
  all_goals
    have hc1 := hcl hc_1
    have hc0' := ly_claim_fk hc0 f1 hn1 hlim (by decide) (by decide) (by decide) (by decide)
    clear hc0
    rcases hr : (Model.verifyLayerRust (shOf regs) k.toNat c).run tk with _ | ⟨c', t'⟩ <;> rw [hr] at hm
    on_goal 1 => exact absurd hm hc_1
    obtain ⟨hm1, hT1⟩ := hm
    have hrun1 := hrun.trans (run_bind_some hr)
    have hsz' := sized_vl (shOf regs) k.toNat c hsz tk c' t' hr
  · obtain ⟨e1, e2⟩ := ly_step hk hc
    refine ih _ _ _ (by rw [e1]; omega) ⟨k + 1#64, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e2, h4, by f2KF,
      by claimK; exact hc0', by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact b1⟩,
      first, committed, c', t', by rw [e1]; exact hrun1, tr_fo hT1 b1 hlim hT (by foK), rfl, rfl,
      by claimKW; exact hfa1, by claimCW, hsz'⟩
  · have e1 : (k + 1#64).toNat = k.toNat + 1 := toNat_add_ofNat (by have := (regs .x13).isLt; omega)
    refine hout _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, by f2KF, by claimK; exact hc0', by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact b1⟩, first, committed, c', t', ?_, tr_fo hT1 b1 hlim hT (by foK), rfl, rfl,
      by claimKW; exact hfa1, by claimCW⟩
    rw [hrun1, layersFrom_end]
    show (regs .x13).toNat ≤ k.toNat + 1
    rw [hc, e1]

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.p264W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.p264W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ly_loopW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ly_loopW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.fo_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.fo_refl

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.fo_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.fo_set

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.tr_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.tr_fo

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_slot

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.muW_words_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.muW_words_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_words

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claim_fkW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claim_fkW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.muW_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.muW_tag

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_tag

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.err3_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.err3_tag

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.post_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.post_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ly_e338W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ly_e338W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ly_e346W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ly_e346W
