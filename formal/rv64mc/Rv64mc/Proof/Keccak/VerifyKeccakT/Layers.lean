/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Layers

  `verify_keccak`'s parts from `last` to the layers' end: the committed outputs' `next_scalar` (`p214`, label 214),
  `mu`'s `eq_kernel`, the first claim into `sp + 0x98` and the first `verify_layer` (`p231`, label 231), the copy of
  its result into `sp + 0xf0` (`p264`, label 264), and the layers' loop (`ly_loop`, label 293, measure
  `depth - step`), ending at label 326 or (one layer) 370 with `I326`. The errors' three stores into the result
  (`ly_e225`, `ly_e338`, `ly_e346`) go to the epilogue.

  ## Main definitions

  * `J264`, `L293`

  ## Main results

  * `ly_err3`, `ly_e225`, `ly_e338`, `ly_e346`, `p214`, `p231`, `p264`, `ly_loop`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Inv
import Rv64mc.Gen.Tmpl.Verifier.Keccak.VerifyKeccak

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **An `Err`'s three words stored into the result**: `BaseM` kept, `ResOk` vacuous. -/
theorem ly_err3 (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (a b : Word) :
    BaseM env ret top regs m
        (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b) ∧
      ResOk env (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem
        (regs .x10 + 16#64) b) (regs .x10) := by
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_res (a := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _) (by omega)
  obtain ⟨b2, -⟩ := base_res (a := regs .x10 + 8#64) (v := a) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, -⟩ := base_res (a := regs .x10 + 16#64) (v := b) b2 hC hlim (by omega) (by omega)
  refine ⟨b3, fun h => absurd ?_ h⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`next_scalar`'s `Err` into the result** (label 225, after the result's address is loaded into `a1`), to the
    epilogue. -/
theorem ly_e225 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x10 = 18446744073709551615#64 ∧ R .x11 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 450, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨rfl, ly_err3 hX.down hC hlim _ _⟩

set_option rv_sym.heap true in
/-- **`verify_layer`'s first `Err` into the result** (label 338, the result's address in `a0`, the niche in `a1`),
    to the epilogue. -/
theorem ly_e338 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x11 = 18446744073709551615#64 ∧ R .x10 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨rfl, ly_err3 hX.down hC hlim _ _⟩

set_option rv_sym.heap true in
/-- **A later `verify_layer`'s `Err` into the result** (label 346, the result's address in `a3`, the niche in `a2`),
    to the epilogue. -/
theorem ly_e346 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x12 = 18446744073709551615#64 ∧ R .x13 = regs .x10) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 692, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨rfl, ly_err3 hX.down hC hlim _ _⟩

/-- **A frame vector kept by a call** writing the `n` bytes at `top + s` apart from it, `NEXT` not lowered. -/
theorem ly_vec_fk {s c : Word} {n : Nat} {X : MachineState} (h : VecT env M (top + c) 16) (hf : FK top s n M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hs : 18446744073709549072 ≤ s.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 24 < 18446744073709551616) (hd : c.toNat + 24 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) :
    VecT env X (top + c) 16 := by
  have e8 : top + c + 8#64 = top + (c + 8#64) := BitVec.add_assoc _ _ _
  have e16 : top + c + 16#64 = top + (c + 16#64) := BitVec.add_assoc _ _ _
  have c8 : (c + 8#64).toNat = c.toNat + 8 := toNat_add_ofNat (by omega)
  have c16 : (c + 16#64).toNat = c.toNat + 16 := toNat_add_ofNat (by omega)
  refine vecT_of h.1 h.2.1.2.1 (fk_rd hf hlim hs hc (by omega)) ?_ ?_ ((vecOk_of h).mono hn)
  · rw [e8, fk_rd hf hlim hs (by omega) (by omega)]
  · rw [e16, fk_rd hf hlim hs (by omega) (by omega)]

/-- **`F2` kept by a call** writing the `n` bytes at `top + s`, at or above `sp + 0x48`. -/
theorem ly_f2_fk {s : Word} {n : Nat} {X : MachineState} (h : F2 top regs M) (hf : FK top s n M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549144 ≤ s.toNat) : F2 top regs X := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs' : 18446744073709549072 ≤ s.toNat := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fk_rd hf hlim hs' (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact h1
  · rw [fk_rd hf hlim hs' (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact h2
  · rw [fk_rd hf hlim hs' (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact h3
  · rw [fk_rd hf hlim hs' (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact h4

set_option rv_sym.heap true in
/-- **The committed outputs' `next_scalar`** (label 214) into `sp + 0x560`, skipped when `12 < depth` (one
    segment): its `Err` to `ly_e225`, else label 231 with `I214`. -/
theorem p214 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 2544 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, I214 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hns' := ns_sealed (ret := ret) (s := 18446744073709550448#64) hns hC.tO hlim hW.top_le h16 (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV hW8)))
  clear hB hF hV hW8 h2 h19 h20 h27
  rv_introT hR
  rv_symT hp stop [450, 462] with [hL, hlim] using [hns']
  · obtain ⟨hB, hF, hV, hW8⟩ := hX.down
    exact hok _ _ ⟨rfl, rfl, rfl, rfl, h4, hF, hV, hW8, hB⟩
  · unfold TrPre; exact ⟨rfl, rfl, rfl, hX.down.1⟩
  all_goals
    unfold NsPost at hret1_16
    obtain ⟨b1, f1⟩ := hret1_16
    obtain ⟨-, hF, hV, hW8⟩ := hX.down
    have hn1 := hret1_14.1
  · refine hok _ _ ⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk hF f1 hlim (by decide),
      ly_vec_fk hV f1 hn1 hlim (by decide) (by decide) (by decide) (by decide), ?_, b1⟩
    rw [fk_rd (c := 18446744073709549096#64) f1 hlim (by decide) (by decide) (by decide)]
    exact hW8.mono hn1
  · refine ly_e225 env p i L hp hlim hW hC hfin _ _ ⟨⟨rfl, rfl, ?_⟩, b1⟩
    rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]
    exact hF.1

/-- A frame range `top + c` of `n` bytes: in a window and 8-byte aligned. -/
theorem ly_win {c : Word} {n : Nat} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) (hc : 18446744073709549072 ≤ c.toNat)
    (hn : c.toNat + n ≤ 18446744073709551616) (h8 : c.toNat % 8 = 0) :
    InWin env (top + c) n ∧ (top + c).toNat % 8 = 0 := by
  have := slot_eq hlim hc
  exact ⟨.inr ⟨by omega, by omega⟩, by omega⟩

/-- **A frame claim kept by a call** writing the `n` bytes at `top + s` apart from it, `NEXT` not lowered. -/
theorem ly_claim_fk {s c : Word} {n : Nat} {X : MachineState} (h : VerifyLayerT.ClaimT env M (top + c))
    (hf : FK top s n M X) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549072 ≤ s.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat + 88 < 18446744073709551616)
    (hd : c.toNat + 88 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) : VerifyLayerT.ClaimT env X (top + c) := by
  obtain ⟨hw, ha, h0, h24, h48⟩ := h
  have e24 : top + c + 24#64 = top + (c + 24#64) := BitVec.add_assoc _ _ _
  have e48 : top + c + 48#64 = top + (c + 48#64) := BitVec.add_assoc _ _ _
  have c24 : (c + 24#64).toNat = c.toNat + 24 := toNat_add_ofNat (by omega)
  have c48 : (c + 48#64).toNat = c.toNat + 48 := toNat_add_ofNat (by omega)
  refine ⟨hw, ha, ly_vec_fk h0 hf hn hlim hs hc (by omega) (by omega), ?_, ?_⟩
  · rw [e24] at h24 ⊢; exact ly_vec_fk h24 hf hn hlim hs (by omega) (by omega) (by omega)
  · rw [e48] at h48 ⊢; exact ly_vec_fk h48 hf hn hlim hs (by omega) (by omega) (by omega)

/-- `instance`'s first four elements as `eq_kernel`'s point. -/
theorem ly_inst4 (hC : Ctx env top regs m) (h4 : 4 ≤ (regs .x15).toNat) :
    Multilinear.EqKernelT.SliceT env (regs .x14) (4#64).toNat := by
  rcases hC.sI.take (k := 4) h4 with h | ⟨-, hw, ha⟩
  · exact .inl h
  · exact .inr ⟨hw, ha⟩

/-- After the first `verify_layer` (label 264): the transcript in `s11`, `F2`, the first claim `ClaimT`, the result
    at `sp + 0x560` `ClaimT` unless `Err`. -/
def J264 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549224#64) ∧
    (M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      VerifyLayerT.ClaimT env M (top + 18446744073709550448#64)) ∧ BaseM env ret top regs m M

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- A frame header `top + c` (literal) in a window and aligned. -/
local macro "lw" : tactic => `(tactic| exact (ly_win hlim htop h16 (by decide) (by decide) (by decide)))

set_option hygiene false in
/-- The first claim at `sp + 0x98` `ClaimT` through its stores (`hmuOk`, `hptOk`, `hW8`: its vectors' words). -/
local macro "claim0" : tactic => `(tactic| (
  simp only [VerifyLayerT.ClaimT, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨(ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).1,
    (ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).2,
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hmuOk.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hptOk.mono (by nxf; exact hn1)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hW8.mono (by nxf; exact hn1))⟩))

set_option rv_sym.heap true in
/-- **`mu`'s `eq_kernel`, the first claim and the first `verify_layer`** (label 231): `eq_kernel(&instance[..4])`
    into `sp + 0x560`, the claim `(mu, point, weights, committed + last)` into `sp + 0x98`, `verify_layer` on it into
    `sp + 0x560`, to label 264 with `J264`. -/
theorem p231 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needV : Nat} (hnK : 2544 + needK ≤ need) (hnV : 2544 + needV ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hvl : VerifyLayerT.specT env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, J264 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I214 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hV, hW8, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hek' := ek_sealed (ret := ret) (s := 18446744073709550448#64) hek hC.tO hlim htop h16 (by decide)
    (by decide) (by decide)
  have hvl' := vl_sealed (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549224#64) hvl hC.tO hlim
    htop h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hV hW8)))
  clear hB hF hV hW8 h2 h19 h20 h27
  rv_introT hR
  rv_symT hp stop [528] with [hL, hlim] using [hek', hvl']
  · obtain ⟨hB, hF, -, -⟩ := hX.down
    unfold EkPre
    refine ⟨rfl, rfl, ?_, hB⟩
    rw [hF.2.2.1]
    exact ly_inst4 hC h4
  all_goals
    unfold VPost at hret1_16
    obtain ⟨b1, f1, hmu⟩ := hret1_16
    obtain ⟨-, hF, hV, hW8⟩ := hX.down
    have hn1 := hret1_14.1
    have hmuOk := vecOk_of hmu
    have hptOk := vecOk_of hV
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmuOk hptOk
  · unfold VlPre
    refine ⟨rfl, rfl, rfl, rfl, ?_, by bmf; exact b1⟩
    claim0
  · unfold VlPost at hret2_16
    obtain ⟨b2, f2, hcl⟩ := hret2_16
    have hn2 := hret2_14.1
    refine hok _ _ ⟨rfl, rfl, rfl, rfl, h4, ly_f2_fk ?_ f2 hlim (by decide),
      ly_claim_fk (by claim0) f2 hn2 hlim (by decide) (by decide) (by decide) (by decide), hcl, b2⟩
    obtain ⟨g1, g2, g3, g4⟩ := hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1
    · rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2
    · rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3
    · rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4

/-- **A frame claim kept by a store into the frame** apart from its first `72` bytes. -/
theorem ly_claim_slot {c d v : Word} (h : VerifyLayerT.ClaimT env M (top + c))
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 < 18446744073709551616) (hd : 18446744073709549072 ≤ d.toNat)
    (hap : d.toNat + 8 ≤ c.toNat ∨ c.toNat + 72 ≤ d.toNat) :
    VerifyLayerT.ClaimT env (M.setMem (top + d) v) (top + c) := by
  have ec := slot_eq hlim hc
  have ed := slot_eq hlim hd
  have hn : (env.next M).toNat ≤ (env.next (M.setMem (top + d) v)).toNat := by rw [next_slot hlim hd]
  obtain ⟨hw, ha, h0, h24, h48⟩ := h
  have e24 : (top + c + 24#64).toNat = (top + c).toNat + 24 := toNat_add_ofNat (by omega)
  have e48 : (top + c + 48#64).toNat = (top + c).toNat + 48 := toNat_add_ofNat (by omega)
  have rd : ∀ b : Word, (top + c).toNat ≤ b.toNat → b.toNat < (top + c).toNat + 72 →
      (M.setMem (top + d) v).getMem b = M.getMem b := fun b h1 h2 =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  exact ⟨hw, ha, Layout.FormReprT.vecT_keep h0 hn fun b h1 h2 => rd b h1 (by omega),
    Layout.FormReprT.vecT_keep h24 hn fun b h1 h2 => rd b (by omega) (by omega),
    Layout.FormReprT.vecT_keep h48 hn fun b h1 h2 => rd b (by omega) (by omega)⟩

/-- The layers' loop head (label 293), `k` the step: the stack pointer, `log_steps`, `depth`, the transcript, the
    copy's bases `sp + 0x108` and `sp + 0x578` in `s0`, `s2`, the niche in `s5`, `k` in `s10` (below `depth`), `F2`,
    both claims `ClaimT`, the last claim's `mu` in `s7`, `s6`, `BaseM`. -/
def L293 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    R .x8 = top + 18446744073709549336#64 ∧ R .x18 = top + 18446744073709550472#64 ∧
    R .x21 = 18446744073709551615#64 ∧ R .x26 = k ∧ k.toNat < (regs .x13).toNat ∧ 4 ≤ (regs .x15).toNat ∧
    F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549224#64) ∧
    VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64) ∧
    BaseM env ret top regs m M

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
/-- `F2` read through stores into the frame from `sp + 0xf0` on. -/
local macro "f2K" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; exact g1, by rdf; exact g2, by rdf; exact g3, by rdf; exact g4⟩))

set_option rv_sym.heap true in
/-- **The first layer's result into `sp + 0xf0`** (label 264): its `Err` to `ly_e338`, else the copy, then the
    layers' loop head (label 293) with step `1`, or with one layer label 370 with `I326`. -/
theorem p264 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, L293 env ret top regs m 1#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩)
    (hone : ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 740, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J264 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hc0, hcl, hB⟩
  have hlim := hstk
  have htop := hW.top_le
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 := ⟨h2, h19, h20, h27⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 hcl)))
  clear hB hF hc0 hcl h2 h19 h20 h27
  rv_introT hR
  rv_symT hp stop [676, 586, 740] with [hlim]
  · obtain ⟨hB, hF, -, -⟩ := hX.down
    exact ly_e338 env p i L hp hlim hW hC hfin _ _ ⟨⟨rfl, rfl, hF.1⟩, hB⟩
  all_goals
    obtain ⟨hB, hF, hc0, hcl⟩ := hX.down
    have hc1 := hcl hc_1
  · refine hone _ _ ⟨rfl, rfl, rfl, rfl, h4, by f2K, by claimK; exact hc0, by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact hB⟩
  · refine hloop _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.lt_def.mp hc, h4, by f2K,
      by claimK; exact hc0, by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact hB⟩

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on and through a call's `FK` (`f1`) at `sp + 0x560`. -/
local macro "f2KF" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1,
    by rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2,
    by rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3,
    by rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4⟩))

/-- The step `k + 1` below `depth` when it differs from it, `k` below it. -/
theorem ly_step {k d : Word} (hk : k.toNat < d.toNat) (hne : ¬ d = k + 1#64) :
    (k + 1#64).toNat = k.toNat + 1 ∧ (k + 1#64).toNat < d.toNat := by
  have e : (k + 1#64).toNat = k.toNat + 1 := toNat_add_ofNat (by have := d.isLt; omega)
  refine ⟨e, ?_⟩
  have : d.toNat ≠ (k + 1#64).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  omega

set_option rv_sym.heap true in
/-- **The layers' loop** (label 293), measure `depth - k`: `verify_layer(step k)` on the claim at `sp + 0xf0` into
    `sp + 0x560`, its `Err` to `ly_e346`, else its result copied into `sp + 0xf0`, then the head with `k + 1` or,
    at `depth`, label 326 with `I326`. -/
theorem ly_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 2544 + needV ≤ need)
    (hvl : VerifyLayerT.specT env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ k, (regs .x13).toNat - k.toNat = n ∧ L293 env ret top regs m k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hvl' := vl_sealed (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549312#64) hvl hC.tO hlim
    htop h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine Total.loop (I := rvIsa) _ fun n R M ⟨k, hkn, hI⟩ ih => ?_
  obtain ⟨h2, h19, h20, h27, h8, h18, h21, h26, hk, h4, hF, hc0, hcf, h23, h22, hB⟩ := hI
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x8 = top + 18446744073709549336#64 ∧ R .x18 = top + 18446744073709550472#64 ∧
    R .x21 = 18446744073709551615#64 ∧ R .x26 = k := ⟨h2, h19, h20, h27, h8, h18, h21, h26⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 hcf)))
  clear hB hF hc0 hcf h2 h19 h20 h27 h8 h18 h21 h26 h23 h22
  rv_introT hR
  rv_symT hp stop [692, 652] with [hL, hlim] using [hvl']
  · obtain ⟨hB, -, -, hcf⟩ := hX.down
    unfold VlPre
    exact ⟨rfl, rfl, rfl, rfl, hcf, hB⟩
  all_goals
    unfold VlPost at hret1_16
    obtain ⟨b1, f1, hcl⟩ := hret1_16
    obtain ⟨-, hF, hc0, -⟩ := hX.down
    have hn1 := hret1_14.1
  · refine ly_e346 env p i L hp hlim hW hC hfin _ _ ⟨⟨rfl, rfl, ?_⟩, b1⟩
    rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]
    exact hF.1
  all_goals
    have hc1 := hcl hc_1
    have hc0' := ly_claim_fk hc0 f1 hn1 hlim (by decide) (by decide) (by decide) (by decide)
    clear hc0
  · obtain ⟨e1, e2⟩ := ly_step hk hc
    refine ih _ _ _ (by rw [e1]; omega) ⟨k + 1#64, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e2, h4, by f2KF,
      by claimK; exact hc0', by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact b1⟩
  · exact hout _ _ ⟨rfl, rfl, rfl, rfl, h4, by f2KF, by claimK; exact hc0', by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact b1⟩

end Rv64mc.Proof.Keccak.VerifyKeccakT
