/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Entry

  The first parts of `verify_keccak`'s proof and its return: `ret_ok` (the epilogue, label 65, from `FInv`),
  `err2` and `err3` (an `Err`'s words stored into the result, `ResOk` vacuous), `ent_ok` (labels 14 to 81: the
  shape's checks, `grinding_bits` and `grind_check`, or an error to the epilogue), `p81` (labels 81 to 103: the
  segment's challenges, the point's `concat`), `p103` (labels 103 to 114: the lanes' challenges and their
  `eq_kernel`). The two `samples` calls are in separate parts: the executor takes the first contract that matches a
  callee, so each part has one sealed `samples` wrapper.

  ## Main definitions

  * `EInv`, `J103`

  ## Main results

  * `ret_ok`, `err2`, `err3`, `chk_ok`, `sp_le`, `ent_ok`, `e_sliceT_own`, `e_sliceT_vec`, `e_ekSlice`, `sub4`,
    `sub4_toNat`, `p81`, `p103`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Inv
import Rv64mc.Proof.Transcript.GrindingBitsT
import Rv64mc.Gen.Tmpl.Verifier.Keccak.VerifyKeccak

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- **The epilogue and the return** (label 65). -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 2544 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  obtain ⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **An `Err`'s two words stored into the result**: `BaseM` kept, `ResOk` vacuous. -/
theorem err2 (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (a : Word) :
    BaseM env ret top regs m ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a) ∧
      ResOk env ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a) (regs .x10) := by
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_res (a := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _) (by omega)
  obtain ⟨b2, -⟩ := base_res (a := regs .x10 + 8#64) (v := a) b1 hC hlim (by omega) (by omega)
  refine ⟨b2, fun h => absurd ?_ h⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact MachineState.getMem_setMem_eq

/-- **An `Err`'s three words stored into the result**: `BaseM` kept, `ResOk` vacuous. -/
theorem err3 (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (a b : Word) :
    BaseM env ret top regs m
        (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b) ∧
      ResOk env (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem
        (regs .x10 + 16#64) b) (regs .x10) := by
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨b2, -⟩ := err2 hB hC hlim a
  obtain ⟨b3, -⟩ := base_res (a := regs .x10 + 16#64) (v := b) b2 hC hlim (by omega) (by omega)
  refine ⟨b3, fun h => absurd ?_ h⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact MachineState.getMem_setMem_eq

/-- The shape's check passed: `instance`'s length is `log_steps`, at least `4`. -/
theorem chk_ok {a b : Word} (h : BinOp.ult.eval a 4#64 ||| BinOp.ult.eval 0#64 (b ^^^ a) = 0#64) :
    b = a ∧ 4 ≤ a.toNat := by
  unfold BinOp.eval at h
  by_cases h1 : a.ult 4#64 <;> by_cases h2 : (0#64).ult (b ^^^ a) <;> simp only [h1, h2, ite_true] at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt, BitVec.toNat_ofNat] at h1 h2
    have hx : b ^^^ a = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    refine ⟨?_, by omega⟩
    calc b = (b ^^^ a) ^^^ a := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = a := by rw [hx, BitVec.zero_xor]

/-- A frame word `top + c` is at or above the frame's stack pointer. -/
theorem sp_le {c : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat) :
    top + 18446744073709549072#64 ≤ top + c := by
  rw [BitVec.le_def, slot_eq hlim hc, slot_eq hlim (by decide)]
  simp only [BitVec.toNat_ofNat]
  omega

/-- After the prologue's stores (label 14): the stack pointer (`top - 2032`), the arguments, `BaseM`. -/
def EInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549584#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 ∧
    BaseM env ret top regs m M

set_option hygiene false in
/-- `BaseM` after the store of `output` and `grinding_bits` (`b1`). -/
local macro "gb1" f:ident c:ident t:ident k:ident : tactic => `(tactic| (
  have b0 := bs_slot (c := 18446744073709549144#64) (v := regs .x16) hC.tO hlim (by decide) (by decide) hX.down
  obtain ⟨b1, -⟩ := base_none b0 hlim $f $c $t $k))

set_option hygiene false in
/-- `grind_check`'s sealed pre. -/
local macro "gpre" f:ident c:ident t:ident k:ident : tactic => `(tactic| (
  gb1 $f $c $t $k
  unfold GcPre; exact ⟨rfl, rfl, b1⟩))

set_option hygiene false in
/-- `grind_check` passed: `I81`. -/
local macro "gok" f:ident c:ident t:ident k:ident g:ident M:ident : tactic => `(tactic| (
  gb1 $f $c $t $k
  unfold TrPost at $g:ident
  obtain ⟨b2, k2⟩ := $g:ident
  obtain ⟨e15, h4⟩ := chk_ok hc_1
  have h48 : ($M).getMem (top + 18446744073709549144#64) = regs .x16 := by
    rw [k2 _ (by rw [slot_eq hlim (by decide)]; omega) (by rw [slot_eq hlim (by decide)]; omega)
      (.inr (Nat.zero_le _)), $k:ident _ (sp_le hlim (by decide))]
    exact MachineState.getMem_setMem_eq
  exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [e15]; exact h4, h48, b2⟩))

set_option hygiene false in
/-- `grind_check`'s `Err`: three words into the result. -/
local macro "gerr" g:ident : tactic => `(tactic| (
  unfold TrPost at $g:ident
  exact hfin _ _ ⟨rfl, err3 ($g).1 hC hlim _ _⟩))

set_option rv_sym.heap true in
/-- **From the prologue to the segment's challenges** (labels 14 to 81): the shape's checks (an error to the
    epilogue), `grinding_bits`, `grind_check` (its error to the epilogue). -/
theorem ent_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG : Nat} (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, I81 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, h11, h12, h13, h14, h15, h16', hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hgc' := gc_sealed (ret := ret) hgc hC.tO hlim
  have hR : R .x2 = top + 18446744073709549584#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 :=
    ⟨h2, h10, h11, h12, h13, h14, h15, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up hB
  have hwS := hC.wS
  have haS := hC.aS
  clear hB h2 h10 h11 h12 h13 h14 h15 h16'
  rv_introT hR
  rv_symT hp stop [130, 162] with [hL, hlim] using [hgb, hgc']
  · exact hfin _ _ ⟨rfl, err2 hX.down hC hlim _⟩
  · gpre hret1_14 hret1_17 hret1_15 keep1_1
  · gok hret1_14 hret1_17 hret1_15 keep1_1 hret2_16 m2
  · gerr hret2_16
  · gpre hret3_14 hret3_17 hret3_15 keep3_1
  · gok hret3_14 hret3_17 hret3_15 keep3_1 hret4_16 m4
  · gerr hret4_16
  · gpre hret5_14 hret5_17 hret5_15 keep5_1
  · gok hret5_14 hret5_17 hret5_15 keep5_1 hret6_16 m6
  · gerr hret6_16
  · gpre hret7_14 hret7_17 hret7_15 keep7_1
  · gok hret7_14 hret7_17 hret7_15 keep7_1 hret8_16 m8
  · gerr hret8_16
  · gpre hret9_14 hret9_17 hret9_15 keep9_1
  · gok hret9_14 hret9_17 hret9_15 keep9_1 hret10_16 m10
  · gerr hret10_16

/-- **A slice the caller passed is one `concat` takes**, from a stack pointer `sp` no higher, after `NEXT` grew. -/
theorem e_sliceT_own {m0 : MachineState} {sp q n : Word} (hW : Windows env top m)
    (h : OwnSlice env m0 top q n.toNat) (hnx : (env.next m0).toNat ≤ env.heapEnd.toNat)
    (hsp : sp.toNat ≤ top.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m0).toNat ≤ (env.next M).toNat) :
    Runtime.ConcatSliceET.SliceT env M sp q n := by
  rcases h with h | ⟨⟨ho, -⟩, hw, -⟩
  · exact .inl h
  have := env.layout
  refine .inr ⟨hw.inWindow hW, ?_, ?_⟩
  · rcases ho with ho | ho
    · exact .inl (by omega)
    · exact .inr (by omega)
  · rcases ho with ho | ho
    · exact .inl (by omega)
    · exact .inr (by omega)

/-- **A vector's elements are a slice `concat` takes.** -/
theorem e_sliceT_vec {sp c q l : Word} (hW : Windows env top m) (h : VecOk env M c q l)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Runtime.ConcatSliceET.SliceT env M sp q l := by
  obtain ⟨hb, hl, -⟩ := h
  rcases hb with h0 | ⟨hge, hlv, -⟩
  · exact .inl (by omega)
  by_cases hl0 : l.toNat = 0
  · exact .inl hl0
  have := env.layout
  unfold Env.Live at hlv
  have hle : 16 * l.toNat ≤ c.toNat * 16 := by omega
  refine .inr ⟨InWin.inWindow (.inl ⟨hge, by omega⟩) hW, .inl (by omega), .inl (by omega)⟩

/-- **A vector's elements are a slice `eq_kernel` takes.** -/
theorem e_ekSlice {c q l : Word} (h : VecOk env M c q l) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Multilinear.EqKernelT.SliceT env q l.toNat := by
  obtain ⟨hb, hl, -⟩ := h
  rcases hb with h0 | ⟨hge, hlv, hal⟩
  · exact .inl (by omega)
  unfold Env.Live at hlv
  exact .inr ⟨.inl ⟨hge, by omega⟩, hal⟩

/-- `log_steps - 4` as the code computes it. -/
theorem sub4 {a : Word} : a + 18446744073709551612#64 = a - 4#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-- `log_steps - 4` as a number. -/
theorem sub4_toNat {a : Word} (h : 4 ≤ a.toNat) : (a + 18446744073709551612#64).toNat = a.toNat - 4 := by
  have := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- After the point's `concat` (label 103): the transcript in `s2`, `log_steps` in `s3`, `depth` in `s4`, `output`,
    the result, `instance` and `log_steps - 4` in the frame, the segment's challenges (`sp + 0x50`, pointer and
    length also in `s0`, `s1`) and the point (`sp + 0x68`) `VecT`, `BaseM`. -/
def J103 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x18 = regs .x11 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    4 ≤ (regs .x15).toNat ∧ M.getMem (top + 18446744073709549144#64) = regs .x16 ∧
    M.getMem (top + 18446744073709549136#64) = regs .x10 ∧ M.getMem (top + 18446744073709549104#64) = regs .x14 ∧
    M.getMem (top + 18446744073709549088#64) = regs .x15 - 4#64 ∧
    VecT env M (top + 18446744073709549152#64) 16 ∧ R .x8 = M.getMem (top + 18446744073709549160#64) ∧
    R .x9 = M.getMem (top + 18446744073709549168#64) ∧ VecT env M (top + 18446744073709549176#64) 16 ∧
    BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **The segment's challenges and the point** (labels 81 to 103): `samples` into `sp + 0x50`,
    `concat(instance[4..], segment)` into `sp + 0x68`. -/
theorem p81 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needC : Nat} (hnS : 2544 + needS ≤ need) (hnC : 2544 + needC ≤ need)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, J103 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I81 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h9, h18, h19, h20, h21, h4, h48, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hsa1 := sa_sealed (ret := ret) hsa hC.tO hlim htop h16 (s := 18446744073709549152#64) (by decide)
    (by decide) (by decide)
  have hcc' := cc_sealed (ret := ret) hcc hC.tO hlim htop h16 (s := 18446744073709549176#64)
    (a := 18446744073709550448#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x9 = regs .x10 ∧ R .x18 = regs .x11 ∧
    R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x21 = regs .x14 := ⟨h2, h9, h18, h19, h20, h21⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB h48)
  clear hB h2 h9 h18 h19 h20 h21 h48
  rv_introT hR
  rv_symT hp stop [206] with [hL, hlim] using [hsa1, hcc']
  · unfold TrPre
    exact ⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩
  · unfold SaPost at hret1_16
    obtain ⟨b1, f1, v1⟩ := hret1_16
    have b6 := bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) b1
        (c := 18446744073709549104#64) (v := regs .x14))
        (c := 18446744073709550448#64) (v := regs .x14 + 64#64))
        (c := 18446744073709549088#64) (v := regs .x15 + 18446744073709551612#64))
        (c := 18446744073709550456#64) (v := regs .x15 + 18446744073709551612#64))
        (c := 18446744073709550464#64) (v := m1.getMem (top + 18446744073709549160#64)))
        (c := 18446744073709550472#64) (v := m1.getMem (top + 18446744073709549168#64))
    have hn6 := b6.1.1.1
    have hx6 := b6.1.1.2.1
    have ok1 := vecOk_of v1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ok1
    unfold CcPre
    refine ⟨rfl, rfl, rfl, (by show 0 < (2#64).toNat; decide), (by show (2#64).toNat ≤ 3; decide),
      fun k hk => ?_, b6⟩
    have hk2 : k = 0 ∨ k = 1 := by change k < (2#64).toNat at hk; simp only [BitVec.toNat_ofNat] at hk; omega
    rcases hk2 with rfl | rfl
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.mul_zero, Nat.zero_add]
      rdf
      refine e_sliceT_own hW (m0 := m) (n := regs .x15 + 18446744073709551612#64) ?_ (le_trans hn6 hx6)
        (by rw [slot_eq hlim (by decide)]; omega) (by omega) hn6
      rw [sub4_toNat h4]
      have hs := hC.sI.drop (k := 4) h4
      simp only [Nat.reduceMul] at hs
      exact hs
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
      rdf
      have hn1 : (env.next m1).toNat ≤ (env.next ((((((MachineState.setMem m1 (top + 18446744073709549104#64)
          (regs .x14)).setMem (top + 18446744073709550448#64) (regs .x14 + 64#64)).setMem
          (top + 18446744073709549088#64) (regs .x15 + 18446744073709551612#64)).setMem
          (top + 18446744073709550456#64) (regs .x15 + 18446744073709551612#64)).setMem
          (top + 18446744073709550464#64) (MachineState.getMem m1 (top + 18446744073709549160#64))).setMem
          (top + 18446744073709550472#64) (MachineState.getMem m1 (top + 18446744073709549168#64)))).toNat := by
        rw [next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide),
          next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide)]
      refine e_sliceT_vec (c := m1.getMem (top + 18446744073709549152#64)) hW ?_ ?_
      · exact ok1.mono hn1
      · exact hx6
  · unfold SaPost at hret1_16
    obtain ⟨b1, f1, v1⟩ := hret1_16
    unfold VPost at hret2_16
    obtain ⟨b2, f2, v2⟩ := hret2_16
    have rd2 := fun c h1 h2 => fk_rd (c := c) f2 hlim (by decide) h1 h2
    have rd1 := fun c h1 h2 => fk_rd (c := c) f1 hlim (by decide) h1 h2
    have hn2 : (env.next m1).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1
      rw [next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide),
        next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide)] at this
      exact this
    have hX2 := hX.down.2
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v2, b2⟩
    · rw [rd2 _ (by decide) (by decide)]; rdf
      rw [rd1 _ (by decide) (by decide)]; rdf; exact hX2
    · rw [rd2 _ (by decide) (by decide)]; rdf
      rw [rd1 _ (by decide) (by decide)]; rdf
    · rw [rd2 _ (by decide) (by decide)]; rdf
    · rw [rd2 _ (by decide) (by decide)]; rdf; exact sub4
    · refine VerifyLayerT.vec_keep3 v1 hn2 ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); rw [rd2 _ (by decide) (by decide)]; rdf)
    · show m1.getMem (top + 18446744073709549160#64) = _
      rw [rd2 _ (by decide) (by decide)]; rdf
    · show m1.getMem (top + 18446744073709549168#64) = _
      rw [rd2 _ (by decide) (by decide)]; rdf

set_option rv_sym.heap true in
/-- **The lanes' challenges and kernel** (labels 103 to 114): the transcript into `sp + 0x38`, `samples` into
    `sp + 0x560`, `eq_kernel` of them into `sp + 0x80`. -/
theorem p103 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needK : Nat} (hnS : 2544 + needS ≤ need) (hnK : 2544 + needK ≤ need)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, I114 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J103 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h18, h19, h20, h4, w48, w40, w20, w10, v50, h8, h9, v68, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hsa2 := sa_sealed (ret := ret) hsa hC.tO hlim htop h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hek' := ek_sealed (ret := ret) hek hC.tO hlim htop h16 (s := 18446744073709549200#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x18 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2, h18, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro w48 (And.intro w40 (And.intro w20 (And.intro w10
    (And.intro v50 (And.intro h8 (And.intro h9 v68))))))))
  clear hB h2 h18 h19 h20 w48 w40 w20 w10 v50 h8 h9 v68
  rv_introT hR
  rv_symT hp stop [228] with [hL, hlim] using [hsa2, hek']
  · unfold TrPre
    exact ⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩
  · unfold SaPost at hret1_16
    obtain ⟨b1, f1, v1⟩ := hret1_16
    have ok1 := vecOk_of v1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ok1
    unfold EkPre
    exact ⟨rfl, rfl, e_ekSlice ok1 b1.1.1.2.1, b1⟩
  · unfold SaPost at hret1_16
    obtain ⟨b1, f1, v1⟩ := hret1_16
    unfold VPost at hret2_16
    obtain ⟨b2, f2, v2⟩ := hret2_16
    obtain ⟨-, w48, w40, w20, w10, v50, h8, h9, v68⟩ := hX.down
    have rd2 := fun c h1 h2 => fk_rd (c := c) f2 hlim (by decide) h1 h2
    have rd1 := fun c h1 h2 => fk_rd (c := c) f1 hlim (by decide) h1 h2
    have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := le_trans hret1_14.1 hret2_14.1
      rw [next_slot hlim (by decide)] at this
      exact this
    have rd : ∀ c : Word, 18446744073709549072 ≤ c.toNat →
        (c.toNat + 8 ≤ 18446744073709549200 ∨ 18446744073709549224 ≤ c.toNat) →
        (c.toNat + 8 ≤ 18446744073709550448 ∨ 18446744073709550472 ≤ c.toNat) → c ≠ 18446744073709549128#64 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 h4 => by
      rw [rd2 _ h1 h2, rd1 _ h1 h3, Transcript.getMem_setMem_off h4]
    refine hnext _ _ ⟨rfl, rfl, rfl, h4, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, v2, b2⟩
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w40
    · rw [rd2 _ (by decide) (by decide), rd1 _ (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w20
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w10
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w48
    · refine VerifyLayerT.vec_keep3 v50 hn2 ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))
    · show R .x8 = _
      rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact h8
    · show R .x9 = _
      rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact h9
    · refine VerifyLayerT.vec_keep3 v68 hn2 ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))

end Rv64mc.Proof.Keccak.VerifyKeccakT
