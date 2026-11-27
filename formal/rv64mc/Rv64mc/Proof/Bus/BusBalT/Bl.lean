/-
  Rv64mc.Proof.Bus.BusBalT.Bl

  From the prologue (instruction 14) of `verify_bus_balance` to the depth's check (instruction 52): the three
  `bus_layout`s (`bl_sealed`) for `push`, `pull` and `count` into the frame's slots `sp + 0x120`, `sp + 0x158`,
  `sp + 0x190`, then `push`'s depth below `64` (instruction 52, `AInv`) or the `AnnouncedTableSizes` error.

  ## Main definitions

  * `EInv`, `BlPre`, `BlPost`, `BlOk`, `AInv`

  ## Main results

  * `lay_vec`, `bl_sealed`, `bl_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Fin
import Rv64mc.Proof.Bus.BusLayoutT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- After the prologue (instruction 14): the stack pointer, the arguments, `BaseM`. -/
def EInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    BaseM env ret top regs m M

/-- **A vector of the `Layout` at `+ c`**, read in a memory with `BaseM`: its pointer and length words are the
    entry's, and they are a buffer of `size`-byte elements (`BufT`). -/
theorem lay_vec (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {c : Nat} {size : Nat} (hc : c + 24 ≤ 192)
    (hV : VecT env m (regs .x11 + BitVec.ofNat 64 c) size) :
    M.getMem (regs .x11 + BitVec.ofNat 64 (c + 8)) = m.getMem (regs .x11 + BitVec.ofNat 64 (c + 8)) ∧
      M.getMem (regs .x11 + BitVec.ofNat 64 (c + 16)) = m.getMem (regs .x11 + BitVec.ofNat 64 (c + 16)) ∧
      BufT env M (m.getMem (regs .x11 + BitVec.ofNat 64 (c + 16))) (m.getMem (regs .x11 + BitVec.ofNat 64 (c + 8)))
        size := by
  refine ⟨keep_lay hC hlim hB (by omega), keep_lay hC hlim hB (by omega), ?_⟩
  have h := (Layout.FormReprT.vecT_buf hV).1.mono hB.1.1.1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add] at h
  exact h

/-- `bus_layout`'s arguments at a call, sealed: the stack pointer, the slot (`a0`) 56 bytes of the frame below the
    saved slots, 8-byte aligned, the sizes `WordsT`, the blocks `BufT`, `BaseM`. -/
@[irreducible] def BlPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ top.toNat - 1152 ≤ (r .x10).toNat ∧
    (r .x10).toNat + 56 + 104 ≤ top.toNat ∧ (r .x10).toNat % 8 = 0 ∧
    BusLayoutT.WordsT env M' (r .x2) (r .x11) (r .x12) ∧ BufT env M' (r .x14) (r .x13) 48 ∧
    BaseM env ret top regs m M'

/-- **The two vectors `bus_layout` leaves at `S`**: the framework's placements (`n1` of them) and the tables' (`n2`),
    each a vector of 16-byte placements. -/
def BlOk (env : Env) (M : MachineState) (S n1 n2 : Word) : Prop :=
  VecT env M S 16 ∧ vecLen M S = n1 ∧ VecT env M (S + 24#64) 16 ∧ vecLen M (S + 24#64) = n2

/-- After `bus_layout`, sealed: `BaseM`, the frame kept but the slot, the function's heap kept, `BlOk`. -/
@[irreducible] def BlPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 56) M' m' ∧ HKeep env m M' m' ∧
    BlOk env m' (r .x10) (r .x12) (r .x14)

/-- **`bus_layout`'s contract at its calls**, from `BlPre` to `BlPost`. -/
theorem bl_sealed {p : Lprog (Op Reg) Reg} {j needB : Nat} (hbl : BusLayoutT.SpecT env p j needB)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needB (BlPre env ret top regs m) (BlPost env ret top regs m) (Spec.Whir.SretOut 56)
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hbl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold BlPre at hcp
    obtain ⟨e2, l1, l2, al, hw, hb, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 56) l1 (by omega)
    unfold BusLayoutT.PreT
    rw [← e2] at hoS
    exact ⟨hoS, hwS, al, hw, hb⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold BlPre at hcp
    obtain ⟨e2, l1, l2, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold BlPost
    unfold BusLayoutT.PostT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 56) hO hB hlim
      hf hc hst (by omega) (by omega) fun a h => by unfold Spec.Whir.SretOut at h; exact h
    exact ⟨b, k1, k2, hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.2.2.1⟩

/-- **`BlOk` kept** by a memory agreeing on both headers, `NEXT` no lower. -/
theorem blOk_keep {X : MachineState} {S n1 n2 : Word} (h : BlOk env M S n1 n2)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + 48 → X.getMem b = M.getMem b) :
    BlOk env X S n1 n2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := Layout.FormReprT.vecT_lt h1
  have hl' := Layout.FormReprT.vecT_lt h3
  have e24 : (S + 24#64).toNat = S.toNat + 24 := toNat_add_ofNat (by omega)
  have e16 : (S + 16#64).toNat = S.toNat + 16 := toNat_add_ofNat (by omega)
  have e40 : (S + 24#64 + 16#64).toNat = S.toNat + 40 := by rw [toNat_add_ofNat (by omega), e24]
  refine ⟨Layout.FormReprT.vecT_keep h1 hn fun b h1 h2 => hk b h1 (by omega), ?_,
    Layout.FormReprT.vecT_keep h3 hn fun b h1 h2 => hk b (by omega) (by omega), ?_⟩
  · rw [Runtime.VecHdrT.vecLen_eq, hk _ (by omega) (by omega)]; exact h2
  · rw [Runtime.VecHdrT.vecLen_eq, hk _ (by omega) (by omega)]; exact h4

/-- **The words of a frame range `[S, S + n)` kept by `FKeep`** when the range lies below or above its slot. -/
theorem fk_blk {X : MachineState} {lo hi : Nat} {S : Word} {n : Nat} (h : FKeep top lo hi M X)
    (h1 : top.toNat - 1152 ≤ S.toNat) (h2 : S.toNat + n ≤ top.toNat)
    (h3 : S.toNat + n + 7 ≤ lo ∨ hi ≤ S.toNat) :
    ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + n → X.getMem b = M.getMem b :=
  fun b hb1 hb2 => h b (by omega) (by omega) (by omega)

/-- A slot `top + c` of the frame, 8-byte aligned when `c` is. -/
theorem slot_al (h16 : top.toNat % 16 = 0) {c : Word} (hc8 : c.toNat % 8 = 0) : (top + c).toNat % 8 = 0 := by
  have := c.isLt
  rw [BitVec.toNat_add]
  omega

/-- The three `bus_layout`s' results: `push`'s and `pull`'s at `sp + 0x120` and `sp + 0x158` (three framework
    placements, as many table placements as blocks), `count`'s at `sp + 0x190` (none, and as many as blocks). -/
def BL3 (env : Env) (top : Word) (m M : MachineState) (a : Word) : Prop :=
  BlOk env M (top + 18446744073709550752#64) 3#64 (m.getMem (a + 40#64)) ∧
    BlOk env M (top + 18446744073709550808#64) 3#64 (m.getMem (a + 64#64)) ∧
    BlOk env M (top + 18446744073709550864#64) 0#64 (m.getMem (a + 88#64))

/-- At the depth's check (instruction 52): the stack pointer, the result `x8`, the transcript `x22`, the `Layout`
    `x23`, its `log_memory` `x19` and `log_bytecode` `x18`, the blocks' pointers and lengths (`x24`, `x26`: `push`;
    `x27`, `x20`: `pull`; `x21`, `x25`: `count`), `push`'s depth `x10` below `64`, `BaseM`,
    `BL3`. -/
def AInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    (R .x10).toNat < 64 ∧ BaseM env ret top regs m M ∧
    BL3 env top m M (regs .x11)

set_option rv_sym.heap true in
/-- **From the prologue to the depth's check**: the three `bus_layout`s, then `AInv` or the error. -/
theorem bl_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 1152 + needB ≤ need)
    (hbl : BusLayoutT.SpecT env p L.busLayout.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, AInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, h11, h12, hB⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hbl' := bl_sealed (ret := ret) hbl hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hX := PLift.up hB
  have hCX := PLift.up hC
  clear hB h2 h10 h11 h12 hC
  rv_introT hR
  rv_symT hp stop [104, 130] with [hL, hlim] using [hbl']
  · have hb := lay_vec hCX.down (by omega) hX.down (c := 24) (by omega) hCX.down.lay.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
    refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inr ⟨?_, .inr (by tn), .inr ?_⟩, ?_,
      bs_slot hCX.down.tO hlim (by decide) (by decide) (bs_slot hCX.down.tO hlim (by decide) (by decide)
        (bs_slot hCX.down.tO hlim (by decide) (by decide) hX.down))⟩
    · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
        (by tn)).1.inWindow hW
    · have := env.layout; have := env.heapEnd.isLt; tn
    · rw [hb.1, hb.2.1]
      refine hb.2.2.mono ?_
      nxf
      exact Nat.le_refl _
  · unfold BlPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret1_16
    have hb := lay_vec hCX.down (by omega) hret1_16.1 (c := 48) (by omega) hCX.down.lay.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
    refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inr ⟨?_, .inr (by tn), .inr ?_⟩, ?_,
      hret1_16.1⟩
    · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
        (by tn)).1.inWindow hW
    · have := env.layout; have := env.heapEnd.isLt; tn
    · rw [hb.1, hb.2.1]; exact hb.2.2
  · unfold BlPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret2_16
    have hb := lay_vec hCX.down (by omega) hret2_16.1 (c := 72) (by omega) hCX.down.lay.2.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
    refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inl rfl, ?_, hret2_16.1⟩
    rw [hb.1, hb.2.1]; exact hb.2.2
  · unfold BlPost at hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret3_16
    exact err_ok env p i L hp hstk (by omega) hW hCX.down hfin 130 (by decide) _ _
      ⟨rfl, rfl, hret3_16.1, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · unfold BlPost at hret1_16 hret2_16 hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      at hret1_16 hret2_16 hret3_16
    obtain ⟨hB1, -, -, hL1⟩ := hret1_16
    obtain ⟨hB2, hF2, -, hL2⟩ := hret2_16
    obtain ⟨hB3, hF3, -, hL3⟩ := hret3_16
    have hC := hCX.down
    have k := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hX.down hk
    have k1 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB1 hk
    have k2 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB2 hk
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, k (by decide), k (by decide), k (by decide), k (by decide), k1 (by decide),
      k1 (by decide), k2 (by decide), k2 (by decide), by rw [Tactic.rf_get_x10]; exact BitVec.lt_def.1 hc, hB3,
      ?_, ?_, ?_⟩
    · rw [← k (k := 40) (by decide)]
      exact blOk_keep (blOk_keep hL1 hret2_14.1 (fk_blk hF2 (by tn) (by tn) (.inl (by tn)))) hret3_14.1
        (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k1 (k := 64) (by decide)]
      exact blOk_keep hL2 hret3_14.1 (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k2 (k := 88) (by decide)]
      exact hL3

end Rv64mc.Proof.Bus.BusBalT
