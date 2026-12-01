/-
  Rv64mc.Proof.Bus.BusBalT.SideB3

  The block loop's first instructions with `NLo` carried (template labels 674 to 692): `b1_0x` and `b1_1x` are
  `SideB1`'s `b1_0` and `b1_1` (block `j`'s address, its owner checked against the forms' count) with `NLo` at the
  same memory, which they do not change; `b1_2` (687 to 692): the owner's `Vec<Form>` length `[F + 16]` checked
  against `k` (`panic_bounds_check` at 927), and the second table's entry `T2[j]`'s address `t2 + 16 j`.

  ## Main definitions

  * `BB`, `OW`, `FF`, `BDInv`

  ## Main results

  * `b1_0x`, `b1_1x`, `ff_at`, `b1_2`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB2

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- Block `j`'s address. -/
abbrev BB (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) : Word := RW top k 24 M1 + BitVec.ofNat 64 (48 * j)

/-- Block `j`'s owner, read in `M`. -/
abbrev OW (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) (M : MachineState) : Word :=
  M.getMem (BB top k M1 j + 40#64)

/-- The owner's `Vec<Form>` header. -/
abbrev FF (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) (M : MachineState) : Word :=
  vecPtr M1 (FH top) + BitVec.ofNat 64 (24 * (OW top k M1 j M).toNat)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

set_option rv_sym.heap true in
/-- **`b1_0` with `NLo`.** -/
theorem b1_0x (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BAInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, hj, hc1, hc2, hD, hS, hL⟩ hN
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 := ⟨h2, h8, h23, h24, h13⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sA := hL.2.1
  have hX := PLift.up (And.intro hN (And.intro hD (And.intro hS (And.intro hL (And.intro hj (And.intro hc1 hc2))))))
  clear hB h2 h8 h23 h24 h13 hD hS hL hj hc1 hc2 hN
  generalize hjw : BitVec.ofNat 64 j = jw at hR
  rv_introT hR
  rv_symT hp stop [1358] with [hlim]
  subst hjw
  rw [sA, sh48, sh16]
  exact hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, hX.down.2⟩ hX.down.1

set_option rv_sym.heap true in
/-- **`b1_1` with `NLo`.** -/
theorem b1_1x (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nB : Nat} (hnB : 1152 + nB ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BCInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BAInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, h12, h20, hM⟩ hN
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 hM
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨R1, hI⟩ := hM.1.2.1
  have hF := linv_lframe hI
  have hk := hM.1.2.2.1
  have ed0 : M.getMem (top + 18446744073709550672#64) = vecLen M1 (top + 18446744073709551128#64) := by
    rw [hk.2.1 _ (by tn) (by tn)]; exact hF.2.2.2.2.2.2.2.2.2.2.1
  have ec8 : M.getMem (top + 18446744073709550664#64) = vecPtr M1 (top + 18446744073709551128#64) := by
    rw [hk.2.1 _ (by tn) (by tn)]; exact hF.2.2.2.2.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
      R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) := ⟨h2, h8, h23, h24, h13, h12, h20⟩
  have hX := PLift.up (And.intro hM hN)
  clear hB h2 h8 h23 h24 h13 h12 h20 hM hI hF hk hN
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1374] with [hL, hlim] using [hpb]
  subst hBd
  rw [ec8, sh24]
  rw [ed0] at hc
  refine hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, rfl, hX.down.1⟩ hX.down.2
  exact BitVec.lt_def.mp hc

/-- At label 692: `BCInv`'s registers with `k` in `x9` and `t2 + 16 j` in `x12`, `k` below the owner's
    `Vec<Form>` length; `BMem`, `NLo`. -/
def BDInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x9 = BitVec.ofNat 64 k ∧
    R .x12 = t2 + BitVec.ofNat 64 (16 * j) ∧ R .x20 = BB top k M1 j ∧
    (OW top k M1 j M).toNat < (vecLen M1 (FH top)).toNat ∧ R .x10 = FF top k M1 j M ∧
    k < (M.getMem (FF top k M1 j M + 16#64)).toNat ∧
    BMem env ret top regs m k M1 t1 t2 t3 cnt j M ∧ NLo env top m M

/-- **The owner's `Vec<Form>` header** in the forms' buffer: a piece, at or above `NEXT` at the entry, below
    `NEXT`, aligned. -/
theorem ff_at {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (hN : NLo env top m M) (ho : (OW top k M1 j M).toNat < (vecLen M1 (FH top)).toNat) :
    (FF top k M1 j M).toNat = (vecPtr M (FH top)).toNat + 24 * (OW top k M1 j M).toNat ∧
      0x10000000 ≤ (FF top k M1 j M).toNat ∧ (FF top k M1 j M).toNat + 24 ≤ (env.next M).toNat ∧
      (FF top k M1 j M).toNat % 8 = 0 := by
  obtain ⟨⟨hB, -, hK, -, -, -, -, M0, -, -, -, -, hP⟩, -⟩ := h
  have ep := (forms_hdr hK hlim).1
  have el := (forms_hdr hK hlim).2
  have hge := hW.next_ge
  have hnx : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
  unfold FF
  simp only [FH] at ho ⊢
  rw [← ep]
  rw [← el] at ho
  rcases hP.2.1.1 with h0 | ⟨-, h8, hlt⟩
  · omega
  have e : (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * (OW top k M1 j M).toNat)).toNat =
      (vecPtr M (top + 18446744073709551128#64)).toNat + 24 * (OW top k M1 j M).toNat := toNat_add_ofNat (by omega)
  have hlo : (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551128#64)).toNat :=
    hN _ (.inl ⟨Nat.le_refl _, by simp only [FH]; omega⟩)
  exact ⟨e, by omega, by omega, by omega⟩

set_option rv_sym.heap true in
/-- **The owner's `Vec<Form>` length checked against `k`** (labels 687 to 692, `panic_bounds_check` at 927), and
    the second table's entry's address. -/
theorem b1_2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nB : Nat} (hnB : 1152 + nB ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BDInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BCInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, h12, h20, ho, h10, hM⟩ hN
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨-, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have e98 : M.getMem (top + 18446744073709550616#64) = t2 := hM.2.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
      R .x20 = BB top k M1 j ∧ R .x10 = FF top k M1 j M := ⟨h2, h8, h23, h24, h13, h12, h20, h10⟩
  have hX := PLift.up (And.intro hM hN)
  clear hB h2 h8 h23 h24 h13 h12 h20 h10 hM hN
  generalize hFd : FF top k M1 j M = F at hR f1 f2 f3
  have hfw : 0x10000000 ≤ F.toNat ∧ F.toNat + 24 ≤ 0x78000000 := ⟨f1, by omega⟩
  clear f1 f2
  generalize hBd : BB top k M1 j = B at hR
  generalize hjw : BitVec.ofNat 64 (16 * j) = jw at hR
  rv_introT hR
  rv_symT hp stop [1384] with [hL, hlim] using [hpb]
  subst hFd hBd hjw
  rw [e98]
  have hkc := BitVec.lt_def.mp hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hkc
  exact hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, rfl, ho, rfl, hkc, hX.down.1, hX.down.2⟩

end Rv64mc.Proof.Bus.BusBalT
