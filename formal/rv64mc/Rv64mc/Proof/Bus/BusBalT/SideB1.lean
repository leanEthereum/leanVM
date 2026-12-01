/-
  Rv64mc.Proof.Bus.BusBalT.SideB1

  The side loop's block loop of `verify_bus_balance`, its first instructions (template labels 674 to 687): block
  `j`'s address `B = blocks + 48 j` (`b1_0`, 674 to 679), its owner `[B + 40]` checked against the forms' count
  (`panic_bounds_check` at 924) and the owner's `Vec<Form>` header `F = forms + 24 owner` (`b1_1`, 679 to 687).
  Each part ends where an address with a symbolic index is formed, which the next part takes as an atom with its
  window facts (executor lesson (1) of `SideT1`).

  ## Main definitions

  * `BMem`, `BAInv`, `BCInv`

  ## Main results

  * `vec_buf48`, `blk_ok`, `base_m`, `b1_0`, `b1_1`
-/

import Rv64mc.Proof.Bus.BusBalT.SideD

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

/-- What block `j` of the `cnt` keeps: `DMem`, the frame words, `j < cnt`, `cnt` at most the second table's length
    and the blocks'. -/
def BMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (M : MachineState) : Prop :=
  DMem env ret top regs m k M1 t1 t2 t3 M ∧ SlT top k M1 M t1 t2 ∧ SlL top k M1 M cnt ∧ j < cnt.toNat ∧
    cnt.toNat ≤ (M1.getMem (BLA top k + 40#64)).toNat ∧ cnt.toNat ≤ (RW top k 32 M1).toNat

/-- At label 679: `BLInv`'s registers, `j · 16` in `x12`, block `j`'s address in `x20`; `BMem`. -/
def BAInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
    R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) ∧ BMem env ret top regs m k M1 t1 t2 t3 cnt j M

/-- At label 687: `BAInv`'s registers, the owner's `Vec<Form>` header `forms + 24 owner` in `x10`, the owner below
    the forms' count; `BMem`. -/
def BCInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
    R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) ∧
    (M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64)).toNat <
      (vecLen M1 (top + 18446744073709551128#64)).toNat ∧
    R .x10 = vecPtr M1 (top + 18446744073709551128#64) +
      BitVec.ofNat 64 (24 * (M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64)).toNat) ∧
    BMem env ret top regs m k M1 t1 t2 t3 cnt j M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- A vector of 48-byte elements' buffer, nonempty: in the heap's window, below `NEXT`, aligned. -/
theorem vec_buf48 {M : MachineState} {S : Word} (hV : VecT env M S 48) (hn : 0 < (vecLen M S).toNat) :
    0x10000000 ≤ (vecPtr M S).toNat ∧ (vecPtr M S).toNat + 48 * (vecLen M S).toNat ≤ (env.next M).toNat ∧
      (vecPtr M S).toNat % 8 = 0 := by
  rw [Runtime.VecHdrT.vecPtr_eq]
  have h1 := hV.2.1.2.2.1
  have h2 := hV.2.2
  simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at h1
  rw [Runtime.VecHdrT.vecCap_eq] at h2
  rcases h1 with h1 | ⟨h1, h3, h4⟩
  · omega
  · unfold Env.Live at h3
    have := Nat.mul_le_mul_right 48 h2
    exact ⟨h1, by omega, h4⟩

/-- **Side `k`'s blocks** (the `Layout`'s `push`, `pull` or `count`, by its record at `M1`): nonempty, their buffer
    in the heap's window, below `NEXT` at the entry, aligned, and `BlocksF` at the entry. -/
theorem blk_ok {k : Nat} {M1 : MachineState} (hC : Ctx env top regs m) (hk : k < 3)
    (hS : SideOk env top m M1 (regs .x11) (top + 18446744073709551192#64) k) (hn : 0 < (RW top k 32 M1).toNat) :
    0x10000000 ≤ (RW top k 24 M1).toNat ∧
      (RW top k 24 M1).toNat + 48 * (RW top k 32 M1).toNat ≤ (env.next m).toNat ∧
      (RW top k 24 M1).toNat % 8 = 0 ∧ BlocksF env m (RW top k 24 M1) (RW top k 32 M1).toNat := by
  have e24 : RW top k 24 M1 = m.getMem (regs .x11 + BitVec.ofNat 64 (32 + 24 * k)) := hS.2.1
  have e32 : RW top k 32 M1 = m.getMem (regs .x11 + BitVec.ofNat 64 (40 + 24 * k)) := hS.2.2.1
  obtain ⟨-, -, -, -, ⟨v0, b0⟩, ⟨v1, b1⟩, ⟨v2, b2⟩, -⟩ := hC.lay
  rw [e32] at hn
  rw [e24, e32]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have ep : vecPtr m (regs .x11 + 24#64) = m.getMem (regs .x11 + BitVec.ofNat 64 (32 + 24 * 0)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    have el : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + BitVec.ofNat 64 (40 + 24 * 0)) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    rw [← el] at hn
    rw [← ep, ← el]
    exact ⟨(vec_buf48 v0 hn).1, (vec_buf48 v0 hn).2.1, (vec_buf48 v0 hn).2.2, b0⟩
  · have ep : vecPtr m (regs .x11 + 48#64) = m.getMem (regs .x11 + BitVec.ofNat 64 (32 + 24 * 1)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    have el : vecLen m (regs .x11 + 48#64) = m.getMem (regs .x11 + BitVec.ofNat 64 (40 + 24 * 1)) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    rw [← el] at hn
    rw [← ep, ← el]
    exact ⟨(vec_buf48 v1 hn).1, (vec_buf48 v1 hn).2.1, (vec_buf48 v1 hn).2.2, b1⟩
  · have ep : vecPtr m (regs .x11 + 72#64) = m.getMem (regs .x11 + BitVec.ofNat 64 (32 + 24 * 2)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    have el : vecLen m (regs .x11 + 72#64) = m.getMem (regs .x11 + BitVec.ofNat 64 (40 + 24 * 2)) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    rw [← el] at hn
    rw [← ep, ← el]
    exact ⟨(vec_buf48 v2 hn).1, (vec_buf48 v2 hn).2.1, (vec_buf48 v2 hn).2.2, b2⟩

/-- A word below `NEXT` at the entry reads as at the entry, through the function's frame. -/
theorem base_m {M : MachineState} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : BaseM env ret top regs m M) {c : Word} (hc : c.toNat < (env.next m).toNat) : M.getMem c = m.getMem c := by
  have hlay := env.layout
  have hnm := hM.1.1.2.1
  have hnm0 := hM.1.1.1
  refine hM.1.1.2.2 c fun h => ?_
  rcases h with h | h | h | h
  · omega
  · omega
  · rw [h] at hc; omega
  · have := out_ge hC (by omega) h; omega

/-- `j << 5 + j << 4` is `48 j`. -/
theorem sh48 (j : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 j <<< 4 = BitVec.ofNat 64 (48 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `j << 4` is `16 j`. -/
theorem sh16 (j : Nat) : BitVec.ofNat 64 j <<< 4 = BitVec.ofNat 64 (16 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `o << 4 + o << 3` is `24 o`. -/
theorem sh24 (o : Word) : o <<< 4 + o <<< 3 = BitVec.ofNat 64 (24 * o.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **Block `j`'s address** (labels 674 to 679). -/
theorem b1_0 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BAInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, hj, hc1, hc2, hD, hS, hL⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 := ⟨h2, h8, h23, h24, h13⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sA := hL.2.1
  have hX := PLift.up (And.intro hD (And.intro hS (And.intro hL (And.intro hj (And.intro hc1 hc2)))))
  clear hB h2 h8 h23 h24 h13 hD hS hL hj hc1 hc2
  generalize hjw : BitVec.ofNat 64 j = jw at hR
  rv_introT hR
  rv_symT hp stop [1358] with [hlim]
  subst hjw
  rw [sA, sh48, sh16]
  exact hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, hX.down⟩

/-- **Block `j`'s address in the heap**: below `NEXT` at the entry, aligned, its words read as at the entry. -/
theorem blk_at {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hk : k < 3) (h : BMem env ret top regs m k M1 t1 t2 t3 cnt j M) :
    0x10000000 ≤ (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat ∧
      (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤ (env.next m).toNat ∧
      (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat % 8 = 0 ∧
      (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat = (RW top k 24 M1).toNat + 48 * j ∧
      BlocksF env m (RW top k 24 M1) (RW top k 32 M1).toNat := by
  obtain ⟨⟨-, ⟨R1, hI⟩, -⟩, -, -, hj, -, hc2⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := blk_ok hC hk ((linv_lframe hI).2.2.2.2.1 k hk) (by omega)
  have hnx : (env.next m).toNat < 2 ^ 64 := (env.next m).isLt
  have e : (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat = (RW top k 24 M1).toNat + 48 * j :=
    toNat_add_ofNat (by have := Nat.mul_le_mul_left 48 (show j + 1 ≤ (RW top k 32 M1).toNat by omega); omega)
  refine ⟨by omega, ?_, by omega, e, b4⟩
  have := Nat.mul_le_mul_left 48 (show j + 1 ≤ (RW top k 32 M1).toNat by omega)
  omega

set_option rv_sym.heap true in
/-- **Block `j`'s owner** (labels 679 to 687): checked against the forms' count (`panic_bounds_check` at 924), its
    `Vec<Form>` header's address. -/
theorem b1_1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nB : Nat} (hnB : 1152 + nB ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BCInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BAInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, h12, h20, hM⟩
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
  have hX := PLift.up hM
  clear hB h2 h8 h23 h24 h13 h12 h20 hM hI hF hk
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1374] with [hL, hlim] using [hpb]
  subst hBd
  rw [ec8, sh24]
  rw [ed0] at hc
  refine hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, rfl, hX.down⟩
  exact BitVec.lt_def.mp hc

end Rv64mc.Proof.Bus.BusBalT
