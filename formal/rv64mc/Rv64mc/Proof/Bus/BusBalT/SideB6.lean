/-
  Rv64mc.Proof.Bus.BusBalT.SideB6

  The block's coordinates (template labels 701 to 715 or 727): their count `nc` and pointer from block `j`'s header
  (its entry words, the block lying below `NEXT` at the entry), the bound `x21` on the inner loop's counter (the
  weights' length `w` less `nc - 1`, or zero when the weights are fewer), the weights' cursor and count; with no
  coordinate, straight to label 727.

  ## Main definitions

  * `NCm`, `CPm`, `ILInv`, `BFInv`

  ## Main results

  * `cmem_bmem`, `dec_val`, `cnt_val`, `wts_ok`, `crd_ok`, `b1_3b`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB5

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- Block `j`'s coordinates' count, by its entry word. -/
abbrev NCm (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) (m : MachineState) : Word :=
  m.getMem (BB top k M1 j + 16#64)

/-- Block `j`'s coordinates' pointer, by its entry word. -/
abbrev CPm (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) (m : MachineState) : Word :=
  m.getMem (BB top k M1 j + 8#64)

/-- At label 715, the inner loop's head, coordinate `i`: `BEInv`'s registers but `x23`; the weights' count left
    plus one in `x22`, the weights' cursor in `x26`, the coordinates' cursor in `x23`, the bound in `x21`; `i` below
    the coordinates' count and at most the weights'; `CnMem`. -/
def ILInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ k < 3 ∧ R .x24 = BitVec.ofNat 64 j ∧
    R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    (R .x22).toNat = (RW top k 56 M1).toNat + 1 - i ∧
    R .x26 = RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * i) ∧
    R .x23 = CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * i) ∧
    (R .x21).toNat = (RW top k 56 M1).toNat - ((NCm top k M1 j m).toNat - 1) ∧
    i < (NCm top k M1 j m).toNat ∧ i ≤ (RW top k 56 M1).toNat ∧
    ∃ Nc, CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M

/-- At label 727, after the coordinates: `BEInv`'s registers but `x23`; `CnMem`. -/
def BFInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ k < 3 ∧ R .x24 = BitVec.ofNat 64 j ∧
    R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ ∃ Nc, CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `BMem` from `CnMem`. -/
theorem cmem_bmem {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (h : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M) : BMem env ret top regs m k M1 t1 t2 t3 cnt j M :=
  ⟨(xmem_dmem h.1).1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `(n << 3 - 8) >> 3` is `n - 1` for `n ≥ 1`. -/
theorem dec_val {n : Word} (h1 : n.toNat ≠ 0) (h8 : 8 * n.toNat < 2 ^ 64) :
    ((n <<< 3 + 18446744073709551608#64) >>> 3).toNat = n.toNat - 1 := by
  have h1 : (n <<< 3).toNat = n.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h2 : (n <<< 3 + 18446744073709551608#64).toNat = n.toNat * 8 - 8 := by
    rw [BitVec.toNat_add, h1, show (18446744073709551608#64).toNat = 18446744073709551608 from rfl]; omega
  rw [BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl]; omega

/-- The count the code computes, `e - s` masked to `0` when `s > e` (as `FromIterET.cnt_toNat`). -/
theorem cnt_val (s e : Word) :
    ((BinOp.ult.eval e (e - s) + 18446744073709551615#64) &&& (e - s)).toNat = e.toNat - s.toNat := by
  simp only [BinOp.eval, BitVec.ult]
  by_cases h : s.toNat ≤ e.toNat
  · have hd : (e - s).toNat = e.toNat - s.toNat := by rw [BitVec.toNat_sub]; omega
    have hlt : ¬ (e.toNat < (e - s).toNat) := by omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (0 : Word) + 18446744073709551615#64 = BitVec.allOnes 64 by decide, BitVec.allOnes_and, hd]
  · have hd : (e - s).toNat = 2 ^ 64 - s.toNat + e.toNat := by rw [BitVec.toNat_sub]; have := s.isLt; omega
    have hlt : e.toNat < (e - s).toNat := by have := s.isLt; omega
    simp only [hlt, decide_true, ↓reduceIte]
    rw [show (1 : Word) + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and]
    simp only [BitVec.toNat_ofNat]
    omega

/-- **Side `k`'s weights** (their record at `M1`): in a window, aligned. -/
theorem wts_ok {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (h : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M) (hk : k < 3) :
    inWindow (RW top k 48 M1) (16 * (RW top k 56 M1).toNat) = true ∧ (RW top k 48 M1).toNat % 8 = 0 := by
  obtain ⟨R1, hI⟩ := h.1.2.1
  have hS := (linv_lframe hI).2.2.2.2.1 k hk
  exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2⟩

/-- **Block `j`'s coordinates** at the entry: a vector of `Form`s, read alike in `M`, fewer than `2^59`. -/
theorem crd_ok {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hk : k < 3) :
    M.getMem (BB top k M1 j + 16#64) = NCm top k M1 j m ∧ M.getMem (BB top k M1 j + 8#64) = CPm top k M1 j m ∧
      VecT env m (BB top k M1 j) 24 ∧ FormsT env m (CPm top k M1 j m) (NCm top k M1 j m).toNat ∧
      (NCm top k M1 j m).toNat * 24 < 2 ^ 63 := by
  simp only [NCm, CPm, BB]
  obtain ⟨b1, b2, b3, b4, b5⟩ := blk_at hC hk (cmem_bmem h)
  have hj : j < (RW top k 32 M1).toNat := by have := h.2.2.2.1; have := h.2.2.2.2.2.1; omega
  obtain ⟨hV, hF⟩ := b5 j hj
  have e8 : (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 8#64).toNat =
      (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 16#64).toNat =
      (RW top k 24 M1 + BitVec.ofNat 64 (48 * j)).toNat + 16 := toNat_add_ofNat (by omega)
  have hl := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hF
  rw [Runtime.VecHdrT.vecLen_eq] at hl
  exact ⟨base_m hC hlim h.1.1 (by rw [e16]; omega), base_m hC hlim h.1.1 (by rw [e8]; omega), hV, hF,
    by have := hl.2.1; have := hl.2.2; omega⟩

set_option rv_sym.heap true in
/-- **The block's coordinates** (labels 701 to 715, or 727 with none). -/
theorem b1_3b (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat)
    (hloop : ∀ R M, ILInv env ret top regs m k M1 t1 t2 t3 cnt j 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BFInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BEInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h9, h20, Nc, hM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hY := PLift.up (And.intro (crd_ok hC hlim hM hk3) (And.intro (inWindow_iff.mp (wts_ok hM hk3).1) hM.2.2.1))
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 (cmem_bmem hM)
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) := ⟨h2, h8, h24, h9, h20⟩
  have hX := PLift.up hM
  clear hB h2 h8 h23 h24 h9 h20 hM
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hlim]
  all_goals subst hBd
  · exact hnext _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, hX.down⟩
  · obtain ⟨⟨c16, c8, -, -, cb⟩, hw, sL⟩ := hY.down
    rw [c16] at hc ⊢
    rw [c8, sL.2.2.2.1, sL.2.2.2.2.1, sL.2.2.2.2.2.1]
    have hn0 : (NCm top k M1 j m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hloop _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, by omega, Nc, hX.down⟩
    · simp only [Tactic.rf_get_x22]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf_get_x26]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x23]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x21]; rw [cnt_val, dec_val hn0 (by omega)]

end Rv64mc.Proof.Bus.BusBalT
