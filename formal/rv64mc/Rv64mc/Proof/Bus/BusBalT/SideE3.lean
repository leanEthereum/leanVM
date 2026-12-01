/-
  Rv64mc.Proof.Bus.BusBalT.SideE3

  The side loop's tail of `verify_bus_balance`, its second part (template labels 819 to 822 or 827): the `k`-th value's
  two words (in the values' buffer: `k` below their length, `SlOk` at the iteration's start), then the totals'
  capacity tested against `k` (their length): full (`EGInv`, `grow_one` next) or room for one more (`EPInv`).

  ## Main definitions

  * `EGInv`, `EPInv`

  ## Main results

  * `val_at`, `eb_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideE2

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- At label 822, side `k`, the totals full (capacity `k`): the stack pointer, the result `x8`, `k` in `x23`;
    `DMem`, `SlT`, `XOk` at `k + 1` (`k` below the values' length). -/
def EGInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 k ∧ DMem env ret top regs m k M1 t1 t2 t3 M ∧
    SlT top k M1 M t1 t2 ∧ XOk env top m (k + 1) M1 M

/-- At label 827, side `k`, room in the totals for one more: the stack pointer, the result `x8`, `k` in `x23`;
    `DMem`, `SlT`, `XOk` at `k + 1`. -/
def EPInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    k < (vecCap M (top + 18446744073709551104#64)).toNat ∧ DMem env ret top regs m k M1 t1 t2 t3 M ∧
    SlT top k M1 M t1 t2 ∧ XOk env top m (k + 1) M1 M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The `k`-th value's address** in the heap window, aligned: the values `SlOk` at the iteration's start. -/
theorem val_at {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (hW : Windows env top m)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) (hk : k < (M1.getMem (top + 18446744073709550624#64)).toNat) :
    0x10000000 ≤ (M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4).toNat ∧
      (M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4).toNat + 16 ≤ 0x78000000 ∧
      (M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4).toNat % 8 = 0 := by
  obtain ⟨R1, hI⟩ := hD.2.1
  obtain ⟨c, hb, hlc, -⟩ := (linv_lframe hI).2.2.1
  have hnx := hI.2.2.2.2.2.2.1.1.1.2.1
  have he := hW.heapEnd_le
  rcases hb with h0 | ⟨h1, hl, h8⟩
  · omega
  · unfold Env.Live at hl
    have hs : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      have := (M1.getMem (top + 18446744073709550624#64)).isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have e : (M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4).toNat =
        (M1.getMem (top + 18446744073709550688#64)).toNat + 16 * k := by rw [BitVec.toNat_add, hs]; omega
    rw [e]
    omega

set_option rv_sym.heap true in
/-- **The `k`-th value and the totals' capacity test** (labels 819 to 822 or 827). -/
theorem eb_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (hW : Windows env top m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word)
    (hgrow : ∀ R M, EGInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩)
    (hpush : ∀ R M, EPInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1638, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h10, h11, hkl, hD, hS, hX⟩
  have hlim := hstk
  obtain ⟨hv1, hv2, hv8⟩ := val_at hW hD hkl
  generalize M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4 = v at h10 hv1 hv2 hv8
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x10 = v ∧ R .x11 = M.getMem (top + 18446744073709551104#64) := ⟨h2, h8, h23, h10, h11⟩
  have hX' : XOk env top m (k + 1) M1 M := ⟨hX.1, hX.2.1, hkl⟩
  have hY := PLift.up (And.intro hD (And.intro hS hX'))
  clear h2 h8 h23 h10 h11 hB hD hS hX hX'
  rv_introT hR
  rv_symT hp stop [1644, 1654] with [hlim, hv1, hv2, hv8]
  · obtain ⟨hD, hS, hX⟩ := hY.down
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    have hlc := hT.1.2.2
    rw [hT.2.1, Runtime.VecHdrT.vecCap_eq] at hlc
    have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hne : (M.getMem (top + 18446744073709551104#64)).toNat ≠ k := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [ek]; exact h.symm))
    exact hpush _ _ ⟨rfl, rfl, rfl, hk3, by rw [Runtime.VecHdrT.vecCap_eq]; omega, hD, hS, hX⟩
  · obtain ⟨hD, hS, hX⟩ := hY.down
    exact hgrow _ _ ⟨rfl, rfl, rfl, hk3, hc.symm, hD, hS, hX⟩

end Rv64mc.Proof.Bus.BusBalT
