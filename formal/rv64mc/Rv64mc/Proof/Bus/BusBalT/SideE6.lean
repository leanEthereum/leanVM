/-
  Rv64mc.Proof.Bus.BusBalT.SideE6

  The side loop's tail of `verify_bus_balance`, its last parts (template labels 827 to 842): the push's address
  (`EQInv`, `ed_ok`), the push and the length's store (`push_mem`), the next side's head (label 477, `LInv (k + 1)`
  by `linv_of`) or the loop's exit (label 843, `OInv`) (`ee_ok`); and the whole tail from the join (`side_e`).

  ## Main definitions

  * `EQInv`

  ## Main results

  * `push_at`, `ed_ok`, `ee_ok`, `side_e`
-/

import Rv64mc.Proof.Bus.BusBalT.SideE5

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- At label 836, side `k`, room in the totals: the stack pointer, the result `x8`, `k + 1` in `x23`, the push's
    address in `x26`; `DMem`, `SlT`, `XOk` at `k + 1`. -/
def EQInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 (k + 1) ∧ k < 3 ∧
    R .x26 = vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4 ∧
    k < (vecCap M (top + 18446744073709551104#64)).toNat ∧ DMem env ret top regs m k M1 t1 t2 t3 M ∧
    SlT top k M1 M t1 t2 ∧ XOk env top m (k + 1) M1 M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

set_option rv_sym.heap true in
/-- **The push's address** (labels 827 to 836). -/
theorem ed_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hnext : ∀ R M, EQInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EPInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, hk, hD, hS, hX⟩
  have hlim := hstk
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h23⟩
  have h68 : M.getMem (top + 18446744073709550568#64) = vecPtr M (top + 18446744073709551104#64) := by
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact hT.2.2.1
  have hf8 : M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4 := hS.2.2.2.2.2.2.2
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hY := PLift.up (And.intro hD (And.intro hS hX))
  clear h2 h8 h23 hD hS hX
  rv_introT hR
  rv_symT hp stop [1672] with [hlim, h16]
  obtain ⟨hD, hS, hX⟩ := hY.down
  refine hnext _ _ ?_
  refine ⟨rfl, rfl, ?_, hk3, ?_, hk, hD, hS, hX⟩
  · show BitVec.ofNat 64 k + 1#64 = _
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · show M.getMem _ + M.getMem _ = _
    rw [h68, hf8]

/-- **The push's address** in the heap window, aligned: the totals' buffer, room for one more. -/
theorem push_at {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (hW : Windows env top m) (hk3 : k < 3)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) (hk : k < (vecCap M (top + 18446744073709551104#64)).toNat) :
    0x10000000 ≤ (vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4).toNat ∧
      (vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4).toNat + 16 ≤ 0x78000000 ∧
      (vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4).toNat % 8 = 0 := by
  obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hT.1
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  have hnx := hD.1.1.1.2.1
  have he := hW.heapEnd_le
  obtain ⟨hp1, hpl, hp8⟩ := h3.resolve_left (by omega)
  unfold Env.Live at hpl
  have hs : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have e : (vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4).toNat =
      (vecPtr M (top + 18446744073709551104#64)).toNat + 16 * k := by rw [BitVec.toNat_add, hs]; omega
  rw [e]
  omega

/-- **`CSep` at the loop's exit**: the claims' pointer bound, and the claims at the snapshot `M0`, their header kept
    since, below `NEXT` at `M0`, where no piece of the forms lies. -/
theorem csep_of {k : Nat} {M0 M : MachineState} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hp : (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat)
    (hCl : ClaimsT env M0 (top + 18446744073709550968#64)) (hFc : FR (top.toNat - 648) (top.toNat - 624) M0 M)
    (hP : Pieces env top (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat k) :
    CSep env top m M := by
  refine ⟨hp, ⟨_, hP.1⟩, fun b hb hin => ?_⟩
  have hlay := env.layout
  have hb0 := (hP.1.1 b hb).1
  have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlt : (top + 18446744073709550968#64).toNat + 24 < 2 ^ 64 := by rw [eC]; omega
  obtain ⟨eP, -, ec⟩ := hdr3 hlt fun c h1 h2 => hFc c (by omega) (by omega)
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hCl.1
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  rw [eP, ec] at hin
  unfold InRange at hin
  rcases h3 with h3 | ⟨-, h3, -⟩
  · omega
  · unfold Env.Live at h3; omega

set_option rv_sym.heap true in
/-- **The push and the next side** (labels 836 to 842): `LInv (k + 1)` at label 477, or `OInv` at 843. -/
theorem ee_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : ∀ R M, LInv env ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, OInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EQInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h26, hk, hD, hS, hX⟩
  have hlim := hstk
  obtain ⟨hu1, hu2, hu8⟩ := push_at hW hk3 hD hk
  generalize hu : vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4 = u at h26 hu1 hu2 hu8
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 (k + 1) ∧
      R .x26 = u := ⟨h2, h8, h23, h26⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX (And.intro hk hu))))
  clear h2 h8 h23 h26 hD hS hX hk hu
  rv_introT hR
  rv_symT hp stop [954, 1686] with [hlim, h16, hu1, hu2, hu8]
  all_goals
    obtain ⟨hD, hS, hX, hk, hu⟩ := hY.down
    obtain ⟨b, hF, hH, hCl, -, hv⟩ := push_mem (a := R .x10) (b := R .x11) hC hlim hk3 hD hS hX hk hu.symm
  · have hk1 : k + 1 < 3 := by
      have : k + 1 ≠ 3 := fun h => hc (by rw [h])
      omega
    refine hhead _ _ ?_
    exact linv_of rfl rfl rfl rfl hS.2.2.2.2.2.2.1 hk1 b hF (by rw [hv]; exact hX.2.2) hH
  · refine hexit _ _ ?_
    obtain ⟨M0, -, -, hCl0, hFc, hP⟩ := hH
    exact ⟨rfl, rfl, b, hCl, hF.2.2.2.1, hF.2.1.1, hF.2.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1,
      csep_of hlim hF.2.2.2.2.2.2.2.2.2.2.2 hCl0 hFc hP⟩

/-- **`XOk` at the join**: the totals' buffer and the claims from `DMem`'s snapshot, `k` at most the values' length
    from `LInv k` at the iteration's start. -/
theorem xok_of {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} {R : Reg → Word}
    (h : TlInv env ret top regs m k M1 t1 t2 t3 R M) : XOk env top m k M1 M := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, ⟨R1, hI⟩, -, -, -, -, -, M0, hm0, hS0, hCl, hFc, hP⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := hI
  have hT := hP.2.2.2.2.2
  exact ⟨hT.imp_right fun h => by have := h.1; omega,
    ⟨M0, hS0.1, hS0.2, hCl, hFc, hT.imp_right fun h => h.1⟩, hv⟩

/-- **The side loop's tail**: from the join (`TlInv`, label 794), `LInv (k + 1)` at label 477 or `OInv` at 843, or
    the guest's abort. -/
theorem side_e (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nB nG : Nat} (hnU : 1152 + nU ≤ need) (hnB : 1152 + nB ≤ need)
    (hnG : 1152 + nG ≤ need) (hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : ∀ R M, LInv env ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, OInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hpush := ed_ok env p i L hp hlim h16 hW k M1 t1 t2 t3
    (ee_ok env p i L hp hlim h16 hW hC k M1 t1 t2 t3 hhead hexit)
  exact ea_ok env p i L hp hL hnU hnB hsum hpb hstop hstk h16 hW hC k M1 t1 t2 t3
    (eb_ok env p i L hp hlim hW k M1 t1 t2 t3
      (ec_ok env p i L hp hL hnG hgo hstop hstk h16 hW hC k M1 t1 t2 t3 hpush) hpush) R M h (xok_of h)

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.side_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.side_e
