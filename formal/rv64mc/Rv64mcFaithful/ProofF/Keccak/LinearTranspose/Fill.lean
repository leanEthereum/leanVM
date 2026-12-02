/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Fill

  `linear_transpose`'s first loop, `g`'s fill: `g[64 lane + z] = w[64 PI[lane] + (z + RHO[lane]) % 64]`. The outer
  head is label 32 (index 64): a lane's `KECCAK_PI` and `KECCAK_RHO` read (the bound check's panic ruled out by
  `PI[lane] < 25`), to the inner head, label 47 (index 94); one position from there stores `g`'s entry and goes to
  the inner head, the outer head, or label 59 (index 118) after the last.

  ## Main definitions

  * `RegsO`, `RegsI`

  ## Main results

  * `outer`, `inner`, `fill`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Common

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.Proof.Keccak (PairsAt)
open Rv64mc.Proof.Keccak.LinearTranspose (gF pi_lt rho_lt)
open Rv64mc.ProofF.Keccak.Callees (ESliceH)

/-- Registers at the fill's outer head (label 32), lane `lane`. -/
def RegsO (L : Link) (top : Word) (regs R : Reg → Word) (lane : Nat) : Prop :=
  RegsB top regs R ∧ R .x9 = regs .x11 ∧ R .x10 = BitVec.ofNat 64 lane ∧
    R .x11 = top + gO + BitVec.ofNat 64 (16 * (64 * lane)) + 8#64 ∧ R .x12 = piA L ∧ R .x13 = rhoA L ∧
    R .x14 = 1599#64

/-- Registers at the fill's inner head (label 47), bit `z` of lane `lane`. -/
def RegsI (L : Link) (top : Word) (regs R : Reg → Word) (lane z : Nat) : Prop :=
  RegsB top regs R ∧ R .x9 = regs .x11 ∧ R .x10 = BitVec.ofNat 64 (lane + 1) ∧
    R .x11 = top + gO + BitVec.ofNat 64 (16 * (64 * lane)) + 8#64 ∧ R .x12 = piA L ∧ R .x13 = rhoA L ∧
    R .x14 = 1599#64 ∧ R .x15 = BitVec.ofNat 64 (Model.keccakRhoRust.getD lane 0 + z) ∧
    R .x16 = top + gO + BitVec.ofNat 64 (16 * (64 * (lane + 1))) + 8#64 ∧
    R .x17 = regs .x11 + BitVec.ofNat 64 (64 * Model.keccakPiRust.getD lane 0) <<< 4 ∧
    R .x5 = top + gO + BitVec.ofNat 64 (16 * (64 * lane + z)) + 8#64

set_option rv_sym.heap true in
/-- **A lane's head** (label 32): its tables read, to the inner head at bit `0`. -/
theorem outer (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needB : Nat} (hpb : AbortsH env p L.panicBoundsCheck.idx needB) (hD : LtDataAt env L)
    (hA : LtAddr L) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hW : WindowsH env top m) {lane : Nat} (hlane : lane < 25) {R : Reg → Word}
    {M : MachineState} (hR : RegsO L top regs R lane)
    (hK : KS env ret top regs m M)
    (hk : ∀ R', RegsI L top regs R' lane 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R', M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hB, h9, h10, h11, h12, h13, h14⟩ := hR
  have hR := And.intro hB.1 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 h14)))))
  have hWM : WindowsH env top M := hW.after hK.2.2.2
  have hpw := pi_win hL hD hA hWM hlane
  have hrw := rho_win hL hD hA hWM hlane
  have hpl := pi_load hL hD hK.2.2.1 hlane
  have hrl := rho_load hL hD ⟨hA.2.2.1, hA.2.2.2⟩ hK.2.2.1 hlane
  rv_introT hR
  have hP := pi_lt lane hlane
  rv_symTH hp stop [94] with [hL] using [hpb]
  all_goals try first
    | (exfalso
       rw [hpl, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
       omega)
    | exact hpw.1
    | exact hrw.1
  obtain ⟨-, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hB
  refine hk _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
    by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20, by rw [Tactic.rf_get_x21]; exact b21,
    by rw [Tactic.rf_get_x22]; exact b22, by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
    by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26, by rw [Tactic.rf_get_x27]; exact b27⟩,
    rfl, by rw [Tactic.rf_get_x10]; bvn, rfl, rfl, rfl, rfl, by rw [Tactic.rf_get_x15, hrl]; rfl,
    by rw [Tactic.rf_get_x16, b20]; exact lane_end _ _, by rw [Tactic.rf_get_x17, hpl],
    by rw [Tactic.rf_get_x5]; exact ofs_eq _ (by omega)⟩

/-- `g`'s entry at position `64 lane + z` is `w`'s at `64 PI[lane] + (z + RHO[lane]) % 64`. -/
theorem gF_eq {ws : List E} (hlen : ws.length = 1600) {lane z : Nat} (hlane : lane < 25) (hz : z < 64) :
    ∃ h : 64 * Model.keccakPiRust.getD lane 0 + (z + Model.keccakRhoRust.getD lane 0) % 64 < ws.length,
      gF ws (64 * lane + z) = Model.limbs ws[64 * Model.keccakPiRust.getD lane 0 +
        (z + Model.keccakRhoRust.getD lane 0) % 64] := by
  have hp := pi_lt lane hlane
  have hj : 64 * Model.keccakPiRust.getD lane 0 + (z + Model.keccakRhoRust.getD lane 0) % 64 < ws.length := by
    have := Nat.mod_lt (z + Model.keccakRhoRust.getD lane 0) (show 64 > 0 by decide); omega
  refine ⟨hj, ?_⟩
  unfold gF
  rw [Model.transposeG_getD_eq ws (by omega), Model.gIdx, show (64 * lane + z) / 64 = lane by omega,
    show (64 * lane + z) % 64 = z by omega, List.getD_eq_getElem _ _ hj]

set_option rv_sym.heap true in
/-- **One position of `g`'s fill** (label 47): `w`'s entry read and stored, to the inner head at the next bit, the
outer head at the next lane, or label 59 after the last position. -/
theorem inner (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {ws : List E} (hlen : ws.length = 1600) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m)
    (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat) (htal : top.toNat % 16 = 0)
    (hsl : ESliceH env top (regs .x11) (regs .x12) ws m)
    {lane z : Nat} (hlane : lane < 25) (hz : z < 64) {R : Reg → Word} {M : MachineState}
    (hR : RegsI L top regs R lane z) (hK : KS env ret top regs m M) (hg : PairsAt M (top + gO) (gF ws) (64 * lane + z))
    (k94 : z + 1 < 64 → ∀ R' M', RegsI L top regs R' lane (z + 1) → KS env ret top regs m M' →
      PairsAt M' (top + gO) (gF ws) (64 * lane + (z + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R', M'⟩)
    (k64 : z = 63 → lane + 1 < 25 → ∀ R' M', RegsO L top regs R' (lane + 1) → KS env ret top regs m M' →
      PairsAt M' (top + gO) (gF ws) (64 * (lane + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R', M'⟩)
    (k118 : ∀ R' M', RegsB top regs R' → KS env ret top regs m M' → PairsAt M' (top + gO) (gF ws) 1600 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hB, h9, h10, h11, h12, h13, h14, h15, h16, h17, h5⟩ := hR
  have hR := And.intro hB.1 (And.intro h15 (And.intro h16 (And.intro h17 (And.intro h5 (And.intro h10 h11)))))
  obtain ⟨hj, hgF⟩ := gF_eq hlen hlane hz
  obtain ⟨v0, v8, w0, a0, w8, a8⟩ := w_load hsl hK.2.1 hj
  have ea : regs .x11 + BitVec.ofNat 64 (64 * Model.keccakPiRust.getD lane 0) <<< 4 +
      (BitVec.ofNat 64 (Model.keccakRhoRust.getD lane 0 + z) &&& 63#64) <<< 4 =
      regs .x11 + BitVec.ofNat 64 (16 * (64 * Model.keccakPiRust.getD lane 0 +
        (z + Model.keccakRhoRust.getD lane 0) % 64)) := by
    have := pi_lt lane hlane
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]
    rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [← hgF] at v0 v8
  rw [← ea] at v0 v8 w0 a0 w8 a8
  rv_introT hR
  have hgk := toNat_g (top := top) (by omega) (k := 64 * lane + z) (by omega)
  have htl := hW.top_le
  have h48 : 48 ≤ top.toNat := by omega
  have x0lo : env.stackLimit.toNat ≤ (top + gO + BitVec.ofNat 64 (16 * (64 * lane + z))).toNat := by
    rw [hgk.1]; omega
  have x0hi : (top + gO + BitVec.ofNat 64 (16 * (64 * lane + z))).toNat + 48 < top.toNat := by rw [hgk.1]; omega
  have x8lo : env.stackLimit.toNat ≤ (top + gO + BitVec.ofNat 64 (16 * (64 * lane + z)) + 8#64).toNat := by
    rw [hgk.2]; omega
  have x8hi : (top + gO + BitVec.ofNat 64 (16 * (64 * lane + z)) + 8#64).toNat + 48 < top.toNat := by
    rw [hgk.2]; omega
  have hK' := (hK.set (v := (gF ws (64 * lane + z)).1) h48 x0lo x0hi).set (v := (gF ws (64 * lane + z)).2) h48
    x8lo x8hi
  have s0 := stk_ok hW hK.2.2.2 (a := top + gO + BitVec.ofNat 64 (16 * (64 * lane + z))) x0lo (by omega)
  have s8' : ∀ v, RiscvZkvm.Rv64.noCodeAt (M.setMem (top + gO + BitVec.ofNat 64 (16 * (64 * lane + z))) v)
      (top + gO + BitVec.ofNat 64 (16 * (64 * lane + z)) + 8#64) 8 = true := fun v =>
    (stk_ok hW (by rw [MachineState.code_setMem]; exact hK.2.2.2) x8lo (by omega)).2
  have hg' := hg.push (by rw [toNat_off (k := 30792) rfl (by omega)]; omega)
  rv_symTH hp stop [94, 64, 118] with [hlim]
  all_goals try first
    | with_reducible exact w0 | with_reducible exact w8
    | with_reducible exact s0.2 | with_reducible exact s8' _
  all_goals rw [v0, v8]
  all_goals obtain ⟨-, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hB
  · -- the next bit
    have hz1 : z + 1 < 64 := by
      by_contra hn
      exact hc (by have : z = 63 := by omega
                   subst this; exact ofs_eq _ (by omega))
    refine k94 hz1 _ _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
      by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20, by rw [Tactic.rf_get_x21]; exact b21,
      by rw [Tactic.rf_get_x22]; exact b22, by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
      by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
      by rw [Tactic.rf_get_x27]; exact b27⟩, by rw [Tactic.rf_get_x9]; exact h9, rfl, rfl,
      by rw [Tactic.rf_get_x12]; exact h12, by rw [Tactic.rf_get_x13]; exact h13, by rw [Tactic.rf_get_x14]; exact h14,
      by rw [Tactic.rf_get_x15]; bvn, rfl, rfl, by rw [Tactic.rf_get_x5]; exact ofs_eq _ (by omega)⟩
      hK' (by rw [← Nat.add_assoc]; exact hg')
  all_goals
    have hz63 : z = 63 := by
      have := ofs_inj hc_1 (by omega) (by omega)
      omega
    subst hz63
  · -- the next lane
    have hl1 : lane + 1 < 25 := by
      rw [b19] at hc
      by_contra hn
      exact hc (by have : lane = 24 := by omega
                   subst this; rfl)
    refine k64 rfl hl1 _ _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
      by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20, by rw [Tactic.rf_get_x21]; exact b21,
      by rw [Tactic.rf_get_x22]; exact b22, by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
      by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
      by rw [Tactic.rf_get_x27]; exact b27⟩, by rw [Tactic.rf_get_x9]; exact h9, rfl,
      by rw [Tactic.rf_get_x11]; exact ofs_eq _ (by omega), by rw [Tactic.rf_get_x12]; exact h12,
      by rw [Tactic.rf_get_x13]; exact h13, by rw [Tactic.rf_get_x14]; exact h14⟩
      hK' (by rw [show 64 * (lane + 1) = 64 * lane + 63 + 1 by omega]; exact hg')
  · -- the last position
    have hl24 : lane = 24 := by
      rw [b19] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    subst hl24
    exact k118 _ _ ⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
      by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20, by rw [Tactic.rf_get_x21]; exact b21,
      by rw [Tactic.rf_get_x22]; exact b22, by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
      by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
      by rw [Tactic.rf_get_x27]; exact b27⟩ hK' hg'

/-- **`g`'s fill**, from the outer head at lane `0` to label 59 with `g` complete. -/
theorem fill (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needB : Nat} (hpb : AbortsH env p L.panicBoundsCheck.idx needB) (hD : LtDataAt env L)
    (hA : LtAddr L) {ws : List E} (hlen : ws.length = 1600) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m)
    (hlim : env.stackLimit.toNat + 30816 + needB ≤ top.toNat) (htal : top.toNat % 16 = 0)
    (hsl : ESliceH env top (regs .x11) (regs .x12) ws m)
    (k118 : ∀ R' M', RegsB top regs R' → KS env ret top regs m M' → PairsAt M' (top + gO) (gF ws) 1600 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R', M'⟩)
    {R : Reg → Word} {M : MachineState} (hR : RegsO L top regs R 0) (hK : KS env ret top regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  have hlim' : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  have key : ∀ n lane z R M, 64 * lane + z + n = 1600 → z < 64 → lane < 25 → RegsI L top regs R lane z →
      KS env ret top regs m M → PairsAt M (top + gO) (gF ws) (64 * lane + z) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
    intro n
    induction n with
    | zero => intro lane z R M h hz hl; omega
    | succ n ih =>
      intro lane z R M h hz hl hR hK hg
      refine inner env p i L hp hlen hW hlim' htal hsl hl hz hR hK hg
        (fun hz1 R' M' hR' hK' hg' => ih lane (z + 1) R' M' (by omega) hz1 hl hR' hK' hg')
        (fun hz63 hl1 R' M' hR' hK' hg' => outer env p i L hp hL hpb hD hA hW hl1 hR' hK'
          fun R'' hR'' => ih (lane + 1) 0 R'' M' (by omega) (by omega) hl1 hR'' hK' (by simpa using hg'))
        k118
  exact outer env p i L hp hL hpb hD hA hW (by omega) hR hK
    fun R' hR' => key 1600 0 0 R' M (by omega) (by omega) (by omega) hR' hK (fun k hk => absurd hk (by omega))

end Rv64mc.ProofF.Keccak.LinearTranspose
