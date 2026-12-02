/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.PiLoop

  `keccak_f`'s `π` loop (labels 193 to 210): lane `j` of θ rotated by `ρ j` (the legacy `rot_reg`, the table's word
  by `Tables.rho_word`) and stored at the array's entry `π j` (`Tables.pi_word`), by `Total.loop` with the lanes
  left; at the exit every entry is written (`chiIn_of`, the legacy `piR_getD`).

  ## Main results

  * `pi_entry`, `ThetaOut.store`, `chiIn_of`, `arr_step`, `pi_loop`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl d_c200_f4afdee4_words d_c100_179d68cc_words)
open Rv64mc.Proof.Hash.KeccakF (stAt thetaR piR piInv piR_getD pi_piInv piInv_lt length_stAt length_thetaR rot_reg)
open Rv64mc.Proof.Hash.KeccakFT (off_succ idx_last)

set_option rv_sym.heap true in
/-- **Into the `π` loop** (labels 193 to 195): the state's, the `ρ` table's and the `π` table's addresses in `a0`,
`a1`, `a2`, no lane done. -/
theorem pi_entry {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) {k : Nat}
    (hin : ∀ R M, PiInv env L ret top regs m ws k 25 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hT : ThetaOut env L ret top regs m ws k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, hsl, hth⟩ := hT
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have hR := And.intro h2 (And.intro h8 (And.intro h19 h21))
  rv_introT hR
  rv_symTH hp stop [392]
  refine hin _ _ ⟨⟨⟨hS, hF, hst, hcode⟩, ⟨?_, ?_, ?_, ?_, hrho, hrc⟩, hk0, hk24, hsl, hth⟩, by decide, le_rfl,
    ?_, ?_, ?_, fun j hj => absurd hj (by omega)⟩
  all_goals rv_mem
  all_goals simp only [Nat.sub_self, Nat.mul_zero, hrho]
  all_goals exact (BitVec.add_zero _).symm

/-- An array entry's address, as a number. -/
theorem arr_toNat {top : Word} {q : Nat} (htop : 0x130 ≤ top.toNat) (hq : q < 25) :
    (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)).toNat = top.toNat - 0x130 + 8 * q := by
  rw [toNat_add_ofNat (by rw [toNat_neg (k := 0x130) rfl htop]; omega), toNat_neg (k := 0x130) rfl htop]

/-- A word other than an array entry, kept by a store into the entry. -/
theorem arr_keep {top x v : Word} {M : MachineState} {q : Nat} (htop : 0x130 ≤ top.toNat) (hq : q < 25)
    (hx : x.toNat ≠ top.toNat - 0x130 + 8 * q) :
    (M.setMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)) v).getMem x = M.getMem x :=
  MachineState.getMem_setMem_ne fun h => hx (by rw [h, arr_toNat htop hq])

/-- **`ThetaOut` through a store into the array's entry `q`**, the round's registers kept. -/
theorem ThetaOut.store {env : EnvH} {L : Link} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} {k q : Nat} (C : Ctx env L top regs m) {R R' : Reg → Word} {M : MachineState} {v : Word}
    (hT : ThetaOut env L ret top regs m ws k R M) (hq : q < 25)
    (hfix : R' .x2 = top + 0xfffffffffffffd80#64 ∧ R' .x8 = regs .x10 ∧
      R' .x19 = L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo ∧ R' .x21 = top + 0xfffffffffffffed0#64) :
    ThetaOut env L ret top regs m ws k R' (M.setMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)) v) := by
  obtain ⟨hK, ⟨-, -, -, -, hrho, hrc⟩, hk0, hk24, ⟨hcnt, hrcs⟩, hth⟩ := hT
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have hroom := C.room
  have eq := arr_toNat (top := top) (by omega) hq
  have hmem : LoopW env top regs (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)) :=
    .inr (.inr (.inl ⟨by omega, by omega⟩))
  have hLW : FrameW (LoopW env top regs) M (M.setMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)) v) :=
    (FrameW.refl _ M).setMem hmem
  refine ⟨Kept.roundW C hK (loopW_roundW hroom hLW) (EnvH.static_setMem hK.2.2.1 (loopW_static C hmem))
      (by rw [MachineState.code_setMem]; exact hK.2.2.2),
    ⟨hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2, (rho_loopW C hLW).trans hrho,
      rcAt_roundW C hrc (loopW_roundW hroom hLW)⟩,
    hk0, hk24, ⟨?_, ?_⟩, fun j hj => ?_⟩
  · rw [arr_keep (by omega) hq (by rw [toNat_neg (k := 0x230) rfl (by omega)]; omega)]; exact hcnt
  · rw [arr_keep (by omega) hq (by rw [toNat_neg (k := 0x210) rfl (by omega)]; omega)]; exact hrcs
  · rw [arr_keep (by omega) hq (by rw [toNat_add_ofNat (by omega)]; have := C.dst; omega)]; exact hth j hj

/-- **χ's entry from the `π` loop's exit**: every lane's entry written. -/
theorem chiIn_of {env : EnvH} {L : Link} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} {k : Nat} (hws : ws.length = 25) {R : Reg → Word} {M : MachineState}
    (hT : ThetaOut env L ret top regs m ws k R M)
    (hb : ∀ i < 25, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD i 0)) =
      ((thetaR (stAt ws k)).getD i 0).rotateLeft (Model.keccakRhoRust.getD i 0)) :
    ChiIn env L ret top regs m ws k R M := by
  obtain ⟨hK, hF, hk0, hk24, hsl, -⟩ := hT
  refine ⟨hK, hF, hk0, hk24, hsl, fun q hq => ?_⟩
  rw [piR_getD (length_thetaR (length_stAt hws k)) hq]
  have := hb (piInv.getD q 0) (piInv_lt q hq)
  rwa [pi_piInv q hq] at this

/-- The array's entries after a store into the entry of lane `j`, the entries of the lanes before it kept (`π` is
injective). -/
theorem arr_step {top : Word} {M : MachineState} {f : Nat → Word} {j : Nat} (htop : 0x130 ≤ top.toNat)
    (hj : j < 25)
    (hb : ∀ i < j, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD i 0)) = f i) :
    ∀ i < j + 1, (M.setMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0))
      (f j)).getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD i 0)) = f i := by
  intro i hi
  rcases Nat.lt_or_ge i j with h | h
  · have hne := pi_inj i (by omega) j hj (by omega)
    have := pi_lt i (by omega)
    have := pi_lt j hj
    rw [arr_keep htop (pi_lt j hj) (by rw [arr_toNat htop (pi_lt i (by omega))]; omega)]
    exact hb i h
  · obtain rfl : i = j := by omega
    exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- **The `π` loop**, from `PiInv` with `n` lanes left: lane `j = 25 - n` of θ rotated by `ρ j` into the array's
entry `π j`, to the head with one lane fewer or, after the last, to χ's entry. -/
theorem pi_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) (hws : ws.length = 25) {k : Nat}
    (hex : ∀ R M, ChiIn env L ret top regs m ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 422, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, PiInv env L ret top regs m ws k n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PiInv env L ret top regs m ws k) fun n R M hI ih => ?_
  obtain ⟨⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, ⟨hcnt, hrcs⟩, hth⟩, hn0, hn25, h10, h11,
    h12, hb⟩ := hI
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have htl := hW.top_le
  have hj : 25 - n < 25 := by omega
  -- the `π` table's word
  have hpd := C.pi (25 - n) (by simp only [d_c200_f4afdee4_words, List.length_cons, List.length_nil]; omega)
  have hpw := hW.data_ok _ hpd
  have hv : M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n))) =
      d_c200_f4afdee4_words.getD (25 - n) 0 := by
    rw [env.static_data M hst _ hpd, List.getD_eq_getElem]
  have hpiw : M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n))) <<< 3 =
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0) := by
    rw [hv]; exact pi_word _ hj
  have hpi := pi_lt _ hj
  obtain ⟨hpal, hpwin⟩ := C.piWin
  obtain ⟨hral, hrwin⟩ := C.rhoWin
  rw [inWindow_iff] at hpwin hrwin
  have eP : (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n))).toNat =
      (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo).toNat + 8 * (25 - n) := toNat_add_ofNat (by omega)
  -- the `ρ` table's word
  have hrd := C.rho ((25 - n) / 2) (by simp only [d_c100_179d68cc_words, List.length_cons, List.length_nil]; omega)
  have eR : (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo + BitVec.ofNat 64 (4 * (25 - n))).toNat =
      (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo).toNat + 4 * (25 - n) := toNat_add_ofNat (by omega)
  have eRw : (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo + BitVec.ofNat 64 (8 * ((25 - n) / 2))).toNat =
      (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo).toNat + 8 * ((25 - n) / 2) := toNat_add_ofNat (by omega)
  have hrho4 : (UnOp.sext .b4).eval (BitVec.zeroExtend 64 (M.getWord32
      (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo + BitVec.ofNat 64 (4 * (25 - n))))) =
      BitVec.ofNat 64 (Model.keccakRhoRust.getD (25 - n) 0) := by
    have e := loadVal_aligned (w := .b4) (M := M) (b := L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo)
      (k := (25 - n) / 2) (o := 4 * ((25 - n) % 2)) (c := 4 * (25 - n)) hral (by omega) (by omega) (by omega)
      (by decide)
    change (UnOp.sext Width.b4).eval (Tactic.loadVal .b4 M _) = _
    rw [e, env.static_data M hst _ hrd, ← List.getD_eq_getElem _ 0, rho_word _ hj]
  have hthj := hth (25 - n) hj
  have eS : (regs .x10 + BitVec.ofNat 64 (8 * (25 - n))).toNat = (regs .x10).toNat + 8 * (25 - n) :=
    toNat_add_ofNat (by omega)
  have eQ := arr_toNat (top := top) (by omega) hpi
  have hdst := C.dst
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h21 (And.intro h10 (And.intro h11 h12)))))
  rv_introT hR
  rv_symTH hp stop [422]
  all_goals try simp only [hrho4, hpiw, hthj, rot_reg _ (rho_lt _ hj)]
  all_goals first
    | (rw [inWindow_iff, eQ]; omega)
    | (rw [eQ]; have := C.al; omega)
    | exact hW.noCodeAt_of_code hcode (by rw [inWindow_iff, eQ]; omega) (by decide)
    | skip
  · have hlast := idx_last (d := L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo) (j := 25 - n) (by omega) (by omega)
    have hn1 : n ≠ 1 := fun h1 => hc (hlast.2 (by omega))
    have e := show 25 - (n - 1) = 25 - n + 1 by omega
    refine ih (n - 1) _ _ (by omega) ⟨ThetaOut.store C ⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0,
      hk24, ⟨hcnt, hrcs⟩, hth⟩ hpi ⟨?_, ?_, ?_, ?_⟩, by omega, by omega, ?x10, ?x11, ?x12, ?arr⟩
    case x10 => rw [e, ← off_succ]; rfl
    case x11 => rw [e, ← off_succ]; rfl
    case x12 => rw [e, ← off_succ]; rfl
    case arr => rw [e]; exact arr_step (by omega) hj hb
    all_goals (rv_mem; with_reducible rfl)
  · have hlast := idx_last (d := L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo) (j := 25 - n) (by omega) (by omega)
    have hn1 : n = 1 := by have := hlast.1 hc; omega
    subst hn1
    have hT0 : ThetaOut env L ret top regs m ws k R M :=
      ⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, ⟨hcnt, hrcs⟩, hth⟩
    refine hex _ _ (chiIn_of hws (ThetaOut.store C hT0 hpi ⟨?_, ?_, ?_, ?_⟩)
      fun q hq => arr_step (by omega) hj hb q (by omega))
    all_goals (rv_mem; with_reducible rfl)

end Rv64mc.ProofF.Hash.KeccakF
