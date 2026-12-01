/-
  Rv64mc.Proof.Hash.KeccakF.R2

  `keccak_f`'s `π` loop (instructions 400 to 429), by `Total.loop` with the lanes left: lane `j` of the θ-state,
  rotated by `ρ j` (`Tables.rot_reg`, the table's word by `Tables.rho_word`), stored at `sp + 0x160 + 8 π j`
  (`Tables.pi_word`). `InnerF` keeps the entries written so far (`π` injective, `Tables.pi_inj`) and everything else
  the round needs; at the exit all 25 entries are written (`ChiF`).

  ## Main results

  * `r2_ok`
-/

import Rv64mc.Proof.Hash.KeccakF.Defs
import Rv64mc.Proof.Hash.KeccakF.Tables
import Rv64mc.Tactic.SymT

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {Q : State rvIsa → Prop}
  {ws : List Word} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}

set_option rv_sym.heap true in
/-- **The `π` loop**, from `InnerF` with `n` lanes left. -/
theorem r2_ok (C : CtxF env p i L needC Q ws ret top rest regs m) {k : Nat}
    (hex : ∀ r M, ChiF env ret top regs m ws k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, r, M⟩) :
    ∀ n r M, InnerF env L ret top regs m ws k n r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 400, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (InnerF env L ret top regs m ws k)
    fun n r M ⟨⟨⟨⟨h2, h8, hM⟩, h23, h13, hk0⟩, h10, h11, h12, h13', hn0, hn25⟩, hrc, hrcs, hth, hb⟩
      ih => ?_
  have hp := C.hp; have F := C.F
  have hW := F.win; have hroom := F.room; have hal := F.sal; have hwin := F.swin
  have hoff := F.soff; unfold OffStack at hoff
  have hS := hM.2.1; have hcode := hM.2.2.1; have hsv := hM.2.2.2
  have hown := C.own
  simp only [stateBytes] at hown hwin hoff
  obtain ⟨⟨-, -, -⟩, ⟨pi1, pi2, pi3⟩, ⟨ro1, ro2, ro3⟩⟩ := tables_ok F.tabs hW F.static
  have hwd : DataRef.Words env L.d_c200_f4afdee4 d_c200_f4afdee4_words :=
    F.tabs.words (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hv := hwd.get hS (25 - n) (by simp [d_c200_f4afdee4_words]; omega)
  have hpi : (M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n)))).toNat < 25 := by
    rw [hv]; exact KeccakFT.pi_lt _ (by omega)
  have hsh : (M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n))) <<< 3).toNat =
      8 * (M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n)))).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hl := hW.top_le
  have h16 := F.al
  have hly := env.layout
  have hna := hW.nextAddr_ge
  have hR := And.intro h2 (And.intro h8 (And.intro h23 (And.intro h10 (And.intro h11 (And.intro h12 h13')))))
  rw [inWindow_iff] at pi2 ro2
  have hsb : stateBytes = 200 := rfl
  have hhe := hW.heapEnd_le
  have hpi8 :
      (M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n))) <<< 3).toNat ≤
        192 := by
    omega
  have hlast := idx_last (d := L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo) (j := 25 - n) (by omega) (by omega)
  have hwr : DataRef.Words env L.d_c100_179d68cc d_c100_179d68cc_words :=
    F.tabs.words (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hj : 25 - n < 25 := by omega
  have hrho : (UnOp.sext Width.b4).eval (BitVec.zeroExtend 64 (M.getWord32
      (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo + BitVec.ofNat 64 (4 * (25 - n))))) =
      BitVec.ofNat 64 (Model.keccakRhoRust.getD (25 - n) 0) := by
    have := env.nextAddr.isLt
    have e := hwr.load (M := M) (w := .b4) hS
      ⟨ro1, by simp only [d_c100_179d68cc_words, List.length_cons, List.length_nil]; omega⟩
      (k := (25 - n) / 2) (o := 4 * ((25 - n) % 2)) (c := 4 * (25 - n))
      (List.getElem?_eq_getElem (by simp [d_c100_179d68cc_words]; omega)) (by omega) (by omega) (by decide)
    change (UnOp.sext Width.b4).eval (Tactic.loadVal .b4 M _) = _
    rw [e, ← List.getD_eq_getElem _ 0, rho_word _ hj]
  have hpiw : M.getMem (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n))) <<< 3 =
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0) := by
    rw [hv, ← List.getD_eq_getElem _ 0, pi_word _ hj]
  have hthj := hth (25 - n) hj
  have hbA : ∀ j < 25, (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)).toNat =
      top.toNat - 0x130 + 8 * Model.keccakPiRust.getD j 0 := fun j hj => by
    have := pi_lt j hj
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- what the store into the array keeps
  have hA := hbA (25 - n) hj
  have hpj := pi_lt (25 - n) hj
  have kp : ∀ x : Word, x.toNat ≠ top.toNat - 0x130 + 8 * Model.keccakPiRust.getD (25 - n) 0 →
      ∀ v, (M.setMem (top + 0xfffffffffffffed0#64 +
        BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0)) v).getMem x
        = M.getMem x := fun x hx v =>
    MachineState.getMem_setMem_ne fun h => by have := congrArg BitVec.toNat h; rw [hA] at this; omega
  have hrc' : ∀ v, RCAt top (M.setMem (top + 0xfffffffffffffed0#64 +
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0)) v) := fun v c hc => by
    rw [kp _ (by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)]
    exact hrc c hc
  have hrcs' : ∀ v, (M.setMem (top + 0xfffffffffffffed0#64 +
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0)) v).getMem (top + 0xfffffffffffffde0#64) =
      Model.keccakRCRust.getD (24 - k) 0 := fun v => by
    rw [kp _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)]
    exact hrcs
  have hb' : ∀ j < 25 - n + 1, (M.setMem (top + 0xfffffffffffffed0#64 +
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0))
      (((thetaR (stAt ws k)).getD (25 - n) 0).rotateLeft (Model.keccakRhoRust.getD (25 - n) 0))).getMem
      (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)) =
      ((thetaR (stAt ws k)).getD j 0).rotateLeft (Model.keccakRhoRust.getD j 0) := fun j hj' => by
    rcases Nat.lt_or_ge j (25 - n) with h | h
    · have hne := pi_inj j (by omega) (25 - n) hj (by omega)
      have := pi_lt j (by omega)
      rw [kp _ (by rw [hbA j (by omega)]; omega)]
      exact hb j h
    · obtain rfl : j = 25 - n := by omega
      exact MachineState.getMem_setMem_eq
  have hmem : ∀ v, MemInv env ret top regs m (M.setMem (top + 0xfffffffffffffed0#64 +
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0)) v) := fun v =>
    hM.pi hroom (by simp only [BitVec.toNat_ofNat]; omega)
  have hcnt : ∀ v, ((M.setMem (top + 0xfffffffffffffed0#64 +
      BitVec.ofNat 64 (8 * Model.keccakPiRust.getD (25 - n) 0)) v).getMem (cnt top)).toNat + k = 24 := fun v => by
    rw [cnt_pi (by omega) (by simp only [BitVec.toNat_ofNat]; omega)]; exact h13
  rv_introT hR
  rv_symT hp stop [430]
  all_goals try first
    | (rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega)
    | (rw [BitVec.toNat_add, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega)
  all_goals rw [hrho, hpiw, hthj, rot_reg _ (rho_lt _ hj)]
  · have hn1 : n ≠ 1 := fun h1 => hc (hlast.2 (by omega))
    have e := show 25 - (n - 1) = 25 - n + 1 by omega
    refine ih (n - 1) _ _ (by omega)
      ⟨⟨⟨⟨?_, ?_, hmem _⟩, ?_, hcnt _, hk0⟩, ?_, ?x11, ?x12, ?x13, by omega, by omega⟩, hrc' _, hrcs' _,
        ?th,
        fun j hj' => hb' j (by omega)⟩
    case x11 => rw [e, ← off_succ]; rfl
    case x12 => rw [e, ← off_succ]; rfl
    case x13 => rw [e, ← off_succ]; rfl
    case th =>
      intro j hj'
      rw [kp _ (by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
        rcases hoff with h | h <;> omega)]
      exact hth j hj'
    all_goals rv_closeT
  · have hn1 : n = 1 := by have := hlast.1 hc; omega
    subst hn1
    refine hex _ _ ⟨⟨⟨?_, ?_, hmem _⟩, ?_, hcnt _, hk0⟩, hrc' _, hrcs' _, hb'⟩
    all_goals rv_closeT

end Rv64mc.Proof.Hash.KeccakF
