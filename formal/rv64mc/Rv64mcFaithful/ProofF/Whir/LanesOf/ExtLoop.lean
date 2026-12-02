/-
  Rv64mcFaithful.ProofF.Whir.LanesOf.ExtLoop

  `ext_row`'s copy loop in `lanes_of` (labels 32 to 40): from its head (program counter 64) with `k` lanes copied
  (`ExtI`), lane `k` is the row's words `2 k` and `2 k + 1` stored at `P + 16 k` (`store_lane`), then the loop goes
  round, or after the last lane the header's words go to the exit (label 79, `FinS`). By induction on the lanes left.

  ## Main results

  * `ext_body`, `ext_loop`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf.Fin
import Rv64mcFaithful.ProofF.Whir.LanesOf.Store

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

set_option rv_sym.heap true in
/-- **One lane of `ext_row`'s copy**, from the loop's head to its head again or to the exit. -/
theorem ext_body {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {row : List Word} {live : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i L row live τ Q ret top rest regs m) (hlv : regs .x11 ≠ 0#64) (k : Nat)
    (hnext : ∀ R M, ExtI env row live τ top ret regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ExtI env row live τ top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, h8, ⟨c21, c22, c23, c24, c25, c26, c27⟩, hK, h9, h18, P, h', h10, h11, h19, hk, hA, hfr, hst, hel⟩ := hI
  have hcd := hK.2.2.2
  obtain ⟨-, -, -, ⟨hr8, -, -, -⟩, -⟩ := E.pre
  have hrw := row_win E.pre (by omega)
  have hla : 16 * (row.length / 2) ≤ alignSize (16 * (row.length / 2)) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hb := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hb
  have wf := hw.winFacts
  unfold WinFacts at wf
  have hP8 : P.toNat % 8 = 0 := by omega
  have r0 : (regs .x12 + BitVec.ofNat 64 (8 + 16 * k)).toNat = (regs .x12).toNat + 8 + 16 * k :=
    by rw [toNat_add_ofNat (by omega)]; omega
  have r1 : (regs .x12 + BitVec.ofNat 64 (8 + 16 * k) + 18446744073709551608#64).toNat =
      (regs .x12).toNat + 16 * k := by rw [BitVec.toNat_add, r0]; simp; omega
  have p0 : (P + BitVec.ofNat 64 (8 + 16 * k)).toNat = P.toNat + 8 + 16 * k := by rw [toNat_add_ofNat (by omega)]; omega
  have p1 : (P + BitVec.ofNat 64 (8 + 16 * k) + 18446744073709551608#64).toNat = P.toNat + 16 * k := by
    rw [BitVec.toNat_add, p0]; simp; omega
  obtain ⟨hK', hA', hnew, hold⟩ := store_lane (v0 := M.getMem (regs .x12 + BitVec.ofNat 64 (8 + 16 * k) +
    18446744073709551608#64)) (v1 := M.getMem (regs .x12 + BitVec.ofNat 64 (8 + 16 * k))) hw hstk hK hA
    (sz := alignSize (16 * (row.length / 2))) (k := k) (a1 := P + BitVec.ofNat 64 (8 + 16 * k)) (by omega) p1
    (by omega)
  have q0 : regs .x12 + BitVec.ofNat 64 (8 + 16 * k) + 18446744073709551608#64 =
      regs .x12 + BitVec.ofNat 64 (8 * (2 * k)) :=
    BitVec.eq_of_toNat_eq (by rw [r1, toNat_add_ofNat (by omega)]; omega)
  have q1 : regs .x12 + BitVec.ofNat 64 (8 + 16 * k) = regs .x12 + BitVec.ofNat 64 (8 * (2 * k + 1)) :=
    BitVec.eq_of_toNat_eq (by rw [r0, toNat_add_ofNat (by omega)]; omega)
  have v0 : M.getMem (regs .x12 + BitVec.ofNat 64 (8 + 16 * k) + 18446744073709551608#64) = row[2 * k] := by
    rw [q0]; exact row_kept E.pre hK.2.1 (2 * k) (by omega)
  have v1 : M.getMem (regs .x12 + BitVec.ofNat 64 (8 + 16 * k)) = row[2 * k + 1] := by
    rw [q1]; exact row_kept E.pre hK.2.1 (2 * k + 1) (by omega)
  have hel' : ∀ j (h : 2 * j + 1 < row.length), j < k + 1 → EAtH ((M.setMem (P + BitVec.ofNat 64 (8 + 16 * k) +
      18446744073709551608#64) (M.getMem (regs .x12 + BitVec.ofNat 64 (8 + 16 * k) + 18446744073709551608#64))).setMem
        (P + BitVec.ofNat 64 (8 + 16 * k)) (M.getMem (regs .x12 + BitVec.ofNat 64 (8 + 16 * k))))
      (P + BitVec.ofNat 64 (16 * j)) (row[2 * j], row[2 * j + 1]) := fun j hj hjk => by
    rcases Nat.lt_or_ge j k with hjk' | hjk'
    · exact hold j _ hjk' (hel j hj hjk')
    · obtain rfl : j = k := by omega
      simp only [EAtH] at hnew ⊢
      exact ⟨hnew.1.trans v0, hnew.2.trans v1⟩
  have hPt : P.toNat + alignSize (16 * (row.length / 2)) ≤ env.alloc.top := by rw [← htp]; exact hb.2.2.2.2
  have hX : True → _ := fun _ => And.intro hK' (And.intro hA' hel')
  clear hK' hA' hel' hnew hold hel hK hA v0 v1 q0 q1
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h10 (And.intro h11 (And.intro h19
    (And.intro c21 (And.intro c22 (And.intro c23 (And.intro c24 (And.intro c25 (And.intro c26 c27))))))))))))
  rv_introT hR
  rv_symTH hp stop [64, 158] with [hL]
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by rw [p0]; omega, by rw [p0]; omega⟩)
    | exact inWindow_iff.2 (.inl ⟨by rw [p1]; omega, by rw [p1]; omega⟩)
    | exact WindowsH.noCodeAt_of_code hw (by rw [MachineState.code_setMem]; exact hcd)
        (inWindow_iff.2 (.inl ⟨by rw [p0]; omega, by rw [p0]; omega⟩)) (by decide)
    | exact WindowsH.noCodeAt_of_code hw hcd (inWindow_iff.2 (.inl ⟨by rw [p1]; omega, by rw [p1]; omega⟩))
        (by decide)
  all_goals obtain ⟨hK', hA', hel'⟩ := hX trivial
  all_goals have h16 : (16#64 : Word).toNat = 16 := rfl
  · -- round again
    have hk1 : k + 1 < row.length / 2 := by
      have : k + 1 ≠ row.length / 2 := fun e => hc (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, p0, h16, toNat_add_ofNat (by omega)]; omega))
      omega
    refine hnext _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK', rfl, ?_, P, h', rfl, ?_, rfl, hk1, hA', hfr,
      hst, hel'⟩
    · apply BitVec.eq_of_toNat_eq
      rw [Tactic.rf_get_x18, BitVec.toNat_add, r0, h16, toNat_add_ofNat (by omega)]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [Tactic.rf_get_x11, BitVec.toNat_add, p0, h16, toNat_add_ofNat (by omega)]; omega
  · -- the last lane: the exit
    have hk1 : k + 1 = row.length / 2 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, p0, h16, toNat_add_ofNat (by omega)] at this; omega
    have hlen := lanes_ext_length (row := row) hlv
    refine fin E _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK', row.length / 2, [⟨P.toNat, _⟩], h', rfl,
      by rw [hlen, Tactic.rf_get_x11], by omega, by rw [Tactic.rf_get_x10]; omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩,
      fun j hj => ?_, hA',
      by simpa using ⟨hfr, hst⟩⟩
    rw [lanes_ext_get hlv hj]
    exact hel' j _ (by omega)

/-- **`ext_row`'s copy loop**, from its head with no lane copied. -/
theorem ext_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {row : List Word} {live : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i L row live τ Q ret top rest regs m) (hlv : regs .x11 ≠ 0#64) :
    ∀ R M, ExtI env row live τ top ret regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  suffices h : ∀ r k, k + r = row.length / 2 → ∀ R M, ExtI env row live τ top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ from h (row.length / 2) 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk R M hI
    obtain ⟨-, -, -, -, -, -, P, h', -, -, -, hk', -⟩ := hI
    omega
  | succ r ih => intro k hk; exact ext_body E hlv k (ih (k + 1) (by omega))

end Rv64mc.ProofF.Whir.LanesOf
