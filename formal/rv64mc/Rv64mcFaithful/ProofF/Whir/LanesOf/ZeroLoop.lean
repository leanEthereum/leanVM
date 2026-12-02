/-
  Rv64mcFaithful.ProofF.Whir.LanesOf.ZeroLoop

  Level `0`'s copy loop in `lanes_of` (labels 70 to 76): from its head (program counter 140) with `k` lanes copied
  (`ZeroI`), lane `k` is the row's word `len - 1 - k` with high word `0`, stored at `P + 16 k` (`store_lane`), then the
  loop goes round, or after the last lane the header's words go to the exit (label 79, `FinS`). By induction on the
  lanes left.

  ## Main results

  * `zero_body`, `zero_loop`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf.Fin
import Rv64mcFaithful.ProofF.Whir.LanesOf.Store

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

set_option rv_sym.heap true in
/-- **One lane of level `0`'s copy**, from the loop's head to its head again or to the exit. -/
theorem zero_body {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {row : List Word} {live : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i L row live τ Q ret top rest regs m) (hlv : regs .x11 = 0#64) (k : Nat)
    (hnext : ∀ R M, ZeroI env row live τ top ret regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ZeroI env row live τ top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, h8, ⟨c21, c22, c23, c24, c25, c26, c27⟩, hK, h9, h11, h18, P, h', h10, h12, h13, hk, hA, hfr, hst,
    hel⟩ := hI
  have hcd := hK.2.2.2
  obtain ⟨-, -, -, ⟨hr8, -, -, -⟩, -⟩ := E.pre
  have hrw := row_win E.pre (by omega)
  have hla : 16 * row.length ≤ alignSize (16 * row.length) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hb := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hb
  have wf := hw.winFacts
  unfold WinFacts at wf
  have hP8 : P.toNat % 8 = 0 := by omega
  have hPt : P.toNat + alignSize (16 * row.length) ≤ env.alloc.top := by rw [← htp]; exact hb.2.2.2.2
  have r0 : (regs .x12 + BitVec.ofNat 64 (8 * (row.length - 1 - k))).toNat =
      (regs .x12).toNat + 8 * (row.length - 1 - k) := by rw [toNat_add_ofNat (by omega)]
  have p0 : (P + BitVec.ofNat 64 (8 + 16 * k)).toNat = P.toNat + 8 + 16 * k := by rw [toNat_add_ofNat (by omega)]; omega
  have p1 : (P + BitVec.ofNat 64 (8 + 16 * k) + 18446744073709551608#64).toNat = P.toNat + 16 * k := by
    rw [BitVec.toNat_add, p0]; simp; omega
  obtain ⟨hK', hA', hnew, hold⟩ := store_lane (v0 := M.getMem (regs .x12 + BitVec.ofNat 64 (8 * (row.length - 1 - k))))
    (v1 := 0#64) hw hstk hK hA (sz := alignSize (16 * row.length)) (k := k) (a1 := P + BitVec.ofNat 64 (8 + 16 * k))
    (by omega) p1 (by omega)
  have v0 : M.getMem (regs .x12 + BitVec.ofNat 64 (8 * (row.length - 1 - k))) = row[row.length - 1 - k] :=
    row_kept E.pre hK.2.1 _ (by omega)
  have hel' : ∀ j (h : j < row.length), j < k + 1 → EAtH ((M.setMem (P + BitVec.ofNat 64 (8 + 16 * k) +
      18446744073709551608#64) (M.getMem (regs .x12 + BitVec.ofNat 64 (8 * (row.length - 1 - k))))).setMem
        (P + BitVec.ofNat 64 (8 + 16 * k)) 0#64)
      (P + BitVec.ofNat 64 (16 * j)) (row[row.length - 1 - j], 0#64) := fun j hj hjk => by
    rcases Nat.lt_or_ge j k with hjk' | hjk'
    · exact hold j _ hjk' (hel j hj hjk')
    · obtain rfl : j = k := by omega
      simp only [EAtH] at hnew ⊢
      exact ⟨hnew.1.trans v0, hnew.2⟩
  have hX : True → _ := fun _ => And.intro hK' (And.intro hA' hel')
  clear hK' hA' hel' hnew hold hel hK hA v0
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h11 (And.intro h18 (And.intro h10 (And.intro h12
    (And.intro h13 (And.intro c21 (And.intro c22 (And.intro c23 (And.intro c24 (And.intro c25 (And.intro c26
    c27)))))))))))))
  rv_introT hR
  rv_symTH hp stop [140, 158] with [hL]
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
    have hk1 : k + 1 < row.length := by
      have : k + 1 ≠ row.length := fun e => hc (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, p0, h16, toNat_add_ofNat (by omega)]; omega))
      omega
    refine hnext _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK', rfl, rfl, ?_, P, h', rfl, ?_, rfl, hk1, hA',
      hfr, hst, hel'⟩
    · apply BitVec.eq_of_toNat_eq
      rw [Tactic.rf_get_x18, BitVec.toNat_add, r0, toNat_add_ofNat (by omega)]; simp; omega
    · apply BitVec.eq_of_toNat_eq
      rw [Tactic.rf_get_x12, BitVec.toNat_add, p0, h16, toNat_add_ofNat (by omega)]; omega
  · -- the last lane: the exit
    have hk1 : k + 1 = row.length := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, p0, h16, toNat_add_ofNat (by omega)] at this; omega
    have hlen := lanes_zero_length (row := row) hlv
    refine fin E _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK', row.length, [⟨P.toNat, _⟩], h', rfl,
      by rw [hlen, Tactic.rf_get_x11], by omega, by rw [Tactic.rf_get_x10]; omega,
      .inr ⟨by omega, _, rfl, rfl, rfl⟩, fun j hj => ?_, hA', by simpa using ⟨hfr, hst⟩⟩
    rw [lanes_zero_get hlv hj]
    exact hel' j (by rw [hlen] at hj; exact hj) (by rw [hlen] at hj; omega)

/-- **Level `0`'s copy loop**, from its head with no lane copied. -/
theorem zero_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {row : List Word} {live : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i L row live τ Q ret top rest regs m) (hlv : regs .x11 = 0#64) :
    ∀ R M, ZeroI env row live τ top ret regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩ := by
  suffices h : ∀ r k, k + r = row.length → ∀ R M, ZeroI env row live τ top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩ from h row.length 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk R M hI
    obtain ⟨-, -, -, -, -, -, -, P, h', -, -, -, hk', -⟩ := hI
    omega
  | succ r ih => intro k hk; exact zero_body E hlv k (ih (k + 1) (by omega))

end Rv64mc.ProofF.Whir.LanesOf
