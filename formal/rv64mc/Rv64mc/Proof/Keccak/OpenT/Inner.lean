/-
  Rv64mc.Proof.Keccak.OpenT.Inner

  The loop over a lane's weights in `keccak::open`'s total proof (`OpenT`): the weight's load (`p284`), its product
  with the lane's scale added into the row (`p288`), and the loop (`inner`, `Total.loop` on the lane's weights
  left), to its exit (`IX`).

  ## Main definitions

  * `IL`, `IX`

  ## Main results

  * `wt_win`, `row_toNat`, `p284`, `p288`, `inner`
-/

import Rv64mc.Proof.Keccak.OpenT.Loop

namespace Rv64mc.Proof.Keccak.OpenT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- **Weight `k` of the claim's weights at `w`** (`k < len`), as the inner loop's cursor addresses it (`+ 8`, and
    `d = -8`): both doublewords in a window and aligned. -/
theorem wt_win {env : Env} {w l top d : Word} {m : MachineState} {k : Nat} (hd : TabW env w l)
    (hW : Windows env top m) (hk : k < l.toNat) (h8 : d.toNat + 8 = 18446744073709551616) :
    (inWindow (w + BitVec.ofNat 64 (16 * k + 8) + d) 8 = true ∧
      (w + BitVec.ofNat 64 (16 * k + 8) + d).toNat % 8 = 0) ∧
    (inWindow (w + BitVec.ofNat 64 (16 * k + 8)) 8 = true ∧ (w + BitVec.ofNat 64 (16 * k + 8)).toNat % 8 = 0) := by
  rcases hd with h0 | ⟨hw, hal⟩
  · omega
  have := hw.lt
  have := d.isLt
  have e0 : (w + BitVec.ofNat 64 (16 * k + 8)).toNat = w.toNat + (16 * k + 8) := toNat_add_ofNat (by omega)
  have e1 : (w + BitVec.ofNat 64 (16 * k + 8) + d).toNat = w.toNat + 16 * k := by
    rw [BitVec.toNat_add, e0]; omega
  exact ⟨hw.dword hW hal e1 (by omega) (by omega), hw.dword hW hal e0 (by omega) (by omega)⟩

/-- The row's entry `e` (`e < 64`, the row at `top + c`, `c = 2 ^ 64 - k`), as the inner loop's cursor addresses it
    (`+ 8`, and `d = -8`), as numbers. -/
theorem row_toNat {top c d : Word} {k e : Nat} (hck : c.toNat + k = 18446744073709551616)
    (h8 : d.toNat + 8 = 18446744073709551616) (htop : k + 8 ≤ top.toNat) (he : 16 * e + 8 ≤ k) :
    (top + c + BitVec.ofNat 64 (16 * e) + d).toNat + 8 = top.toNat - k + 16 * e ∧
    (top + c + BitVec.ofNat 64 (16 * e)).toNat = top.toNat - k + 16 * e := by
  have e1 := fr (top := top) hck (by omega)
  have := d.isLt
  have e2 : (top + c + BitVec.ofNat 64 (16 * e)).toNat = top.toNat - k + 16 * e := by
    rw [toNat_add_ofNat (by omega), e1]
  refine ⟨?_, e2⟩
  rw [BitVec.toNat_add, e2]
  omega

/-- After the weight's load (instruction 144): `IInv` with `e`. -/
abbrev IL (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (e : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m s r e R M

/-- The inner loop's exit (instruction 157): the stack pointer, the segment's weight (`ElW`), the weights left
    after the lane in `s10`, the next lane's start `s5`, the slots `TabW`, `FrK`. -/
def IX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550320#64 ∧ ElW (R .x19) ∧ r ≠ 0#64 ∧
    r.toNat ≤ (M.getMem (top + 18446744073709550408#64)).toNat ∧
    (R .x26).toNat = r.toNat - min r.toNat 64 ∧
    R .x21 = M.getMem (top + 18446744073709550392#64) + BitVec.ofNat 64
      (16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64)) ∧
    TabW env (R .x20) (R .x22) ∧ FrK env ret top regs m s M

set_option rv_sym.heap true in
/-- The weight's load (instructions 142, 143). -/
theorem p284 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) {s r : Word} {e : Nat}
    (hok : ∀ R M, IL env ret top regs m s r e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInv env ret top regs m s r e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨h2, he, hr0, hrl, h26, hen, h27, h18, h21, h25, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hWM : Windows env top M := hW.after hc0 hn0
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := wt_win (k := (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e)
    (d := 18446744073709551608#64) hF.2.2.2.2.1 hWM (by omega) (by decide)
  have hR := And.intro h2 h27
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro hen (And.intro h18
    (And.intro h21 (And.intro h25 (And.intro hsl hF)))))))))
  clear he hr0 hrl h26 hen h18 h21 h25 hsl hF hB
  rv_symT hp stop [288]
  all_goals try (first | with_reducible exact w0 | with_reducible exact w8)
  obtain ⟨he, hr0, hrl, h26, hen, h18, h21, h25, hsl, hF⟩ := hX.down
  apply hok
  exact ⟨rfl, he, hr0, hrl, h26, hen, rfl, h18, h21, h25, hsl, hF⟩

/-- A word of the frame below the slots, 8-byte aligned: in a window. -/
theorem frame_dw {env : Env} {top a : Word} {m : MachineState} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (h1 : top.toNat - 1296 ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ top.toNat) (ha : a.toNat % 8 = 0) : inWindow a 8 = true ∧ a.toNat % 8 = 0 := by
  have := hW.top_le
  exact ⟨Runtime.MemsetT.InWin.inWindow (Or.inr ⟨by omega, by omega⟩) hW, ha⟩

/-- **`FrK` kept** by changes to the row only (`rd`: every frame word outside `[top - 1128, top - 104)` as
    before). -/
theorem frk_keep' {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {s : Word}
    (h : FrK env ret top regs m s M) (hB : BaseM env ret top regs m X) (htop : 1296 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
      X.getMem a = M.getMem a) : FrK env ret top regs m s X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11⟩ := h
  have r : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1128 + 8 ≤ k → k ≤ 1296 →
      X.getMem (top + c) = M.getMem (top + c) := fun c k hck hk1 hk =>
    rd _ (by rw [fr (top := top) hck (by omega)]; omega) (by rw [fr (top := top) hck (by omega)]; omega)
  have e50 := r 18446744073709550400#64 1216 (by decide) (by decide) (by decide)
  have e70 := r 18446744073709550432#64 1184 (by decide) (by decide) (by decide)
  have e40 := r 18446744073709550384#64 1232 (by decide) (by decide) (by decide)
  have e48 := r 18446744073709550392#64 1224 (by decide) (by decide) (by decide)
  have e58 := r 18446744073709550408#64 1208 (by decide) (by decide) (by decide)
  have e68 := r 18446744073709550424#64 1192 (by decide) (by decide) (by decide)
  have e38 := r 18446744073709550376#64 1240 (by decide) (by decide) (by decide)
  exact ⟨h1, by rw [e50]; exact h2, by rw [e70]; exact h3, by rw [e40, e50]; exact h4, by rw [e48, e58]; exact h5,
    by rw [e58]; exact h6, by rw [e58]; exact h7, hB, e68.trans h9, e38.trans h10,
    keepV (k := 1264) h11 (by decide) (by decide) htop hn rd (by omega)⟩

/-- The cursor equations after a weight: both cursors `16` on. -/
theorem step16 (w : Word) (a : Nat) : w + BitVec.ofNat 64 a + 16#64 = w + BitVec.ofNat 64 (a + 16) := by
  rw [addO]; rfl

set_option rv_sym.heap true in
/-- A weight times the lane's scale added into the row (instructions 144 to 156): back to the loop's head with
    `e + 1`, or out of the lane (157). -/
theorem p288 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word} {e : Nat}
    (hloop : ∀ R M, IInv env ret top regs m s r (e + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, IX env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IL env ret top regs m s r e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨h2, he, hr0, hrl, h26, hen, h27, h18, h21, h25, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have htop : 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have he64 : e < 64 := by omega
  obtain ⟨t8, t0⟩ := row_toNat (top := top) (c := 18446744073709550496#64) (d := 18446744073709551608#64) (k := 1120)
    (e := e) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨w8, a8⟩ := frame_dw (a := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) +
    18446744073709551608#64) hW hlim (by omega) (by omega) (by omega)
  obtain ⟨w0, a0⟩ := frame_dw (a := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) hW hlim (by omega)
    (by omega) (by omega)
  have hR := And.intro h2 (And.intro h27 (And.intro h18 h25))
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro hen (And.intro h21
    (And.intro hsl hF)))))))
  clear he hr0 hrl h26 hen h21 hsl hF hB
  rv_symT hp stop [284, 314] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨he, hr0, hrl, h26, hen, h21, hsl, hF⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_none hF.2.2.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
    have rd2 : ∀ (X8 X0 : Word) (a : Word), top.toNat - 1296 ≤ a.toNat →
        (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem a = M.getMem a :=
      fun X8 X0 a h1 h2 => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact rd a h1
    have hn2 : ∀ X8 X0 : Word, (env.next M).toNat ≤ (env.next ((m1.setMem (top + 18446744073709550496#64 +
        BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
        (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0)).toNat := fun X8 X0 => by
      have hlay := env.layout
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
      exact hret1_14.1
    have hrw : ∀ (X8 X0 c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1136 ≤ k → k ≤ 1296 →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem (top + c) = M.getMem (top + c) :=
      fun X8 X0 c k hck hk1 hk2 => rd2 X8 X0 _ (by rw [fr (top := top) hck (by omega)]; omega)
        (by rw [fr (top := top) hck (by omega)]; omega)
    have bF : ∀ X8 X0 : Word, FrK env ret top regs m s
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0) := fun X8 X0 =>
      frk_keep' hF (base_slot' (base_slot' hB1 hC.tO hlim hnx (by omega) (by omega)) hC.tO hlim hnx (by omega)
        (by omega)) htop (hn2 X8 X0) (rd2 X8 X0)
  · apply hloop
    have hne : e + 1 ≠ min r.toNat 64 := fun h => hc (by
      rw [step16, show 16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8 + 16 =
        16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64) + 8 by omega])
    refine ⟨rfl, he, hr0, ?_, h26, by omega, ?_, ?_, ?_, ?_, hsl, bF _ _⟩
    · rw [hrw _ _ _ 1208 (by decide) (by decide) (by decide)]; exact hrl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      show _ + _ + 16#64 = _
      rw [step16, show 16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8 + 16 =
        16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + (e + 1)) + 8 by omega]
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      rfl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      exact h21
    · show _ + _ + 16#64 = _
      rw [step16, show 16 * e + 16 = 16 * (e + 1) by omega]
  · apply hout
    refine ⟨rfl, he, hr0, ?_, h26, ?_, hsl, bF _ _⟩
    · rw [hrw _ _ _ 1208 (by decide) (by decide) (by decide)]; exact hrl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      exact h21

set_option rv_sym.heap true in
/-- **The loop over a lane's weights** (`Total.loop` on the lane's weights left). -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word}
    (hout : ∀ R M, IX env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ e, IInv env ret top regs m s r e R M ∧ min r.toNat 64 - e = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ e, IInv env ret top regs m s r e R M ∧ min r.toNat 64 - e = k)
    fun _ R M ⟨e, hI, _⟩ ih => ?_
  exact p284 env p i L hp hW (p288 env p i L hp hL hnM hmul hstk hal hW hC
    (fun R' M' h => ih (min r.toNat 64 - (e + 1)) R' M' (by have := h.2.2.2.2.2.1; omega) ⟨e + 1, h, rfl⟩)
    hout) R M hI

end Rv64mc.Proof.Keccak.OpenT
