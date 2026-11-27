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

set_option rv_sym.heap true in
/-- Out of a lane (instructions 157 to 162): the next lane (119), the next segment (105), or the row's copy (163). -/
theorem p314 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {s r : Word}
    (hmid : ∀ R M, MInv env ret top regs m s (R .x26) R M ∧ (R .x26).toNat < r.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, OInv env ret top regs m (s + 1#64) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, F326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IX env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, he, hr0, hrl, h26, h21, hsl, hF⟩
  obtain ⟨hsc, hsg, h70, htg, htw, hw0, hwl, hB, hK, hS, h1⟩ := hF
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT h2
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro h21 (And.intro hsl
    (And.intro hsc (And.intro hsg (And.intro h70 (And.intro htg (And.intro htw (And.intro hw0 (And.intro hwl
    (And.intro hB (And.intro hK (And.intro hS h1))))))))))))))))
  clear he hr0 hrl h26 h21 hsl hsc hsg h70 htg htw hw0 hwl hB hK hS h1
  rv_symT hp stop [238, 210, 326] with [hlim]
  all_goals obtain ⟨he, hr0, hrl, h26, h21, hsl, hsc, hsg, h70, htg, htw, hw0, hwl, hB, hK, hS, h1⟩ := hX.down
  · apply hmid
    have hr1 : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr0 (BitVec.eq_of_toNat_eq (by simpa using h))
    refine ⟨⟨rfl, he, rfl, hc, by show (R .x26).toNat ≤ _; omega, ?_, hsl, ⟨hsc, hsg, h70, htg, htw, hw0, hwl, hB,
      hK, hS, h1⟩⟩, by show (R .x26).toNat < _; omega⟩
    show R .x21 = _
    rw [h21, show (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64 =
      (M.getMem (top + 18446744073709550408#64)).toNat - (R .x26).toNat by omega]
    rfl
  · apply hnext
    have e1 : (s + 1#64).toNat = s.toNat + 1 := by
      have := (regs .x16).isLt
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hne : (s + 1#64).toNat ≠ (regs .x16).toNat := fun h => hc (by rw [h70, hK]; exact BitVec.eq_of_toNat_eq h)
    refine ⟨rfl, ?_, by omega, by omega, hsl, htg, htw, hw0, hwl, hB, hK, hS, h1⟩
    show M.getMem _ = _
    exact h70
  · apply hfin
    exact ⟨rfl, hB, hS, h1⟩

set_option rv_sym.heap true in
/-- **The loop over the claim's lanes** for segment `s` (`Total.loop` on the weights left). -/
theorem middle (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 1296 + needM ≤ need) (hnP : 1296 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s : Word}
    (hnext : ∀ R M, OInv env ret top regs m (s + 1#64) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, F326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ r, MInv env ret top regs m s r R M ∧ r.toNat = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) (fun k R M => ∃ r, MInv env ret top regs m s r R M ∧ r.toNat = k)
    fun k R M ⟨r, hI, hk⟩ ih => ?_
  exact p238 env p i L hp hL hnP hpb hstop hstk hal hW (p250 env p i L hp hW (p262 env p i L hp hL hnM hmul hstk hal
    hW hC (fun R' M' h => inner env p i L hp hL hnM hmul hstk hal hW hC
      (p314 env p i L hp hlim hal hW (fun R'' M'' h' => ih _ R'' M'' (by rw [← hk]; exact h'.2) ⟨_, h'.1, rfl⟩)
        hnext hfin) _ R' M' ⟨0, h, rfl⟩))) R M hI

set_option rv_sym.heap true in
/-- **The loop over the segments** (`Total.loop` on the segments left). -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 1296 + needM ≤ need) (hnP : 1296 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, F326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ s, OInv env ret top regs m s R M ∧ (regs .x16).toNat - s.toNat = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ s, OInv env ret top regs m s R M ∧ (regs .x16).toNat - s.toNat = k)
    fun k R M ⟨s, hI, hk⟩ ih => ?_
  have hsc := hI.2.2.1
  exact p210 env p i L hp hL hnP hpb hstop hstk hal hW hC (fun R' M' h => middle env p i L hp hL hnM hnP hmul hpb
    hstop hstk hal hW hC (fun R'' M'' h' => ih _ R'' M'' (by
      have h1 := h'.2.2.1
      have e1 : (s + 1#64).toNat = s.toNat + 1 := by
        have := (regs .x16).isLt
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega) ⟨_, h', rfl⟩) hfin _ R' M' ⟨_, h, rfl⟩) R M hI

/-- `memcpy`'s total precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def CPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := CopyPreT false env regs m

/-- `memcpy`'s total contract with its precondition sealed (`CPre`). -/
theorem cp_sealed {env : Env} {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Runtime.MemcpyT.MemcpySpecT env p j need) :
    HoldsT env p j need (CPre env) (CopyPostT env) CopyOut :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h Q ret top rest regs m ⟨⟨he, hs, hst, hn, by unfold CPre at hP; exact hP, hal⟩, hW⟩ hstop hk

/-- **`CPre` of the row's copy**: `1024` bytes from the row (`sp + 0xa8`) to `result + 0x18`. -/
theorem cpre_of {env : Env} {top : Word} {regs r : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hW : Windows env top M) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h2 : r .x2 = top + 18446744073709550320#64) (h10 : r .x10 = regs .x10 + 24#64)
    (h11 : r .x11 = top + 18446744073709550488#64) (h12 : r .x12 = 1024#64) : CPre env r M := by
  unfold CPre CopyPreT CopyPre NoWrap OffStack
  have hlay := env.layout
  have hwS := hC.wS
  have hlS := hwS.lt
  have hoS := hC.oS.1
  have := hW.top_le
  have e2 := fr (top := top) (c := 18446744073709550320#64) (k := 1296) (by decide) (by omega)
  have e11 := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
  have e10 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  rw [h2, h10, h11, h12, e2, e10, e11]
  simp only [show (1024#64 : Word).toNat = 1024 from rfl]
  unfold InWin at hwS
  refine ⟨⟨by omega, by omega, fun _ b h1 h2 => ?_⟩, .inr ⟨by omega, by omega,
    Runtime.MemsetT.InWin.inWindow (Or.inr ⟨by omega, by omega⟩) hW, by omega⟩⟩
  unfold InRange at h1 h2
  rw [e10] at h1
  rw [e11] at h2
  omega

set_option rv_sym.heap true in
/-- The row's copy into the result (`memcpy` to `result + 0x18`, instructions 163 to 168). -/
theorem p326 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 1296 + needC ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, (R .x2 = top + 18446744073709550320#64 ∧ R .x8 = regs .x10) ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709550352#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hB, hS, h1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_introT h2
  have hX := PLift.up (And.intro hB h1)
  clear hB h1
  have hmc' := cp_sealed hmc
  rv_symT hp stop [338] with [hL, hlim] using [hmc']
  · exact cpre_of hC (hW.after hc0 hn0) hlim (le_trans hn0 hnM)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hS])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
  obtain ⟨hB, h1⟩ := hX.down
  have hwS := hC.wS
  have hlS := hwS.lt
  have hoS := hC.oS.1
  have hlay := env.layout
  have hco : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s7.hi (top + 18446744073709550320#64) (R .x3) (R .x4) (R .x5)
      (R .x6) (R .x7) (M.getMem (top + 18446744073709550376#64)) (R .x9)
      (M.getMem (top + 18446744073709550376#64) + 24#64) (top + 18446744073709550488#64) (1024#64) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 676#64)) M a →
      (regs .x10).toNat + 24 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24 + 1024 := fun a h => by
    have e10 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have := Runtime.VecHdrT.copyOut_in (P := regs .x10 + 24#64) (n := 1024)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hS])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)
      (by rw [e10]; have := hC.aS; omega) h
    rw [e10] at this
    exact this
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_19 hret1_15 (fun a ha => .inr (.inl (by
    have := hco a ha; unfold InRange; omega))) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inr (by
      have := hco a ha; unfold InRange; omega))
  have hnm := hB.1.1.1
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat →
      (a.toNat < top.toNat ∨ 18446744073709551616 ≤ a.toNat) → m1.getMem a = M.getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := hco a h
      have := a.isLt
      rcases hoS with h3 | h3 <;> omega
  apply hok
  refine ⟨⟨rfl, ?_⟩, hB1, keepV (k := 1264) h1 (by decide) (by decide) (by omega) hret1_14.1 rd' (by omega)⟩
  show M.getMem _ = _
  exact hS

/-- A frame word read through a store into the result. -/
theorem rd_S {env : Env} {top x v c : Word} {regs : Reg → Word} {m M : MachineState} {k : Nat}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hx1 : (regs .x10).toNat ≤ x.toNat)
    (hx2 : x.toNat < (regs .x10).toNat + 1064) (hck : c.toNat + k = 18446744073709551616) (hk : k ≤ 1296) :
    (M.setMem x v).getMem (top + c) = M.getMem (top + c) := by
  have hlay := env.layout
  have e := fr (top := top) hck (by omega)
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [e]
  rcases hC.oS.1 with h | h <;> omega

set_option rv_sym.heap true in
/-- The slot's challenges and the claim into the result (instructions 169 to 179), to the return. -/
theorem p338 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709550320#64 ∧ R .x8 = regs .x10) ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709550352#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, h1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  rv_introT hR
  have hX := PLift.up (And.intro hB h1)
  clear hB h1
  rv_symT hp stop [366] with [hlim]
  obtain ⟨hB, h1⟩ := hX.down
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hB.1.1.1 hB.1.1.2.1
  have t8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have e1 := rd_S (M := M) (x := regs .x10) (v := M.getMem (top + 18446744073709550352#64))
    (c := 18446744073709550360#64) (k := 1256) hC hlim hnx (Nat.le_refl _) (by omega) (by decide) (by decide)
  rw [e1]
  have e2 := rd_S (M := M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64))) (x := regs .x10 + 8#64)
    (v := M.getMem (top + 18446744073709550360#64)) (c := 18446744073709550368#64) (k := 1248) hC hlim hnx
    (by omega) (by omega) (by decide) (by decide)
  rw [e2, rd_S (k := 1248) (c := 18446744073709550368#64) hC hlim hnx (Nat.le_refl _) (by omega) (by decide)
    (by decide)]
  have hv := Transcript.SumcheckT.hdrV_at 18446744073709550352#64 h1
  simp only [BitVec.reduceAdd] at hv
  have hV3 := Transcript.NextScalarsT.vecT_stores (hwS.sub (Nat.le_refl _) (by omega)) haS hv.1 hv.2.1 hv.2.2
  apply hret
  refine ⟨rfl, ?_, fun _ => ?_⟩
  · exact (base_out (base_out (base_out (base_out (base_out hB hC hlim (Nat.le_refl _) (by omega)).1 hC hlim
      (by omega) (by omega)).1 hC hlim (by omega) (by omega)).1 hC hlim (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)).1 hC hlim (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)])).1
  · have t1 : (regs .x10 + 1048#64).toNat = (regs .x10).toNat + 1048 := toNat_add_ofNat (by omega)
    have t2 : (regs .x10 + 1056#64).toNat = (regs .x10).toNat + 1056 := toNat_add_ofNat (by omega)
    refine vec_keep3 hV3 ?_ ?_ ?_ ?_
    · have n1 : regs .x10 + 1048#64 ≠ env.nextAddr := hwS.ne_next (by omega) (by omega)
      have n2 : regs .x10 + 1056#64 ≠ env.nextAddr := hwS.ne_next (by omega) (by omega)
      rw [Tactic.next_setMem n2, Tactic.next_setMem n1]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

end Rv64mc.Proof.Keccak.OpenT
