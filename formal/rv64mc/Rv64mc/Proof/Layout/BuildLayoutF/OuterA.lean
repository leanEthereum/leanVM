/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterA

  **Table `k`'s push and pull blocks** (`B1Stmt`): `build_layout`'s outer loop from its head (pc 424, `OIF k`)
  through the two `extend_trusted` calls of table `k` (labels 241, 256) to pc 514 (`TBF k`), the total proof's
  `pa_ok` and `pb_ok` replayed with `extend_trusted`'s functional contract sealed at these calls (`et_sealedF`).
  Before the first call the run stores table `k`'s height and rows at `sp + 0x1a0` and `sp + 0x148` (labels 223,
  224), read from the heights' buffer and the rows' slice (`hts_at`, `rows_at`); the calls append the blocks of the
  table's `push` and `pull` flushes, giving `midOf rows k`. Group B2's count stores read the two words back, so the
  run ends in `TBF2` (`TBF` and the two words, `SW`), `B1Stmt2`'s continuation.

  ## Main definitions

  * `S484F`, `B1Stmt2`

  ## Main results

  * `paF_ok`, `pbF_ok`, `b1_ok2`, `b1_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterAEt
import Rv64mc.Proof.Layout.BuildLayoutF.OuterBV

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SF k80 k8 up1)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **After `push`'s `extend_trusted`** (pc 484): `S484`'s registers and `SF`, `VP` with `push`'s blocks of table
    `k` added. -/
def S484F (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    SF env top ret regs m MT B hc hp hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧
    R .x8 = top + 18446744073709551488#64 ∧ R .x18 = top + 18446744073709551400#64 ∧
    VP env top regs bc rows MT B hp hl k M (addB false (bpOf rows k) (blksK rows k false))

set_option rv_sym.heap true in
/-- **From the outer loop's head** (pc 424) to `push`'s `extend_trusted`'s return (pc 484). -/
theorem paF_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : ExtendTrustedF.SpecF env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)} (hctx : Ctx env p need bc rows Q top regs m) {k : Nat}
    (h484 : ∀ R M, S484F env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OIF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hneed, hW, h16, h2, hpre⟩ := hctx
  rintro R M ⟨MT, B, hc, hq, hl, r2, r27, r21, r19, r20, hk, hSF, hnm, hXF⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have hx := hts_at hSF hXF hk
  have hy := rows_at hlim h2 hpre hSF hXF hk
  rw [← r19, ← r27] at hx
  rw [← r20, ← r27] at hy
  have hkl : k < (hsOf rows).length := by have := hXF.2.1; omega
  have hSF' := hSF
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨-, -, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hHb, hHl, hHc, hH63⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hSF
  have hk6 : k < 6 := by omega
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have wH : inWindow (R .x19 + R .x27 <<< 3) 8 = true ∧ (R .x19 + R .x27 <<< 3).toNat % 8 = 0 := by
    rw [r19, r27]
    rcases hHb with h0 | ⟨g1, g2, g3⟩
    · omega
    · unfold Env.Live at g2
      exact Runtime.MemsetT.InWin.dword (n := 8 * hc.toNat) (.inl ⟨g1, by omega⟩) hWM g3
        (k8 hk6 (by have := env.heapEnd.isLt; omega))
        (by omega) (by omega)
  have wR : inWindow (R .x20 + R .x27 <<< 3) 8 = true ∧ (R .x20 + R .x27 <<< 3).toNat % 8 = 0 := by
    rw [r20, r27]
    rcases hpre.1.2.2.2.2 with h0 | ⟨g1, g2⟩
    · omega
    · exact g1.dword hWM g2 (k8 hk6 (by have := g1.lt; omega)) (by omega) (by omega)
  have eT : M.getMem (top + 18446744073709551128#64) + (R .x27 <<< 6 + R .x27 <<< 4) =
      B + BitVec.ofNat 64 (80 * k) := by
    rw [w38, r27, k80 k]
  have wT : ∀ o, o % 8 = 0 → o + 8 ≤ 80 → inWindow (M.getMem (top + 18446744073709551128#64) +
      (R .x27 <<< 6 + R .x27 <<< 4) + BitVec.ofNat 64 o) 8 = true ∧ (M.getMem (top + 18446744073709551128#64) +
      (R .x27 <<< 6 + R .x27 <<< 4) + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => by
    rw [eT]
    exact hTw.dword_add hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have wT40 := wT 40 (by decide) (by decide)
  have wT32 := wT 32 (by decide) (by decide)
  clear wT
  replace hSF := fun _ : True => hSF'
  replace hXF := fun _ : True => hXF
  replace hx := fun _ : True => hx
  replace hy := fun _ : True => hy
  replace hpre := fun _ : True => hpre
  clear hSF'
  rv_introT r2
  rv_symT hp stop [484] with [hL, hnE] using [et_sealedF (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B)
    (hc := hc) (hp := hq) (hl := hl) (bc := bc) (rows := rows) (k := k) (q := false) (bp := bpOf rows k) hext hlim
    htl h16]
  · exact wH.1
  · exact wR.1
  · exact wT40.1
  · exact wT32.1
  · exact etpreF_of (o := 32) (o8 := 40) hlim htl
      (vp_two hlim (hSF trivial) (hXF trivial) hkl (hx trivial) (hy trivial)) hnm hk6 eT (.inl ⟨rfl, rfl⟩) rfl
      (by rw [up1, Tactic.rf_get_x2]) (by rw [up1, Tactic.rf_get_x10]; rfl) (by rw [up1, Tactic.rf_get_x11])
  · unfold EtPostF at hret1_16
    obtain ⟨hS', hV'⟩ := hret1_16
    exact h484 _ _ ⟨MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r19], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, eT], hk, hS', hnm, by rw [Tactic.rf_get_x8], by rw [Tactic.rf_get_x18], hV'⟩

set_option rv_sym.heap true in
/-- **From `push`'s `extend_trusted`'s return** (pc 484) to `pull`'s (pc 514). -/
theorem pbF_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : ExtendTrustedF.SpecF env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)} (hctx : Ctx env p need bc rows Q top regs m) {k : Nat}
    (h514 : ∀ R M, TBF2 env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S484F env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hneed, hW, h16, -, -⟩ := hctx
  rintro R M ⟨MT, B, hc, hq, hl, r2, r27, r21, r9, r20, r22, hk, hSF, hnm, r8, r18, hV⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hSF.2.2.2.1.2.1; omega
  have hTw := hSF.2.2.2.2.1.2.1
  have hTa := hSF.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have wT : ∀ o, o % 8 = 0 → o + 8 ≤ 80 → inWindow (R .x22 + BitVec.ofNat 64 o) 8 = true ∧
      (R .x22 + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o h1 h2 => by
    rw [r22]
    exact hTw.dword_add hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have wT64 := wT 64 (by decide) (by decide)
  have wT56 := wT 56 (by decide) (by decide)
  clear wT
  replace hSF := fun _ : True => hSF
  replace hV := fun _ : True => hV
  rv_introT r2
  rv_symT hp stop [514] with [hL, hnE] using [et_sealedF (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B)
    (hc := hc) (hp := hq) (hl := hl) (bc := bc) (rows := rows) (k := k) (q := true)
    (bp := addB false (bpOf rows k) (blksK rows k false)) hext hlim htl h16]
  · exact wT64.1
  · exact wT56.1
  · rw [r8, r18]
    exact etpreF_of (o := 56) (o8 := 64) hlim htl ⟨hSF trivial, hV trivial⟩ hnm hk6 r22 (.inr ⟨rfl, rfl⟩) rfl
      (by rw [up1, Tactic.rf_get_x2]) (by rw [up1, Tactic.rf_get_x10]; rfl) (by rw [up1, Tactic.rf_get_x11])
  · unfold EtPostF at hret1_16
    obtain ⟨hS', hV'⟩ := hret1_16
    exact h514 _ _ ⟨⟨MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, r22], hk, hS', hnm, by rw [midOf_addB]; exact hV'.1⟩, hV'.2.2.1, hV'.2.2.2⟩

/-- **Table `k`'s push and pull blocks** (`OIF k` to `TBF2 k`): `B1Stmt` with the frame's height and row words at
    pc 514. -/
def B1Stmt2 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m → ∀ k,
    (∀ R M, TBF2 env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OIF env top ret regs m bc rows k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

/-- **Table `k`'s push and pull blocks**: `OIF k` to `TBF2 k`, with 544 bytes of stack beyond `extend_trusted`'s. -/
theorem b1_ok2 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : ExtendTrustedF.SpecF env p L.extendTrustedMapIterVecFH61757d77.idx needE) (bc : BytecodeRust)
    (rows : List (BitVec 64)) : B1Stmt2 env p i need bc rows := by
  intro Q ret top rest regs m hctx k h514
  exact paF_ok hp hL hnE hext hctx (pbF_ok hp hL hnE hext hctx h514)

/-- **Table `k`'s push and pull blocks**: `OIF k` to `TBF k`. -/
theorem b1_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 544 + needE ≤ need)
    (hext : ExtendTrustedF.SpecF env p L.extendTrustedMapIterVecFH61757d77.idx needE) (bc : BytecodeRust)
    (rows : List (BitVec 64)) : B1Stmt env p i need bc rows :=
  fun Q ret top rest regs m hctx k h514 =>
    b1_ok2 hp hL hnE hext bc rows Q ret top rest regs m hctx k fun R M h => h514 R M h.1

end Rv64mc.Proof.Layout.BuildLayoutF

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.b1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.b1_ok

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.b1_ok2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.b1_ok2
