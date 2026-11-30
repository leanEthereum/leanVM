/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailMid

  `build_layout` (function 45) from the outer loop's exit (`MSF`, pc 630) to label 338 (`P338F`, pc 676), as
  `BuildLayoutT.mid_ok` with the values: `keccak_shape`'s `log_steps` in `x20`, `log_bytecode` in `x18`, the kappas
  `ksOf` at `sp + 0xa0` (`column_kappas`, `ColumnKappasW`), the offsets and the log of `Model.stackRust` at
  `sp + 0xd8` (`stack`, `StackF`). `column_kappas` needs the heights apart from its result, so `mid_okF` assumes the
  heights' pointer below `NEXT` (`XF` gives it only when there are heights).

  ## Main definitions

  * `CkX`, `CkY`, `SkX`, `SkY`, `ksB`, `P338F`

  ## Main results

  * `ck_sealed`, `sk_sealed`, `heights_eq`, `kaps_eq`, `mid_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailDefs

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt UsizesAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Fr MS Kb up1 next_slot ms)
open Rv64mc.Proof.Layout.StackF (OptU64At)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-! ## The callees' functional contracts, sealed -/

/-- `column_kappas`' functional precondition beyond its total one, sealed. -/
@[irreducible] def CkX (ops : List Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  ops.length = (regs .x12).toNat ∧
    (∀ j (h : j < ops.length), (m.getMem (regs .x11 + BitVec.ofNat 64 (80 * j + 72))).toNat = ops[j]) ∧
    ((regs .x11).toNat + 80 * (regs .x12).toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x11).toNat) ∧
    ((regs .x15).toNat + 8 * (regs .x16).toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x15).toNat)

/-- `column_kappas`' values, sealed. -/
@[irreducible] def CkY (ops : List Nat) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  vecLen m' (regs .x10) = BitVec.ofNat 64 (ColumnKappasW.kaps m regs ops ops.length).length ∧
    UsizesAt m' (vecPtr m' (regs .x10)) (ColumnKappasW.kaps m regs ops ops.length)

theorem ck_sealed {p : Lprog (Op Reg) Reg} {j need : Nat} (hck : ColumnKappasW.SpecF env p j need)
    (ops : List Nat) :
    HoldsT env p j need (fun r m => ColumnKappasT.PreT env r m ∧ CkX ops r m)
      (fun r m r' m' => ColumnKappasT.PostT env r m r' m' ∧ CkY ops r m m') SretVecOut AbortStop := by
  refine Isa.TContract.mono (hck ops) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · obtain ⟨h1, h2⟩ := hcp
    unfold CkX at h2
    exact ⟨h1, h2⟩
  · refine ⟨⟨ha, hf, hst, hP.1, ?_⟩, hc⟩
    unfold CkY
    exact hP.2

/-- `stack`'s functional precondition beyond its total one, sealed. -/
@[irreducible] def SkX (ks : List Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x12).toNat = ks.length ∧ UsizesAt m (regs .x11) ks ∧ ∀ k ∈ ks, k < 2 ^ 64

/-- `stack`'s values, sealed. -/
@[irreducible] def SkY (ks : List Nat) (regs : Reg → Word) (m' : MachineState) : Prop :=
  (∃ q cap, VecAt (ElemsAt 16 OptU64At) m' (regs .x10) q cap (stackRust ks).1) ∧
    m'.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 (stackRust ks).2

theorem sk_sealed {p : Lprog (Op Reg) Reg} {j need : Nat} (hsk : StackF.SpecF env p j need) (ks : List Nat) :
    HoldsT env p j need (fun r m => StackT.PreT env r m ∧ SkX ks r m)
      (fun r m r' m' => StackT.PostT env r m r' m' ∧ SkY ks r m') (Spec.Whir.SretOut 32) AbortStop := by
  refine Isa.TContract.mono (hsk ks) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · obtain ⟨h1, h2⟩ := hcp
    unfold SkX at h2
    exact ⟨h1, h2⟩
  · refine ⟨⟨ha, hf, hst, hP.1, ?_⟩, hc⟩
    unfold SkY
    exact hP.2

/-! ## Label 338 -/

/-- The kappas `column_kappas` returns. -/
abbrev ksB (bc : BytecodeRust) (regs : Reg → Word) (rows : List (BitVec 64)) : List Nat :=
  ksOf bc.len (regs .x12) rows

/-- **At label 338** (pc 676): `BuildLayoutT.P338`, `XF` at the outer loop's exit, `log_bytecode` and Keccak's
    `log_steps` in `x18` and `x20`, the kappas at `sp + 0xa0`, the offsets and the log of `Model.stackRust` at
    `sp + 0xd8`. -/
def P338F (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧ VecT env M (top + 18446744073709551232#64) 8 ∧
    R .x21 = vecPtr M (top + 18446744073709551232#64) ∧ R .x22 = vecLen M (top + 18446744073709551232#64) ∧
    VecT env M (top + 18446744073709551288#64) 16 ∧
    XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows) ∧
    R .x18 = BitVec.ofNat 64 (lbOf bc.len) ∧ R .x20 = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps ∧
    vecLen M (top + 18446744073709551232#64) = BitVec.ofNat 64 (ksB bc regs rows).length ∧
    UsizesAt M (vecPtr M (top + 18446744073709551232#64)) (ksB bc regs rows) ∧
    (∃ q cap, VecAt (ElemsAt 16 OptU64At) M (top + 18446744073709551288#64) q cap (stackRust (ksB bc regs rows)).1) ∧
    M.getMem (top + 18446744073709551312#64) = BitVec.ofNat 64 (stackRust (ksB bc regs rows)).2

/-- The tables' opcodes. -/
theorem ops_eq : tablesRust.map (·.opcode) = [0, 1, 2, 3, 4, 5] := by decide

/-- **`Kb` gives `Keeps`** below its bound. -/
theorem kb_keeps {N : Nat} {X Y : MachineState} {a : Word} {n : Nat} (h : Kb N X Y) (ha : a.toNat + n ≤ N) :
    Keeps X Y a n := fun b hb => h b (by have := hb.2; omega)

/-- **The heights read back** from a memory agreeing with `tables`' return `MT` below `NEXT` there. -/
theorem heights_eq {top : Word} {regs : Reg → Word} {bc : BytecodeRust} {rows : List (BitVec 64)}
    {MT M0 X : MachineState} {B hp hl : Word}
    {bp : List LeanVM.Protocol.Verifier.BusBlock × List LeanVM.Protocol.Verifier.BusBlock ×
      List LeanVM.Protocol.Verifier.BusBlock}
    (hX : XF env top regs bc rows MT B hp hl M0 bp)
    (hk : ∀ a : Word, a.toNat < (env.next MT).toNat → X.getMem a = MT.getMem a) :
    ColumnKappasT.wordsOf X hp hl.toNat = hsOf rows := by
  obtain ⟨hg, hn, hv, hb, -⟩ := hX
  have hlt := (env.next MT).isLt
  rw [hn] at hb ⊢
  rw [ColumnKappasW.wordsOf_keep (X := MT) fun k hk' => hk _ (by
    rcases hb with h0 | h1
    · omega
    · rw [toNat_add_ofNat (by omega)]; omega)]
  exact wordsOf_eq hv fun x hx => by have := hsOf_le hg x hx; omega

/-- **`column_kappas`' result is `ksOf`**, from its arguments. -/
theorem kaps_eq {X : MachineState} {r regs : Reg → Word} {bc : BytecodeRust} {rows : List (BitVec 64)}
    (h13 : (r .x13).toNat = (regs .x12).toNat) (h14 : (r .x14).toNat = lbOf bc.len)
    (hw : ColumnKappasT.wordsOf X (r .x15) (r .x16).toNat = hsOf rows) :
    ColumnKappasW.kaps X r (tablesRust.map (·.opcode)) (tablesRust.map (·.opcode)).length = ksB bc regs rows := by
  unfold ColumnKappasW.kaps ColumnKappasW.hsOf
  rw [hw, h13, h14, ColumnKappasVals.kapsOf_take_length, ← ColumnKappasVals.columnKappasRust_eq]
  rfl

theorem ops_get (j : Nat) (h : j < (tablesRust.map (·.opcode)).length) : (tablesRust.map (·.opcode))[j] = j := by
  have : j < 6 := by simpa [tablesRust_length] using h
  interval_cases j <;> rfl

theorem cky_val {r regs : Reg → Word} {X X' : MachineState} {bc : BytecodeRust}
    {rows : List (BitVec 64)} (h : CkY (tablesRust.map (·.opcode)) r X X')
    (h13 : (r .x13).toNat = (regs .x12).toNat) (h14 : (r .x14).toNat = lbOf bc.len)
    (hw : ColumnKappasT.wordsOf X (r .x15) (r .x16).toNat = hsOf rows) :
    vecLen X' (r .x10) = BitVec.ofNat 64 (ksB bc regs rows).length ∧
      UsizesAt X' (vecPtr X' (r .x10)) (ksB bc regs rows) := by
  unfold CkY at h
  rw [kaps_eq h13 h14 hw] at h
  exact h

theorem skx_of {ks : List Nat} {r : Reg → Word} {X : MachineState} (h12 : (r .x12).toNat = ks.length)
    (hu : UsizesAt X (r .x11) ks) (hb : ∀ k ∈ ks, k < 2 ^ 64) : SkX ks r X := by
  unfold SkX; exact ⟨h12, hu, hb⟩

theorem sky_val {ks : List Nat} {r : Reg → Word} {X : MachineState} {a : Word} (h : SkY ks r X) (ha : r .x10 = a) :
    (∃ q cap, VecAt (ElemsAt 16 OptU64At) X a q cap (stackRust ks).1) ∧
      X.getMem (a + 24#64) = BitVec.ofNat 64 (stackRust ks).2 := by
  unfold SkY at h; rw [ha] at h; exact h

set_option rv_sym.heap true in
/-- **From the outer loop's exit** (pc 630) to label 338 (pc 676), with the values. -/
theorem mid_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needC needS : Nat} (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need) (hnS : 544 + needS ≤ need)
    (hks : KeccakShapeT.specT env p L.keccakShape.idx needK)
    (hck : ColumnKappasW.SpecF env p L.columnKappas.idx needC) (hsk : StackF.SpecF env p L.stack.idx needS)
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h676 : ∀ R M, P338F env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MSF env top ret regs m bc rows R M → (R .x19).toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hc, hq, hl, r2, r19, hSF, hX⟩ hqlo
  rw [r19] at hqlo
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hks' := ColumnKappasW.ks_val hks
  have hck' := ck_sealed hck (tablesRust.map (·.opcode))
  have hsk' := sk_sealed hsk (ksB bc regs rows)
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hFr := BuildLayoutT.Fr.init hM
  obtain ⟨-, ⟨v8, v28, v30⟩, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hHb, hHl, hHc, hH63⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩,
    -⟩ := id hSF
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hT := fun _ : True => hT
  replace hTk := fun _ : True => hTk
  have hlay := env.layout
  have hX0 := hX
  have hlb : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) := hX0.2.2.2.2.2.1
  have hlb30 := lbOf_le hX0.1
  have hkT : ∀ a : Word, a.toNat < (env.next MT).toNat → M.getMem a = MT.getMem a := fun a ha => hTk trivial a ha
  have hw0 := heights_eq hX0 hkT
  have hhb := hX0.2.2.2.1
  have hB := hTw
  have q232 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  replace hX0 := fun _ : True => hX0
  rv_introT r2
  rv_symT hp stop [676] with [hL, hnK, hnC, hnS] using [hks', hck', hsk']
  · have hw1 : ∀ a : Word, a.toNat < (env.next MT).toNat → MachineState.getMem m1 a = MT.getMem a := fun a ha =>
      (keep1_2 a (.inl (by omega))).trans (hkT a ha)
    have hBl : B.toNat + 480 < 2 ^ 64 := by have := (env.next MT).isLt; omega
    unfold CkX
    simp (disch := decide) only [up1, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x15, Tactic.rf_get_x16]
    rw [w38, w10, w18, r19, q232]
    refine ⟨by rw [ops_eq]; rfl, fun j hj => ?_, .inl (by simp; omega), ?_⟩
    · have hj6 : j < 6 := by simpa [tablesRust_length] using hj
      rw [ops_get j hj, hw1 _ (by rw [toNat_add_ofNat (by omega)]; omega), (hT trivial j hj6).2.2,
        BitVec.toNat_ofNat]
      omega
    · left; rcases hhb with h0 | h1
      · rw [h0]; omega
      · omega
  all_goals
    have hV2 : VecT env m2 (top + 18446744073709551232#64) 8 :=
      ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
    have e1 : vecLen m2 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551248#64) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    have e2 : vecPtr m2 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551240#64) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    have hw1 : ∀ a : Word, a.toNat < (env.next MT).toNat → MachineState.getMem m1 a = MT.getMem a := fun a ha =>
      (keep1_2 a (.inl (by omega))).trans (hkT a ha)
    obtain ⟨cl, cu⟩ := cky_val (regs := regs) (bc := bc) (rows := rows) hret2_23
      (by simp (disch := decide) only [up1, Tactic.rf_get_x13]; rw [v30])
      (by simp (disch := decide) only [up1, Tactic.rf_get_x14]; rw [hlb, BitVec.toNat_ofNat]; omega)
      (by simp (disch := decide) only [up1, Tactic.rf_get_x15, Tactic.rf_get_x16]; rw [w18, r19]
          exact heights_eq (hX0 trivial) hw1)
    simp (disch := decide) only [up1, Tactic.rf_get_x10] at cl cu
  · have := (FormReprT.vecT_buf hV2).1
    rw [e1, e2] at this; exact this
  · have hlen : (ksB bc regs rows).length < 2 ^ 64 := by have := cu.1; simp at this; omega
    refine skx_of ?_ ?_ (ksOf_lt (hX0 trivial).1)
    · simp (disch := decide) only [up1, Tactic.rf_get_x12]; rw [← e1, cl, BitVec.toNat_ofNat]; omega
    · simp (disch := decide) only [up1, Tactic.rf_get_x11]; rw [← e2]; exact cu
  have ea : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  have eb : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hF1 := BuildLayoutT.Fr.call hlim (hFr trivial) hret1_14 (fun a h => h.elim) (fun a ha _ => keep1_1 a ha)
    hret1_17 hret1_15
  have hF2 := BuildLayoutT.Fr.call hlim hF1.1 hret2_14 (fun a h => by
      unfold SretVecOut InRange at h; rw [up1, Tactic.rf_get_x10] at h
      simp only [Layouts.Vec.byteSize] at h; omega)
    (fun a ha ho => keep2_1 a ha ho) hret2_24 hret2_15
  have hF3 := BuildLayoutT.Fr.call hlim hF2.1 hret3_14 (fun a h => by
      unfold Spec.Whir.SretOut InRange at h; rw [up1, Tactic.rf_get_x10] at h; omega)
    (fun a ha ho => keep3_1 a ha ho) hret3_26 hret3_15
  have rd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551288 →
      m3.getMem (top + c) = m2.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact hF3.2 _ (by omega) (by unfold Spec.Whir.SretOut InRange; rw [up1, Tactic.rf_get_x10]; omega)
  have hV3 : VecT env m3 (top + 18446744073709551232#64) 8 :=
    FormReprT.vecT_keep hV2 hret3_14.1 fun b h1 h2 => hF3.2 b (by omega)
      (by unfold Spec.Whir.SretOut InRange; rw [up1, Tactic.rf_get_x10]; omega)
  have f1 : vecLen m3 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551248#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; exact rd _ (by decide) (by decide)
  have f2 : vecPtr m3 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551240#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; exact rd _ (by decide) (by decide)
  obtain ⟨sv, sl⟩ := sky_val (a := top + 18446744073709551288#64) hret3_25
    (by simp (disch := decide) only [up1, Tactic.rf_get_x10])
  have hks64 : (ksB bc regs rows).length < 2 ^ 64 := by have := cu.1; simp only [List.length_map] at this; omega
  have hcl : (vecLen m2 (top + 18446744073709551232#64)).toNat = (ksB bc regs rows).length := by
    rw [cl, BitVec.toNat_ofNat]; omega
  have hn2 := (BuildLayoutT.Fr.mem hF2.1).1.2.1
  have hku : Keeps m2 m3 (vecPtr m2 (top + 18446744073709551232#64))
      (8 * ((ksB bc regs rows).map (BitVec.ofNat 64)).length) := by
    intro b hb
    unfold InRange at hb
    simp only [List.length_map] at hb
    rcases (FormReprT.vecT_buf hV2).1 with h0 | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2
      rw [hcl] at h2
      exact keep3_2 b (.inl (by omega)) (by
        unfold Spec.Whir.SretOut InRange; rw [up1, Tactic.rf_get_x10]; omega)
  exact h676 _ _ ⟨M, MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, w18], hSF trivial, hF3.1, hV3,
    by rw [Tactic.rf_get_x21, f2], by rw [Tactic.rf_get_x22, f1],
    ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩, hX0 trivial,
    by rw [Tactic.rf_get_x18, hlb], by rw [Tactic.rf_get_x20, w18, r19, hw0], by rw [f1, ← e1, cl],
    by rw [f2, ← e2]; exact cu.keep hku, sv,
    by rw [show top + 18446744073709551312#64 = top + 18446744073709551288#64 + 24#64 by
      rw [BitVec.add_assoc]; rfl]; exact sl⟩

end Rv64mc.Proof.Layout.BuildLayoutF
