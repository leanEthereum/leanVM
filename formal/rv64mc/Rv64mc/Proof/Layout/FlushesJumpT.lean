/-
  Rv64mc.Proof.Layout.FlushesJumpT

  `flushes_jump` (function 191) is total and its result is what `tables` needs: a `Flushes` of `Form`s at `sret` whose
  whole footprint was allocated by the call, writing besides its stack and fresh memory only `sret`'s 48 bytes
  (`flushes_set`'s contract, `FlushesSetT.PreT`, `PostT`, `OutT`). Safety only (class D).

  The body: `Flushes::default()` at `sp + 8`; `npc` at `sp + 0x38` and `nfp` at `sp + 0x68`, each the sum of two
  products and a column (`prod`, `prod`, `add`, `col`, `add`); `state_derived`; then `flushes_set`'s second half with
  three `prod`/`memory_cols` pairs (`FlushesJumpTailT`). The entry runs to label 41 (`total`), then `p41` builds
  `nfp`, `p70` calls `state_derived` and `alloc`, and `FlushesJumpTailT.p79` takes over. Each `Form` built before
  `state_derived` is tracked by `FlushesJumpPartsT`'s lemmas (`cstep`, `astep`, `ckeep`).

  ## Main definitions

  * `SpecT`, `J1`, `J2`

  ## Main results

  * `p41`, `p70`, `total`
-/

import Rv64mc.Proof.Layout.FlushesJumpPartsT

namespace Rv64mc.Proof.Layout.FlushesJumpT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40 APre APost)
open Rv64mc.Proof.Layout.StateDerivedFootT (TermBlk)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi MCPre MCPost BCPre BCPost Above fnat self_nat ent ent_ok
  alloc_step)
open Rv64mc.Proof.Layout.FlushesJumpPartsT (SDPre SDPost Fresh40.mono cstep ckeep astep apre sd_pre sdstep)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl d_c8_f13ee6ed_words d_c8_23d7f42b_words d_c8_aae89fc0_words)

variable {env : Env}

/-- **The total contract of `flushes_jump`**, `flushes_set`'s, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The invariant at label 41: the registers, the saved words, the empty `Flushes`, and `npc` at `top - 120` a `Form`
    whose block was allocated since the entry. -/
def J1 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ R .x8 = regs .x10 ∧ Hi regs R ∧
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M ∧
    FInv env m (top + 18446744073709551448#64) (env.next m).toNat M ∧
    FormT env M (top + 18446744073709551496#64) ∧
    Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat

/-- The invariant at label 70: `J1`, and `nfp` at `top - 72` a `Form` whose block was allocated since the entry. -/
def J2 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J1 env top ret regs m R M ∧ FormT env M (top + 18446744073709551544#64) ∧
    Fresh40 M (top + 18446744073709551544#64) (env.next m).toNat (env.next M).toNat

theorem s48_8 (top : Word) : top + 18446744073709551568#64 + 8#64 = top + 18446744073709551576#64 := by
  rw [BitVec.add_assoc]; rfl

theorem s48_16 (top : Word) : top + 18446744073709551568#64 + 16#64 = top + 18446744073709551584#64 := by
  rw [BitVec.add_assoc]; rfl

set_option rv_sym.heap true in
/-- **From label 41** (pc 83): `nfp` built (`prod`, `prod`, `add`, `col`, `add`), then `p70`. -/
theorem p41 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA : Nat} (hnC : 176 + needC ≤ need) (hnP : 176 + needP ≤ need)
    (hnA : 176 + needA ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hadd : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h141 : ∀ R M, J2 env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J1 env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 83, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨r2, r8, hH, hM, hF, G0, B0⟩ := hJ
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) (env.next m).toNat M := fun _ => hF
  replace G0 : True → FormT env M (top + 18446744073709551496#64) := fun _ => G0
  replace B0 : True → Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B0
  rv_introT r2
  rv_symT hp stop [141] with [hL, hnC, hnP, hnA] using [hcol, hprod, hadd]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  all_goals
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hW h16 hlim (hM trivial) (hF trivial)
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    obtain ⟨G1, B1⟩ := ckeep (d := top + 18446744073709551544#64) hlim htl hret1_14 rfl
      (G0 trivial) (B0 trivial) (Nat.le_refl _) (by omega) (by omega) (by omega)
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hW h16 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    obtain ⟨G2, B2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      G1 B1 n1 (by omega) (by omega) (by omega)
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  all_goals
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have hN := (hF trivial).2.2.2
    obtain ⟨M3, F3, C3, BC3, K3⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hW h16 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2) hN
      (by omega)
      hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_17
    obtain ⟨G3, B3⟩ := K3 _ _ _ G2 B2 (Nat.le_refl _) (by omega) (by omega) (by omega)
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hW h16 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
    obtain ⟨G4, B4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      G3 B3 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact apre hlim htl (s := top + 18446744073709551544#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · have n5 := hret5_14.1
    obtain ⟨M5, F5, N5, BN5, K5⟩ := astep (s := top + 18446744073709551544#64) (f := top + 18446744073709551520#64)
      hW h16 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4) hN
      (by omega)
      hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_17
    obtain ⟨G5, B5⟩ := K5 _ _ _ G4 B4 (Nat.le_refl _) (by omega) (by omega) (by omega)
    exact h141 _ _ ⟨⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M5, F5, G5,
      Fresh40.mono B5 (Nat.le_refl _) (by omega)⟩, N5, Fresh40.mono BN5 hN (Nat.le_refl _)⟩

set_option rv_sym.heap true in
/-- **From label 70** (pc 141): `state_derived`, `alloc` (its null result to `panic_nounwind_fmt`), then `p79`. -/
theorem p70 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hsd : HoldsT env p L.stateDerived.idx needS (SDPre env) (SDPost env) PairT.OutT AbortStop)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h159 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J2 env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨⟨r2, r8, hH, hM, hF, G1, B1⟩, G2, B2⟩ := hJ
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) (env.next m).toNat M := fun _ => hF
  replace G1 : True → FormT env M (top + 18446744073709551496#64) := fun _ => G1
  replace B1 : True → Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B1
  replace G2 : True → FormT env M (top + 18446744073709551544#64) := fun _ => G2
  replace B2 : True → Fresh40 M (top + 18446744073709551544#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B2
  rv_introT r2
  rv_symT hp stop [159] with [hL, hnS, hnA] using [hsd, hal, hpanic]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact sd_pre hW h16 hlim (hF trivial) (G1 trivial) (G2 trivial) rfl rfl rfl rfl
  have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
      ∀ x : Word, FFoot m1 (top + 18446744073709551448#64) x → FFoot M (top + 18446744073709551448#64) x ∨
        (env.next M).toNat ≤ x.toNat ∨ TermBlk M (top + 18446744073709551496#64) x ∨
        TermBlk M (top + 18446744073709551544#64) x := by
    unfold SDPost StateDerivedFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
  obtain ⟨M1, F1⟩ := sdstep hW hlim (hM trivial) (hF trivial) (G1 trivial) (B1 trivial) (G2 trivial) (B2 trivial)
    hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
  obtain ⟨M2, F2⟩ := alloc_step hW h16 hlim M1 F1 hret2_14 hret2_19 hret2_15
  refine h159 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M2 F2 hret2_16 hret2_17 ?_
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-- The prologue's stores keep `NEXT`. -/
theorem ent_next {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) : env.next (ent m top ret regs) = env.next m := by
  have hlay := env.layout
  have htl := hW.top_le
  have q8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have q16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have q24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have q168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have q160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have q152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have q144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have q136 := top_sub (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  show (ent m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
  unfold ent
  repeat rw [StateDerivedT.get_ne (by omega)]

set_option rv_sym.heap true in
/-- **`flushes_jump` is total**, with 176 bytes of stack beyond its callees', given its three columns in the static
    data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd1 : DataRef.InData env [(L.d_c8_f13ee6ed, d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(L.d_c8_23d7f42b, d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(L.d_c8_aae89fc0, d_c8_aae89fc0_words)])
    {need needS needA needC needB needP needM needD : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need) (hnD : 176 + needD ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hadd : FormAddT.SpecT env p L.add.idx needD)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hsd : StateDerivedFootT.SpecF env p L.stateDerived.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hbc : BytecodeT.SpecT env p L.bytecode.idx needB)
    (hmc : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecT env p i need := by
  have hadd' : HoldsT env p L.add.idx needD (APre env) (APost env) FormAddT.OutT AbortStop := by
    unfold APre APost; exact hadd
  have hsd' : HoldsT env p L.stateDerived.idx needS (SDPre env) (SDPost env) PairT.OutT AbortStop := by
    unfold SDPre SDPost; exact hsd
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop := by
    unfold BCPre BCPost; exact hbc
  have hmc' : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop := by
    unfold MCPre MCPost; exact hmc
  rv_autoT hp stop [83] with [hL, hnP, hnD, hnC] using [hprod, hadd', hcol]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have htl := hpre_10.top_le
    obtain ⟨M0, F0, -⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hpre_9 hlim hpre_4 hpre_5
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n0 := F0.2.2.2
    have hn0 := ent_next (ret := ret) (regs := regs) hpre_10 hlim
    have hn0' := congrArg BitVec.toNat hn0
    have e1 := hret1_16
    rw [← hn0] at e1
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hpre_10 hpre_9 hlim M0 F0
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl e1 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hpre_10 hpre_9 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  all_goals
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    obtain ⟨M3, F3, C3, BC3, -⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hpre_10 hpre_9 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2)
      n0 (by have := F2.2.2.2; omega) hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_17
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hpre_10 hpre_9 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact apre hlim htl (s := top + 18446744073709551496#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · have n5 := hret5_14.1
    obtain ⟨M5, F5, N5, BN5, -⟩ := astep (s := top + 18446744073709551496#64) (f := top + 18446744073709551520#64)
      hpre_10 hpre_9 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4)
      n0 (by have := F4.2.2.2; omega) hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_17
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    have c1 := Layout.CloneFormsT.data_ok hpre_10 hd1 (List.mem_singleton_self _) (by simp [d_c8_f13ee6ed_words])
    have c2 := Layout.CloneFormsT.data_ok hpre_10 hd2 (List.mem_singleton_self _) (by simp [d_c8_23d7f42b_words])
    have c3 := Layout.CloneFormsT.data_ok hpre_10 hd3 (List.mem_singleton_self _) (by simp [d_c8_aae89fc0_words])
    have h172 := FlushesJumpTailT.p172 hp hL hnM hmc' c3.1 c3.2 hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
    have h158 := FlushesJumpTailT.p158 hp hL hnM hnP hmc' hprod c2.1 c2.2 hstop hpre_3 hpre_10 hpre_9 h172
    have h144 := FlushesJumpTailT.p144 hp hL hnM hnP hmc' hprod c1.1 c1.2 hstop hpre_3 hpre_10 hpre_9 h158
    have h104 := FlushesJumpTailT.p104 hp hL hnB hnP hbc' hprod hstop hpre_3 hpre_10 hpre_9 h144
    have h79 := FlushesJumpTailT.p79 hp hL hnK hnC hconst hcol hstop hpre_3 hpre_10 hpre_9 h104
    have h70 := p70 hp hL hnS hnA hsd' hal' hpanic hstop hpre_3 hpre_10 hpre_9 h79
    have h41 := p41 hp hL hnC hnP hnD hcol hprod hadd' hstop hpre_3 hpre_10 hpre_9 h70
    exact h41 _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, M5, F5, N5,
      Fresh40.mono BN5 n0 (Nat.le_refl _)⟩

end Rv64mc.Proof.Layout.FlushesJumpT

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpT.total
