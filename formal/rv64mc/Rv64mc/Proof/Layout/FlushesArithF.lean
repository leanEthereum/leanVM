/-
  Rv64mc.Proof.Layout.FlushesArithF

  `flushes_arith(opcode, multiply)` (function 188) returns `Model.flushesArithRust opcode multiply`, `multiply` the
  flag's word not `0`: the `Flushes` at `sret` holds the Model's value (`PairW.FlushesIn`). The run is
  `FlushesArithT`'s and `FlushesArithPartsT`'s, its parts carrying `Base`, with the callees by their functional
  contracts: `state_step` (`StateStepF`), `bytecode` (`BytecodeF`), both `memory_cols` (`MemoryColsF`), the sums
  (`SumMapF`, their slices the static tables of `TOWER_LANES`), `add` (`FormAddG`, its `self` the `col` before it with
  its `self` value, `LayoutLimbF.ColAF`) and `memory` (`MemoryF`). The `Flushes`' value is carried as
  `FlushesInBuild.FlIn` from `state_step` to `bytecode` and from the second `memory_cols` to `memory`
  (`FlushesArithVals.fl_out`); the branch's two values are moved to the join's slots and then to `memory`'s slice.

  ## Main definitions

  * `PostF`, `SpecF`, `specW`

  ## Main results

  * `cpv_keep`, `prod_keep`, `fin_okF`, `sm_spec`, `sum_step`, `add_out`, `add_step`, `keep_sha`, `addv_keep`,
    `colv_keep`, `fl_keepB`, `keep_shf`, `sumA1F`, `sumA2F`, `addAF`, `addBF`, `cols1F`, `cols2F`, `bcF`, `ss0F`,
    `totalF`
-/

import Rv64mc.Proof.Layout.FlushesArithVals
import Rv64mc.Proof.Layout.FlushesSetF

namespace Rv64mc.Proof.Layout.FlushesArithF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo ColAF)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call flushesIn_default formIn_keep')
open Rv64mc.Proof.Layout.FormInKeep (formIn_keep)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF BCPostF bc_specF MCPreF MCPostF mc_specF mcPostF_elim mc_preF)
open Rv64mc.Proof.Layout.FlushesDerefVals (tout MPreF MPostF mem_specF mPostF_elim)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self cs)
open Rv64mc.Proof.Layout.FlushesArithT (cpB)
open Rv64mc.Proof.Layout.FlushesArithPartsT (PreT PostT OutT cpv cpS shf sha JRegs BRegs Keep cpv_ok prod_ok
  mem_post cpS_ok)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.FlushesArithVals (fl0 fl1 fl2 fl3 ops lane0 lane1 resS resA fl_eqS fl_eqA fl_out fv_keep
  fv_call cpB_vals shf_mv sha_mv cpv_mv exA lane_sv mem_preF fin_flushes)
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link tmpl d_c48_d54022a9_words d_c72_414ecd3a_words
  d_c16_493630ab_words d_c16_1f281a4e_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional postcondition**: `PostT`, `sret` holding `Model.flushesArithRust opcode multiply`, `multiply`
    the flag's word not `0`. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    FlushesIn env m' (regs .x10) (Model.flushesArithRust (regs .x11).toNat (regs .x12 != 0#64))

/-- **The functional total contract of `flushes_arith`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

/-- `cpv` keeps every word outside `[top - 304, top - 256)`. -/
theorem cpv_keep {M : MachineState} {top V x : Word} (ht : 384 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 304 ∨ top.toNat - 256 ≤ x.toNat) : (cpv M top V).getMem x = M.getMem x := by
  have := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551352#64) (k := 264) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  unfold cpv; repeat rw [get_ne (by omega)]

/-- **Across `prod` into `top - 64`**: the `Flushes`' value and the two values at `top - 304` and `top - 280` kept. -/
theorem prod_keep {M M1 : MachineState} {top : Word} {R1 : Reg → Word} {N : Nat} {fl : Flushes} {r0 r1 : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551232#64) (Term.Out R1 M) M M1)
    (r10 : R1 .x10 = top + 18446744073709551552#64) (hN : N ≤ (env.next M).toNat)
    (hfl : FlIn env N M (self top) fl) (w0 : FormIn 0#64 (env.next M) M (top + 18446744073709551312#64) r0)
    (w1 : FormIn 0#64 (env.next M) M (top + 18446744073709551336#64) r1) :
    FlIn env N M1 (self top) fl ∧ FormIn 0#64 (env.next M1) M1 (top + 18446744073709551312#64) r0 ∧
      FormIn 0#64 (env.next M1) M1 (top + 18446744073709551336#64) r1 ∧ N ≤ (env.next M1).toNat := by
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t280 := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have n1 := hf.1
  refine ⟨fl_out hlim hf hN (fun x hx => by have := tout r10 x hx; exact .inl (by omega)) hfl,
    fv_call hlim htl hf (tout r10) (by omega) (.inl ⟨by omega, by omega, by omega⟩) w0,
    fv_call hlim htl hf (tout r10) (by omega) (.inl ⟨by omega, by omega, by omega⟩) w1, by omega⟩

section Fin

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmem : MemoryF.SpecF env p L.memory.idx needM) (hmemF : MemoryFootT.SpecF env p L.memory.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
include hp hL hnP hnM hprod hmem hmemF hk hstop hneed hW h16 h2 hpre

set_option rv_sym.heap true in
/-- **From the join** (instruction 216): the values at `V` copied to `sp + 0x50` (`cpv_mv`), `prod`, `memory` by
    `MemoryF` over them (`self` from `FlIn`), the copy to `sret`, the return. -/
theorem fin_okF : ∀ V R M N (r0 r1 : Form), JRegs top regs V R → Base env ret top regs m M →
    top.toNat - 256 ≤ V.toNat → V.toNat + 48 ≤ top.toNat - 64 → V.toNat % 8 = 0 →
    FormT env M V → FormT env M (V + 24#64) → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
    N ≤ (env.next M).toNat → FormIn 0#64 (env.next M) M V r0 → FormIn 0#64 (env.next M) M (V + 24#64) r1 →
    Model.FlushesRust.memory (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [r0, r1] =
      Model.flushesArithRust (regs .x11).toNat (regs .x12 != 0#64) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 432, ret, top⟩ :: rest, R, M⟩ := by
  intro V R M N ra rb hR hB hV1 hV2 hV3 G0 G1 hfl hN w0 w1 heq
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hlay := env.layout
  have htl := hW.top_le
  have hxM := hB.1.1.2.1
  have hmem' := mem_specF hmem hmemF (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [ra, rb]
  obtain ⟨w0', w1'⟩ := cpv_mv (top := top) (V := V) (M := M) (by omega) htl (by omega) w0 w1
  have hfl' : FlIn env N (cpv M top V) (self top) (fl3 (regs .x11).toNat) := by
    have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
    exact hfl.keep (fun x hx => cpv_keep (by omega) (.inl (by omega)))
      fun b l1 l2 => cpv_keep (by omega) (.inl (by omega))
  have hn1 : (env.next (cpv M top V)) = env.next M := cpv_keep (by omega) (.inl (by omega))
  rw [← hn1] at w0' w1'
  have hN' : N ≤ (env.next (cpv M top V)).toNat := by rw [hn1]; exact hN
  have hX := PLift.up (And.intro hB (And.intro G0 (And.intro G1 (And.intro hfl' (And.intro w0' (And.intro w1'
    hN'))))))
  clear hB G0 G1 hfl w0 w1 hfl' w0' w1' hN' hn1
  rv_introT hR
  rv_symT hp with [hL, hlim] using [hprod, hmem']
  all_goals
    obtain ⟨hB, G0, G1, hfl, w0, w1, hN⟩ := hX.down
    obtain ⟨hBc, hnc, Gc0, Gc1⟩ := cpv_ok hB hW hlim h16 hV1 hV2 G0 G1
  all_goals
    obtain ⟨hB1, P1, H0, H1⟩ := prod_ok hBc hW hlim h16 Gc0 Gc1 hret1_14 hret1_19 hret1_15
      (hW.after hB.1.2.1 hB.1.1.1).next_ge hret1_16
      ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hfl1, v0, v1, hN1⟩ := prod_keep (M := cpv M top V) hlim htl hret1_14 rfl hN hfl w0 w1
  · refine mem_preF (by omega) ?_ (hfl1.get hN1) (formIn_lo hret1_16 (by simp)) v0 v1 rfl rfl rfl rfl
    rw [show MemoryT.PreT env = FlushesArithPartsT.MPre env from by unfold FlushesArithPartsT.MPre; rfl]
    exact FlushesArithPartsT.mem_pre hB1 hW hlim h16 P1 H0 H1 rfl rfl rfl rfl
  all_goals
    obtain ⟨hv2, hP2, hg2⟩ := mPostF_elim hret2_16
    have hB2 : Base env ret top regs m m2 := FlushesArithBaseT.base_flush hB1 hW hlim hret2_14 hret2_17 hret2_15 rfl
      hP2 hg2
    have hS := hB2.1.2.2.2
    simp only [Runtime.SavedT.Saved] at hS
    obtain ⟨s8, s16, s24, s32, s40, -⟩ := hS
  · exact s8
  · obtain ⟨hP, hFr, hSt⟩ := cpS_ok hB2 hW hlim h16 h2 hpre
    have hvo : FlushesIn env (cpS m2 top (regs .x10)) (regs .x10)
        (Model.FlushesRust.memory (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [ra, rb]) :=
      fin_flushes hW hlim hpre h2 hB2 hv2
    rw [heq] at hvo
    exact ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hFr, hSt, hP _, hvo⟩

end Fin

/-! ## The multiplying branch -/

/-- The sum's functional precondition, sealed. -/
@[irreducible] def SMPre (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumMapF.PreF env lane regs m

/-- The sum's functional postcondition, sealed. -/
@[irreducible] def SMPost (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SumMapF.PostF env lane regs m r' m'

theorem sm_spec {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumMapF.SpecF env p i need)
    (lane : List (Nat × Nat × Nat)) :
    HoldsT env p i need (SMPre env lane) (SMPost env lane) SumArr3T.OutT AbortStop := by
  unfold SMPre SMPost; exact h lane

/-- **A sum into `top - 64` and the stores after it** (`shf`, to `top + c`): the `Flushes`' value kept, the sum's
    value moved. -/
theorem sum_step {M m1 : MachineState} {top c c8 c16 : Word} {R1 : Reg → Word} {N k : Nat} {fl : Flushes}
    {acc : List (List Nat × E)} (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551232#64) (SumArr3T.OutT R1 M) M m1)
    (r10 : R1 .x10 = top + 18446744073709551552#64) (hN : N ≤ (env.next M).toNat)
    (hfl : FlIn env N M (self top) fl) (V1 : SelfV env (env.next M) (top + 18446744073709551552#64) m1 acc)
    (hc : (top + c).toNat = top.toNat - k) (hk1 : 136 ≤ k) (hk2 : k ≤ 160) (hk8 : k % 8 = 0)
    (e8 : top + c + 8#64 = top + c8) (e16 : top + c + 16#64 = top + c16)
    (g : ∀ x : Word, x.toNat < top.toNat - 304 → (shf m1 top c c8 c16).getMem x = m1.getMem x) :
    FlIn env N (shf m1 top c c8 c16) (self top) fl ∧ N ≤ (env.next (shf m1 top c c8 c16)).toNat ∧
      FormIn 0#64 (env.next (shf m1 top c c8 c16)) (shf m1 top c c8 c16) (top + c) ⟨acc⟩ := by
  have hlay := env.layout
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have n1 := hf.1
  have x1 := hf.2.1
  have hn : env.next (shf m1 top c c8 c16) = env.next m1 := g _ (by omega)
  have hfl1 := fl_out hlim hf hN (fun x hx => by
    unfold SumArr3T.OutT InRange at hx; rw [r10] at hx; exact .inl (by omega)) hfl
  refine ⟨hfl1.keep (fun x hx => g x (by omega)) fun b l1 l2 => g b (by omega), by rw [hn]; omega, ?_⟩
  rw [hn]
  exact shf_mv (by omega) htl (by omega) hc hk1 hk2 hk8 e8 e16 (formIn_lo V1.1 (by simp))

/-- **A value in the frame kept by `shf`**: its header in `[top - 280, top - k)`, its region in the heap. -/
theorem keep_shf {M : MachineState} {top c c8 c16 b lo hi : Word} {k : Nat} {f : Form} (ht : 384 ≤ top.toNat)
    (hb1 : top.toNat - 280 ≤ b.toNat) (hb2 : b.toNat + 24 ≤ top.toNat - k) (hhi : hi.toNat ≤ top.toNat - 384)
    (g : ∀ x : Word, (x.toNat < top.toNat - 304 ∨ (top.toNat - 280 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - k)) →
      (shf M top c c8 c16).getMem x = M.getMem x)
    (h : FormIn lo hi M b f) : FormIn lo hi (shf M top c c8 c16) b f :=
  formIn_keep h (fun j hj => g _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega)))
    fun x _ l2 => g x (.inl (by omega))

/-- `fin_okF`'s continuation at the join, as the branches hand it on. -/
abbrev At432 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ V R M N (r0 r1 : Form), JRegs top regs V R → Base env ret top regs m M →
    top.toNat - 256 ≤ V.toNat → V.toNat + 48 ≤ top.toNat - 64 → V.toNat % 8 = 0 →
    FormT env M V → FormT env M (V + 24#64) → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
    N ≤ (env.next M).toNat → FormIn 0#64 (env.next M) M V r0 → FormIn 0#64 (env.next M) M (V + 24#64) r1 →
    Model.FlushesRust.memory (fl3 (regs .x11).toNat) (Model.prodRust 1 4 0) 11 [r0, r1] =
      Model.flushesArithRust (regs .x11).toNat (regs .x12 != 0#64) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 432, ret, top⟩ :: rest, R, M⟩

/-- What `add` writes, from `top - 384`: its result's and `self`'s headers, and `self`'s buffer, fresh since `lo`. -/
theorem add_out {M : MachineState} {top lo : Word} {R : Reg → Word} {N : Nat}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (r10 : R .x10 = top + 18446744073709551504#64)
    (r11 : R .x11 = top + 18446744073709551552#64)
    (hb : Fresh40 M (top + 18446744073709551552#64) lo.toNat (env.next M).toNat) (hlo : N ≤ lo.toNat)
    (hx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    ∀ x, FormAddT.OutT R M x → top.toNat - 328 ≤ x.toNat ∨ (N ≤ x.toNat ∧ x.toNat < top.toNat - 384) := by
  intro x hx'
  have hlay := env.layout
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  unfold FormAddT.OutT InRange at hx'
  rw [r10, r11] at hx'
  unfold Fresh40 at hb
  rcases hx' with h | h | h
  · exact .inl (by omega)
  · exact .inl (by omega)
  · rcases hb with hb | hb
    · omega
    · exact .inr ⟨by omega, by omega⟩

/-- **An `add` into `top - 112` and the stores after it** (`sha`, to `top + c`): the `Flushes`' value kept, the
    result's value moved. -/
theorem add_step {M m3 : MachineState} {top c c8 c16 lo : Word} {R3 : Reg → Word} {N k : Nat} {fl : Flushes}
    {acc : List (List Nat × E)} (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551232#64) (FormAddT.OutT R3 M) M m3)
    (r10 : R3 .x10 = top + 18446744073709551504#64) (r11 : R3 .x11 = top + 18446744073709551552#64)
    (hb : Fresh40 M (top + 18446744073709551552#64) lo.toNat (env.next M).toNat) (hlo : N ≤ lo.toNat)
    (hx : (env.next M).toNat ≤ env.heapEnd.toNat) (hN : N ≤ (env.next M).toNat)
    (hfl : FlIn env N M (self top) fl) (W : SelfV env lo (top + 18446744073709551504#64) m3 acc)
    (hc : (top + c).toNat = top.toNat - k) (hk1 : 232 ≤ k) (hk2 : k ≤ 256) (hk8 : k % 8 = 0)
    (e8 : top + c + 8#64 = top + c8) (e16 : top + c + 16#64 = top + c16)
    (g : ∀ x : Word, x.toNat + 8 ≤ top.toNat - k → (sha m3 top c c8 c16).getMem x = m3.getMem x) :
    FlIn env N (sha m3 top c c8 c16) (self top) fl ∧ N ≤ (env.next (sha m3 top c c8 c16)).toNat ∧
      FormIn 0#64 (env.next (sha m3 top c c8 c16)) (sha m3 top c c8 c16) (top + c) ⟨acc⟩ := by
  have hlay := env.layout
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have n1 := hf.1
  have x1 := hf.2.1
  have hn : env.next (sha m3 top c c8 c16) = env.next m3 := g _ (by omega)
  have hfl1 := fl_out hlim hf hN (add_out hlim r10 r11 hb hlo hx) hfl
  refine ⟨hfl1.keep (fun x hx => g x (by omega)) fun b l1 l2 => g b (by omega), by rw [hn]; omega, ?_⟩
  rw [hn]
  exact sha_mv (by omega) htl (by omega) hc hk1 hk2 hk8 e8 e16 (formIn_lo W.1 (by simp))

/-- **A value in the frame kept by `sha`**: its header below `top - k`, its region in the heap. -/
theorem keep_sha {M : MachineState} {top c c8 c16 b lo hi : Word} {k : Nat} {f : Form} (ht : 384 ≤ top.toNat)
    (hb1 : top.toNat - 384 ≤ b.toNat) (hb2 : b.toNat + 24 ≤ top.toNat - k) (hhi : hi.toNat ≤ top.toNat - 384)
    (g : ∀ x : Word, x.toNat + 8 ≤ top.toNat - k → (sha M top c c8 c16).getMem x = M.getMem x)
    (h : FormIn lo hi M b f) : FormIn lo hi (sha M top c c8 c16) b f :=
  formIn_keep h (fun j hj => g _ (by rw [toNat_add_ofNat (by omega)]; omega)) fun x _ l2 => g x (by omega)

/-- `addBF`'s continuation, as `addAF` hands it on. -/
abbrev At370 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ R M N, BRegs top regs R → Base env ret top regs m M → FormT env M (top + 18446744073709551360#64) →
    Fresh40 M (top + 18446744073709551360#64) (env.next m).toNat (env.next M).toNat →
    FormIn 0#64 (env.next M) M (top + 18446744073709551360#64) (Model.addRust (Model.colRust 5 0) (Model.colRust 7 0)) →
    FlIn env N M (self top) (fl3 (regs .x11).toNat) → N ≤ (env.next M).toNat → (regs .x12 != 0#64) = false →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, top⟩ :: rest, R, M⟩

/-- **A value in the frame kept by `add`**: its header apart from the result's and `self`'s, its region below
    `self`'s buffer. -/
theorem addv_keep {M M3 : MachineState} {top lo b lo' hi : Word} {R : Reg → Word} {f : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551232#64) (FormAddT.OutT R M) M M3)
    (r10 : R .x10 = top + 18446744073709551504#64) (r11 : R .x11 = top + 18446744073709551552#64)
    (hb : Fresh40 M (top + 18446744073709551552#64) lo.toNat (env.next M).toNat) (hhi : hi.toNat ≤ lo.toNat)
    (hlo : lo.toNat ≤ (env.next M).toNat) (hx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hb1 : top.toNat - 384 ≤ b.toNat)
    (hb2 : b.toNat + 24 ≤ top.toNat - 112) (h : FormIn lo' hi M b f) : FormIn lo' hi M3 b f := by
  have hlay := env.layout
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have hl := hb
  unfold Fresh40 at hl
  have ho : ∀ x, FormAddT.OutT R M x → top.toNat - 112 ≤ x.toNat ∨ (lo.toNat ≤ x.toNat ∧
      x.toNat < (env.next M).toNat) := fun x hx' => by
    unfold FormAddT.OutT InRange at hx'
    rw [r10, r11] at hx'
    rcases hx' with h | h | h
    · exact .inl (by omega)
    · exact .inl (by omega)
    · rcases hl with hl | hl
      · omega
      · exact .inr ⟨by omega, by omega⟩
  exact fv_keep hf (by omega) (by omega) (.inl (by omega)) (by omega)
    (fun x l1 l2 h => by have := ho x h; omega) (fun x l1 l2 h => by have := ho x h; omega) h

/-- **A value in the frame kept by a builder into `d`**: its header apart from `d`'s, its region in the heap. -/
theorem colv_keep {M M1 : MachineState} {top d b lo hi : Word} {R : Reg → Word} {f : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551232#64) (Term.Out R M) M M1) (r10 : R .x10 = d)
    (hd : top.toNat - 384 ≤ d.toNat) (hb1 : top.toNat - 384 ≤ b.toNat) (hb2 : b.toNat + 24 ≤ top.toNat)
    (hbd : b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat) (hhi : hi.toNat ≤ (env.next M).toNat)
    (h : FormIn lo hi M b f) : FormIn lo hi M1 b f := by
  have hlay := env.layout
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have x1 := hf.2.1
  have n1 := hf.1
  exact fv_keep hf (by omega) (by omega) (.inl (by omega)) hhi
    (fun x l1 l2 h => by have := tout r10 x h; omega) (fun x l1 l2 h => by have := tout r10 x h; omega) h

/-- **A `Flushes`' value kept by a builder into a frame slot** at or above `self`'s end. -/
theorem fl_keepB {M M1 : MachineState} {top d : Word} {R : Reg → Word} {fl : Flushes}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) (Term.Out R M) M M1) (r10 : R .x10 = d)
    (hd : top.toNat - 328 ≤ d.toNat) (hF : FlushesFormT env M (self top)) (hv : FlushesIn env M (self top) fl) :
    FlushesIn env M1 (self top) fl :=
  (fl_out hlim hf le_rfl (fun x hx => by have := tout r10 x hx; exact .inl (by omega))
    (FlushesInBuild.FlIn.of hv hF.1 hF.2.1)).get hf.1

/-- `sumA2F`'s continuation at the join's slots, as `sumA1F` hands it on. -/
abbrev At264 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ R M N, BRegs top regs R → Base env ret top regs m M → FormT env M (top + 18446744073709551456#64) →
    FormIn 0#64 (env.next M) M (top + 18446744073709551456#64) (Model.formSumRust (SumMapF.mapF lane0)) →
    FlIn env N M (self top) (fl3 (regs .x11).toNat) → N ≤ (env.next M).toNat → (regs .x12 != 0#64) = true →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩

section Mid

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
include hp hL hstop hneed hW h16

set_option rv_sym.heap true in
/-- **The first sum** (instruction 111): `TOWER_LANES[0]`'s sum (`SumMapF`) into `sp + 0x140`, moved to `sp + 0xe0`,
    then `At264`. -/
theorem sumA1F {needS : Nat} (hnS : 384 + needS ≤ need)
    (hsm : SumMapF.SpecF env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS)
    (hd0 : DataRef.InData env [(L.d_c48_d54022a9, d_c48_d54022a9_words)])
    (h264 : At264 env p i Q ret top rest regs m) :
    ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = true →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  have hsm' := sm_spec hsm lane0
  intro R M N hR hB hfl hN hmu
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hX := PLift.up (And.intro hB (And.intro hfl hN))
  clear hB hfl hN
  rv_introT hR
  rv_symT hp stop [264] with [hL, hlim] using [hsm']
  all_goals obtain ⟨hB, hfl, hN⟩ := hX.down
  · exact hB.1.1.2.1
  · unfold SMPre SumMapF.PreF
    refine ⟨?_, lane_sv hd0 hW rfl (by decide) (by decide) (by decide) (fun n hn => ?_) rfl rfl⟩
    · rw [show SumMapT.PreT env = FlushesArithPartsT.SPre env from by unfold FlushesArithPartsT.SPre; rfl]
      exact FlushesArithPartsT.s_pre hd0 hW hlim h16 (n := 6) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl
    · have hn2 : n < 2 := hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · have hlay := env.layout
    unfold SMPost SumMapF.PostF at hret1_16
    obtain ⟨hP, hSV⟩ := hret1_16
    obtain ⟨hB1, P1, k1⟩ := FlushesArithPartsT.s_call hB hW hlim h16 hret1_14 hret1_17 hret1_15
      (by unfold FlushesArithPartsT.SPost; exact hP) rfl
    obtain ⟨hS1, A1, -, g1⟩ := FlushesArithPartsT.shf_ok (c := 18446744073709551456#64)
      (c8 := 18446744073709551464#64) (c16 := 18446744073709551472#64) (k := 160) hB1 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) P1
    obtain ⟨hfl2, hN2, v2⟩ := sum_step (k := 160) hlim htl hret1_14 rfl hN hfl hSV (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl)
      fun x hx => g1 x (.inl hx)
    exact h264 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS1 A1 v2 hfl2 hN2 hmu

set_option rv_sym.heap true in
/-- **The second sum** (instruction 132): `TOWER_LANES[1]`'s sum into `sp + 0x140`, moved to `sp + 0xf8`, the first
    sum's value at `sp + 0xe0` kept, then the join. -/
theorem sumA2F {needS : Nat} (hnS : 384 + needS ≤ need)
    (hsm : SumMapF.SpecF env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS)
    (hd1 : DataRef.InData env [(L.d_c72_414ecd3a, d_c72_414ecd3a_words)])
    (hnext : At432 env p i Q ret top rest regs m) : At264 env p i Q ret top rest regs m := by
  have hsm' := sm_spec hsm lane1
  intro R M N hR hB A1 w0 hfl hN hmu
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hX := PLift.up (And.intro hB (And.intro A1 (And.intro w0 (And.intro hfl hN))))
  clear hB A1 w0 hfl hN
  rv_introT hR
  rv_symT hp stop [432] with [hL, hlim] using [hsm']
  all_goals obtain ⟨hB, A1, w0, hfl, hN⟩ := hX.down
  · exact hB.1.1.2.1
  · unfold SMPre SumMapF.PreF
    refine ⟨?_, lane_sv hd1 hW rfl (by decide) (by decide) (by decide) (fun n hn => ?_) rfl rfl⟩
    · rw [show SumMapT.PreT env = FlushesArithPartsT.SPre env from by unfold FlushesArithPartsT.SPre; rfl]
      exact FlushesArithPartsT.s_pre hd1 hW hlim h16 (n := 9) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl
    · have hn3 : n < 3 := hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · have hlay := env.layout
    unfold SMPost SumMapF.PostF at hret1_16
    obtain ⟨hP, hSV⟩ := hret1_16
    obtain ⟨hB2, P2, k2⟩ := FlushesArithPartsT.s_call hB hW hlim h16 hret1_14 hret1_17 hret1_15
      (by unfold FlushesArithPartsT.SPost; exact hP) rfl
    have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    obtain ⟨hS2, B2, FS2, g2⟩ := FlushesArithPartsT.shf_ok (c := 18446744073709551480#64)
      (c8 := 18446744073709551488#64) (c16 := 18446744073709551496#64) (k := 136) hB2 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) P2
    have A2 := k2 (top + 18446744073709551456#64) (by omega) (by omega) A1
    have hnM := hB2.1.1.2.1
    have A3 := (FlushesArithBaseT.form_mv (d := top + 18446744073709551456#64) A2 FS2 hnM (by omega) (by omega)
      (by omega) (g2 _ (by omega))
      (g2 _ (by rw [toNat_add_ofNat (by omega)]; omega)) (g2 _ (by rw [toNat_add_ofNat (by omega)]; omega))).1
    obtain ⟨hfl2, hN2, w1⟩ := sum_step (k := 136) hlim htl hret1_14 rfl hN hfl hSV (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl)
      fun x hx => g2 x (.inl hx)
    have w0' := fv_call (d := top + 18446744073709551552#64) hlim htl hret1_14
      (fun x hx => by unfold SumArr3T.OutT InRange at hx; exact hx) (by omega)
      (.inl ⟨by omega, by omega, by omega⟩) w0
    have hn2 : env.next (shf m1 top 18446744073709551480#64 18446744073709551488#64 18446744073709551496#64) =
        env.next m1 := g2 _ (.inl (by omega))
    have w0'' := keep_shf (k := 136) (c := 18446744073709551480#64) (c8 := 18446744073709551488#64)
      (c16 := 18446744073709551496#64) (by omega) (by omega) (by omega) (by omega)
      (fun x hx => g2 x (by rcases hx with h | h; exacts [.inl h, .inr (.inl h)])) w0'
    rw [← hn2] at w0''
    refine hnext (top + 18446744073709551456#64) _ _ N (Model.formSumRust (SumMapF.mapF lane0))
      (Model.formSumRust (SumMapF.mapF lane1)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS2 (by omega) (by omega) (by omega) A3 ?_ hfl2 hN2 w0'' ?_ ?_
    · rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; exact B2
    · rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; exact w1
    · rw [hmu]; exact fl_eqS _

set_option rv_sym.heap true in
/-- **The first half of the adding branch** (instruction 155): `col(5, 0)` at `sp + 0x140` with its `self` value,
    `col(7, 0)` at `sp + 0x50`, their `add` (`FormAddG`, its values `exA`) at `sp + 0x110`, moved to `sp + 0x80`. -/
theorem addAF {needC needD : Nat} (hnC : 384 + needC ≤ need) (hnD : 384 + needD ≤ need)
    (hcol : ColAF env p L.col.idx needC) (hadd : FormAddG.SpecG env p L.add.idx needD)
    (h370 : At370 env p i Q ret top rest regs m) :
    ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = false →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 310, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hR hB hfl hN hmu
  have hadd' := hadd (env.next M)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hfl hN))
  clear hB hfl hN
  rv_introT hR
  rv_symT hp stop [370] with [hL, hlim] using [hcol, hadd']
  all_goals obtain ⟨hB, hfl, hN⟩ := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨hB1, G5, F5, sub1, -⟩ := FlushesArithPartsT.col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_21 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hB2, G7, -, sub2, keep2⟩ := FlushesArithPartsT.col_ok (k := 304) hB1 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) hret2_14 hret2_21 hret2_15 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ rfl
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨G5', ep, ec⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) G5
    have n1 := hret2_14.1
    have n0 := hret1_14.1
    have F5' : Fresh40 m2 (top + 18446744073709551552#64) (env.next M).toNat (env.next m2).toNat := by
      unfold Fresh40 at F5 ⊢; rw [ep, ec]; rcases F5 with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    have X1 := exA hlim htl hret2_14 rfl ⟨hret1_19, hret1_20⟩ n0 (MemoryIfT.blk_of hret1_16) hret2_16
      ⟨hret2_19, hret2_20⟩
  · refine FlushesArithPartsT.add_pre' (N := (env.next m1).toNat) hW hlim h16 G5' G7 ?_
      (StateDerivedT.FormIn.terms hret2_16 |>.imp id (·.1)) rfl rfl rfl rfl rfl
    unfold Fresh40 at F5 ⊢; rw [ep, ec]; rcases F5 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  · exact AddScaledF.hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl⟩
  · have hF0 := hB.2.1
    have W3 := (AddScaledF.hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have hxm2 := hB2.1.1.2.1
    obtain ⟨hfl1, hN1⟩ : FlIn env N m2 (self top) (fl3 (regs .x11).toNat) ∧ N ≤ (env.next m2).toNat := by
      have h1 := fl_out hlim hret1_14 hN (fun x hx => by
        have := tout (d := top + 18446744073709551552#64) rfl x hx; exact .inl (by omega)) hfl
      exact ⟨fl_out hlim hret2_14 (by omega) (fun x hx => by
        have := tout (d := top + 18446744073709551312#64) rfl x hx; exact .inl (by omega)) h1, by omega⟩
    obtain ⟨hB3, Gr, Fr, -⟩ := FlushesArithPartsT.add_ok (N := (env.next M).toNat) hB2 hW hlim h16 hret3_14
      hret3_18 hret3_15 hret3_16 rfl rfl rfl F5' hn0 (by omega)
      fun x hx => FlushesMoveT.FFoot.lt hF0 (sub1 x (sub2 x hx))
    obtain ⟨hS, GS, FS, -, g⟩ := FlushesArithPartsT.sha_ok (c := 18446744073709551360#64)
      (c8 := 18446744073709551368#64) (c16 := 18446744073709551376#64) (k := 256) hB3 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) Gr Fr
    obtain ⟨hfl3, hN3, v3⟩ := add_step (k := 256) hlim htl hret3_14 rfl rfl F5' (by omega) hxm2 hN1 hfl1 W3
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) fun x hx => g x (.inl hx)
    exact h370 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS GS (FlushesArithPartsT.fresh_lo FS hn0)
      v3 hfl3 hN3 hmu

set_option rv_sym.heap true in
/-- **The second half of the adding branch** (instruction 185): `col(6, 0)`, `col(8, 0)`, their `add`, moved to
    `sp + 0x98`, the first half's value at `sp + 0x80` kept, then the join. -/
theorem addBF {needC needD : Nat} (hnC : 384 + needC ≤ need) (hnD : 384 + needD ≤ need)
    (hcol : ColAF env p L.col.idx needC) (hadd : FormAddG.SpecG env p L.add.idx needD)
    (hnext : At432 env p i Q ret top rest regs m) : At370 env p i Q ret top rest regs m := by
  intro R M N hR hB G1 F1 w0 hfl hN hmu
  have hadd' := hadd (env.next M)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro G1 (And.intro F1 (And.intro w0 (And.intro hfl hN)))))
  clear hB G1 F1 w0 hfl hN
  rv_introT hR
  rv_symT hp stop [432] with [hL, hlim] using [hcol, hadd']
  all_goals obtain ⟨hB, G1, F1, w0, hfl, hN⟩ := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    have t256 := top_sub (top := top) (c := 18446744073709551360#64) (k := 256) rfl (by omega)
    obtain ⟨hB1, G6, F6, sub1, keep1⟩ := FlushesArithPartsT.col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_21 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hB2, G8, -, sub2, keep2⟩ := FlushesArithPartsT.col_ok (k := 304) hB1 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) hret2_14 hret2_21 hret2_15 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ rfl
    obtain ⟨G6', ep, ec⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) G6
    obtain ⟨G1a, ep1, ec1⟩ := keep1 (top + 18446744073709551360#64) (by omega) (.inl (by omega)) (by omega) G1
    obtain ⟨G1b, ep2, ec2⟩ := keep2 (top + 18446744073709551360#64) (by omega) (.inr (by omega)) (by omega) G1a
    have n0 := hret1_14.1
    have n1 := hret2_14.1
    have F6' : Fresh40 m2 (top + 18446744073709551552#64) (env.next M).toNat (env.next m2).toNat := by
      unfold Fresh40 at F6 ⊢; rw [ep, ec]; rcases F6 with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    have X1 := exA hlim htl hret2_14 rfl ⟨hret1_19, hret1_20⟩ n0 (MemoryIfT.blk_of hret1_16) hret2_16
      ⟨hret2_19, hret2_20⟩
  · refine FlushesArithPartsT.add_pre' (N := (env.next m1).toNat) hW hlim h16 G6' G8 ?_
      (StateDerivedT.FormIn.terms hret2_16 |>.imp id (·.1)) rfl rfl rfl rfl rfl
    unfold Fresh40 at F6 ⊢; rw [ep, ec]; rcases F6 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  · exact AddScaledF.hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl⟩
  · have hF0 := hB.2.1
    have hle := G1b.1.2.2
    have W3 := (AddScaledF.hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have hxm2 := hB2.1.1.2.1
    obtain ⟨hfl1, hN1⟩ : FlIn env N m2 (self top) (fl3 (regs .x11).toNat) ∧ N ≤ (env.next m2).toNat := by
      have h1 := fl_out hlim hret1_14 hN (fun x hx => by
        have := tout (d := top + 18446744073709551552#64) rfl x hx; exact .inl (by omega)) hfl
      exact ⟨fl_out hlim hret2_14 (by omega) (fun x hx => by
        have := tout (d := top + 18446744073709551312#64) rfl x hx; exact .inl (by omega)) h1, by omega⟩
    have u1 := colv_keep (d := top + 18446744073709551552#64) hlim htl hret1_14 rfl (by omega) (by omega)
      (by omega) (.inl (by omega)) le_rfl w0
    have u2 := colv_keep (d := top + 18446744073709551312#64) hlim htl hret2_14 rfl (by omega) (by omega)
      (by omega) (.inr (by omega)) n0 u1
    have u3 := addv_keep hlim htl hret3_14 rfl rfl F6' le_rfl (by omega) hxm2 (by omega) (by omega) u2
    obtain ⟨hB3, Gr, Fr, keep3⟩ := FlushesArithPartsT.add_ok (N := (env.next M).toNat) hB2 hW hlim h16 hret3_14
      hret3_18 hret3_15 hret3_16 rfl rfl rfl F6' hn0 (by omega)
      fun x hx => FlushesMoveT.FFoot.lt hF0 (sub1 x (sub2 x hx))
    have G1c := keep3 (top + 18446744073709551360#64) (by omega) (by omega) (.inl (by omega)) (by omega) G1b (by
      rw [ep2, ep1]
      unfold Fresh40 at F1
      rw [ec2, ec1] at hle
      rcases F1 with h | h
      · exact .inl (by omega)
      · exact .inr (by omega))
    obtain ⟨hS, GS, -, FS, g⟩ := FlushesArithPartsT.sha_ok (c := 18446744073709551384#64)
      (c8 := 18446744073709551392#64) (c16 := 18446744073709551400#64) (k := 232) hB3 hW hlim h16
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) Gr Fr
    have G1d := (FlushesArithBaseT.form_mv (d := top + 18446744073709551360#64) G1c FS hB3.1.1.2.1 (by omega)
      (by omega) (by omega) (g _ (.inl (by omega))) (g _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)))
      (g _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)))).1
    obtain ⟨hfl3, hN3, v3⟩ := add_step (k := 232) hlim htl hret3_14 rfl rfl F6' (by omega) hxm2 hN1 hfl1 W3
      (top_sub rfl (by omega)) (by omega) (by omega) (by omega) (StateDerivedT.add_add rfl)
      (StateDerivedT.add_add rfl) fun x hx => g x (.inl hx)
    have hn4 : env.next (sha m3 top 18446744073709551384#64 18446744073709551392#64 18446744073709551400#64) =
        env.next m3 := g _ (.inl (by omega))
    have u4 := keep_sha (k := 232) (c := 18446744073709551384#64) (c8 := 18446744073709551392#64)
      (c16 := 18446744073709551400#64) (by omega) (by omega) (by omega) (by omega) (fun x hx => g x (.inl hx)) u3
    have u5 : FormIn 0#64 (env.next (sha m3 top 18446744073709551384#64 18446744073709551392#64
        18446744073709551400#64)) (sha m3 top 18446744073709551384#64 18446744073709551392#64
        18446744073709551400#64) (top + 18446744073709551360#64) (Model.addRust (Model.colRust 5 0)
        (Model.colRust 7 0)) := by
      rw [hn4]; exact formIn_mono u4 (by have := hret3_14.1; omega)
    refine hnext (top + 18446744073709551360#64) _ _ N (Model.addRust (Model.colRust 5 0) (Model.colRust 7 0))
      (Model.addRust (Model.colRust 6 0) (Model.colRust 8 0)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hS (by omega) (by omega) (by omega) G1d ?_ hfl3 hN3 u5 ?_ ?_
    · rw [StateDerivedT.add_add (d := 18446744073709551384#64) rfl]; exact GS
    · rw [StateDerivedT.add_add (d := 18446744073709551384#64) rfl]; exact v3
    · rw [hmu]; exact fl_eqA _

set_option rv_sym.heap true in
/-- **The first column pair** (instruction 82): `prod(1, 2, 0)` at `sp + 0x50`, `memory_cols` over `VA` (`MemoryColsF`),
    then `At192`. -/
theorem cols1F {needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsF.SpecF env p L.memoryCols.idx needM) (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat ∧
      (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (h192 : ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl2 (regs .x11).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl1 (regs .x11).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  have hmc' := mc_specF hmc hmcF (fl1 (regs .x11).toNat) (Model.prodRust 1 2 0) 9 d_c16_493630ab_words
  have hdw := hd0.words (List.mem_singleton_self _)
  intro R M hR h9 hB hv
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  obtain ⟨hw, -⟩ := FlushesArithBaseT.tbl_win hd0 hW (by decide) (by decide)
  have hw' := inWindow_iff.1 hw
  have hX := PLift.up (And.intro hB hv)
  clear hB hv
  rv_introT hR
  rv_symT hp stop [192] with [hL, hlim] using [hprod, hmc']
  all_goals obtain ⟨hB, hv⟩ := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨hB1, P1, -, -, -⟩ := FlushesArithPartsT.col_ok (k := 304) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_19 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    have hv1 := fl_keepB (d := top + 18446744073709551312#64) hlim hret1_14 rfl (by omega) hB.2.1 hv
  · refine mc_preF ?_ hdw (by simp only [d_c16_493630ab_words, List.length_cons, List.length_nil]; omega)
      (by simp only [d_c16_493630ab_words, List.length_cons, List.length_nil]; omega) hret1_15 hv1
      (formIn_lo hret1_16 (by simp)) rfl rfl rfl rfl rfl
    rw [show MemoryColsT.PreT env = FlushesArithT.MCPre env from by unfold FlushesArithT.MCPre; rfl]
    exact FlushesArithT.mc_pre hB1 hW hlim h16 P1 hd0 rfl rfl rfl rfl rfl rfl
  · obtain ⟨hv2, hP2, hg2⟩ := mcPostF_elim hret2_16
    have hB2 := FlushesArithBaseT.base_flush hB1 hW hlim hret2_14 hret2_17 hret2_15 rfl hP2 hg2
    exact h192 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h9 hB2 hv2

set_option rv_sym.heap true in
/-- **The second column pair** (instruction 96): `prod(1, 3, 0)` at `sp + 0x50`, `memory_cols` over `VB`
    (`MemoryColsF`), the `Flushes`' value as of `NEXT` after it (`FlIn`), then the branch on `multiply`. -/
theorem cols2F {needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsF.SpecF env p L.memoryCols.idx needM) (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat ∧
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (hA : ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = true →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩)
    (hB' : ∀ R M N, BRegs top regs R → Base env ret top regs m M → FlIn env N M (self top) (fl3 (regs .x11).toNat) →
      N ≤ (env.next M).toNat → (regs .x12 != 0#64) = false →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 310, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl2 (regs .x11).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩ := by
  have hmc' := mc_specF hmc hmcF (fl2 (regs .x11).toNat) (Model.prodRust 1 3 0) 10 d_c16_1f281a4e_words
  have hdw := hd1.words (List.mem_singleton_self _)
  intro R M hR h9 hB hv
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  obtain ⟨hw, -⟩ := FlushesArithBaseT.tbl_win hd1 hW (by decide) (by decide)
  have hw' := inWindow_iff.1 hw
  have hX := PLift.up (And.intro hB hv)
  clear hB hv
  rv_introT hR
  rv_symT hp stop [222, 310] with [hL, hlim] using [hprod, hmc']
  all_goals obtain ⟨hB, hv⟩ := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨hB1, P1, -, -, -⟩ := FlushesArithPartsT.col_ok (k := 304) hB hW hlim h16 (top_sub rfl (by omega))
      (by omega) (by omega) (by omega) hret1_14 hret1_19 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    have hv1 := fl_keepB (d := top + 18446744073709551312#64) hlim hret1_14 rfl (by omega) hB.2.1 hv
  · refine mc_preF ?_ hdw (by simp only [d_c16_1f281a4e_words, List.length_cons, List.length_nil]; omega)
      (by simp only [d_c16_1f281a4e_words, List.length_cons, List.length_nil]; omega) hret1_15 hv1
      (formIn_lo hret1_16 (by simp)) rfl rfl rfl rfl rfl
    rw [show MemoryColsT.PreT env = FlushesArithT.MCPre env from by unfold FlushesArithT.MCPre; rfl]
    exact FlushesArithT.mc_pre hB1 hW hlim h16 P1 hd1 rfl rfl rfl rfl rfl rfl
  all_goals
    obtain ⟨hv2, hP2, hg2⟩ := mcPostF_elim hret2_16
    have hB2 := FlushesArithBaseT.base_flush hB1 hW hlim hret2_14 hret2_17 hret2_15 rfl hP2 hg2
    have hfl := FlushesInBuild.FlIn.of (env := env) (a := self top) hv2 hP2.1 hP2.2.1
  · exact hB' _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB2 hfl le_rfl
      (by rw [← h9, hc]; rfl)
  · exact hA _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB2 hfl le_rfl
      (by rw [← h9]; simpa using hc)

set_option rv_sym.heap true in
/-- **The operands and `bytecode`** (instruction 38): `constant(0)` at `sp + 0x140` and at `sp + 0x50`, the five
    operands copied into the block (`cpB_vals`), `bytecode` by `BytecodeF` (`self` from `FlIn`), then `cols1F`. -/
theorem bcF {needB : Nat} (hnK : 384 + Constant.need ≤ need) (hnB : 384 + needB ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hbc : BytecodeF.SpecF env p L.bytecode.idx needB)
    (hnext : ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      FlushesIn env M (self top) (fl1 (regs .x11).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M (B : Word) N lo, BRegs top regs R → R .x9 = regs .x12 → R .x18 = regs .x11 → R .x19 = B →
      Base env ret top regs m M → B.toNat % 8 = 0 → (env.next m).toNat ≤ B.toNat →
      B.toNat + 120 ≤ (env.next M).toNat → (∀ x, FlushesMoveT.FFoot M (self top) x → x.toNat < B.toNat) →
      FormT env M B → Fresh40 M B (B.toNat + 120) (env.next M).toNat →
      FormT env M (top + 18446744073709551504#64) →
      Fresh40 M (top + 18446744073709551504#64) (B.toNat + 120) (env.next M).toNat →
      FormT env M (top + 18446744073709551528#64) →
      Fresh40 M (top + 18446744073709551528#64) (B.toNat + 120) (env.next M).toNat →
      FlIn env N M (self top) fl0 → N ≤ B.toNat → B.toNat + 120 ≤ lo.toNat → lo.toNat ≤ (env.next M).toNat →
      FormIn lo (env.next M) M B (Model.colRust 2 0) →
      FormIn lo (env.next M) M (top + 18446744073709551504#64) (Model.colRust 3 0) →
      FormIn lo (env.next M) M (top + 18446744073709551528#64) (Model.colRust 4 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  have hbc' := bc_specF hbc fl0 ops
  intro R M B N lo hR h9 h18 h19 hB hB8 hBlo hBhi hFB G2 F2 G3 F3 G4 F4 hfl hNB hlo1 hlo2 V0 V1 V2
  subst h19
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hFB (And.intro G2 (And.intro F2 (And.intro G3 (And.intro F3
    (And.intro G4 (And.intro F4 (And.intro hfl (And.intro V0 (And.intro V1 V2)))))))))))
  clear hB hFB G2 F2 G3 F3 G4 F4 hfl V0 V1 V2
  rv_introT hR
  rv_symT hp stop [164] with [hL, hlim] using [hconst (Model.ofLimbsW (0#64, 0#64)), hbc']
  all_goals
    obtain ⟨hB, hFB, G2, F2, G3, F3, G4, F4, hfl, V0, V1, V2⟩ := hX.down
    have CB := FlushesArithT.bc_fin hB hW hlim h16 hB8 hBlo hBhi hFB G2 F2 G3 F3 G4 F4 hret1_14 hret1_19 hret1_15
      hret1_16 ⟨hret1_17, hret1_18⟩ rfl hret2_14 hret2_19 hret2_15 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have hlay := env.layout
    have htl := hW.top_le
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have x2 := hret2_14.2.1
  · have hfl2 := fl_out hlim hret2_14 (by omega) (fun x hx => by
      have := tout (d := top + 18446744073709551312#64) rfl x hx; exact .inl (by omega))
      (fl_out hlim hret1_14 (by omega) (fun x hx => by
        have := tout (d := top + 18446744073709551552#64) rfl x hx; exact .inl (by omega)) hfl)
    have v0 := fv_call (d := top + 18446744073709551312#64) hlim htl hret2_14 (tout rfl) (by omega)
      (.inr (by omega)) (fv_call (d := top + 18446744073709551552#64) hlim htl hret1_14 (tout rfl) (by omega)
      (.inr (by omega)) V0)
    have kM : ∀ x : Word, x.toNat < (env.next M).toNat → m2.getMem x = M.getMem x := fun x hx =>
      (keep_call hret2_14 (by omega) (.inr (by omega)) fun h => by
        have := tout (d := top + 18446744073709551312#64) rfl x h; omega).trans
      (keep_call hret1_14 (by omega) (.inr hx) fun h => by
        have := tout (d := top + 18446744073709551552#64) rfl x h; omega)
    have k1 : ∀ x : Word, x.toNat < (env.next m1).toNat → m2.getMem x = m1.getMem x := fun x hx =>
      keep_call hret2_14 (by omega) (.inr hx) fun h => by
        have := tout (d := top + 18446744073709551312#64) rfl x h; omega
    exact cpB_vals hlim htl (by omega) hNB hlo1 (by omega) n1 n2 x2 hfl2 v0 V1 V2
      (formIn_lo hret1_16 hlo2) (formIn_lo hret2_16 (by omega)) kM k1 CB.2 _ rfl rfl rfl
  · unfold BCPostF BytecodeF.PostF at hret3_16
    obtain ⟨hPT, hv3⟩ := hret3_16
    have hv3' : FlushesIn env m3 (self top) (Model.FlushesRust.bytecode fl0 0 12 (R .x18).toNat ops) := hv3
    rw [h18] at hv3'
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h9
      (FlushesArithT.b_post CB.1 hW hlim hret3_14 hret3_17 hret3_15 (by unfold FlushesArithT.BPost; exact hPT) rfl)
      hv3'

end Mid

/-- **`Flushes::default()` holds `{}`** after the prologue, and `state_step`'s functional precondition. -/
theorem ss0F {m : MachineState} {top ret : Word} {regs : Reg → Word} (ht : 384 ≤ top.toNat)
    (hS : ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      FlushesArithT.SSPre env R (FlushesArithT.st0 m top ret regs)) :
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      FlushesSetF.SSPreF env R (FlushesArithT.st0 m top ret regs) := by
  intro R r2 r10
  have s16 := top_sub (top := top) (c := 18446744073709551256#64) (k := 360) rfl (by omega)
  have s24 := top_sub (top := top) (c := 18446744073709551264#64) (k := 352) rfl (by omega)
  have s32 := top_sub (top := top) (c := 18446744073709551272#64) (k := 344) rfl (by omega)
  have s40 := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
  have h0 := hS R r2 r10
  unfold FlushesArithT.SSPre at h0
  unfold FlushesSetF.SSPreF StateStepF.PreF
  refine ⟨⟨h0, ?_⟩, h0⟩
  rw [r10]
  refine flushesIn_default ?_ ?_
  · rw [StateDerivedT.add_add (d := 18446744073709551256#64) rfl]
    unfold FlushesArithT.st0; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega),
      MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551280#64) rfl]
    unfold FlushesArithT.st0; rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`flushes_arith` returns `Model.flushesArithRust opcode multiply`**, total, with 384 bytes of stack beyond its
    callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    (hd2 : DataRef.InData env [(L.d_c48_d54022a9, d_c48_d54022a9_words)])
    (hd3 : DataRef.InData env [(L.d_c72_414ecd3a, d_c72_414ecd3a_words)])
    (hck0 : env.heapEnd.toNat ≤ (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat ∧
      (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (hck1 : env.heapEnd.toNat ≤ (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat ∧
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM needSM needD needY : Nat} (hnS : 384 + needS ≤ need)
    (hnA : 384 + needA ≤ need) (hnC : 384 + needC ≤ need) (hnK : 384 + Constant.need ≤ need)
    (hnB : 384 + needB ≤ need) (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need) (hnSM : 384 + needSM ≤ need)
    (hnD : 384 + needD ≤ need) (hnY : 384 + needY ≤ need)
    (hss : StateStepF.SpecF env p L.stateStep.idx needS) (hssF : StateStepFootT.SpecF env p L.stateStep.idx needS)
    (hal : AllocSpecT env p L.alloc.idx needA)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hcolS : ColF.colSpecF env p L.col.idx needC)
    (hconst : ConstantAlT.specT env p L.constant.idx)
    (hbc : BytecodeF.SpecF env p L.bytecode.idx needB) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsF.SpecF env p L.memoryCols.idx needM)
    (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hsm : SumMapF.SpecF env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needSM)
    (hadd : FormAddG.SpecG env p L.add.idx needD) (hmem : MemoryF.SpecF env p L.memory.idx needY)
    (hmemF : MemoryFootT.SpecF env p L.memory.idx needY)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) :
    SpecF env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hss' := FlushesSetF.ss_specF hss hssF
  have hcolA := LayoutLimbF.colAF_of hcol hcolS
  suffices h : HoldsT env p i need (FlushesArithT.PreS env) (PostF env) OutT AbortStop by
    rwa [FlushesArithT.preS_eq] at h
  rv_autoT hp stop [76] with [hL] using [hss', hal', hcol, hpanic]
  all_goals
    have hP : PreT env regs m := by rw [← FlushesArithT.preS_eq]; exact hpre_6
    have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
    obtain ⟨hB0, hS0⟩ := FlushesArithT.st0_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_7 hpre_4 hpre_5
  · exact ss0F (by omega) hS0 _ rfl rfl
  · have hlay := env.layout
    have htl := hpre_8.top_le
    unfold FlushesSetF.SSPostF at hret1_16
    obtain ⟨⟨-, hv⟩, hP1⟩ := hret1_16
    have hFF := hP1.1.1
    obtain ⟨hB6, hBlo, hBhi, hFB, G2, F2, G3, F3, G4, F4⟩ := FlushesArithT.en_fin hB0 hpre_8 hlim hpre_7 hret1_14
      hret1_17 hret1_15 (by unfold FlushesArithT.SSPost; exact hP1) rfl hret2_14 hret2_15 hret2_16 hret2_17
      hret2_18 hret2_19 hret4_14 hret4_15 hret4_16 ⟨hret4_17, hret4_18⟩ hret4_19 rfl hret5_14 hret5_15 hret5_16
      ⟨hret5_17, hret5_18⟩ hret5_19 rfl hret6_14 hret6_15 hret6_16 ⟨hret6_17, hret6_18⟩ hret6_19 rfl
    have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
    have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
    have e376 := FlushesArithBaseT.self_toNat (top := top) (by omega)
    have a3 : (r2 .x10).toNat + 120 = (env.next m2).toNat := hret2_18
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n4 := hret4_14.1
    have n5 := hret5_14.1
    have n6 := hret6_14.1
    have x2 := hret2_14.2.1
    have x4 := hret4_14.2.1
    have fl1' := FlushesInBuild.FlIn.of (env := env) (a := self top) hv hFF.1 hFF.2.1
    have fl2' : FlIn env (env.next m1).toNat m2 (self top) fl0 :=
      fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
        fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
    have fl4' := fl_out hlim hret4_14 (by omega) (fun x hx => by
      have := tout (d := r2 .x10) (by rfl) x hx; exact .inr ⟨by omega, by omega⟩) fl2'
    have fl5' := fl_out hlim hret5_14 (by omega) (fun x hx => by
      have := tout (d := top + 18446744073709551504#64) rfl x hx; exact .inl (by omega)) fl4'
    have fl6' := fl_out hlim hret6_14 (by omega) (fun x hx => by
      have := tout (d := top + 18446744073709551528#64) rfl x hx; exact .inl (by omega)) fl5'
    have V0 : FormIn (env.next m2) (env.next m4) m4 (r2 .x10) (Model.colRust 2 0) := hret4_16
    have V1 : FormIn (env.next m2) (env.next m5) m5 (top + 18446744073709551504#64) (Model.colRust 3 0) :=
      formIn_lo hret5_16 n4
    have V2 : FormIn (env.next m2) (env.next m6) m6 (top + 18446744073709551528#64) (Model.colRust 4 0) :=
      formIn_lo hret6_16 (by omega)
    have V0 := fv_call (d := top + 18446744073709551504#64) hlim htl hret5_14 (tout rfl) (by omega)
      (.inr (by omega)) V0
    have V0 := fv_call (d := top + 18446744073709551528#64) hlim htl hret6_14 (tout rfl) (by omega)
      (.inr (by omega)) V0
    have V1 := fv_call (d := top + 18446744073709551528#64) hlim htl hret6_14 (tout rfl) (by omega)
      (.inl ⟨by omega, by omega, by omega⟩) V1
    have Cf := fin_okF hp hL hnP hnY hprod hmem hmemF hk hstop hpre_3 hpre_8 hpre_7 hpre_2 hP
    have Cs2 := sumA2F hp hL hstop hpre_3 hpre_8 hpre_7 hnSM hsm hd3 Cf
    have Cs1 := sumA1F hp hL hstop hpre_3 hpre_8 hpre_7 hnSM hsm hd2 Cs2
    have Cb := addBF hp hL hstop hpre_3 hpre_8 hpre_7 hnC hnD hcolA hadd Cf
    have Ca := addAF hp hL hstop hpre_3 hpre_8 hpre_7 hnC hnD hcolA hadd Cb
    have Cc2 := cols2F hp hL hstop hpre_3 hpre_8 hpre_7 hnP hnM hprod hmc hmcF hd1 hck1 Cs1 Ca
    have Cc1 := cols1F hp hL hstop hpre_3 hpre_8 hpre_7 hnP hnM hprod hmc hmcF hd0 hck0 Cc2
    exact bcF hp hL hstop hpre_3 hpre_8 hpre_7 hnK hnB hconst hbc Cc1 _ _ (r2 .x10) _ (env.next m2)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hB6 hret2_17 hBlo hBhi hFB G2 F2 G3 F3 G4 F4
      fl6' (by omega) (by omega) (by omega) V0 V1 V2

end Rv64mc.Proof.Layout.FlushesArithF

/-- info: 'Rv64mc.Proof.Layout.FlushesArithF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesArithF.totalF
