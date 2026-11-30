/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsD2

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from the lane weights (instruction 366) to `t`'s
  words (391): `VerifyLayerT.PartsD`'s parts re-run with values. The lane weights through `TryFromFnW.FnT` into
  `sp + 0xa0` (`p732W`, its precondition from `eq_lane`'s header by `tf_pre`), the next weights through
  `FromIterEW.FnT` into `sp + 0x230` (`p752W`, its iterator's four words and precondition by `fi_pre`; the products
  are `Model.nextWeightsRust`, `NextWeights.products_eq`), `t`'s length checks (`p772W`).

  ## Main definitions

  * `TfS`, `TfQ`, `FiS`, `FiQ`, `StM`, `V752`, `V772`

  ## Main results

  * `tfW`, `fiW`, `tf_pre`, `fi_pre`, `heap_trans`, `stM_get`, `stM_next`, `stM_heap`
  * `p732W`, `p752W`, `p772W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsD1
import Rv64mc.Proof.Keccak.TryFromFnW
import Rv64mc.Proof.Runtime.FromIterEW

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Spec.Keccak.LaneWeights (laneWeights)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- `try_from_fn`'s first contract's precondition, sealed. -/
@[irreducible] def TfS (env : Env) (eqLane : List E) (beta : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Keccak.LaneWeights.Pre env eqLane beta regs m
/-- `try_from_fn`'s first contract's postcondition, sealed. -/
@[irreducible] def TfQ (eqLane : List E) (beta : E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Keccak.LaneWeights.Post eqLane beta regs m r' m'

theorem tfQ {eqLane : List E} {beta : E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : TfQ eqLane beta regs m r' m' ↔ Spec.Keccak.LaneWeights.Post eqLane beta regs m r' m' := by
  unfold TfQ; rfl

theorem tfW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : TryFromFnW.FnT env p i need) (eqLane : List E)
    (beta : E) :
    HoldsT env p i need (fun regs m => TryFromFnT.PreT env regs m ∧ TfS env eqLane beta regs m)
      (TfQ eqLane beta) TryFromFnT.OutT AbortStop := by
  unfold TfS TfQ; exact h eqLane beta

/-- `from_iter`'s first contract's precondition, sealed. -/
@[irreducible] def FiS (env : Env) (ws zs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Keccak.NextWeights.Pre env ws zs 0 1600 regs m
/-- `from_iter`'s first contract's postcondition, sealed. -/
@[irreducible] def FiQ (env : Env) (ws zs : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Keccak.NextWeights.Post env ws zs 0 1600 regs m r' m'

theorem fiQ {env : Env} {ws zs : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} :
    FiQ env ws zs regs m r' m' ↔ Spec.Keccak.NextWeights.Post env ws zs 0 1600 regs m r' m' := by
  unfold FiQ; rfl

theorem fiW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Runtime.FromIterEW.FnT env p i need)
    (ws zs : List E) :
    HoldsT env p i need (fun regs m => Runtime.FromIterET.PreT env regs m ∧ FiS env ws zs regs m)
      (fun regs m r' m' => Runtime.FromIterET.PostT env regs m r' m' ∧ FiQ env ws zs regs m r' m')
      SretVecOut AbortStop := by
  unfold FiS FiQ; exact h ws zs 0 1600

/-- A heap kept twice is kept. -/
theorem heap_trans {env : Env} {M1 M2 M3 : MachineState} (h1 : HeapKept env M1 M2) (h2 : HeapKept env M2 M3) :
    HeapKept env M1 M3 :=
  ⟨le_trans h1.1 h2.1, fun b hb => (h2.2 b (lt_of_lt_of_le hb h1.1)).trans (h1.2 b hb)⟩

/-- **`try_from_fn`'s precondition** from `eq_lane`'s header at `sp + 0x88`, `beta` in `a3`, `a4`. -/
theorem tf_pre {env : Env} {M : MachineState} {top : Word} {eqLane : List E} {beta : E} {r : Reg → Word}
    (hel : MuW env M (top + 18446744073709551032#64) eqLane) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (r2 : r .x2 = top + 18446744073709550896#64) (r10 : r .x10 = top + 18446744073709551056#64)
    (r11 : r .x11 = M.getMem (top + 18446744073709551040#64)) (r12 : r .x12 = M.getMem (top + 18446744073709551048#64))
    (r13 : r .x13 = (Model.limbs beta).1) (r14 : r .x14 = (Model.limbs beta).2) : TfS env eqLane beta r M := by
  have hlay := env.layout
  obtain ⟨q, hq8, hq16, hE, hl⟩ := muW_words hel
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq8 hq16
  have := (env.next M).isLt
  unfold Env.Live at hl
  unfold TfS Spec.Keccak.LaneWeights.Pre Env.Owned
  rw [r2, r10, r11, r12, r13, r14, hq8, hq16]
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have e1 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine ⟨⟨.inr (by omega), by omega⟩, hE, ⟨.inl (by omega), by omega⟩, rfl, rfl, rfl⟩

/-- The values after the lane weights: `V732`'s, `beta` in `s1`, `s6`, the lane weights at `sp + 0xa0`. -/
def V752 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    DW env top M R mu point eqZ eqLane tv ∧ R .x9 = (Model.limbs beta).1 ∧ R .x22 = (Model.limbs beta).2 ∧
    EListAt M (top + 18446744073709551056#64) ((laneWeights eqLane beta).map Model.limbs)

set_option rv_sym.heap true in
/-- **The lane weights with values** (instructions 366 to 375) through `TryFromFnW.FnT`: `laneWeights eq_lane beta`
    at `sp + 0xa0`. -/
theorem p732W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 720 + needT ≤ need)
    (htf : TryFromFnW.FnT env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, GD7 env ret top regs m R M ∧ V752 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 752, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M ∧ V732 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 732, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hD, h9, h11⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧
    R .x9 = (Model.limbs beta).1 ∧ R .x11 = (Model.limbs beta).2 := ⟨hG.1, hG.2.1, hG.2.2.1, h9, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsl := el_slice hG.2.2.2.2.2.2.2.2 hnM
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hel := hD.2.2.1
  have hpre := fun (r : Reg → Word) (r2 : r .x2 = top + 18446744073709550896#64)
      (r10 : r .x10 = top + 18446744073709551056#64) (r11 : r .x11 = M.getMem (top + 18446744073709551040#64))
      (r12 : r .x12 = M.getMem (top + 18446744073709551048#64)) (r13 : r .x13 = (Model.limbs beta).1)
      (r14 : r .x14 = (Model.limbs beta).2) => tf_pre hel hlim r2 r10 r11 r12 r13 r14
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hsl (And.intro hrest hD)))
  clear hG hsl hrest hD hel
  rv_symT hp stop [752] with [hL, hlim] using [tfW htf eqLane beta]
  · exact hX.down.2.1
  · exact hpre _ (by rg) (by rg) (by rg) (by rg) (by rg) (by rg)
  obtain ⟨hG, -, hrest, hD⟩ := hX.down
  have hS := sponge_keep hB hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_17 hret1_15
    (fun a ha => .inl ⟨(tff_out htop (by rg) ha).1, (tff_out htop (by rg) ha).2.1⟩) keep1_1
    (hS fun a ha => .inl ⟨(tff_out htop (by rg) ha).1, (tff_out htop (by rg) ha).2.1⟩)
  have hh := heap_call hret1_14 hnM hlim fun a ha => (tff_out htop (by rg) ha).1
  have hgw : ∀ a, GW top a → m1.getMem a = M.getMem a := fun a ha =>
    rd a (gw_frame ha) (gw_tff htop (by rg) ha).2
  have hq := hret1_16
  rw [tfQ] at hq
  simp only [Spec.Keccak.LaneWeights.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  exact hok _ _ ⟨⟨g6_keep hG hB1 hret1_14.1 hgw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
    mu, point, eqZ, eqLane, tv, beta, tk,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 rd fun a ha => ⟨(tff_out htop (by rg) ha).1, by
      have := (tff_out htop (by rg) ha).2.1; omega⟩⟩,
    dw_keep hD hh hgw htop rfl rfl rfl, rfl, rfl, hq⟩

/-- The iterator's four words stored at `sp + 0x248` (instructions 376 to 383): the lane weights' address, `eq_z`'s,
    `0`, `1600`. -/
abbrev StM (M : MachineState) (top : Word) : MachineState :=
  (((M.setMem (top + 18446744073709551480#64) (top + 18446744073709551056#64)).setMem
    (top + 18446744073709551488#64) (top + 18446744073709551008#64)).setMem (top + 18446744073709551496#64)
    0#64).setMem (top + 18446744073709551504#64) 1600#64

/-- A word outside the iterator's `32` bytes read through its stores. -/
theorem stM_get {M : MachineState} {top b : Word} (htop : 720 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 136 ∨ top.toNat - 104 ≤ b.toNat) : (StM M top).getMem b = M.getMem b := by
  have e : ∀ c : Word, 18446744073709550896 ≤ c.toNat → (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 :=
    fun c hc => by have := c.isLt; have := top.isLt; rw [BitVec.toNat_add]; omega
  have e1 := e 18446744073709551480#64 (by decide)
  have e2 := e 18446744073709551488#64 (by decide)
  have e3 := e 18446744073709551496#64 (by decide)
  have e4 := e 18446744073709551504#64 (by decide)
  simp only [BitVec.toNat_ofNat] at e1 e2 e3 e4
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

theorem stM_next {env : Env} {M : MachineState} {top : Word} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) :
    env.next (StM M top) = env.next M := by
  simp (disch := first | exact hlim | decide) only [StM, next_setMem_frame]

/-- **`HeapKept` across the iterator's stores.** -/
theorem stM_heap {env : Env} {M : MachineState} {top : Word} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : HeapKept env M (StM M top) := by
  have hlay := env.layout
  refine ⟨by rw [stM_next hlim], fun b hb => stM_get (by omega) (.inl (by omega))⟩

/-- **`from_iter`'s precondition** over the iterator's stores: the lane weights at `sp + 0xa0`, `eq_z` at
    `sp + 0x70`. -/
theorem fi_pre {env : Env} {M : MachineState} {top : Word} {ws zs : List E} {r : Reg → Word}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hws : EListAt M (top + 18446744073709551056#64) (ws.map Model.limbs)) (hwl : ws.length = 25)
    (hez : MuW env M (top + 18446744073709551008#64) zs)
    (r2 : r .x2 = top + 18446744073709550896#64) (r10 : r .x10 = top + 18446744073709551456#64)
    (r11 : r .x11 = top + 18446744073709551480#64) : FiS env ws zs r (StM M top) := by
  have hlay := env.layout
  have htop : 720 ≤ top.toNat := by omega
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have e1 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have e2 : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
  have e3 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have e4 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  have hN := stM_next (M := M) hlim
  have hws' : EListAt (StM M top) (top + 18446744073709551056#64) (ws.map Model.limbs) :=
    hws.keep fun b hb => stM_get htop (.inl (by
      unfold InRange at hb; simp only [List.length_map, hwl, Layouts.E.byteSize] at hb; omega))
  have hez' : MuW env (StM M top) (top + 18446744073709551008#64) zs :=
    muW_keep hez (by omega) (by rw [hN]) fun b hb => stM_get htop (by omega)
  obtain ⟨q, cap, hv, hl⟩ := hez'
  have := (env.next (StM M top)).isLt
  unfold Env.Live at hl
  simp only [List.length_map, Layouts.E.byteSize] at hl
  unfold FiS Spec.Keccak.NextWeights.Pre Spec.Keccak.NextWeights.IterAt SretPre Env.Owned
  rw [r2, r10, r11]
  simp (disch := decide) only [StM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq]
  simp only [Layouts.E.byteSize, Layouts.Vec.byteSize]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hwl, hws', ⟨?_, ?_⟩, ⟨q, cap, hv, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals first | omega | exact .inl hl | exact ⟨trivial, trivial, by decide, by decide⟩

/-- The values after the next weights: `V752`'s without the lane weights, the next weights at `sp + 0x230`. -/
def V772 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    DW env top M R mu point eqZ eqLane tv ∧ R .x9 = (Model.limbs beta).1 ∧ R .x22 = (Model.limbs beta).2 ∧
    MuW env M (top + 18446744073709551456#64) (Model.nextWeightsRust eqZ eqLane beta)

set_option rv_sym.heap true in
/-- **The next weights with values** (instructions 376 to 385): the iterator into `sp + 0x248`, `from_iter` through
    `FromIterEW.FnT` into `sp + 0x230`, `Model.nextWeightsRust eq_z eq_lane beta`. -/
theorem p752W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hfi : Runtime.FromIterEW.FnT env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G8 env ret top regs m R M ∧ V772 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GD7 env ret top regs m R M ∧ V752 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 752, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h8⟩, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hD, h9, h22, hlw⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧
    R .x8 = top + 18446744073709551056#64 := ⟨hG.1, hG.2.1, hG.2.2.1, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hpre := fun (r : Reg → Word) (r2 : r .x2 = top + 18446744073709550896#64)
      (r10 : r .x10 = top + 18446744073709551456#64) (r11 : r .x11 = top + 18446744073709551480#64) =>
    fi_pre (ws := laneWeights eqLane beta) hlim hnM hlw (by simp [laneWeights]) hD.2.1 r2 r10 r11
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hrest (And.intro hD (And.intro h9 h22))))
  clear hG hrest hD h9 h22 hlw
  rv_symT hp stop [772] with [hL, hlim] using [fiW hfi (laneWeights eqLane beta) eqZ]
  all_goals try (
    fail_if_success show rvIsa.Total _ _ _ _ _
    fail_if_success show FiS _ _ _ _ _
    have hez4 := vec_store1 (d := 18446744073709551504#64) (v := 1600#64)
      (vec_store1 (d := 18446744073709551496#64) (v := 0#64)
        (vec_store1 (d := 18446744073709551488#64) (v := top + 18446744073709551008#64)
          (vec_store1 (d := 18446744073709551480#64) (v := top + 18446744073709551056#64)
            hX.down.1.2.2.2.2.2.2.2.1 hlim (by decide) (by decide) (by decide) (by decide))
          hlim (by decide) (by decide) (by decide) (by decide))
        hlim (by decide) (by decide) (by decide) (by decide))
      hlim (by decide) (by decide) (by decide) (by decide)
    obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hez4
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    first | with_reducible exact hc | with_reducible exact hl | exact hb)
  all_goals try (
    fail_if_success show rvIsa.Total _ _ _ _ _
    exact hpre _ (by rg) (by rg) (by rg))
  obtain ⟨hG, hrest, hD, h9, h22⟩ := hX.down
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hB4 := base_slot' (v := 1600#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709551008#64)
    (base_slot' (v := top + 18446744073709551056#64) hB hC.tO hlim hnx (a := top + 18446744073709551480#64)
      (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551488#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551496#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551504#64)
    (by tn) (by tn)
  have hS := sponge_keep hB4 hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB4 hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (svo htop (by rg) ha).1) keep1_1 (hS fun a ha => .inl (svo htop (by rg) ha).1)
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    rw [stM_next hlim] at this
    exact this
  have hw : ∀ a, GW top a → m1.getMem a = M.getMem a := fun a ha => by
    rw [rd a (gw_frame ha) fun ho => by have := (svo htop (by rg) ho).2; unfold GW at ha; omega]
    exact stM_get htop (by unfold GW at ha; omega)
  have hh : HeapKept env M m1 := heap_trans (stM_heap hlim hnM)
    (heap_call hret1_14 (by rw [stM_next hlim]; exact hnM) hlim fun a ha => (svo htop (by rg) ha).1.1)
  have hT4 : TranscriptAt env (StM M top) (regs .x11) tk :=
    tr_keep hrest.2 hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) (by rw [stM_next hlim])
      fun b hb => stM_get htop (by have := env.layout; omega)
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, Runtime.FromIterET.count] at hret1_22
  have hq := hret1_24
  rw [fiQ] at hq
  simp only [Spec.Keccak.NextWeights.Post, Spec.Keccak.NextWeights.products_eq, Lprog.updReg_apply, Tactic.rf,
    reduceCtorEq, ↓reduceIte] at hq
  obtain ⟨q, hv, hfr⟩ := hq
  refine hok _ _ ⟨⟨g6_keep hG hB1 hn4 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, by rw [hret1_22]; decide⟩,
    mu, point, eqZ, eqLane, tv, beta, tk,
    ⟨hrest.1, tr_call hB4 hC hlim hT hT4 hret1_14 rd fun a ha => ⟨(svo htop (by rg) ha).1.1, by
      have := (svo htop (by rg) ha).1.2; omega⟩⟩,
    dw_keep hD hh hw htop rfl rfl rfl, by rg; exact h9, by rg; exact h22, q, _, hv, ?_⟩
  rcases hfr with h0 | hf
  · simp [Model.nextWeightsRust] at h0
  · unfold Env.Fresh at hf; unfold Env.Live; simpa only [List.length_map] using hf.2

set_option rv_sym.heap true in
/-- **`t`'s length checks with values** (instructions 386 to 390). -/
theorem p772W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, (G8 env ret top regs m R M ∧ 3 ≤ (R .x24).toNat) ∧ V772 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M ∧ V772 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, hV⟩
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG hV)
  clear hG hB hV
  rv_symT hp stop [782] with [hL, hlim] using [hpb]
  obtain ⟨hG, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hD, h9, h22, hnw⟩ := hX.down
  have h3 : 3 ≤ (R .x24).toNat := by
    have := (BitVec.lt_def).1 hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  exact hok _ _ ⟨⟨⟨g6_keep hG.1 hG.1.2.2.2.2.2.1 (Nat.le_refl _) (fun _ _ => rfl) (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hG.2⟩, h3⟩, mu, point, eqZ, eqLane, tv, beta, tk, hrest,
    dw_keep hD ⟨Nat.le_refl _, fun _ _ => rfl⟩ (fun _ _ => rfl) (by omega) rfl rfl rfl, h9, h22, hnw⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.tf_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.tf_pre

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.fi_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.fi_pre

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p732W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p732W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p752W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p752W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p772W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p772W
