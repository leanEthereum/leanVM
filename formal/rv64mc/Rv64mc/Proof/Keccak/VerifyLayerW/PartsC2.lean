/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsC2

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from `eq_z` (instruction 245) to the zip's
  arguments (262): `VerifyLayerT.PartsC`'s parts re-run with values. `eq_z = eq_kernel(local[..6])` (`p490W`) and
  `eq_lane = eq_kernel(local[6..])` (`p504W`), each through `EqKernelW.FnT` (sealed in `ekW`): `eqKernelRust` of the
  second `sumcheck`'s point's first `6` and last `5` coordinates, `64` and `32` elements (`eqk_length`), at
  `sp + 0x70` and `sp + 0x88`; then `transcript.checked()` (`p514W`): unchecked, the rest is `afterLocal`
  (`afterT_unchecked`), the state `V696` at the second grind; checked, the layer check's operands loaded.

  ## Main definitions

  * `VCore`, `V504`, `V514`, `V524`, `EkS`, `EkQ`

  ## Main results

  * `eqk_length`, `ekW`, `sret_hfr`, `vcore_call`, `p490W`, `p504W`, `p514W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsC1
import Rv64mc.Proof.Multilinear.EqKernelW

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- `eq_kernel` of fewer than `64` coordinates has `2 ^ len` elements. -/
theorem eqk_length (pt : List E) (h : pt.length < 64) : (Model.eqKernelRust pt).length = 2 ^ pt.length := by
  rw [Model.eqKernelRust_eq _ h, Model.eqKernel_length]

/-- The values after `eq_z` (instruction 252): `VCore`'s, `local`, `eq_z` at `sp + 0x70`. -/
def V504 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point lp : List E) (v : E) (tv : List E) (tk : Model.TState),
    VCore env top regs M t c R (afterT c mu point lp v tv) mu point v tv tk ∧
    EListAt M (R .x22) (lp.map Model.limbs) ∧ env.Live M (R .x22) (16 * 11) ∧ lp.length = 11 ∧
    MuW env M (top + 18446744073709551008#64) (Model.eqKernelRust (lp.take 6))

/-- The values after `eq_lane` (instruction 257): `VCore`'s, `eq_z` and `eq_lane` at `sp + 0x70`, `sp + 0x88`. -/
def V514 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point lp : List E) (v : E) (tv : List E) (tk : Model.TState),
    VCore env top regs M t c R (afterT c mu point lp v tv) mu point v tv tk ∧ lp.length = 11 ∧
    MuW env M (top + 18446744073709551008#64) (Model.eqKernelRust (lp.take 6)) ∧
    MuW env M (top + 18446744073709551032#64) (Model.eqKernelRust (lp.drop 6))

/-- The values on the checked branch (instruction 262): `V514`'s, the transcript checked. -/
def V524 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point lp : List E) (v : E) (tv : List E) (tk : Model.TState),
    VCore env top regs M t c R (afterT c mu point lp v tv) mu point v tv tk ∧ lp.length = 11 ∧
    MuW env M (top + 18446744073709551008#64) (Model.eqKernelRust (lp.take 6)) ∧
    MuW env M (top + 18446744073709551032#64) (Model.eqKernelRust (lp.drop 6)) ∧ tk.checked = true

/-- `eq_kernel`'s first contract's corrected precondition, sealed. -/
@[irreducible] def EkS (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Multilinear.EqKernel.PreR env pt regs m
/-- `eq_kernel`'s first contract's postcondition, sealed. -/
@[irreducible] def EkQ (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.EqKernel.Post env pt regs m r' m'

theorem ekS {env : Env} {pt : List E} {regs : Reg → Word} {m : MachineState} :
    EkS env pt regs m ↔ Spec.Multilinear.EqKernel.PreR env pt regs m := by unfold EkS; rfl
theorem ekQ {env : Env} {pt : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    EkQ env pt regs m r' m' ↔ Spec.Multilinear.EqKernel.Post env pt regs m r' m' := by unfold EkQ; rfl

theorem ekW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.EqKernelW.FnT env p i need)
    (pt : List E) :
    HoldsT env p i need (fun regs m => Multilinear.EqKernelT.PreT env regs m ∧ EkS env pt regs m)
      (fun regs m r' m' => Multilinear.EqKernelT.PostT env regs m r' m' ∧ EkQ env pt regs m r' m')
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  unfold EkS EkQ; exact h pt

/-- A frame word outside a call's `24`-byte slot at `top - s` reads as before the call. -/
theorem sret_hfr {top c : Word} {r : Reg → Word} {M X : MachineState} {s : Nat} (h10 : r .x10 = top + c)
    (hc : c.toNat + s = 18446744073709551616) (hs : s ≤ 720) (htop : 720 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → ¬ Spec.Whir.SretOut Layouts.Vec.byteSize r M a →
      X.getMem a = M.getMem a) :
    ∀ a : Word, top.toNat - 720 ≤ a.toNat → (a.toNat < top.toNat - s ∨ top.toNat - s + 24 ≤ a.toNat) →
      X.getMem a = M.getMem a := by
  intro a h1 h2
  refine rd a h1 fun h => ?_
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat - s := by rw [BitVec.toNat_add]; omega
  unfold Spec.Whir.SretOut InRange at h
  rw [h10, e] at h
  simp only [Layouts.Vec.byteSize] at h
  omega

/-- **`VCore` across a call** from `sp` writing a `24`-byte slot at `top - s` below the value words' and `mu`'s,
    keeping the heap and the transcript. -/
theorem vcore_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {t : Model.TState}
    {c : KeccakClaim} {R R' : Reg → Word} {k : Model.TM KeccakClaim} {mu point : List E} {v : E} {tv : List E}
    {tk : Model.TState} {s : Nat} (h : VCore env top regs M t c R k mu point v tv tk)
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hs : 584 ≤ s) (hs' : s ≤ 608)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hfr : ∀ a : Word, top.toNat - 720 ≤ a.toNat → (a.toNat < top.toNat - s ∨ top.toNat - s + 24 ≤ a.toNat) →
      X.getMem a = M.getMem a)
    (htr : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hR : R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧ R' .x26 = R .x26 ∧ R' .x18 = R .x18 ∧ R' .x27 = R .x27 ∧
      R' .x24 = R .x24) :
    VCore env top regs X t c R' k mu point v tv tk := by
  obtain ⟨hrest, hMu, h19, h20, hPt, hPl, hv1, hv2, hE, hl, h3, hLt⟩ := h
  obtain ⟨r19, r20, r26, r18, r27, r24⟩ := hR
  have hsp : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  refine ⟨⟨hrest.1, tr_keep hrest.2 hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hn fun b hb => ?_⟩,
    muW_keep hMu (by tn) hn fun b hb => ?_, r19 ▸ h19, r20 ▸ h20,
    r26 ▸ r18 ▸ ptW_keep hPt hn hh (hfr _ (by omega) (.inl (by omega))), hPl, ?_, ?_,
    r27 ▸ hE.keep fun b hb => hh b ?_, r24 ▸ hl, h3, r27 ▸ Nat.le_trans hLt hn⟩
  · rcases hb with hb | hb
    · exact hh b hb
    · exact htr b hb
  · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
    rcases hb with hb | hb
    · exact hh b hb
    · exact hfr b (by omega) (by omega)
  · rw [hfr _ (by tn) (.inl (by tn))]; exact hv1
  · rw [hfr _ (by tn) (.inl (by tn))]; exact hv2
  · unfold InRange at hb; unfold Env.Live at hLt
    simp only [List.length_map, Layouts.E.byteSize] at hb; omega

set_option rv_sym.heap true in
/-- **`eq_z = eq_kernel(local[..6])` with values** (instructions 245 to 251) through `EqKernelW.FnT`: `eq_z` at
    `sp + 0x70`. -/
theorem p490W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 720 + needK ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G5b env ret top regs m R M ∧ V504 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 504, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5 env ret top regs m R M ∧ V490 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 490, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, mu, pt, lp, v, tv, tk, hV, hE, hLv, hl11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hlay := env.layout
  rw [h21] at hl
  have hsl := (local_slices hl hnM).1
  have hEk : ∀ r : Reg → Word, r .x2 = top + 18446744073709550896#64 → r .x10 = top + 18446744073709551008#64 →
      r .x11 = R .x22 → r .x12 = 6#64 → EkS env (lp.take 6) r M := fun r r2 r10 r11 r12 => by
    have e2 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
    have e10 : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    have hl6 : (lp.take 6).length = 6 := by simp [hl11]
    rw [ekS]
    refine ⟨⟨⟨.inr ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> try simp only [Layouts.Vec.byteSize]
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
    · rw [r12, List.length_map, hl6]
    · rw [r11, List.map_take]; exact Whir.EListAt.take hE 6
    · rw [r11, hl6]; unfold Env.Live at hLv ⊢; simp only [Layouts.E.byteSize]; omega
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 h21)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hV
    (And.intro hE hLv)))))))
  clear hB hv hl ht hmu hV hE hLv
  rv_symT hp stop [504] with [hL, hlim] using [ekW hek (lp.take 6)]
  · exact hEk _ (by rg) (by rg) (by rg) (by rg)
  obtain ⟨hB, hv, hl, ht, hmu, hV, hE, hLv⟩ := hX.down
  have hn1 := hret1_14.1
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (sret_frame (c := 18446744073709551008#64) (s := 608) (by rg) (by decide) (by decide)
      (by decide) (by omega) ha)) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (sret_frame
      (c := 18446744073709551008#64) (s := 608) (by rg) (by decide) (by decide) (by decide) (by omega) ha))
  have hh := heap_call hret1_14 hnM hlim fun a ha => (sret_frame (c := 18446744073709551008#64) (s := 608)
    (by rg) (by decide) (by decide) (by decide) (by omega) ha).1
  have hfr := sret_hfr (top := top) (c := 18446744073709551008#64) (s := 608) (by rg) (by decide) (by decide)
    (by omega) rd
  have hV1 := vcore_call (R' := Tactic.rf (r1 Reg.x0) (r1 Reg.x1) (top + 18446744073709550896#64) (r1 Reg.x3)
    (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (R Reg.x8) (regs Reg.x15) (r1 Reg.x10) (r1 Reg.x11) (r1 Reg.x12)
    (r1 Reg.x13) (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (R Reg.x18) (R Reg.x19) (R Reg.x20) (11#64)
    (R Reg.x22) (regs Reg.x10) (R Reg.x24) (regs Reg.x11) (R Reg.x26) (R Reg.x27) (r1 Reg.x28) (r1 Reg.x29)
    (r1 Reg.x30) (r1 Reg.x31)) hV hB hC hlim hT (by decide) (le_refl _) hh.1 hh.2 hfr
    (fun b hb => rd b (by omega) fun h => by
      have := sret_frame (top := top) (c := 18446744073709551008#64) (s := 608) (by rg) (by decide) (by decide)
        (by decide) (by omega) h
      omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hq := hret1_24
  rw [ekQ] at hq
  obtain ⟨ptr, cap, hvA, hfrA⟩ := hq
  have h64 : (Model.eqKernelRust (lp.take 6)).length = 64 := by rw [eqk_length _ (by simp [hl11])]; simp [hl11]
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, ht.mono hn1, hB1, ?_⟩, ?_, ?_⟩, mu, pt, lp, v, tv, tk,
    hV1, hE.keep fun b hb => hh.2 b ?_, Nat.le_trans hLv hh.1, hl11, ptr, cap, hvA, ?_⟩
  · rw [hfr _ (by tn) (.inl (by tn))]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551008#64) (s := 608) (by rg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · have h22 := hret1_22
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h22
    rw [h22]; decide
  · unfold InRange at hb; unfold Env.Live at hLv
    simp only [List.length_map, hl11, Layouts.E.byteSize] at hb; omega
  · have hcap := hvA.len_le
    simp only [List.length_map, h64] at hcap
    rcases hfrA with h0 | hf
    · omega
    · unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map] at hf ⊢; omega

set_option rv_sym.heap true in
/-- **`eq_lane = eq_kernel(local[6..])` with values** (instructions 252 to 256) through `EqKernelW.FnT`: `eq_lane`
    at `sp + 0x88`. -/
theorem p504W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 720 + needK ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G5c env ret top regs m R M ∧ V514 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5b env ret top regs m R M ∧ V504 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 504, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, hez, hzl⟩, mu, pt, lp, v, tv, tk, hV, hE, hLv, hl11,
    hEz⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hlay := env.layout
  rw [h21] at hl
  have hsl := (local_slices hl hnM).2
  have hEk : ∀ r : Reg → Word, r .x2 = top + 18446744073709550896#64 → r .x10 = top + 18446744073709551032#64 →
      r .x11 = R .x22 + 96#64 → r .x12 = 5#64 → EkS env (lp.drop 6) r M := fun r r2 r10 r11 r12 => by
    have e2 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
    have e10 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have hl5 : (lp.drop 6).length = 5 := by simp [hl11]
    have hLv' := hLv
    unfold Env.Live at hLv'
    have := (env.next M).isLt
    have e96 : (R .x22 + 96#64).toNat = (R .x22).toNat + 96 := toNat_add_ofNat (by omega)
    rw [ekS]
    refine ⟨⟨⟨.inr ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> try simp only [Layouts.Vec.byteSize]
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
    · rw [r12, List.length_map, hl5]
    · rw [r11, List.map_drop]; exact Multilinear.OwnSliceT.EListAt.drop hE 6
    · rw [r11, hl5]; unfold Env.Live; rw [e96]; simp only [Layouts.E.byteSize]; omega
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 h21)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hez
    (And.intro hzl (And.intro hV hEz))))))))
  clear hB hv hl ht hmu hez hzl hV hEz
  rv_symT hp stop [514] with [hL, hlim] using [ekW hek (lp.drop 6)]
  · exact hEk _ (by rg) (by rg) (by rg) (by rg)
  obtain ⟨hB, hv, hl, ht, hmu, hez, hzl, hV, hEz⟩ := hX.down
  have hn1 := hret1_14.1
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (sret_frame (c := 18446744073709551032#64) (s := 584) (by rg) (by decide) (by decide)
      (by decide) (by omega) ha)) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (sret_frame
      (c := 18446744073709551032#64) (s := 584) (by rg) (by decide) (by decide) (by decide) (by omega) ha))
  have hh := heap_call hret1_14 hnM hlim fun a ha => (sret_frame (c := 18446744073709551032#64) (s := 584)
    (by rg) (by decide) (by decide) (by decide) (by omega) ha).1
  have hfr := sret_hfr (top := top) (c := 18446744073709551032#64) (s := 584) (by rg) (by decide) (by decide)
    (by omega) rd
  have hV1 := vcore_call (R' := Tactic.rf (r1 Reg.x0) (r1 Reg.x1) (top + 18446744073709550896#64) (r1 Reg.x3)
    (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (R Reg.x8) (regs Reg.x15) (r1 Reg.x10) (r1 Reg.x11) (r1 Reg.x12)
    (r1 Reg.x13) (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (R Reg.x18) (R Reg.x19) (R Reg.x20) (11#64)
    (R Reg.x22) (regs Reg.x10) (R Reg.x24) (regs Reg.x11) (R Reg.x26) (R Reg.x27) (r1 Reg.x28) (r1 Reg.x29)
    (r1 Reg.x30) (r1 Reg.x31)) hV hB hC hlim hT (le_refl _) (by decide) hh.1 hh.2 hfr
    (fun b hb => rd b (by omega) fun h => by
      have := sret_frame (top := top) (c := 18446744073709551032#64) (s := 584) (by rg) (by decide) (by decide)
        (by decide) (by omega) h
      omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hq := hret1_24
  rw [ekQ] at hq
  obtain ⟨ptr, cap, hvA, hfrA⟩ := hq
  have h32 : (Model.eqKernelRust (lp.drop 6)).length = 32 := by rw [eqk_length _ (by simp [hl11])]; simp [hl11]
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, ht.mono hn1, hB1, ?_⟩, ⟨?_, ?_⟩, ?_⟩, mu, pt, lp, v,
    tv, tk, hV1, hl11, muW_keep hEz (by tn) hh.1 fun b hb => ?_, ptr, cap, hvA, ?_⟩
  · rw [hfr _ (by tn) (.inl (by tn))]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551032#64) (s := 584) (by rg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · exact vec_keep_call 608 hez hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551032#64) (s := 584) (by rg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · rw [hfr _ (by tn) (.inl (by tn))]; exact hzl
  · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · have : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    rcases hb with hb | hb
    · exact hh.2 b hb
    · exact hfr b (by omega) (.inl (by omega))
  · have hcap := hvA.len_le
    simp only [List.length_map, h32] at hcap
    rcases hfrA with h0 | hf
    · omega
    · unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map] at hf ⊢; omega

set_option rv_sym.heap true in
/-- **`transcript.checked()` with values** (instruction 257): unchecked, to the second grind (348) with the rest
    `afterLocal` (`afterT_unchecked`); checked, `eq_lane`'s header and the weights' length loaded (262). -/
theorem p514W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hun : ∀ R M, G6 env ret top regs m R M ∧ V696 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G5d env ret top regs m R M ∧ V524 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 524, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5c env ret top regs m R M ∧ V514 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, mu, pt, lp, v, tv, tk, hV, hl11, hEz,
    hEl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT := hB.2.1.2.1
  have hlT := hwT.lt
  have hd40 := claim_dw hC hW (c := 64#64) (by decide) (by decide)
  have hck := hV.1.2.checked
  have e352 : regs .x11 + BitVec.ofNat 64 Layouts.Transcript.checked = regs .x11 + 352#64 := rfl
  rw [e352] at hck
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hez
    (And.intro hel (And.intro hV (And.intro hEz hEl)))))))))
  clear hB hv hl ht hmu hez hel hV hEz hEl
  rv_symT hp stop [696, 524] with [hlim]
  all_goals obtain ⟨hB, hv, hl, ht, hmu, hez, hel, hV, hEz, hEl⟩ := hX.down
  · have hf : tk.checked = false := by rw [← checked_byte, ← hck]; exact hc
    obtain ⟨hrest, hMu, -, -, hPt, hPl, -, -, hEt, h24, h3, hLt⟩ := hV
    exact hun _ _ ⟨⟨rfl, rfl, rfl, ht, hv, hB, hmu, hez, hel⟩, mu, pt, lp, tv, tk,
      ⟨hrest.1.trans (afterT_unchecked hf), hrest.2⟩, hMu, hPt, hPl, hEt, h24, h3, hEz, hEl, hl11, hLt⟩
  · have hck' : tk.checked = true := by
      cases h : tk.checked
      · exact absurd (by rw [hck, h]; rfl) hc
      · rfl
    exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hv, hl, h21, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, rfl, rfl, rfl⟩, mu, pt, lp,
      v, tv, tk, hV, hl11, hEz, hEl, hck'⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.eqk_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.eqk_length

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.ekS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.ekS

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.ekQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.ekQ

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.ekW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.ekW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.sret_hfr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.sret_hfr

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.vcore_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.vcore_call

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p490W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p490W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p504W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p504W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p514W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p514W
