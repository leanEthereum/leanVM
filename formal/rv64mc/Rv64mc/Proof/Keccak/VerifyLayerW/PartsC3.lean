/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsC3

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) on the checked branch, from the zip's arguments
  (instruction 262) to `E::sum` over the chunks' return (310): `VerifyLayerT.PartsC`'s `p524` and `p616` re-run
  with values. The zip (`p524W`) over `1600` weights and `eq_lane`'s `32` elements has `25` chunks of `64`
  (`lane_n`), and its words meet `ESumLaneW.PreF` (`laneF`); `E::sum` (`p616W`) through `ESumLaneW.SumFnT` (sealed
  in `slW`) returns `at_local` (`atLocal_lacc`).

  ## Main definitions

  * `LaneOk`, `V616`, `VChk`

  ## Main results

  * `vcore_keep`, `lane_n`, `laneF`, `slW`, `p524W`, `p616W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsC2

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

set_option hygiene false in
/-- A frame word read as before a call writing nothing of the caller's (`rd`). -/
local macro "kept0 " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact $rd:term _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **`VCore` kept** by a memory agreeing below `NEXT`, from `top` on and on the frame below the zip
    (`[top - 720, top - 560)`), `NEXT` not lower. -/
theorem vcore_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {t : Model.TState}
    {c : KeccakClaim} {R R' : Reg → Word} {k : Model.TM KeccakClaim} {mu point : List E} {v : E} {tv : List E}
    {tk : Model.TState} (h : VCore env top regs M t c R k mu point v tv tk)
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hfr : ∀ a : Word, top.toNat - 720 ≤ a.toNat → a.toNat < top.toNat - 560 → X.getMem a = M.getMem a)
    (htr : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hR : R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧ R' .x26 = R .x26 ∧ R' .x18 = R .x18 ∧ R' .x27 = R .x27 ∧
      R' .x24 = R .x24) :
    VCore env top regs X t c R' k mu point v tv tk := by
  obtain ⟨hrest, hMu, h19, h20, hPt, hPl, hv1, hv2, hE, hl, h3, hLt⟩ := h
  obtain ⟨r19, r20, r26, r18, r27, r24⟩ := hR
  refine ⟨⟨hrest.1, tr_keep hrest.2 hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hn fun b hb => ?_⟩,
    muW_keep hMu (by tn) hn fun b hb => ?_, r19 ▸ h19, r20 ▸ h20,
    r26 ▸ r18 ▸ ptW_keep hPt hn hh (hfr _ (by tn) (by tn)), hPl, ?_, ?_,
    r27 ▸ hE.keep fun b hb => hh b ?_, r24 ▸ hl, h3, r27 ▸ Nat.le_trans hLt hn⟩
  · rcases hb with hb | hb
    · exact hh b hb
    · exact htr b hb
  · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
    rcases hb with hb | hb
    · exact hh b hb
    · exact hfr b (by omega) (by omega)
  · rw [hfr _ (by tn) (by tn)]; exact hv1
  · rw [hfr _ (by tn) (by tn)]; exact hv2
  · unfold InRange at hb; unfold Env.Live at hLt
    simp only [List.length_map, Layouts.E.byteSize] at hb; omega

/-- `E::sum`'s functional precondition at the zip (`sp + 0xa0`) for `25` chunks of `64` of the weights `vs`, `eq_z`
    and `eq_lane`. -/
def LaneOk (env : Env) (top : Word) (M : MachineState) (vs zs bs : List E) : Prop :=
  ∀ r : Reg → Word, r .x2 = top + 18446744073709550896#64 → r .x10 = top + 18446744073709551056#64 →
    Field.ESumLaneW.PreF env 25 64 vs zs bs r M

/-- The values at `E::sum` over the chunks (instruction 308): `V524`'s and `LaneOk` over the claim's weights,
    `eq_z` and `eq_lane`. -/
def V616 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point lp : List E) (v : E) (tv : List E) (tk : Model.TState),
    VCore env top regs M t c R (afterT c mu point lp v tv) mu point v tv tk ∧ lp.length = 11 ∧
    MuW env M (top + 18446744073709551008#64) (Model.eqKernelRust (lp.take 6)) ∧
    MuW env M (top + 18446744073709551032#64) (Model.eqKernelRust (lp.drop 6)) ∧ tk.checked = true ∧
    LaneOk env top M c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6))

/-- The values on the checked branch from `at_local` on: `VCore`'s, `eq_z`, `eq_lane`, the transcript checked,
    `at_local`'s value `a`, and `X` of `mu`, `t` and `a` (what the registers hold). -/
def VChk (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (X : List E → List E → E → Prop) : Prop :=
  ∃ (mu point lp : List E) (v : E) (tv : List E) (tk : Model.TState) (a : E),
    VCore env top regs M t c R (afterT c mu point lp v tv) mu point v tv tk ∧ lp.length = 11 ∧
    MuW env M (top + 18446744073709551008#64) (Model.eqKernelRust (lp.take 6)) ∧
    MuW env M (top + 18446744073709551032#64) (Model.eqKernelRust (lp.drop 6)) ∧ tk.checked = true ∧
    Model.atLocalRust c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)) = some a ∧
    X mu tv a

/-- The frame below the zip, `[top - 720, top - 560)`. -/
abbrev KZ (top : Word) (b : Nat) : Prop := top.toNat - 720 ≤ b ∧ b < top.toNat - 560

/-- **The zip's stores keep** `NEXT`, the heap, the caller's frame and the frame below the zip. -/
theorem zipFK {env : Env} {M : MachineState} {top wp wl elp ee n : Word}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    FK env top (KZ top) M (ZipM M top wp wl elp ee n) := by
  unfold ZipM
  refine FK.store (FK.store (FK.store (FK.store (FK.store (FK.store (FK.store (FK.store FK.refl ?_ hlim hnx ?_)
    ?_ hlim hnx ?_) ?_ hlim hnx ?_) ?_ hlim hnx ?_) ?_ hlim hnx ?_) ?_ hlim hnx ?_) ?_ hlim hnx ?_) ?_ hlim hnx ?_
  all_goals first | decide | (intro ⟨h1, h2⟩; rw [BitVec.toNat_ofNat] at h1 h2; omega)

set_option rv_sym.heap true in
/-- **The zip's arguments with values** (instructions 262 to 307): `1600` weights and `32` elements of `eq_lane`
    give `25` chunks, and the zip at `sp + 0xa0` meets `ESumLaneW.PreF` (`LaneOk`). -/
theorem p524W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hwl : c.weights.length = 1600)
    (hok : ∀ R M, G5z env ret top regs m R M ∧ V616 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 616, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5d env ret top regs m R M ∧ V524 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 524, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h23, h25, h9, hv, hl, -, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, h15, h11, h12⟩, mu, pt, lp, v, tv, tk,
    hV, hl11, hEz, hEl, hck⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hd38 := claim_dw hC hW (c := 56#64) (by decide) (by decide)
  obtain ⟨-, -, ⟨wp, wcap, hvw, hlw⟩, -⟩ := claimAt_keep hCA hB hC (by omega) hS hT
  have hwp : M.getMem (regs .x15 + 56#64) = wp := by
    have := hvw.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.weights, BitVec.reduceAdd] using this
  have hwn : M.getMem (regs .x15 + 64#64) = 1600#64 := by
    have := hvw.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.weights, BitVec.reduceAdd, List.length_map, hwl] using this
  have h32 : (Model.eqKernelRust (lp.drop 6)).length = 32 := by rw [eqk_length _ (by simp [hl11])]; simp [hl11]
  obtain ⟨elp, hel8, hel16, hElE, hElL⟩ := muW_words hEl
  simp only [BitVec.add_assoc, BitVec.reduceAdd, h32] at hel8 hel16
  rw [hwn] at h12
  rw [hel16] at h15
  rw [hel8] at h11
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 (And.intro h15 (And.intro h11 h12)))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro ht (And.intro hmu (And.intro hez (And.intro hzl
    (And.intro hel (And.intro hV (And.intro hEz hEl)))))))))
  clear hB hv hl ht hmu hez hel hzl hV hEz hEl
  rv_symT hp stop [616] with [hlim]
  all_goals obtain ⟨hB, hv, ht, hmu, hez, hzl, hel, hV, hEz, hEl⟩ := hX.down
  on_goal 2 => exact absurd hc (by decide)
  rw [show BinOp.ult.eval 0#64 0#64 + 25#64 = 25#64 by decide]
  have hZ := memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel hel16.symm hel8.symm hwn.symm (n := 25#64)
    (by decide)
  have hF : FK env top (KZ top) M (ZipM M top (M.getMem (regs .x15 + 56#64)) 1600#64 elp (elp + 32#64 <<< 4)
      25#64) := zipFK hlim hnM
  have hn1 : (env.next M).toNat ≤ (env.next (ZipM M top (M.getMem (regs .x15 + 56#64)) 1600#64 elp
      (elp + 32#64 <<< 4) 25#64)).toNat := by rw [hF.1]
  have hV1 := vcore_keep (R' := R) hV hB hC hlim hT hn1 (fun b hb => hF.2 b (.inl hb))
    (fun a h1 h2 => hF.2 a (.inr (.inr ⟨h1, h2⟩))) (fun b hb => hF.2 b (.inr (.inl hb))) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEz1 := muW_keep hEz (by tn) hn1 fun b hb => by
    have : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    rcases hb with hb | hb
    · exact hF.2 b (.inl hb)
    · exact hF.2 b (.inr (.inr ⟨by omega, by omega⟩))
  have hEl1 := muW_keep hEl (by tn) hn1 fun b hb => by
    have : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    rcases hb with hb | hb
    · exact hF.2 b (.inl hb)
    · exact hF.2 b (.inr (.inr ⟨by omega, by omega⟩))
  refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, hZ⟩, mu, pt, lp, v, tv, tk, hV1, hl11, hEz1, hEl1, hck, ?_⟩
  intro r r2 r10
  have hzk := hZ.2.2.2.2.2.2
  obtain ⟨ezp, hez8, hez16, hEzE, hEzL⟩ := muW_words hEz
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hez8 hez16
  have h64 : (Model.eqKernelRust (lp.take 6)).length = 64 := by rw [eqk_length _ (by simp [hl11])]; simp [hl11]
  have hk := fun b (hb : b.toNat < (env.next M).toNat) => hF.2 b (.inl hb)
  refine ⟨hzk r r2 r10, ?_⟩
  rw [r10, r2]
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq]
  have hlay := env.layout
  have hW0 : EListAt M (M.getMem (regs .x15 + 56#64)) (c.weights.map Model.limbs) := hwp ▸ hvw.elems
  rw [← hwp] at hlw
  refine ⟨trivial, rfl, ?_, by rw [hwl], ?_, by rw [h32]; omega, ⟨.inl (Nat.le_trans ?_ hn1), ?_⟩, ?_, ?_⟩
  · exact hW0.keep fun b hb => hk b (by
      unfold Env.Live at hlw; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hlw hb; omega)
  · exact hElE.keep fun b hb => hk b (by
      unfold Env.Live at hElL; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hElL hb
      omega)
  · unfold Env.Live at hElL; omega
  · unfold Env.Live at hElL; have := (env.next M).isLt; omega
  · rw [hez8]
    exact hEzE.keep fun b hb => hk b (by
      unfold Env.Live at hEzL; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hEzL hb
      omega)
  · exact hez16

/-- **`E::sum` over the chunks' functional contract at its call**, sealed, from `LaneOk`. -/
theorem slW {env : Env} {p : Lprog (Op Reg) Reg} {j needZ : Nat} {top : Word} {M1 : MachineState} {vs zs bs : List E}
    (hsl : Field.ESumLaneW.SumFnT env p j needZ) (hz : LaneOk env top M1 vs zs bs) :
    HoldsT env p j needZ (CallZ top M1) (Field.ESumLaneW.PostF 25 64 vs zs bs) (Stop := AbortStop) := by
  refine Isa.TContract.mono (hsl 25 64 vs zs bs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallZ at hcp
  obtain ⟨e2, e10, eM⟩ := hcp
  subst eM
  exact hz r e2 e10

set_option rv_sym.heap true in
/-- **`E::sum` over the chunks with values** (instructions 308, 309) through `ESumLaneW.SumFnT`: `at_local`'s value
    in `a0`, `a1` (`atLocal_lacc`). -/
theorem p616W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needZ : Nat} (hnZ : 720 + needZ ≤ need)
    (hsl : Field.ESumLaneW.SumFnT env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hwl : c.weights.length = 1600)
    (hok : ∀ R M, G7 env ret top regs m R M ∧
      VChk env top regs M t c R (fun _ _ a => R .x10 = (Model.limbs a).1 ∧ R .x11 = (Model.limbs a).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5z env ret top regs m R M ∧ V616 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 616, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h10, h8, h9, ht, hv, hB, hmu, hez, hel, hz⟩, mu, pt, lp, v, tv, tk, hV, hl11, hEz, hEl, hck,
    hLn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h64 : (Model.eqKernelRust (lp.take 6)).length = 64 := by rw [eqk_length _ (by simp [hl11])]; simp [hl11]
  have h32 : (Model.eqKernelRust (lp.drop 6)).length = 32 := by rw [eqk_length _ (by simp [hl11])]; simp [hl11]
  obtain ⟨a, ha, hla⟩ := atLocal_lacc hwl h64 h32
  have hsl' := slW hsl hLn
  have hR := And.intro h2 (And.intro h10 (And.intro h8 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro ht (And.intro hmu (And.intro hez (And.intro hel
    (And.intro hV (And.intro hEz hEl))))))))
  clear hB hv ht hmu hez hel hz hsl hV hEz hEl hLn
  rv_symT hp stop [620] with [hL, hlim] using [hsl']
  · unfold CallZ; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hB, hv, ht, hmu, hez, hel, hV, hEz, hEl⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  have hmw := fun {xs : List E} {o : Nat} {a : Word} (hm : MuW env M a xs)
      (ha : a.toNat = top.toNat - o) (ho : o ≤ 720) (ho' : 24 ≤ o) =>
    muW_keep hm (by omega) hh.1 fun b hb => by
      rcases hb with hb | hb
      · exact hh.2 b hb
      · exact rd b (by omega)
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩, mu, pt, lp, v, tv, tk, a,
    vcore_keep hV hB hC hlim hT hn1 hh.2 (fun a h1 _ => rd a h1) (fun b hb => rd b (by omega))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hl11, hmw hEz (o := 608) (by tn) (by decide) (by decide),
    hmw hEl (o := 584) (by tn) (by decide) (by decide), hck, ha, ?_, ?_⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kept0 rd) (by kept0 rd) (by kept0 rd)
  · exact vec_keep3 hez hn1 (by kept0 rd) (by kept0 rd) (by kept0 rd)
  · exact vec_keep3 hel hn1 (by kept0 rd) (by kept0 rd) (by kept0 rd)
  · rg; exact (hret1_16 _ hla).1
  · rg; exact (hret1_16 _ hla).2

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.vcore_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.vcore_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.zipFK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.zipFK

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p524W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p524W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.slW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.slW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p616W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p616W
