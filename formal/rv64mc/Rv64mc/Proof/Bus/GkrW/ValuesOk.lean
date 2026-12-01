/-
  Rv64mc.Proof.Bus.GkrW.ValuesOk

  The values' first part of `verify_gkr_grand_products` with values (`GkrT.va_ok`, instructions 287 to 351): from
  the products' check passed (`GInvF`) through the second grind (of `0` bits, its `Err` refuted), `samples` and the
  shunt's first `next` over the children, to the values' loop head with the first value (`Va.VInvF`) or, where
  `multilinear_eval` fails on the first child, an error's stores (`XInvF`). The shunt's `None` with the residual
  `Ok`'s niche is refuted: before the end the step's `None` leaves the residual not the niche.

  The loop's invariant keeps the children's, the samples' and the challenges' elements below the values' block
  (`Va.Below`), which the loop's stores into the block then keep (`Va.esl_keepB`).

  ## Main definitions

  * `Va.Below`, `Va.VInvF`

  ## Main results

  * `Va.esl_keepB`, `Va.below_of`, `Va.mapM_length`, `Va.shl_le4`, `Va.esl_of_fresh`, `va_okF`
-/

import Rv64mc.Proof.Bus.GkrW.ValuesCalls
import Rv64mc.Proof.Bus.GkrT.ValuesLoop
import Rv64mc.Proof.Bus.GkrW.Tail
import Rv64mc.Proof.Multilinear.ShuntEvalW

namespace Rv64mc.Proof.Bus.GkrW.Va

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM GInv VInv TInv Blk ChOk VecOk BQ GcPre TrPost SaPre SaPost SePre SePost
  base_none chOk_hk sh4 sh43 fk_se fk00 fk_sa kp_above rd_lo rd_set hk_lo bq_base bq_slot bq_fresh bq_fresh0
  next_slot rd_qf rd_qf0 rd_fq rd_fq0 rd_q0 rd_0q next_q next_q0)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- The elements of the vector with header `h` end below `B` (or there are none): what the stores into the values'
    block, at and above `B`, keep. -/
def Below (M : MachineState) (h : Word) (xs : List E) (B : Word) : Prop :=
  xs = [] ∨ (M.getMem (h + 8#64)).toNat + 16 * xs.length ≤ B.toNat

/-- `ESl` across a memory keeping its header's two words and every word below `B`, its elements below `B`. -/
theorem esl_keepB {env : Env} {M X : MachineState} {h B : Word} {xs : List E}
    (hE : Multilinear.ShuntEvalW.ESl env M h xs) (hb : Below M h xs B)
    (h8 : X.getMem (h + 8#64) = M.getMem (h + 8#64)) (h16 : X.getMem (h + 16#64) = M.getMem (h + 16#64))
    (hnx : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < B.toNat → X.getMem b = M.getMem b) : Multilinear.ShuntEvalW.ESl env X h xs := by
  obtain ⟨⟨hlen, hel⟩, hlive⟩ := hE
  unfold Multilinear.ShuntEvalW.ESl
  rw [h8, h16]
  unfold Env.Live at hlive ⊢
  simp only [Layouts.E.byteSize] at hlive ⊢
  refine ⟨⟨hlen, ?_⟩, by omega⟩
  rcases hb with rfl | hb
  · exact ⟨hel.1, fun k hk => absurd hk (by simp)⟩
  · refine hel.keep fun b hb' => hk b ?_
    unfold InRange at hb'
    simp only [List.length_map, Layouts.E.byteSize] at hb'
    omega

/-- `Below` from the header's pointer word kept and the elements live under a `NEXT` at most `B`. -/
theorem below_of {env : Env} {M X : MachineState} {h B : Word} {xs : List E}
    (hE : Multilinear.ShuntEvalW.ESl env M h xs) (h8 : X.getMem (h + 8#64) = M.getMem (h + 8#64))
    (hB : (env.next M).toNat ≤ B.toNat) : Below X h xs B := by
  have hl := hE.2
  unfold Env.Live at hl
  simp only [Layouts.E.byteSize] at hl
  exact .inr (by rw [h8]; omega)

/-- `mapM` into `Option` keeps the length. -/
theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {vs : List β} (h : l.mapM f = some vs) :
    vs.length = l.length := by
  induction l generalizing vs with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        simp [ih hl]

/-- **The values' loop head with values** (instruction 351), `t + 1` values collected: `GkrT.VInv` with three
    children at `q`; the grind slot `0`; the residual's first word `Ok`'s niche; the children `cs` at their headers,
    the samples `y` (nonempty) at `sp + 0xe0`, the challenges `x`, the transcript at `t2`, `G` the values then the
    next layers (`VRest`), and the first `t + 1` values `vs` (each child's at `y`) in the block `x21`. -/
def VInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer q : Word)
    (n : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  VInv env ret top regs m layer 3 q n R M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64 ∧ ∃ cs x y t2 vs,
    G t regs = finR (cntR R) (VRest layer.toNat x cs y t2) ∧ TrW env t regs M t2 ∧ cs.length = 3 ∧
      (∀ j (h : j < cs.length), Multilinear.ShuntEvalW.ESl env M (q + BitVec.ofNat 64 (24 * j)) cs[j] ∧
        Below M (q + BitVec.ofNat 64 (24 * j)) cs[j] (R .x21)) ∧
      Multilinear.ShuntEvalW.ESl env M (top + 18446744073709551424#64) y ∧
      Below M (top + 18446744073709551424#64) y (R .x21) ∧ y ≠ [] ∧
      SliceArgs EListAt M (M.getMem (top + 18446744073709551288#64)) (R .x25) (x.map Model.limbs) ∧
      (x = [] ∨ (M.getMem (top + 18446744073709551288#64)).toNat + 16 * x.length ≤ (R .x21).toNat) ∧
      (cs.take (n + 1)).mapM (fun c ↦ Model.multilinearEvalRust c y) = some vs ∧
      EListAt M (R .x21) (vs.map Model.limbs)

variable {env : Env}

/-- The second grind's numerator as the code computes it: the step shifted by at most one, at most `4`. -/
theorem shl_le4 (s a : Word) (hs : s.toNat ≤ 2) : (s <<< (BinOp.ult.eval a 1#64 &&& 63#64).toNat).toNat ≤ 4 := by
  have he : (BinOp.ult.eval a 1#64 &&& 63#64).toNat ≤ 1 := by
    have h1 : (BinOp.ult.eval a 1#64).toNat ≤ 1 := by simp only [BinOp.eval]; split <;> decide
    rw [BitVec.toNat_and]
    exact le_trans Nat.and_le_left h1
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  generalize (BinOp.ult.eval a 1#64 &&& 63#64).toNat = e at he
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp only [pow_zero, pow_one] <;>
    exact le_trans (Nat.mod_le _ _) (by omega)

/-- **A fresh vector of a nonempty list** is an `ESl` at its header. -/
theorem esl_of_fresh {M' m' : MachineState} {a : Word} {xs : List E}
    (hF : Spec.Multilinear.FreshVecE env M' m' a xs) (hne : xs ≠ []) : Multilinear.ShuntEvalW.ESl env m' a xs := by
  obtain ⟨ptr, cap, hva, hfr⟩ := hF
  have ep : m'.getMem (a + 8#64) = ptr := hva.ptr_eq
  have el : m'.getMem (a + 16#64) = BitVec.ofNat 64 (xs.map Model.limbs).length := hva.len_eq
  have hle := hva.len_le
  simp only [List.length_map] at hle el
  have h0 : 0 < xs.length := List.length_pos_iff.2 hne
  refine ⟨⟨by rw [el, List.length_map], by rw [ep]; exact hva.elems⟩, ?_⟩
  rcases hfr with h | h
  · omega
  · unfold Env.Fresh at h; unfold Env.Live; rw [ep]; simp only [Layouts.E.byteSize] at h ⊢
    have := Nat.mul_le_mul_left 16 hle; omega

end Rv64mc.Proof.Bus.GkrW.Va

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM GInv VInv TInv Blk ChOk VecOk BQ GcPre TrPost SaPre SaPost SePre SePost
  base_none chOk_hk sh4 sh43 fk_se fk00 fk_sa kp_above rd_lo rd_set hk_lo bq_base bq_slot bq_fresh bq_fresh0
  next_slot rd_qf rd_qf0 rd_fq rd_fq0 rd_q0 rd_0q next_q next_q0)
open Rv64mc.Proof.Bus.GkrW.Va
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine GkrT.bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- Frame reads back to the part's entry memory, through the shunt's `next` (`f4`), the stores, `samples`
    (`f3`), `grind_check` (`f2`) and `grinding_bits` (`keep1_1`). -/
local macro "frd" : tactic => `(tactic| ((try simp (disch := decide) only [fk_se f4 hlim]) <;> rdf <;>
  try simp (disch := decide) only [fk_sa f3 hlim, fk00 f2 hlim, kp_above keep1_1 hlim]))

set_option hygiene false in
/-- A heap word below `NEXT` at the part's entry, read in the memory at the loop's head back to the entry's: the
    frame stores, the block's two (`hret5_16`), `alloc` (`keep5_2`), the shunt (`hk4`), the frame stores before it,
    then `hlo3`. -/
local macro "lo5" b:term:max hb:term:max : tactic => `(tactic| (
  have hbe : ($b).toNat < env.heapEnd.toNat := by omega
  simp (disch := decide) only [rd_lo hbe hlim]
  rw [rd_set (by rw [b8]; omega), rd_set (by omega), keep5_2 $b (.inl (by omega)),
    hk4 $b (by nxf; omega)]
  simp (disch := decide) only [rd_lo hbe hlim]
  exact hlo3 $b $hb))

-- One executor run over six calls whose sealed contracts carry values; measured, about 1.5 times its use.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The values' first part with values** (instruction 287): the second grind (of `0` bits), the samples, the
    shunt over `multilinear_eval` and its first `next`, to the values' loop (351) with the first value, or an
    error's stores (the shunt's `None` with the residual not `Ok`'s niche: the mirror fails). -/
theorem va_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needE needA needH : Nat} (hnB : 416 + needB ≤ need)
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnE : 416 + needE ≤ need) (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgbP : GrindingBits.spec env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsaP : Samples.spec env p L.samples.idx needS)
    (hse : Multilinear.ShuntEvalW.FnT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hXe : ∀ pc R M, (pc = 840 ∨ pc = 870 ∨ pc = 872) → XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hV : ∀ q R M, VInvF env ret top regs m t layer q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 702, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2r, h8, h9, hl0, h18, h19, h23, h24, hk3, hB, h30, h68, hVc, hBl, hCh⟩, h38, cs, x, tj, hG, hT, hcl,
    hcE, hsx⟩
  obtain ⟨c0, c1, c2, rfl⟩ : ∃ a b c, cs = [a, b, c] := by
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hcl
    exact ⟨c0, c1, c2, rfl⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hEnt : Ent env t top regs m := ⟨hS, h2⟩
  obtain ⟨y, t2, hy, hyl, hyp⟩ := samples_run (stepOf layer.toNat) tj
  have hgb' := hgb.of_holds hgbP
  have hgc' := gcF (ret := ret) hgc hgcP hEnt hC.tO hlim tj
  have hsa' := saF (ret := ret) hsa hsaP hS h2 hC.tO hlim hW.top_le h16 tj (2#64 - (layer &&& 1#64))
  have hse' := seF (ret := ret) hse hC.tO hlim hW.top_le h16 hW.next_ge (S := top + 18446744073709551336#64)
    (H := top + 18446744073709551384#64) 136 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (R .x20) 3 0 c0 y
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 3 ∧ R .x24 = BitVec.ofNat 64 3 <<< 4 :=
    ⟨h2r, h8, h9, h18, h19, h23, h24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have e4 := sh4 hk3
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hBl hCh)))))
  have hY := PLift.up (And.intro h38 (And.intro hG (And.intro hT (And.intro hcl (And.intro hcE hsx)))))
  clear hB h2r h8 h9 h18 h19 h23 h24 h30 h68 hVc hBl hCh h38 hG hT hcl hcE hsx
  rv_introT hR
  rv_symT hp stop [840, 870, 756, 702] with [hL, hlim] using [hgb', hgc', hsa', hse', hac, hhe]
  all_goals obtain ⟨b1, k1⟩ := base_none hX.down.1 hlim hret1_14 hret1_18 hret1_15 keep1_1
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  -- `grind_check`'s arguments: `0` bits, the transcript at `tj`
  · obtain ⟨-, -, h68, -, -, -⟩ := hX.down
    obtain ⟨-, -, hT, -, -, -⟩ := hY.down
    unfold GcPreF
    refine ⟨by unfold GcPre; exact ⟨rfl, rfl, b1⟩, ?_, trK hEnt (by omega) b1 hT.1 hT.2
      fun b hb => keep1_2 b (.inr (by rw [hsp]; omega))⟩
    simp only [Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Tactic.rf_get_x11]
    refine gbw_zero _ (shl_le4 _ _ ?_)
    rw [h68, stepW]
    unfold stepOf; split <;> omega
  · unfold GcPostF at hret2_16; exact absurd hret2_16.2.1 hc
  -- `samples`' arguments
  · obtain ⟨-, -, h68, -, -, -⟩ := hX.down
    unfold GcPostF TrPost at hret2_16
    unfold SaPreF SaPre
    refine ⟨⟨rfl, rfl, rfl, hret2_16.1.1⟩, ?_, hret2_16.2.2.1⟩
    simp only [Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Tactic.rf_get_x12]
    exact h68
  all_goals
    unfold GcPostF TrPost at hret2_16
    obtain ⟨⟨b2, f2⟩, -, -, hk2⟩ := hret2_16
    unfold SaPostF SaPost at hret3_16
    obtain ⟨⟨b3, f3, kh3, vy⟩, hy3, hk3'⟩ := hret3_16
    obtain ⟨-, h30, h68, hVc, hBl, hCh⟩ := hX.down
    obtain ⟨h38, hG, hT, -, hcE, hsx⟩ := hY.down
    have hq1 := chOk_hk (fun a _ h2 => keep1_2 a (.inl h2)) hret1_14.1 hk3 hBl hCh
    have hq2 := chOk_hk (fun a _ h2 => hk2 a h2) hret2_14.1 hk3 hq1.1 hq1.2
    have hq3 := chOk_hk kh3 hret3_14.1 hk3 hq2.1 hq2.2
    have hn3 : (env.next M).toNat ≤ (env.next m3).toNat := by
      have := hret1_14.1; have := hret2_14.1; have := hret3_14.1; omega
    have hlo3 : ∀ a : Word, a.toNat < (env.next M).toNat → m3.getMem a = M.getMem a := fun a ha => by
      have := hret1_14.1; have := hret2_14.1
      rw [hk3' a (by omega), hk2 a (by omega), keep1_2 a (.inl ha)]
    rw [stepW] at hy3
    obtain ⟨hF3, hT3⟩ := hy3 y t2 hy
    have hy0 : y ≠ [] := fun h => by
      rw [h] at hyl; unfold stepOf at hyl; split at hyl <;> simp at hyl
    have hEy := esl_of_fresh hF3 hy0
    have hG' : G t regs = finR (cntR R) (VRest layer.toNat x [c0, c1, c2] y t2) := by
      rw [hG, restL_afterChecked, hy]
  -- the shunt's arguments: the first child, the samples
  · unfold SePreF SePre
    have hle : ∀ a : Word, a.toNat < env.heapEnd.toNat → a.toNat < (env.next M).toNat →
        ((((((m3.setMem (top + 18446744073709551448#64) 18446744073709551615#64).setMem
          (top + 18446744073709551384#64) (R .x20)).setMem (top + 18446744073709551392#64)
          (R .x20 + (3#64 <<< 4 + 24#64))).setMem (top + 18446744073709551400#64)
          (top + 18446744073709551424#64)).setMem (top + 18446744073709551408#64)
          (top + 18446744073709551448#64))).getMem a = M.getMem a := fun a ha ha' => by
      simp (disch := decide) only [rd_lo ha hlim]
      exact hlo3 a ha'
    refine ⟨⟨rfl, rfl, rfl, by rdf; simp, by rdf; rfl, by rdf, by rdf, ?_, ?_, ?_, Nat.zero_le _, hk3,
      by bmf; exact b3⟩, fun _ => ?_, ?_⟩
    · rdf; exact vy.mono (by nxf; exact le_refl _)
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2
    · have hB0 := hBl.resolve_left (by decide)
      have hE := hcE 0 (by simp)
      have e8 : (R .x20 + BitVec.ofNat 64 (24 * 0) + 8#64).toNat = (R .x20).toNat + 8 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by have := hB0.2.1; omega)]; have := hB0.2.1; omega),
          toNat_add_ofNat (by have := hB0.2.1; omega)]
      have e16 : (R .x20 + BitVec.ofNat 64 (24 * 0) + 16#64).toNat = (R .x20).toNat + 16 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by have := hB0.2.1; omega)]; have := hB0.2.1; omega),
          toNat_add_ofNat (by have := hB0.2.1; omega)]
      exact Multilinear.ShuntEvalW.esl_keep hE (hle _ (by rw [e8]; have := hB0.2.1; omega)
        (by rw [e8]; have := hB0.2.1; omega)) (hle _ (by rw [e16]; have := hB0.2.1; omega)
        (by rw [e16]; have := hB0.2.1; omega)) (by nxf; omega) fun b hb => hle b (by omega) hb
    · refine Multilinear.ShuntEvalW.esl_keep hEy ?_ ?_ (by nxf; exact le_refl _) fun b hb => by
        simp (disch := decide) only [rd_lo (by have := hret3_14.2.1; omega : b.toNat < env.heapEnd.toNat) hlim]
      · rdf
      · rdf
  all_goals
    unfold SePostF SePost at hret4_16
    obtain ⟨⟨b4, f4, kh4, hnone, hsome⟩, hst4, -, hk4, hab4⟩ := hret4_16
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := by
      have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega
    have hs4 := hst4 (by decide)
    unfold SeStep at hs4
  -- `None` with the residual not `Ok`'s niche: the mirror fails
  · rcases hv : Model.multilinearEvalRust c0 y with _ | v <;> rw [hv] at hs4
    · refine hXe 870 _ _ (by simp) ⟨⟨rfl, rfl, b4⟩, ?_⟩
      rw [hG']
      simp only [VRest, List.mapM_cons, hv, finR]
      rfl
    · exact absurd (optE_some hs4.1).1 (by rw [hc_2]; decide)
  -- `None` with the residual `Ok`'s niche: refuted
  · rcases hv : Model.multilinearEvalRust c0 y with _ | v <;> rw [hv] at hs4
    · exact absurd hc hs4.2
    · exact absurd (optE_some hs4.1).1 (by rw [hc_2]; decide)
  -- `Some`: the first value stored, the loop's head
  · rcases hv : Model.multilinearEvalRust c0 y with _ | v <;> rw [hv] at hs4
    · exact absurd (optE_none hs4.1) hc_2
    obtain ⟨-, hs8, hs16⟩ := optE_some hs4.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs8 hs16
    have hcur := hsome (by decide)
    obtain ⟨b5, -⟩ := base_none b4 hlim hret5_14 hret5_19 hret5_15 keep5_1
    have hQ : (r5 .x10).toNat + 64 ≤ env.heapEnd.toNat := by
      have := hret5_14.2.1; simp only [BitVec.toNat_ofNat] at hret5_18; omega
    have hQw : (r5 .x10).toNat + 64 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    simp only [BitVec.toNat_ofNat] at hret5_18
    have hq : BQ env ret top regs m (r5 .x10) 64 m5 := ⟨b5, by omega, by omega⟩
    have hq4 := chOk_hk kh4 hret4_14.1 hk3
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1)
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2)
    have hB4 := hq4.1.resolve_left (by decide)
    have hB0 := hBl.resolve_left (by decide)
    have hn5 : (env.next m4).toNat ≤ (env.next m5).toNat := hret5_14.1
    have hn43 : (env.next m3).toNat ≤ (env.next m4).toNat := by
      have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega
    have b8 : (r5 .x10 + 8#64).toNat = (r5 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hst := stepW layer
    refine hV (R .x20) _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by omega, hk3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ⟨show _ ≤ (r5 .x10).toNat by omega, ?_, hret5_17⟩,
      show _ ≤ (r5 .x10).toNat by have := hB4.2.1; omega⟩, ?_, ?_, [c0, c1, c2], x, y, t2, [v], hG', ?_, rfl,
      ?_, ?_, ?_, hy0, ?_, ?_, by simp [hv], ?_⟩
    · refine bq_base (q := r5 .x10) (n := 64) ?_
      iterate 7 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h30
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h68
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact hVc.mono (by nxq; omega)
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact vy.mono (by nxq; omega)
    · rdq; exact hcur
    · rdq; frd; rfl
    · rdq; frd
    · rdq; frd
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).1.resolve_left (by decide)
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).2
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · rdq
    · rdq; rfl
    · rdq; rfl
    · show (r5 .x10).toNat + 64 ≤ _
      nxq; omega
    -- the grind slot, the residual's first word
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h38
    · rdq; rw [kp_above keep5_1 hlim (by decide), hs4.2]; rdf
    -- the transcript at `t2`
    · have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
      have hlay := env.layout
      refine ⟨trK (ret := ret) hEnt (by omega) ?_ hT3 (by rw [hyp]; exact hT.2) fun b hb => ?_, by rw [hyp]; exact hT.2⟩
      · refine bq_base (q := r5 .x10) (n := 64) ?_
        iterate 7 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
        refine bq_fresh hC.tO hlim 8 (by decide) ?_
        refine bq_fresh0 hC.tO hlim (by decide) ?_
        exact hq
      · repeat rw [frame_any (by decide) (by omega) (.inr hb)]
        rw [rd_set (by rw [b8]; omega), rd_set (by omega), keep5_1 b (Tactic.le_of_toNat (by rw [hsp]; omega)),
          hab4 b hb]
        repeat rw [frame_any (by decide) (by omega) (.inr hb)]
    -- the children
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      have e8 : (R .x20 + BitVec.ofNat 64 (24 * j) + 8#64).toNat = (R .x20).toNat + 24 * j + 8 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by have := hB0.2.1; omega)]; have := hB0.2.1; omega),
          toNat_add_ofNat (by have := hB0.2.1; omega)]
      have e16 : (R .x20 + BitVec.ofNat 64 (24 * j) + 16#64).toNat = (R .x20).toNat + 24 * j + 16 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by have := hB0.2.1; omega)]; have := hB0.2.1; omega),
          toNat_add_ofNat (by have := hB0.2.1; omega)]
      have hb8 : (R .x20 + BitVec.ofNat 64 (24 * j) + 8#64).toNat < (env.next M).toNat := by
        rw [e8]; have := hB0.2.1; omega
      have hb16 : (R .x20 + BitVec.ofNat 64 (24 * j) + 16#64).toNat < (env.next M).toNat := by
        rw [e16]; have := hB0.2.1; omega
      have hE := hcE j (by simpa using hj)
      refine ⟨Multilinear.ShuntEvalW.esl_keep hE ?_ ?_ (by nxq; omega) fun b hb => ?_,
        below_of hE ?_ (show _ ≤ (r5 .x10).toNat by omega)⟩
      · lo5 (R .x20 + BitVec.ofNat 64 (24 * j) + 8#64) hb8
      · lo5 (R .x20 + BitVec.ofNat 64 (24 * j) + 16#64) hb16
      · lo5 b hb
      · lo5 (R .x20 + BitVec.ofNat 64 (24 * j) + 8#64) hb8
    -- the samples
    · refine Multilinear.ShuntEvalW.esl_keep hEy ?_ ?_ (by nxq; omega) fun b hb => ?_
      · rdq; rw [kp_above keep5_1 hlim (by decide), fk_se f4 hlim (by decide) (by decide) (by decide) (by decide)]
        rdf
      · rdq; rw [kp_above keep5_1 hlim (by decide), fk_se f4 hlim (by decide) (by decide) (by decide) (by decide)]
        rdf
      · have hbe : b.toNat < env.heapEnd.toNat := by omega
        simp (disch := decide) only [rd_lo hbe hlim]
        rw [rd_set (by rw [b8]; omega), rd_set (by omega), keep5_2 b (.inl (by omega)),
          hk4 b (by nxf; omega)]
        simp (disch := decide) only [rd_lo hbe hlim]
    · refine below_of hEy ?_ (show _ ≤ (r5 .x10).toNat by omega)
      rdq; rw [kp_above keep5_1 hlim (by decide), fk_se f4 hlim (by decide) (by decide) (by decide) (by decide)]
      rdf
    -- the challenges
    · refine ⟨hsx.1, ?_⟩
      have hx := fun (Y : MachineState) (hk : HK env M Y) => EListAt.keepL (Y := Y) hsx.2 (slice_live ⟨_, hVc⟩ hsx) hk
      rdq; rw [kp_above keep5_1 hlim (by decide)]; frd
      exact hx _ fun b hb => by lo5 b hb
    · rcases slice_live ⟨_, hVc⟩ hsx with h | h
      · exact .inl (List.map_eq_nil_iff.1 h)
      · right
        rdq; rw [kp_above keep5_1 hlim (by decide)]; frd
        unfold Env.Live at h
        simp only [List.length_map, Layouts.E.byteSize] at h
        show _ ≤ (r5 .x10).toNat
        omega
    -- the first value in the block
    · have h0 : EListAt m5 (r5 .x10) ([] : List (Word × Word)) := ⟨by simp; omega, fun k hk => absurd hk (by simp)⟩
      have h1 := elist_push (a1 := r5 .x10) (a2 := r5 .x10 + 8#64)
        (l0 := MachineState.getMem m4 (top + 18446744073709551344#64))
        (l1 := MachineState.getMem m4 (top + 18446744073709551352#64)) h0 (by simp; omega) (by simp) (by rw [b8]; simp)
      have e : [] ++ [(MachineState.getMem m4 (top + 18446744073709551344#64),
          MachineState.getMem m4 (top + 18446744073709551352#64))] = [v].map Model.limbs := by
        rw [hs8, hs16]; rfl
      rw [e] at h1
      refine h1.keep fun b hb => ?_
      unfold InRange at hb
      simp only [List.length_map, List.length_singleton, Layouts.E.byteSize] at hb
      have hlay := env.layout
      repeat rw [frame_any (by decide) (by omega) (.inl (by omega))]

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.va_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.va_okF
