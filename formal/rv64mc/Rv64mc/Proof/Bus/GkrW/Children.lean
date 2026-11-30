/-
  Rv64mc.Proof.Bus.GkrW.Children

  The layer's children of `verify_gkr_grand_products` with values (`GkrT.Children`'s instructions 123 to 202): the
  shunt over `next_scalars` set up, its first `next` (`c1_okF`), the collecting loop (`ch_loopF`, `k` children read;
  the push of one, `ch_pushF`), to the end of collecting (`DInvF`, `GkrW.DDefs`). Each `next` is one step of the
  mirror's `nextScalars (1 << step)` (`ShuntScalarsW.FnT`), so `G`, the rest of the run, is `chRest` of the children
  still to read; a `None` from a range not exhausted is a failed child, the residual set and the mirror failing.

  ## Main definitions

  * `CInvF`

  ## Main results

  * `c1_okF`, `ch_pushF`, `ch_loopF`
-/

import Rv64mc.Proof.Bus.GkrW.ChildCalls
import Rv64mc.Proof.Bus.GkrW.Head

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT
open Rv64mc.Proof.Multilinear.ShuntEvalW (ESl)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)
open Rv64mc.Proof.Bus.GkrW.Ch

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- A store's address below `top` (frame) or in a block below the heap's end, `+ 8`, at most `top`. -/
local macro "abv" : tactic => `(tactic| first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | omega)

/-- **The children's loop head with values and its ghosts** (instruction 181), `k` read: `GkrT.CInv`, the grind
    slot `sp + 0x38` still `0`, the residual's first word (`sp + 0xf8`) `Ok`'s niche; the combiner `cb` (its limbs
    at `sp + 0x50` and in `x22`), the claim `cl` (its limbs at `sp + 0x48`, `sp + 0x40`), the challenges `x`
    (pointer `x21`, length `x25`; empty, or live and apart from the headers' block), the children read `cs` (`k` of
    them, `ChF` at the buffer `x24`), the transcript at `tk`, and `G` the rest of the run from the `3 - k` children
    still to read on (`chRest`). -/
def CInvG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (k : Nat) (cb cl : E) (x : List E) (cs : List (List E)) (tk : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  CInv env ret top regs m layer k R M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64 ∧ cs.length = k ∧
    G t regs = finR (cntR R) (RestL layer.toNat (chRest layer.toNat cb cl x (3 - k) cs) tk) ∧
    TrW env t regs M tk ∧ ChF env M (R .x24) cs ∧
    M.getMem (top + 18446744073709551280#64) = (Model.limbs cb).1 ∧ R .x22 = (Model.limbs cb).2 ∧
    M.getMem (top + 18446744073709551272#64) = (Model.limbs cl).1 ∧
    M.getMem (top + 18446744073709551264#64) = (Model.limbs cl).2 ∧
    SliceArgs EListAt M (R .x21) (R .x25) (x.map Model.limbs) ∧
    (x = [] ∨ env.Live M (R .x21) (Layouts.E.byteSize * x.length) ∧
      Apart (R .x21) (Layouts.E.byteSize * x.length) (R .x24) 96)

/-- **The children's loop head with values** (instruction 181), `k` read: `CInvG` for some ghosts. -/
def CInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ cb cl x cs tk, CInvG env ret top regs m t layer k cb cl x cs tk R M

namespace Ch

variable {env : Env} {m : MachineState}

/-- The challenges of `SInvF`: empty, or live. -/
theorem x_live {M : MachineState} {c q l : Word} {x : List E} (hV : VecOk env M c q l) (hW : VecW env m M c q l x) :
    x = [] ∨ env.Live M q (Layouts.E.byteSize * x.length) := by
  obtain ⟨⟨hl, hE⟩, -⟩ := hW
  obtain ⟨hb, hle, -⟩ := hV
  have hlt := hE.1
  simp only [Layouts.E.byteSize, List.length_map] at hlt
  have e : l.toNat = x.length := by rw [hl, BitVec.toNat_ofNat, List.length_map]; omega
  rcases hb with h0 | ⟨-, h2, -⟩
  · left; apply List.eq_nil_of_length_eq_zero; omega
  · right; unfold Env.Live at h2 ⊢; simp only [Layouts.E.byteSize]; omega

/-- **The challenges kept** by a memory keeping every word below `NEXT` but a block above them. -/
theorem x_keep {X Y : MachineState} {q lo : Word} {n : Nat} {x : List E}
    (hE : EListAt X q (x.map Model.limbs))
    (hL : x = [] ∨ q.toNat + Layouts.E.byteSize * x.length ≤ (env.next X).toNat)
    (hk : HKx env X Y lo n)
    (hlo : x = [] ∨ q.toNat + Layouts.E.byteSize * x.length ≤ lo.toNat ∨ lo.toNat + n ≤ q.toNat) :
    EListAt Y q (x.map Model.limbs) := by
  rcases hL with rfl | hL
  · exact ⟨hE.1, fun k hk => absurd hk (by simp)⟩
  · refine hE.keep fun b hb => ?_
    unfold InRange at hb
    simp only [List.length_map] at hb
    rcases hlo with rfl | hlo
    · simp at hb; omega
    · exact hk b (by omega) fun hr => by unfold InRange at hr; omega

end Ch

-- The shunt's and `alloc`'s calls with the stores between, and their closing, exceed the default.
set_option maxHeartbeats 323000 in
set_option rv_sym.heap true in
/-- **The shunt set up, its first `next` with values**: from `sumcheck`'s `Ok` (instruction 123) to the end of
    collecting with no child (202, the first child failed), the children's loop with the first one (181), or
    `alloc`'s abort. -/
theorem c1_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA needH : Nat} (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need)
    (hss : ShuntScalarsW.FnT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hE : Ent env t top regs m) (layer : Word)
    (hD : ∀ R M, DInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩)
    (hL1 : ∀ R M, CInvF env ret top regs m t layer 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, hB, h30, h68, hV⟩, h38, cb, cl, x, tj, hG, ⟨hT, hpf⟩, hcb1, hcb2, hcl1,
    hcl2, hx⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hss' := ssF (ret := ret) hss hE hC.tO hlim hW.top_le h16 (S := top + 18446744073709551464#64)
    (H := top + 18446744073709551384#64) 264 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (.inr (by omega)) tj (2#64 - (layer &&& 1#64))
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 := ⟨h2, h8, h9, h18, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hxl := x_live hV hx
  have hGc := hG
  rw [chRest_three, chRest_succ, ← cntW_eq layer] at hGc
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro h38 (And.intro hGc
    (And.intro hT (And.intro hcb1 (And.intro hcl1 (And.intro hcl2 (And.intro hx hxl)))))))))))
  clear hB h2 h8 h9 h18 h19 h30 h68 hV h38 hG hGc hT hcb1 hcl1 hcl2 hx hxl hss hal
  rv_introT hR
  rv_symT hp stop [362, 404] with [hL, hlim] using [hss', hac, hhe]
  all_goals have hlay := env.layout
  all_goals have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  -- the shunt's call
  · obtain ⟨hB, -, h68, -, -, -, hT, -, -, -, -, -⟩ := hX.down
    unfold SsPreF SsPre
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, by rdf, ?_⟩, trK (ret := ret) hE (by omega) ?_ hT hpf ?_, by rdf; exact h68⟩
    · bmf; exact hB
    · bmf; exact hB
    · repeat (refine ak_snoc ?_ (by abv))
      exact AK.refl
  -- the first child failed: the end of collecting with none
  · unfold SsPostF SsPost at hret1_16
    obtain ⟨⟨b1, f1, -, -, -, -⟩, hq1, -, -⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, h38, hGc, -, -, -, -, -, -⟩ := hX.down
    have g1 := hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq1
    have hq := hq1 (by rdf; decide)
    rcases hrun : (Model.TM.nextScalars (1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat).toNat).run tj with
      _ | ⟨xs, t'⟩
    · rw [hrun] at hq
      refine hD _ _ ⟨0, ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨?_, ?_, ?_, ?_⟩, .inl rfl,
        fun j hj => absurd hj (by omega)⟩, ?_, .inr ⟨?_, ?_⟩⟩
      · bmf; exact b1
      · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h30
      · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h68
      · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
        refine hV.mono ?_
        nxf
        simp (disch := decide) only [next_slot hlim] at g1
        exact g1
      · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h38
      · rdf; exact hq.2
      · rw [hGc, hrun]; rfl
    · rw [hrun] at hq
      exact absurd hc (fresh_ne hq.1)
  -- the first child read: the loop's head with one
  · unfold SsPostF SsPost at hret1_16
    obtain ⟨⟨b1, f1, -, -, a2, v1⟩, hq1, -, hk1⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, h38, hGc, hT, hcb1, hcl1, hcl2, hx, hxl⟩ := hX.down
    obtain ⟨b2, -⟩ := base_none b1 hlim hret2_14 hret2_19 hret2_15 keep2_1
    simp only [BitVec.toNat_ofNat] at hret2_18
    have g1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at g1
    have gm1 := b1.1.1.1
    have g2 := hret2_14.1
    have hQ : (r2 .x10).toNat + 96 ≤ env.heapEnd.toNat := by have := hret2_14.2.1; omega
    have hQw : (r2 .x10).toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    have hq : BQ env ret top regs m (r2 .x10) 96 m2 := ⟨b2, by omega, by omega⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at a2 v1 hq1
    have hq' := hq1 (by rdf; decide)
    rcases hrun : (Model.TM.nextScalars (1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat).toNat).run tj with
      _ | ⟨xs, t'⟩
    · rw [hrun] at hq'; exact absurd hq'.1 hc_1
    rw [hrun] at hq'
    obtain ⟨hF, hT1, hres⟩ := hq'
    have hlen := nextScalars_length _ hrun
    rw [cntW_eq] at hlen
    have hne : xs ≠ [] := fun h => by
      rw [h] at hlen
      have : 1 ≤ 1 <<< stepOf layer.toNat := by unfold stepOf; split <;> decide
      simp at hlen; omega
    obtain ⟨hES, hFr, -⟩ := esl_of_fresh hF hne
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hES hFr
    have hk2 : HK env m1 m2 := hk_frame b1 hret2_14 (fun _ h => h.elim) hlim
    have hx0 : x = [] ∨ (R .x21).toNat + Layouts.E.byteSize * x.length ≤ (env.next M).toNat := by
      rcases hxl with h | h
      · exact .inl h
      · exact .inr h
    have hpf' : t'.proof = t.proof := (nextScalars_proof' hrun).trans hpf
    refine hL1 _ _ ⟨cb, cl, x, [xs], t', ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, le_refl _, by omega,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨Nat.le_trans gm1 hret2_16, ?_, hret2_17⟩, ?_⟩, ?_, ?_, rfl, ?_,
      ⟨?_, hpf'⟩, ?_, ?_, hcb2, ?_, ?_, ⟨hx.1.1, ?_⟩, ?_⟩
    · refine bq_base (q := r2 .x10) (n := 96) ?_
      iterate 8 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 16 (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h30
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h68
    · show VecOk env _ (MachineState.getMem _ (top + 18446744073709551296#64)) (R .x21) (R .x25)
      rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss (c := 18446744073709551296#64) f1 hlim (by decide)
        (by decide) (by decide) (by decide) (by decide)]; rdf
      exact hV.mono (by nxq; omega)
    · rdq
    · rdq; rfl
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [a2 (by rdf; decide)]; rdf; decide
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · show (r2 .x10).toNat + 96 ≤ _
      nxq; omega
    · show ChOk env _ (r2 .x10) 1
      intro j hj
      obtain rfl : j = 0 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
      rdq
      exact (v1 hc_1).mono (by nxq; omega)
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h38
    · rdq; rw [kp_above keep2_1 hlim (by decide), hres]; rdf
    · rw [hGc, hrun]; rfl
    · refine trK (ret := ret) hE (by omega) ?_ hT1 hpf' ?_
      · refine bq_base (q := r2 .x10) (n := 96) ?_
        iterate 8 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
        refine bq_fresh hC.tO hlim 16 (by decide) ?_
        refine bq_fresh hC.tO hlim 8 (by decide) ?_
        refine bq_fresh0 hC.tO hlim (by decide) ?_
        exact hq
      · repeat (refine ak_snoc ?_ (by abv))
        exact fun b hb => keep2_1 b (Tactic.le_of_toNat (by rw [hsp]; omega))
    · simp only [Tactic.rf]
      refine chF_snoc (X := m2) (cs := []) (v1 := MachineState.getMem m1 (top + 18446744073709551472#64))
        (v2 := MachineState.getMem m1 (top + 18446744073709551480#64)) (fun j hj => absurd hj (by simp)) ?_
        hq.2.2 (by simp) ?_ ?_ ⟨hES.1, EListAt.keepL hES.2 (.inr ?_) hk2⟩ ?_ ?_ (by nxq; omega)
      · simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero]
        repeat (refine hkx_snoc ?_ ?_)
        · exact HKx.refl
        all_goals
          first
            | exact .inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            | exact .inr ⟨by first | omega | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                by first | omega | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)⟩
      · simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero]
        rdq
      · simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero]
        rdq
      · have := hFr.2; unfold Env.Live; simp only [List.length_map] at this ⊢; omega
      · have := hFr.2; unfold Env.Live; simp only [Layouts.E.byteSize] at this ⊢; omega
      · have := hFr.2; unfold Apart; omega
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact hcb1
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact hcl1
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact hcl2
    · simp only [Tactic.rf]
      have hlo : x = [] ∨ (R .x21).toNat + Layouts.E.byteSize * x.length ≤ (r2 .x10).toNat ∨
          (r2 .x10).toNat + 96 ≤ (R .x21).toNat := hx0.imp_right fun h => .inl (by omega)
      refine x_keep (env := env) (X := m2) (lo := r2 .x10) (n := 96) ?_ ?_ ?_ hlo
      · refine x_keep (env := env) (X := m1) (lo := r2 .x10) (n := 96) ?_ (hx0.imp_right fun h => by omega)
          (HKx.of_hk hk2) hlo
        refine x_keep (env := env) (lo := r2 .x10) (n := 96) ?_ ?_ (HKx.of_hk hk1) hlo
        · refine x_keep hx.1.2 hx0 (lo := r2 .x10) (n := 96) ?_ hlo
          repeat (refine hkx_snoc ?_ ?_)
          · exact HKx.refl
          all_goals
            exact .inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        · exact hx0.imp_right fun h => by nxf; exact h
      · exact hx0.imp_right fun h => by omega
      · repeat (refine hkx_snoc ?_ ?_)
        · exact HKx.refl
        all_goals
          first
            | exact .inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            | exact .inr ⟨by first | omega | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                by first | omega | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)⟩
    · simp only [Tactic.rf]
      rcases hx0 with h | h
      · exact .inl h
      · exact .inr ⟨by unfold Env.Live; nxq; omega, by unfold Apart; omega⟩

set_option hygiene false in
/-- Reads in the frame through stores into the frame and into the block at offsets `24 k + o` (`hk`, `hQ`). -/
local macro "rdk" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := first | decide | (clear * - hk; omega)) only [MachineState.getMem_setMem_eq,
    Transcript.getMem_setMem_off, rd_qf hQ hlim, rd_qf0 hQ hlim]))

set_option rv_sym.heap true in
/-- **A child's header pushed with values** (instruction 171), after the shunt's `next` returned `Some` with `k`
    read: the three header words into the buffer at `24 k`, the length, back to the loop's head with `k + 1` and
    the child appended. -/
theorem ch_pushF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hE : Ent env t top regs m)
    (layer : Word) (k : Nat) (hk : k < 3) {cb cl : E} {x : List E} {cs : List (List E)} {tk : Model.TState}
    {R0 : Reg → Word} {M0 : MachineState} (hI : CInvG env ret top regs m t layer k cb cl x cs tk R0 M0)
    {m1 : MachineState} {r r' : Reg → Word}
    (hpost : Ch.SsPostF env ret top regs m tk (2#64 - (layer &&& 1#64)) (top + 18446744073709551488#64)
      (top + 18446744073709551336#64) r M0 r' m1)
    (hS : m1.getMem (top + 18446744073709551488#64) ≠ 18446744073709551615#64)
    (hnx : (env.next M0).toNat ≤ (env.next m1).toNat)
    (hih : ∀ R M, CInvF env ret top regs m t layer (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩) :
    ∀ R1 : Reg → Word, R1 .x2 = top + 18446744073709551200#64 ∧ R1 .x8 = regs .x10 ∧ R1 .x9 = layer ∧
      R1 .x18 = regs .x12 ∧ R1 .x19 = 18446744073709551615#64 ∧ R1 .x20 = BitVec.ofNat 64 (24 * k) ∧
      R1 .x21 = R0 .x21 ∧ R1 .x22 = R0 .x22 ∧ R1 .x23 = BitVec.ofNat 64 k ∧ R1 .x24 = R0 .x24 ∧
      R1 .x25 = R0 .x25 ∧ R1 .x26 = R0 .x26 ∧ R1 .x27 = R0 .x27 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 342, ret, top⟩ :: rest, R1, m1⟩ := by
  intro R1 hR
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hlay := env.layout
  unfold Ch.SsPostF SsPost at hpost
  obtain ⟨⟨b1, f1, k1, -, a2, v1⟩, hq1, -, hk1⟩ := hpost
  obtain ⟨hCI, h38, hres0, hcsl, hG, ⟨hT, hpf⟩, hch, hcb1, hcb2, hcl1, hcl2, hx, hxl⟩ := hI
  have hs2 := hCI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs3 := hCI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq1
  rw [hs2, hs3] at hq1
  have hsk : BitVec.ofNat 64 k < 3#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hq' := hq1 hsk
  rcases hrun : (Model.TM.nextScalars (1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat).toNat).run tk with
    _ | ⟨xs, t'⟩
  · rw [hrun] at hq'; exact absurd hq'.1 hS
  rw [hrun] at hq'
  obtain ⟨hF, hT1, hres⟩ := hq'
  have hlen := nextScalars_length _ hrun
  rw [cntW_eq] at hlen
  have hne : xs ≠ [] := fun h => by
    rw [h] at hlen
    have : 1 ≤ 1 <<< stepOf layer.toNat := by unfold stepOf; split <;> decide
    simp at hlen; omega
  obtain ⟨hES, hFr, -⟩ := esl_of_fresh hF hne
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hES hFr
  have hpf' : t'.proof = t.proof := (nextScalars_proof' hrun).trans hpf
  have hG' : G t regs = finR (cntR R0)
      (RestL layer.toNat (chRest layer.toNat cb cl x (3 - (k + 1)) (cs ++ [xs])) t') := by
    rw [hG, show 3 - k = (2 - k) + 1 by omega, chRest_succ, ← cntW_eq layer, hrun,
      show 3 - (k + 1) = 2 - k by omega]
  have hc0 := b1.1.2.1
  have hn0 := b1.1.1.1
  have hs00 := b1.1.2.2.1
  have hnM := b1.1.1.2.1
  have hQa : 268435456 ≤ (R0 .x24).toNat := by
    have := hW.next_ge; have := hCI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1; omega
  have hQb : (R0 .x24).toNat + 96 ≤ env.heapEnd.toNat := by
    have := hCI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1; have := hCI.2.2.2.2.2.2.2.2.2.2.1.1.1.1.2.1; omega
  have hQc : (R0 .x24).toNat % 8 = 0 := hCI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hxk : (R0 .x24 + BitVec.ofNat 64 (24 * k)).toNat = (R0 .x24).toNat + 24 * k := by
    have := env.heapEnd.isLt; rw [toNat_add_ofNat (by omega)]
  have hX := PLift.up (And.intro hCI (And.intro b1 (And.intro f1 (And.intro k1 (And.intro a2 v1)))))
  have hY := PLift.up (And.intro h38 (And.intro hres0 (And.intro hres (And.intro hcsl (And.intro hG' (And.intro hT1
    (And.intro hch (And.intro hcb1 (And.intro hcb2 (And.intro hcl1 (And.intro hcl2 (And.intro hx (And.intro hxl
    (And.intro hES (And.intro hFr hk1)))))))))))))))
  clear hCI b1 f1 k1 a2 v1 h38 hres0 hres hcsl hG hG' hT hT1 hch hcb1 hcb2 hcl1 hcl2 hx hxl hES hFr hk1 hq1 hrun hF
  rv_introT hR
  rv_symT hp stop [362] through [342] with [hlim]
  · have := hW.heapEnd_le; rw [inWindow_iff]; left; rw [toNat_add_ofNat (by omega), hxk]; omega
  · have := hW.heapEnd_le; rw [inWindow_iff]; left; rw [toNat_add_ofNat (by omega), hxk]; omega
  obtain ⟨⟨-, -, -, hl0, -, -, -, -, -, -, ⟨-, h30, h68, hV⟩, he0, he8, hs0, hs1, hs2, hs3, hs4, hBlk, hCh⟩, b1, f1,
    k1, a2, v1⟩ := hX.down
  obtain ⟨h38, hres0, hres, hcsl, hG', hT1, hch, hcb1, hcb2, hcl1, hcl2, hx, hxl, hES, hFr, hk1⟩ := hY.down
  have hQ : (R0 .x24).toNat + 96 ≤ env.heapEnd.toNat := hQb
  have hQw : (R0 .x24).toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at a2 ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at v1
  have hq : BQ env ret top regs m (R0 .x24) 96 m1 := ⟨b1, hBlk.1, by have := hBlk.2.1; omega⟩
  have e24 : BitVec.ofNat 64 (24 * k + 24) = BitVec.ofNat 64 (24 * (k + 1)) := by
    rw [show 24 * k + 24 = 24 * (k + 1) by omega]
  have hn1 : (env.next M0).toNat ≤ (env.next m1).toNat := hnx
  refine hih _ _ ⟨cb, cl, x, cs ++ [xs], t', ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, e24, by omega, by omega,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hBlk.1, ?_, hBlk.2.2⟩, ?_⟩, ?_, ?_, by simp [hcsl], hG',
    ⟨?_, hpf'⟩, ?_, ?_, hcb2, ?_, ?_, ⟨hx.1, ?_⟩, ?_⟩
  · refine bq_base (q := R0 .x24) (n := 96) ?_
    refine bq_slot hC.tO hlim (by decide) (by decide) ?_
    refine bq_fresh hC.tO hlim (24 * k) (by omega) ?_
    refine bq_fresh hC.tO hlim (24 * k + 8) (by omega) ?_
    refine bq_fresh hC.tO hlim (24 * k + 16) (by omega) ?_
    exact hq
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68
  · show VecOk env _ (MachineState.getMem _ (top + 18446744073709551296#64)) (R0 .x21) (R0 .x25)
    rdk; rw [fk_ss (c := 18446744073709551296#64) f1 hlim (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact hV.mono (by rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega),
      next_q hQ (by omega)]; omega)
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he0
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he8
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs1
  · rdk; rw [a2 (by rw [hs2, hs3]; exact hsk), hs2, BitVec.ofNat_add_ofNat]
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs3
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs4
  · show (R0 .x24).toNat + 96 ≤ _
    rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega), next_q hQ (by omega)]
    have := hBlk.2.1; omega
  · show ChOk env _ (R0 .x24) (k + 1)
    refine chOk_push hQ hlim (by decide) hk (hCh.keep (fun j hj o ho h8 => k1 _ ?_ ?_) hnx) (v1 hS)
    · rw [toNat_add_ofNat (by omega)]; have := hBlk.1; omega
    · rw [toNat_add_ofNat (by omega)]; have := hBlk.2.1; omega
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h38
  · rdk; rw [hres]; exact hres0
  · refine trK (ret := ret) hE (by omega) ?_ hT1 hpf' ?_
    · refine bq_base (q := R0 .x24) (n := 96) ?_
      refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim (24 * k) (by omega) ?_
      refine bq_fresh hC.tO hlim (24 * k + 8) (by omega) ?_
      refine bq_fresh hC.tO hlim (24 * k + 16) (by omega) ?_
      exact hq
    · repeat (refine Ch.ak_snoc ?_ (by abv))
      exact Ch.AK.refl
  · have hch1 : Ch.ChF env m1 (R0 .x24) cs := Ch.chF_hkx (lo := R0 .x24 + 96#64) (n := 0) hch
      (Ch.HKx.of_hk hk1) (by have := hBlk.2.1; omega) (by omega)
      ⟨by rw [toNat_add_ofNat (k := 96) (by omega)]; omega, by rw [toNat_add_ofNat (k := 96) (by omega)]; omega⟩
      (le_of_eq (by rw [toNat_add_ofNat (k := 96) (by omega)])) hnx
    simp only [Tactic.rf]
    refine Ch.chF_snoc (X := m1) (v1 := MachineState.getMem m1 (top + 18446744073709551496#64))
      (v2 := MachineState.getMem m1 (top + 18446744073709551504#64)) hch1 ?_ (by have := hBlk.2.1; omega)
      (by omega) ?_ ?_ hES hFr.2 (by unfold Apart; have := hFr.1; have := hBlk.2.1; omega)
      (Nat.le_of_eq (by rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega),
        next_q hQ (by omega)]))
    · rw [hcsl]
      repeat (refine Ch.hkx_snoc ?_ ?_)
      · exact Ch.HKx.refl
      all_goals first
        | exact .inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        | exact .inr ⟨by rw [hxk], by rw [hxk]; omega⟩
        | exact .inr ⟨by rw [hxk, toNat_add_ofNat (by omega)]; omega,
            by rw [hxk, toNat_add_ofNat (by omega)]; omega⟩
    · rw [hcsl]; simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rw [rd_fq hQ hlim (by omega) (by decide), rd_qq hQw (by omega) (by omega) (by omega),
        MachineState.getMem_setMem_eq]
    · rw [hcsl]; simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rw [rd_fq hQ hlim (by omega) (by decide), rd_qq hQw (by omega) (by omega) (by omega),
        rd_qq hQw (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq]
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcb1
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcl1
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcl2
  · have hL0 : x = [] ∨ (R0 .x21).toNat + Layouts.E.byteSize * x.length ≤ (env.next M0).toNat :=
      hxl.imp_right fun h => h.1
    have hlo0 : x = [] ∨ (R0 .x21).toNat + Layouts.E.byteSize * x.length ≤ (R0 .x24).toNat ∨
        (R0 .x24).toNat + 0 ≤ (R0 .x21).toNat := hxl.imp_right fun h => by
      have := h.2; unfold Apart at this; omega
    have hlo1 : x = [] ∨ (R0 .x21).toNat + Layouts.E.byteSize * x.length ≤
        (R0 .x24 + BitVec.ofNat 64 (24 * k)).toNat ∨ (R0 .x24 + BitVec.ofNat 64 (24 * k)).toNat + 24 ≤
        (R0 .x21).toNat := hxl.imp_right fun h => by
      have := h.2; unfold Apart at this; rw [hxk]; omega
    simp only [Tactic.rf]
    refine Ch.x_keep (env := env) (X := m1) (lo := R0 .x24 + BitVec.ofNat 64 (24 * k)) (n := 24)
      (Ch.x_keep (lo := R0 .x24) (n := 0) hx.2 hL0 (Ch.HKx.of_hk hk1) hlo0) (hL0.imp_right fun h => by omega) ?_
      hlo1
    repeat (refine Ch.hkx_snoc ?_ ?_)
    · exact Ch.HKx.refl
    all_goals first
      | exact .inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | exact .inr ⟨by rw [hxk], by rw [hxk]; omega⟩
      | exact .inr ⟨by rw [hxk, toNat_add_ofNat (by omega)]; omega,
          by rw [hxk, toNat_add_ofNat (by omega)]; omega⟩
  · simp only [Tactic.rf]
    rcases hxl with h | ⟨hl, hap⟩
    · exact .inl h
    · refine .inr ⟨?_, hap⟩
      unfold Env.Live at hl ⊢
      rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega), next_q hQ (by omega)]
      omega

set_option rv_sym.heap true in
/-- **The children's loop with values** (instruction 181), `k` read: the shunt's `next`, then the end of collecting
    (202: on the range's end with three children, or on a failed child with the mirror failing) or the child's
    header pushed and back to the head with `k + 1`. The measure is `3 - k`. -/
theorem ch_loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 416 + needN ≤ need)
    (hss : ShuntScalarsW.FnT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hE : Ent env t top regs m) (layer : Word)
    (hD : ∀ R M, DInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, n ≤ 2 ∧ CInvF env ret top regs m t layer (3 - n) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hlay := env.layout
  refine Total.loop (I := rvIsa) (fun n R M => n ≤ 2 ∧ CInvF env ret top regs m t layer (3 - n) R M)
    fun n R M ⟨hn, cb, cl, x, cs, tk, hI⟩ ih => ?_
  have hI' := hI
  obtain ⟨⟨h2, h8, h9, hl0, h18, h19, h23, h20, hk1, hk3, ⟨hB, h30, h68, hV⟩, he0, he8, hs0', hs1, hs2, hs3, hs4,
    hBlk, hCh⟩, h38, hres0, hcsl, hG, ⟨hT, hpf⟩, hch, hcb1, hcb2, hcl1, hcl2, hx, hxl⟩ := hI
  have hss' := Ch.ssF (ret := ret) hss hE hC.tO hlim hW.top_le h16 (S := top + 18446744073709551488#64)
    (H := top + 18446744073709551336#64) 288 136 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (.inr (by omega)) tk (2#64 - (layer &&& 1#64))
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 (3 - n) ∧ R .x20 = BitVec.ofNat 64 (24 * (3 - n)) :=
    ⟨h2, h8, h9, h18, h19, h23, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro he0 (And.intro he8
    (And.intro hs0' (And.intro hs1 (And.intro hs2 (And.intro hs3 (And.intro hs4 (And.intro hBlk hCh))))))))))))
  have hY := PLift.up (And.intro hI' (And.intro h38 (And.intro hres0 (And.intro hcsl (And.intro hG (And.intro hT
    (And.intro hch (And.intro hcb1 (And.intro hcl1 (And.intro hcl2 (And.intro hx hxl)))))))))))
  clear hB h2 h8 h9 h18 h19 h23 h20 h30 h68 hV he0 he8 hs0' hs1 hs2 hs3 hs4 hBlk hCh hI' h38 hres0 hcsl hG hT hch
    hcb1 hcl1 hcl2 hx hxl hss
  rv_introT hR
  rv_symT hp stop [362, 404] with [hL, hlim] using [hss']
  -- the shunt's call
  · obtain ⟨hB, -, h68, -, -, -, hs0', hs1, -, -, hs4, -, -⟩ := hX.down
    obtain ⟨-, -, -, -, -, hT, -⟩ := hY.down
    unfold Ch.SsPreF SsPre
    exact ⟨⟨rfl, rfl, rfl, hs0', by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs1,
      by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs4, hB⟩, hT, h68⟩
  -- the end of collecting
  · have hpost := hret1_16
    unfold Ch.SsPostF SsPost at hret1_16
    obtain ⟨⟨b1, f1, k1, -, -, -⟩, hq1, hq2, hk1'⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, he0, he8, -, -, hs2, hs3, -, hBlk, hCh⟩ := hX.down
    obtain ⟨-, h38, hres0, hcsl, hG, hT, hch, hcb1, hcl1, hcl2, hx, hxl⟩ := hY.down
    have g1 := hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq1 hq2
    rw [hs2, hs3] at hq1 hq2
    have hqb : (R .x24).toNat + 96 ≤ (env.next M).toNat := hBlk.2.1
    have c30 : m1.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 := by
      rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30
    have c68 : m1.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) := by
      rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68
    have cV : VecOk env m1 (m1.getMem (top + 18446744073709551296#64)) (R .x21) (R .x25) := by
      rw [fk_ss (c := 18446744073709551296#64) f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hV.mono g1
    have ce0 : m1.getMem (top + 18446744073709551424#64) = 4#64 := by
      rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he0
    have cBlk : Blk env m m1 (m1.getMem (top + 18446744073709551432#64)) 96 := by
      rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      exact ⟨hBlk.1, by have := hBlk.2.1; omega, hBlk.2.2⟩
    have cCh : ChOk env m1 (m1.getMem (top + 18446744073709551432#64)) (3 - n) := by
      rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      refine hCh.keep (fun j hj o ho h8 => k1 _ ?_ ?_) g1
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.1; omega
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.2.1; omega
    have h38' : m1.getMem (top + 18446744073709551256#64) = 0#64 := by
      rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h38
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨hT1, hres⟩ := hq2 (by decide)
      have hq8 : m1.getMem (top + 18446744073709551432#64) = R .x24 := by
        rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he8
      have hch1 : Ch.ChF env m1 (R .x24) cs := Ch.chF_hkx (lo := R .x24 + 96#64) (n := 0) hch
        (Ch.HKx.of_hk hk1') hqb (by omega)
        ⟨by rw [toNat_add_ofNat (k := 96) (by omega)]; omega, by rw [toNat_add_ofNat (k := 96) (by omega)]; omega⟩
        (le_of_eq (by rw [toNat_add_ofNat (k := 96) (by omega)])) g1
      have hGX : ∀ X : Reg → Word, X .x27 = R .x27 → X .x26 = R .x26 → G t regs =
          finR (cntR X) (RestL layer.toNat (afterChildren layer.toNat cb cl x cs) tk) :=
        fun X e27 e26 => by rw [hG]; unfold cntR; rw [e27, e26]; rfl
      refine hD _ _ ⟨3, ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨b1, c30, c68, cV⟩,
        .inr ⟨ce0, cBlk⟩, cCh⟩, h38', .inl ⟨rfl, by rw [hres]; exact hres0, cb, cl, x, cs, tk, hGX _ rfl rfl,
        ⟨hT1, hpf⟩, hcsl, fun j hj => by rw [hq8]; exact (hch1 j hj).1, ?_, hcb2, ?_, ?_, ⟨hx.1, ?_⟩⟩⟩
      · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcb1
      · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcl1
      · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcl2
      · simp only [Tactic.rf]
        exact Ch.x_keep (lo := R .x24) (n := 0) hx.2 (hxl.imp_right fun h => h.1) (Ch.HKx.of_hk hk1')
          (hxl.imp_right fun h => by have := h.2; unfold Apart at this; omega)
    · have hsk : BitVec.ofNat 64 (3 - n) < 3#64 := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hq := hq1 hsk
      rcases hrun : (Model.TM.nextScalars (1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat).toNat).run tk
        with _ | ⟨xs, t'⟩
      · rw [hrun] at hq
        refine hD _ _ ⟨3 - n, ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨b1, c30, c68, cV⟩,
          .inr ⟨ce0, cBlk⟩, cCh⟩, h38', .inr ⟨hq.2, ?_⟩⟩
        rw [hG, show 3 - (3 - n) = (n - 1) + 1 by omega, chRest_succ, ← cntW_eq layer, hrun]
        rfl
      · rw [hrun] at hq
        exact absurd hc (fresh_ne hq.1)
  -- a child read: its header pushed
  · have hpost := hret1_16
    unfold Ch.SsPostF SsPost at hret1_16
    obtain ⟨⟨-, -, -, a1, -, -⟩, -⟩ := hret1_16
    obtain ⟨-, -, -, -, -, -, -, -, s2, s3, -, -, -⟩ := hX.down
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at a1
    rw [s2, s3] at a1
    have hk : 3 - n < 3 := by
      by_contra h
      exact hc_1 (a1 fun hlt => h (by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt; omega))
    obtain ⟨hI, -⟩ := hY.down
    refine ch_pushF env p i L hp hstk (by omega) h16 hW hC hE layer (3 - n) hk hI hpost hc_1 hret1_14.1
      (fun R' M' h => ih (n - 1) R' M' (by omega) ⟨by omega, by rwa [show 3 - (n - 1) = 3 - n + 1 by omega]⟩) _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- `do_reserve_and_handle`, never reached
  · exfalso
    unfold Ch.SsPostF SsPost at hret1_16
    obtain ⟨⟨-, f1, -, -, -, -⟩, -⟩ := hret1_16
    rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), hX.down.2.2.2.2.1] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.c1_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.c1_okF

/-- info: 'Rv64mc.Proof.Bus.GkrW.ch_pushF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.ch_pushF

/-- info: 'Rv64mc.Proof.Bus.GkrW.ch_loopF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.ch_loopF
