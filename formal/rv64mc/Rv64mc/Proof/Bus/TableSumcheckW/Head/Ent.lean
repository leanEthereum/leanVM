/-
  Rv64mc.Proof.Bus.TableSumcheckW.Head.Ent

  The first parts of `table_sumcheck`'s functional proof, `TableSumcheckT.Ent`'s with values: `n_rounds`, the running
  maximum of the heights (`l1F`, `max_okF`: `S44F`, the heights' `foldl max 0`), then `vec![None; n_rounds]` and
  `sumcheck(target, 4, eqs)` (`sc_okF`) to `Err` with the mirror's `none` (`err_okF`) or to the challenges, the claim
  and the transcript after `sumcheck`, with the rest of the run `afterPoint` at the challenges reversed (`S65F`).

  `from_elem::<Option<E>>`'s functional contract leaves an empty vector's pointer unstated, while `sumcheck`'s
  (`Sumcheck.PreS`) asks the equalities' pointer below `NEXT` even when there are none: the proof takes
  `from_elem`'s contract with that fact added (`FoFnT`, `Runtime.FromElemOptD.FnT`: the dangling pointer `8`).

  ## Main definitions

  * `L1F`, `S44F`, `FoFnT`, `ScPreW`, `ScPostW`, `S65F`

  ## Main results

  * `l1F`, `max_okF`, `fo_seal`, `scpreW_of`, `sc_cases`, `sc_okF`, `err_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Head.Defs
import Rv64mc.Proof.Runtime.FromElemOptD

namespace Rv64mc.Proof.Bus.TableSumcheckW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr Out PostK KRegs F1 E29 L1 S44 S65 base_slot base_callF base_call
  base_out3 slot_apart owned_sp scpre_of eqf_ok)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The maximum's loop head with values: `L1`, the transcript at the entry's state, the running maximum of the first
    `j` heights in `x12`. -/
def L1F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L1 env ret top regs m j R M ∧ TrF env a top m M a.t ∧ (R .x12).toNat = (a.heights.take j).foldl max 0

/-- After the maximum with values (instruction 44): `S44`, the transcript at the entry's state, `n_rounds` in `x12`. -/
def S44F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S44 env ret top regs m R M ∧ TrF env a top m M a.t ∧ (R .x12).toNat = a.heights.foldl max 0

/-- The maximum over one more height `v` (`j + 1` of them), kept or replaced. -/
theorem max_step {l : List Nat} {j : Nat} (hj : j < l.length) {x v : Word} (hx : x.toNat = (l.take j).foldl max 0)
    (hv : v.toNat = l[j]) :
    (v.toNat < x.toNat → x.toNat = (l.take (j + 1)).foldl max 0) ∧
      (x.toNat ≤ v.toNat → v.toNat = (l.take (j + 1)).foldl max 0) := by
  rw [max_take_succ l hj, ← hx, ← hv]
  exact ⟨fun h => (Nat.max_eq_left h.le).symm, fun h => (Nat.max_eq_right h).symm⟩

set_option rv_sym.heap true in
/-- **The maximum's loop with values**, from its head: the height `j`, then back to the head or on to
    instruction 44. -/
theorem l1F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hA : PreA env a regs m)
    (hx2 : regs .x2 = top) (hlw : InWin env (regs .x13) (8 * (regs .x14).toNat)) (hla : (regs .x13).toNat % 8 = 0)
    (hok : ∀ R M, S44F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = (regs .x14).toNat - j ∧ L1F env a ret top regs m j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = (regs .x14).toNat - j ∧ L1F env a ret top regs m j R M)
    fun k R M ⟨j, hk, ⟨hI, hTr, hMx⟩⟩ ih => ?_
  obtain ⟨hR, h8, h18, h20, h13, h14, h10, h11, hj1, hjl, hB, hF⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hlt := hlw.lt
  have hln := heights_len hA
  have hjl' : j < a.heights.length := by omega
  have hv := ht_read hA hC hx2 (by omega) hB hjl' h10
  obtain ⟨hkeep, hnew⟩ := max_step hjl' hMx hv
  have hX := PLift.up (And.intro hTr (And.intro hkeep hnew))
  clear hTr hMx hv hkeep hnew
  rv_introT hR
  rv_introT h8
  rv_introT h18
  rv_introT h20
  rv_introT h13
  rv_introT h14
  rv_symT hp stop [78, 88] through [74] with [hlim]
  all_goals
    have e8 : (R .x10 + 8#64).toNat = (regs .x13).toNat + 8 * (j + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals obtain ⟨hTr, hkeep, hnew⟩ := hX.down
  · have hj : a.heights.take (j + 1) = a.heights :=
      List.take_of_length_le (by have := congrArg BitVec.toNat hc; rw [e8, h11] at this; omega)
    have hM' := hkeep (BitVec.lt_def.1 hc_1)
    rw [hj] at hM'
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hTr, ?_⟩ <;>
      simp only [Tactic.rf] <;> assumption
  · have hj2 : j + 1 < (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e8, h11, h]
    have hM' := hkeep (BitVec.lt_def.1 hc_1)
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, by omega, hj2, hB, hF⟩, hTr, ?_⟩ <;> simp only [Tactic.rf] <;> assumption
  · have hj : a.heights.take (j + 1) = a.heights :=
      List.take_of_length_le (by have := congrArg BitVec.toNat hc; rw [e8, h11] at this; omega)
    have hM' := hnew (BitVec.le_def.1 hc_1)
    rw [hj] at hM'
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hTr, ?_⟩ <;>
      simp only [Tactic.rf] <;> assumption
  · have hj2 : j + 1 < (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e8, h11, h]
    have hM' := hnew (BitVec.le_def.1 hc_1)
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, by omega, hj2, hB, hF⟩, hTr, ?_⟩ <;> simp only [Tactic.rf] <;> assumption

set_option rv_sym.heap true in
/-- **The maximum with values** (instruction 29): no heights, one height, or the loop from the second. -/
theorem max_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hA : PreA env a regs m)
    (hx2 : regs .x2 = top)
    (hok : ∀ R M, S44F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E29F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h18, h20, h13, h14, h10, hB, hF⟩, hTr⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hF80 := hF.2.2
  have hln := heights_len hA
  have hX := PLift.up hTr
  clear hTr
  have hR' := And.intro hR (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h13 (And.intro h14 h10)))))
  clear hR h8 h18 h20 h13 h14 h10
  rv_introT hR'
  rcases hC.log with h0 | ⟨hlw, hla⟩
  · have hz : a.heights = [] := List.eq_nil_of_length_eq_zero (by rw [← hln, h0]; rfl)
    rv_symT hp stop [78, 88] with [hlim, h0]
    all_goals first
      | (refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩ <;>
          simp only [Tactic.rf]
         rw [hz]; rfl)
      | exact absurd h0 ‹_›
  · have hlt := hlw.lt
    have hwin : regs .x14 ≠ 0#64 → inWindow (regs .x13) 8 = true := fun hc => by
      have : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      have := hW.heapEnd_le
      have := hW.nextAddr_ge
      have := env.layout
      rw [inWindow_iff]; unfold InWin at hlw; omega
    rv_symT hp stop [78, 88] with [hlim]
    · have hz : a.heights = [] := List.eq_nil_of_length_eq_zero (by rw [← hln, hc]; rfl)
      refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩ <;>
        simp only [Tactic.rf]
      rw [hz]; rfl
    · exact hwin ‹_›
    · have h1 : a.heights.length = 1 := by rw [← hln, hc]; rfl
      have hv := ht_read hA hC hx2 (by omega) hB (j := 0) (w := regs .x13) (by omega) (by omega)
      obtain ⟨-, h0'⟩ := max_step (x := 0#64) (l := a.heights) (j := 0) (by omega) rfl hv
      have e : a.heights.take 1 = a.heights := List.take_of_length_le (by omega)
      refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩ <;>
        simp only [Tactic.rf]
      exact (h0' (Nat.zero_le _)).trans (by rw [e])
    · have h0 : (regs .x14).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
      have h1 : (regs .x14).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
      have hv := ht_read hA hC hx2 (by omega) hB (j := 0) (w := regs .x13) (by omega) (by omega)
      obtain ⟨-, h0'⟩ := max_step (x := 0#64) (l := a.heights) (j := 0) (by omega) rfl hv
      refine l1F env a p i L hp hstk hn h16 hW hC hA hx2 hlw hla hok _ _ _ ⟨1, rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩
      all_goals try simp only [Tactic.rf]
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hF80, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (a := (regs .x14).toNat * 2 ^ 3) (by omega)]; omega
      · omega
      · omega
      · exact h0' (Nat.zero_le _)

/-- `from_elem::<Option<E>>`'s functional contract with an empty vector's pointer below `NEXT`
    (`Runtime.FromElemOptD.FnT`). -/
abbrev FoFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Runtime.FromElemOptD.FnT env p i need

/-- `from_elem::<Option<E>>`'s values after the call, sealed: the copies of `None`, an empty vector's pointer. -/
@[irreducible] def FoY (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  FromElemOpt.Post none regs m r' m' ∧
    ((regs .x12).toNat = 0 → (vecPtr m' (regs .x10)).toNat ≤ (env.next m').toNat)

/-- `FoFnT` at `None`, its values sealed. -/
theorem fo_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : FoFnT env p j n) :
    HoldsT env p j n (fun r M => Runtime.FromElemOptT.FromElemOptPreT env r M ∧
      Runtime.FromElemOptW.ExtraS env none r M) (fun r M r' M' => ClonePostT env 24 r M r' M' ∧ FoY env r M r' M')
      SretVecOut (Stop := AbortStop) :=
  Isa.TContract.mono (h none)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hW⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨hP, Runtime.FromElemOptW.extraS.1 hP'⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨hCl, hFo⟩, hE⟩, hc⟩ => ⟨⟨ha, hf, hs, hCl, by unfold FoY; exact ⟨hFo, hE⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `sumcheck`'s functional precondition, sealed. -/
@[irreducible] def ScPreW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Transcript.SumcheckW.PreF env t claim eqs regs m

/-- `sumcheck`'s functional postcondition, sealed. -/
@[irreducible] def ScPostW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Transcript.SumcheckW.PostW env t claim eqs regs m r' m'

theorem sc_sealW {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Transcript.SumcheckW.FnT env p j n)
    (t : Model.TState) (claim : E) (eqs : List (Option E)) :
    HoldsT env p j n (ScPreW env t claim eqs) (ScPostW env t claim eqs) Transcript.SumcheckT.Out
      (Stop := AbortStop) := by
  unfold ScPreW ScPostW; exact h t claim eqs

/-- After `sumcheck`'s `Ok` with values (instruction 65): `S65`; the challenges `ch` at `x8` (`x21` of them, below
    `NEXT` unless none), the claim's limbs at `sp + 0xa8`, `sp + 0xb0`, the transcript at `tc`, and the run from there
    `afterPoint` at the challenges reversed. -/
def S65F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S65 env ret top regs m R M ∧ ∃ ch claim tc,
    a.G = (afterPoint a.tables a.heights a.forms a.cps a.fps a.eqp claim ch.reverse).run tc ∧
    TrF env a top m M tc ∧ (R .x21).toNat = ch.length ∧ EListAt M (R .x8) (ch.map Model.limbs) ∧
    (ch = [] ∨ env.Live M (R .x8) (16 * ch.length)) ∧
    M.getMem (top + 18446744073709551448#64) = (Model.limbs claim).1 ∧
    M.getMem (top + 18446744073709551456#64) = (Model.limbs claim).2

/-- A store below `top` keeps every word at or above it. -/
theorem above_set {X : MachineState} {a v b top : Word} (ha : a.toNat + 8 ≤ top.toNat) (hb : top.toNat ≤ b.toNat) :
    (X.setMem a v).getMem b = X.getMem b :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`from_elem`'s element** at `sp + 0xd0`: `None`, in the caller's frame. -/
theorem fo_extra {env : Env} {top : Word} {M' : MachineState} {r : Reg → Word} (hlim : 336 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h2 : r .x2 = top + 18446744073709551280#64)
    (h11 : r .x11 = top + 18446744073709551488#64) (h0 : M'.getMem (top + 18446744073709551488#64) = 0#64) :
    Runtime.FromElemOptW.ExtraS env none r M' := by
  rw [Runtime.FromElemOptW.extraS]
  have e1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e2 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  refine ⟨?_, .inr ?_, ?_⟩
  · simp only [OptionEAt, h11, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero]
    exact h0
  · rw [h2, h11, e1, e2]; omega
  · rw [h11, e1]; simp only [Layouts.OptionE.byteSize]; omega

/-- **`sumcheck`'s functional precondition at the call** (`sp + 0x90` the result, the transcript `tr m top` at the
    entry's state, the target's limbs, the equalities `eqs` below `NEXT`). -/
theorem scpreW_of {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hA : PreA env a regs m) (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hx2 : regs .x2 = top) {r : Reg → Word} {eqs : List (Option E)}
    (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = top + 18446744073709551424#64)
    (h11 : r .x11 = tr m top) (h12 : r .x12 = m.getMem (top + 8#64)) (h13 : r .x13 = m.getMem (top + 16#64))
    (heq : r .x16 = 0#64 ∨ inWindow (r .x15) (24 * (r .x16).toNat) = true ∧ (r .x15).toNat % 8 = 0)
    (hTr : TrF env a top m M a.t) (hsl : SliceArgs Sumcheck.OptionsAt M (r .x15) (r .x16) eqs)
    (hlv : env.Live M (r .x15) (Layouts.OptionE.byteSize * eqs.length)) :
    ScPreW env a.t a.target eqs r M := by
  have e : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hT32 := hC.hT
  have hlt := hC.lts (by omega)
  obtain ⟨a1, a2⟩ := slot_apart (a := top + 18446744073709551424#64) (n := 40) hC hB hlim (by omega) (by omega)
  obtain ⟨⟨hP, hq, -, -, -⟩, -⟩ := hA
  have t1 := hP.2.2.2.2.2.2.2.2.2.1
  have t2 := hP.2.2.2.2.2.2.2.2.2.2.1
  unfold TableSumcheck.arg at t1 t2
  rw [hx2] at t1 t2 hq
  rw [tr_eq hx2] at hq
  have hpa : proofAddr M (tr m top) = proofAddr m (tr m top) := hB.2.2
  unfold ScPreW Transcript.SumcheckW.PreF Sumcheck.PreS NextScalar.SlotArgs InFrame
  refine ⟨scpre_of hC hB hlim hW h16 h2 h10 h11 heq, by rw [h11]; exact hTr.1, ⟨?_, ?_, ?_, ?_, ?_⟩,
    by rw [h12]; exact t1, by rw [h13]; exact t2, hsl, .inl hlv⟩
  · rw [h2, h11, hsp]; simp only [Layouts.Transcript.byteSize]; omega
  · rw [h2, h10, hsp, e]; simp only [Layouts.ResultVecEE.byteSize]; omega
  · unfold ProofSafe at hq ⊢
    rw [h11, h2, hpa, hsp]
    rcases hq with hq | hq
    · exact .inl (by have := hB.1.1.1; unfold Env.Live at hq ⊢; omega)
    · exact .inr (by omega)
  · rw [h10, h11]; exact a1
  · rw [h10, h11]; exact a2

/-- **`sumcheck`'s outcome in the result `sl`**: `Err`'s niche exactly where the mirror fails; otherwise the
    challenges (a vector's words at `sl`), the claim's limbs at `sl + 24`, `sl + 32`, the transcript after. -/
theorem sc_cases {env : Env} {t : Model.TState} {c : E} {eqs : List (Option E)} {r r' : Reg → Word}
    {m1 m2 : MachineState} {sl : Word} (h10 : r .x10 = sl) (h14 : r .x14 = 4#64)
    (hP : Sumcheck.Post env t c eqs r m1 r' m2) :
    (m2.getMem sl = 18446744073709551615#64 → (Model.TM.sumcheck c 4 eqs).run t = none) ∧
    (¬ m2.getMem sl = 18446744073709551615#64 → ∃ ch cl tc,
      (Model.TM.sumcheck c 4 eqs).run t = some ((ch, cl), tc) ∧ (m2.getMem (sl + 16#64)).toNat = ch.length ∧
      EListAt m2 (m2.getMem (sl + 8#64)) (ch.map Model.limbs) ∧
      (ch = [] ∨ env.Live m2 (m2.getMem (sl + 8#64)) (16 * ch.length)) ∧
      m2.getMem (sl + 24#64) = (Model.limbs cl).1 ∧ m2.getMem (sl + 32#64) = (Model.limbs cl).2 ∧
      TranscriptAt env m2 (r .x11) tc) := by
  unfold Sumcheck.Post at hP
  rw [h14, h10, show (4#64 : Word).toNat = 4 from rfl] at hP
  rcases hrun : (Model.TM.sumcheck c 4 eqs).run t with _ | ⟨⟨ch, cl⟩, tc⟩ <;> rw [hrun] at hP
  · refine ⟨fun _ => rfl, fun hc => absurd ?_ hc⟩
    simpa only [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero] using hP
  · obtain ⟨⟨ptr, cap, hV, hfr⟩, ⟨e0, e1⟩, hT⟩ := hP
    simp only [Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero,
      BitVec.add_assoc, BitVec.reduceAdd] at hV hfr e0 e1
    have hcap := hV.cap_eq
    have hptr := hV.ptr_eq
    have hlen := hV.len_eq
    have hle := hV.len_le
    have hlt := hV.cap_lt
    simp only [vecCap, vecPtr, vecLen, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_zero,
      List.length_map] at hcap hptr hlen hle
    refine ⟨fun hc => ?_, fun _ => ⟨ch, cl, tc, rfl, ?_, ?_, ?_, e0, e1, hT⟩⟩
    · rw [hcap] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    · rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [hptr]; exact hV.elems
    · rcases hfr with h0 | ⟨-, h⟩
      · exact .inl (List.eq_nil_of_length_eq_zero (by omega))
      · right; rw [hptr]; unfold Env.Live; simp only [Layouts.E.byteSize] at h; omega

set_option rv_sym.heap true in
/-- **`vec![None; n_rounds]` and `sumcheck` with values** (instructions 44 to 64): to `Err` with the mirror's `none`
    (instruction 73) or on (65). -/
theorem sc_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needS : Nat} (hnF : 336 + needF ≤ need) (hnS : 336 + needS ≤ need)
    (hfe : FoFnT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needF)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (herr : ∀ R M, (KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M) ∧
      a.G = none → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S65F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S44F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h18, h20, h13, h14, hB, hF⟩, hTr, hMx⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h13 h14))))
  clear hR h8 h18 h20 h13 h14
  rv_introT hR'
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hTr hMx)))
  clear hB hF hTr hMx
  have hfe' := fo_seal hfe
  have hsc' := sc_sealW hsc a.t a.target (List.replicate (a.heights.foldl max 0) none)
  rv_symT hp stop [146, 130] with [hL, hlim] using [hfe', hsc']
  · exact fo_extra (by omega) hW.top_le (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [MachineState.getMem_setMem_eq])
  all_goals
    obtain ⟨hB, hF, hTr, hMx⟩ := hX.down
    have hl := env.layout
    obtain ⟨b1, -⟩ := base_slot (a := top + 18446744073709551416#64) (v := regs .x14) hC hB hlim (by tn) (by tn)
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551400#64) (v := regs .x13) hC b1 hlim (by tn) (by tn)
    obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551488#64) (v := 0#64) hC b2 hlim (by tn) (by tn)
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 336 + 0xb8 := by tn
    have hso : ∀ a, SretVecOut (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551280#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (tr m top) (regs .x10) (top + 18446744073709551464#64)
        (top + 18446744073709551488#64) (R .x12) (regs .x13) (regs .x14) (R .x15) (R .x16) (R .x17)
        (m.getMem (top + 16#64)) (regs .x28) (m.getMem (top + 8#64)) (R .x21) (regs .x30) (regs .x29) (regs .x17)
        (regs .x15) (regs .x11) (regs .x12) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 204#64))
        (((M.setMem (top + 18446744073709551416#64) (regs .x14)).setMem (top + 18446744073709551400#64)
          (regs .x13)).setMem (top + 18446744073709551488#64) 0#64) a →
        top.toNat - 336 ≤ a.toNat ∧ a.toNat + 112 ≤ top.toNat := fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      omega
    obtain ⟨hB1, rd1⟩ := base_callF hC b3 hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (hso a ha)) keep1_1 hx2
    have hTr1 : TrF env a top m m1 a.t := trF_keep hA hC hx2 (by omega) hTr hB1 fun b hb => by
      rw [rd1 b (by omega) fun ho => by have := hso b ho; omega, above_set (by tn) hb, above_set (by tn) hb,
        above_set (by tn) hb]
  · unfold FoY at hret1_24
    obtain ⟨hFo, hdang⟩ := hret1_24
    unfold FromElemOpt.Post at hFo
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hFo hdang
    have hV : VecT env m1 (top + 18446744073709551464#64) 24 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hn : (R .x12).toNat = (List.replicate (a.heights.foldl max 0) (none : Option E)).length := by
      rw [List.length_replicate, hMx]
    rw [hMx] at hFo hdang
    refine scpreW_of hA hC hB1 hlim hW h16 hx2 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte]) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) ?_ hTr1 ?_ ?_
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      have := eqf_ok hV hret1_14.2.1 hW.heapEnd_le
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
      exact this
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [← hn]
        have := hret1_22
        rw [Runtime.VecHdrT.vecLen_eq] at this
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
        rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · have := hFo
        rw [Runtime.VecHdrT.vecPtr_eq] at this
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
        exact this
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, List.length_replicate,
        Layouts.OptionE.byteSize]
      unfold Env.Live
      rw [Runtime.VecHdrT.vecPtr_eq] at hdang hret1_23
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdang hret1_23
      rcases hret1_23 with h0 | ⟨-, h⟩
      · rw [hMx] at h0; rw [h0]; have := hdang h0; omega
      · rw [hMx] at h; omega
  all_goals
    unfold ScPostW Transcript.SumcheckW.PostW at hret2_16
    obtain ⟨hPT, hPS⟩ := hret2_16
    unfold Transcript.SumcheckT.PostT at hPT
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hPT
    obtain ⟨hT2, -, hP2, hV2⟩ := hPT
    have hT := hC.hT
    have hlt := hC.lts (by omega)
    obtain ⟨hB2, rd2⟩ := base_call hC hB1 hlim hret2_14 hret2_17 hret2_15 (fun a ha => by
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte] at ha
      rcases ha with h | h | h
      · rw [show (top + 18446744073709551424#64).toNat = top.toNat - 192 by tn] at h
        exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep2_1 hT2 hP2 hx2
    obtain ⟨hE, hO⟩ := sc_cases (sl := top + 18446744073709551424#64)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hPS
  · refine herr _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hB2⟩, ?_⟩
    unfold Arg.G TableSumcheckW.G
    rw [tableSumcheck_run, hE hc]
    rfl
  · obtain ⟨ch, cl, tc, hrun, hlen, hEl, hLv, hc1, hc2, hTc⟩ := hO hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hlen hEl hLv hc1 hc2 hTc
    obtain ⟨f70, f58, f80⟩ := hF
    have nso : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 152 ≤ a.toNat) →
        ¬ Transcript.SumcheckT.Out (updReg (Tactic.rf (r1 .x0) L.s1.hi (top + 18446744073709551280#64) (r1 .x3)
          (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (tr m top) (regs .x10) (top + 18446744073709551424#64) (tr m top)
          (m.getMem (top + 8#64)) (m.getMem (top + 16#64)) (4#64)
          (MachineState.getMem m1 (top + 18446744073709551472#64))
          (MachineState.getMem m1 (top + 18446744073709551480#64)) (r1 .x17) (m.getMem (top + 16#64)) (regs .x28)
          (m.getMem (top + 8#64)) (R .x21) (regs .x30) (regs .x29) (regs .x17) (regs .x15) (regs .x11)
          (regs .x12) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1 (L.base + 240#64)) m1 a := by
      intro a h1 h2 h3 ha
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte, Layouts.Sponge.byteSize] at ha
      rcases ha with h | h | h
      · rw [show (top + 18446744073709551424#64).toNat = top.toNat - 192 by tn] at h; omega
      · omega
      · have e := congrArg BitVec.toNat h
        rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
        simp only [Layouts.Transcript.stream_offset] at e; omega
    have rdw : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat → (top + c).toNat + 8 ≤ top.toNat →
        ((top + c).toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 128 ≤ (top + c).toNat) →
        m2.getMem (top + c) = (((M.setMem (top + 18446744073709551416#64) (regs .x14)).setMem
          (top + 18446744073709551400#64) (regs .x13)).setMem (top + 18446744073709551488#64) 0#64).getMem (top + c) :=
      fun c h1 h2 h3 => (rd2 _ h1 (nso _ h1 h2 (by omega))).trans (rd1 _ h1 fun ho => by
        have := hso _ ho; simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.Vec.byteSize] at ho; omega)
    refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, (hV2 hc).1, ?_, ?_, hB2, ?_, ?_, ?_⟩,
      ch, cl, tc, ?_, ⟨hTc, (GkrW.sumcheck_proof hrun).trans hTr.2⟩, hlen, hEl, hLv, hc1, hc2⟩
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f70
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f58
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f80
    · unfold Arg.G TableSumcheckW.G
      rw [tableSumcheck_run, hrun]
      rfl

set_option rv_sym.heap true in
/-- **`Err` into `sret` with the mirror's `none`** (instruction 73), then the epilogue. -/
theorem err_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, (KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M) ∧ a.G = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h10, hB⟩, hG⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h10
  clear hR h10
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [152] with [hlim]
  obtain ⟨b, h0⟩ := base_out3 (v0 := 18446744073709551615#64) (v1 := R .x8) (v2 := R .x21) hC hX.down hlim
  refine ret_okF env a p i L hp hk hstk hn h16 hW hx2 _ _ ⟨?_, b, fun h => absurd h0 h, ?_⟩
  · rfl
  · have hG' : (Model.tableSumcheckRust a.tables a.heights a.forms a.cps a.fps a.eqp a.target).run a.t = none := hG
    unfold TableSumcheck.Post
    rw [hG']
    simp only [ResultEvaluationsAt, Layouts.ResultTableEvaluations.tagOffset,
      Layouts.ResultTableEvaluations.Err.tag, BitVec.add_zero]
    exact h0

end Rv64mc.Proof.Bus.TableSumcheckW.Head

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.max_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.max_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.sc_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.sc_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.err_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.err_okF
