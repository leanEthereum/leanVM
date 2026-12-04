/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.NsPost

  **`table_sumcheck`'s `Err` after a row's `next_scalars`, at the return** (label 1520 to the caller,
  `campaign/faithful/maps/table_sumcheck.md`): the Model's run is `none` and no panic holds (`tsc_rows_none`,
  `tsc_rows_nf`), so `epi` returns with `TableSumcheckPost`'s `Err` arm when the blocks in use are the caller's.

  ## Main results

  * `not_rowsFail_at`, `tsc_rows_none`, `tsc_rows_nf`, `ns_post`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrExit
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Epi
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelR
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **No row panics** when the first `k` rows succeed and row `k`'s `next_scalars` fails without a panic. -/
theorem not_rowsFail_at : ∀ {Z : List (Model.TableRust × Nat)} {t₁ t : TState} {k : Nat} {pt : List E}
    {rs : List (List E × List E)} (hk : k < Z.length), rowsK pt Z t₁ k = some (rs, t) →
      (TM.nextScalars Z[k].1.width).run t = none → ¬ nextScalarsFail Z[k].1.width t →
      ¬ rowsFail (Z.map (·.1)) t₁
  | [], _, _, _, _, _, hk, _, _, _ => absurd hk (by simp)
  | x :: Z, t₁, t, 0, pt, rs, _, h, hn, hf => by
    simp only [rowsK_zero, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hn hf
    rintro (h' | ⟨vs, t', h1, -⟩)
    · exact hf h'
    · simp only [List.getElem_cons_zero] at hn; rw [hn] at h1; exact absurd h1 (by simp)
  | x :: Z, t₁, t, k + 1, pt, rs, hk, h, hn, hf => by
    unfold rowsK at h
    simp only [List.take_succ_cons, List.mapM_cons, StateT.run_bind] at h
    simp only [rowStep, StateT.run_bind] at h
    rcases hx : (TM.nextScalars x.1.width).run t₁ with _ | ⟨vs, t'⟩
    · simp [hx] at h
    · simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      rcases hr : ((Z.take k).mapM (rowStep pt)).run t' with _ | ⟨rs', t''⟩
      · simp [hr] at h
      · have hrs : rowsK pt Z t' k = some (rs', t'') := hr
        simp [hr] at h
        rw [← h.2] at hn hf
        have ih := not_rowsFail_at (Z := Z) (by simp at hk; omega) hrs hn hf
        rintro (h' | ⟨vs', t3, h1, h2⟩)
        · rw [nextScalarsFail_none _ _ h'] at hx; exact absurd hx (by simp)
        · rw [hx] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rw [← h1.2] at h2
          exact ih (by simpa using h2)

/-- **`tableSumcheckRust`'s run is `none`** when row `k`'s `next_scalars` is. -/
theorem tsc_rows_none {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target c : E} {t t₁ t' : TState} {ch : List E} {rows : List (List E × List E)}
    {k : Nat} (hs : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hk : k < (tables.zip heights).length) (hrk : rowsK ch.reverse (tables.zip heights) t₁ k = some (rows, t'))
    (hn : (TM.nextScalars (tables.zip heights)[k].1.width).run t' = none) :
    (tableSumcheckRust tables heights busForms cps fps eqp target).run t = none := by
  have h1 := rowsK_succ_none hk hrk hn
  have h2 := rowsK_none_mono h1 ((tables.zip heights).length - (k + 1))
  rw [show k + 1 + ((tables.zip heights).length - (k + 1)) = (tables.zip heights).length by omega,
    rowsK_full] at h2
  have h2' : ((tables.zip heights).mapM fun (x : Model.TableRust × Nat) => (do
      let evaluations ← TM.nextScalars x.1.width
      Pure.pure (ch.reverse.take x.2, evaluations) : Model.TM _)).run t₁ = none := h2
  unfold tableSumcheckRust
  simp only [maxHeight] at hs
  simp only [StateT.run_bind, hs, Option.bind_eq_bind, Option.bind_some]
  rw [h2']
  rfl

/-- **No panic** when row `k`'s `next_scalars` fails without one. -/
theorem tsc_rows_nf {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {fps : List E} {target c : E} {t t₁ t' : TState} {ch : List E} {rows : List (List E × List E)}
    {k : Nat} (hs : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hk : k < (tables.zip heights).length) (hrk : rowsK ch.reverse (tables.zip heights) t₁ k = some (rows, t'))
    (hn : (TM.nextScalars (tables.zip heights)[k].1.width).run t' = none)
    (hnf : ¬ nextScalarsFail (tables.zip heights)[k].1.width t') :
    ¬ TableSumcheckFail tables heights busForms fps target t := by
  have h1 := rowsK_succ_none hk hrk hn
  have h2 := rowsK_none_mono h1 ((tables.zip heights).length - (k + 1))
  rw [show k + 1 + ((tables.zip heights).length - (k + 1)) = (tables.zip heights).length by omega,
    rowsK_full] at h2
  rintro (h | ⟨ch', c', t₁', h, h'⟩)
  · have := sumcheckFail_none _ _ _ h
    simp only [TM.sumcheck] at hs
    rw [this] at hs; exact absurd hs (by simp)
  · rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rcases h' with h' | ⟨rows', t₂, h3, -⟩
    · exact not_rowsFail_at hk hrk hn hnf h'
    · rw [h2] at h3; exact absurd h3 (by simp)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The `Err` return after row `k`'s `next_scalars`** (label 1520): with the blocks in use `F` exactly the
caller's, the slot holding the niche and `StreamExhausted`, `epi` returns with `TableSumcheckPost`. -/
theorem ns_post (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ D : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {c : E} {t₁ t' : TState} {rows : List (List E × List E)} {k : Nat}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hkZ : k < (tables.zip heights).length) (hrk : rowsK ch.reverse (tables.zip heights) t₁ k = some (rows, t'))
    (hns : (TM.nextScalars (tables.zip heights)[k].1.width).run t' = none)
    (hnf : ¬ nextScalarsFail (tables.zip heights)[k].1.width t')
    {F : List Hole} {τ'' : Nat} {r : Reg → Word} {M : MachineState} (h2 : r .x2 = top + 18446744073709551040#64)
    (hM : Mx env (TableSumcheckOut regs m) live F τ'' top ret regs m M) (hlnd : live.Nodup)
    (hmem : ∀ b, b ∈ F ↔ b ∈ live)
    (s0 : M.getMem (regs .x10) = 18446744073709551615#64)
    (s8 : M.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag) :
    At p i Q ret top rest 3042 r M := by
  have hpl : F.Perm live := (List.perm_ext_iff_of_nodup hM.nodup hlnd).2 hmem
  refine epi hp hL hroom h16 hx2 (Out := TableSumcheckOut)
    (spec := fun r' m' lv => TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m
      r' m' lv) (fun r' m' h => hk r' m' h) h2 hM
    ⟨fun b hb _ => hpl.mem_iff.2 hb, fun b hb hbl => absurd (hpl.mem_iff.1 hb) hbl⟩ fun r' => ?_
  unfold TableSumcheckPost
  rw [tsc_rows_none hrun hkZ hrk hns]
  refine ⟨tsc_rows_nf hrun hkZ hrk hns hnf, hpl, ?_, ?_⟩
  · rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.tagOffset = regs .x10 from
      BitVec.add_zero _]
    exact s0
  · unfold ErrWordOk
    rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.f0 = regs .x10 + 8#64 from rfl, s8]
    decide

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ns_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ns_post

end Rv64mc.ProofF.Bus.TableSumcheck
