/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ToPost

  **`table_sumcheck`'s `Ok` return against the Post**: after the sumcheck and every row, unchecked, or checked with
  no terminal panic and the terminal the claim, `tableSumcheckRust` is the rows and nothing panics; the epilogue then
  gives `TableSumcheckPost`'s `Ok` arm from the rows, their capacities and the transcript at the slot.

  ## Main results

  * `tsc_ok_run`, `to_post`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TePost

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **`tableSumcheckRust`'s run is the rows, and nothing panics**, unchecked, or checked with no terminal panic and
the terminal the claim. -/
theorem tsc_ok_run {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target cv : E} {t t₁ t' : TState} {ch : List E} {rows : List (List E × List E)}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t'))
    (hop : ∀ tb ∈ tables, tb.opcode < 6) (hc : (tables.map TableRust.nConstraints).sum ≤ cps.length)
    (hcase : t'.checked = false ∨ ¬ termsFail tables rows busForms fps ∧ ((((tables.zip rows).zip busForms).zip
      (tableWeightsRust tables.length heights eqp ch.reverse)).foldl (termStep cps fps) (0, 0)).1 = cv) :
    ¬ TableSumcheckFail tables heights busForms fps target t ∧
      (tableSumcheckRust tables heights busForms cps fps eqp target).run t = some (rows, t') := by
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨ch', c', t₁', h, h'⟩)
    · have := sumcheckFail_none _ _ _ h
      simp only [TM.sumcheck] at hrun
      rw [this] at hrun; exact absurd hrun (by simp)
    · rw [hrun] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rcases h' with h' | ⟨rows', t₂', h3, h4, h5⟩
      · exact not_rowsFail_some hr h'
      · rw [hr] at h3
        simp only [Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        rcases hcase with h0 | ⟨hnt, -⟩
        · rw [h0] at h4; exact absurd h4 (by simp)
        · exact hnt h5
  · rw [tableSumcheckRust_run hrun hr]
    rcases hcase with h0 | ⟨hnt, he⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    · rw [termsRust_eq hop hc hnt]
      simp only [he, ↓reduceIte]
      split <;> rfl

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The `Ok` return** (label 3042): after the sumcheck and every row, unchecked or with the terminal the claim,
the blocks in use the caller's and the rows' `bufs` (new, within the budget: `PostRel`), the rows, their capacities
and the transcript at the slot, the continuation's Post holds. -/
theorem to_post (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ D : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {cv : E} {t₁ t' : TState} {rows : List (List E × List E)}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t'))
    (hop : ∀ tb ∈ tables, tb.opcode < 6) (hc : (tables.map TableRust.nConstraints).sum ≤ cps.length)
    (hcase : t'.checked = false ∨ ¬ termsFail tables rows busForms fps ∧ ((((tables.zip rows).zip busForms).zip
      (tableWeightsRust tables.length heights eqp ch.reverse)).foldl (termStep cps fps) (0, 0)).1 = cv)
    {F bufs : List Hole} {τ'' : Nat} {r : Reg → Word} {M : MachineState} (h2 : r .x2 = top + 18446744073709551040#64)
    (hM : Mx env (TableSumcheckOut regs m) live F τ'' top ret regs m M) (hrel : PostRel live [] τ D F)
    (hperm : F.Perm (bufs ++ live)) (hbl : ∀ b ∈ bufs, b ∉ live) (hR : RowsAtH M (regs .x10) rows bufs)
    (hcap : M.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 tables.length)
    (hc0 : ∀ k (h : k < rows.length), M.getMem (M.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
      BitVec.ofNat 64 (GenF.Layouts.VecEVecE.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 rows[k].1.length)
    (hc1 : ∀ k (h : k < rows.length), M.getMem (M.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
      BitVec.ofNat 64 (GenF.Layouts.VecEVecE.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap rows[k].2.length))
    (hT : TranscriptAtH env M (trAddr regs m) t' bs)
    (hpa : proofAddr M (trAddr regs m) = proofAddr m (trAddr regs m)) :
    At p i Q ret top rest 3042 r M := by
  refine epi hp hL hroom h16 hx2 (Out := TableSumcheckOut)
    (spec := fun r' m' lv => TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m
      r' m' lv) (fun r' m' h => hk r' m' h) h2 hM hrel fun r' => ?_
  obtain ⟨hnf, hrun'⟩ := tsc_ok_run (busForms := busForms) (fps := fps) hrun hr hop hc hcase
  unfold TableSumcheckPost
  rw [hrun']
  exact ⟨hnf, bufs, hperm, hbl, hR, hcap, hc0, hc1, hT, hpa⟩

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.to_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms to_post

end Rv64mc.ProofF.Bus.TableSumcheck
