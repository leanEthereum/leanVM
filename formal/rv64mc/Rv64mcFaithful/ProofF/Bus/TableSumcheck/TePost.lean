/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TePost

  **`table_sumcheck`'s `Err(TableSumcheckTerminal)` return against the Post**: after the sumcheck and every row, checked,
  with no terminal panic and the terminal not the claim, `tableSumcheckRust` is `none` and nothing panics; the
  epilogue then gives `TableSumcheckPost`'s `Err` arm.

  ## Main results

  * `not_rowsFail_some`, `te_post`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.NsPost

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **No row panics** when every row succeeds. -/
theorem not_rowsFail_some : ∀ {Z : List (Model.TableRust × Nat)} {t₁ t₂ : TState} {pt : List E}
    {rs : List (List E × List E)}, (Z.mapM (rowStep pt)).run t₁ = some (rs, t₂) → ¬ rowsFail (Z.map (·.1)) t₁
  | [], _, _, _, _, _ => by simp [rowsFail]
  | x :: Z, t₁, t₂, pt, rs, h => by
    simp only [List.mapM_cons, StateT.run_bind] at h
    simp only [rowStep, StateT.run_bind] at h
    rcases hx : (TM.nextScalars x.1.width).run t₁ with _ | ⟨vs, t'⟩
    · simp [hx] at h
    · simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      rcases hr : (Z.mapM (rowStep pt)).run t' with _ | ⟨rs', t''⟩
      · simp [hr] at h
      · intro hf
        simp only [List.map_cons, rowsFail] at hf
        rcases hf with h' | ⟨vs', t3, h1, h2⟩
        · rw [nextScalarsFail_none _ _ h'] at hx; exact absurd hx (by simp)
        · rw [hx] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rw [← h1.2] at h2
          exact not_rowsFail_some hr h2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The `Err(TableSumcheckTerminal)` return** (label 3042): after the sumcheck and every row, checked, with no
terminal panic and the terminal's limbs not the claim's, the blocks in use the caller's and the slot's tag and
error word written, the continuation's Post holds. -/
theorem te_post (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ D : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {cv : E} {t₁ t₂ : TState} {rows : List (List E × List E)}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t₂)) (hck : t₂.checked = true)
    (hop : ∀ tb ∈ tables, tb.opcode < 6) (hc : (tables.map TableRust.nConstraints).sum ≤ cps.length)
    (hnt : ¬ termsFail tables rows busForms fps)
    (hne : Model.limbs ((((tables.zip rows).zip busForms).zip
      (tableWeightsRust tables.length heights eqp ch.reverse)).foldl (termStep cps fps) (0, 0)).1 ≠ Model.limbs cv)
    {F : List Hole} {τ'' : Nat} {r : Reg → Word} {M : MachineState} (h2 : r .x2 = top + 18446744073709551040#64)
    (hM : Mx env (TableSumcheckOut regs m) live F τ'' top ret regs m M) (hlnd : live.Nodup)
    (hmem : ∀ b, b ∈ F ↔ b ∈ live)
    (s0 : M.getMem (regs .x10) = 18446744073709551615#64) (s8 : M.getMem (regs .x10 + 8#64) = 14#64) :
    At p i Q ret top rest 3042 r M := by
  have hpl : F.Perm live := (List.perm_ext_iff_of_nodup hM.nodup hlnd).2 hmem
  refine epi hp hL hroom h16 hx2 (Out := TableSumcheckOut)
    (spec := fun r' m' lv => TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m
      r' m' lv) (fun r' m' h => hk r' m' h) h2 hM
    ⟨fun b hb _ => hpl.mem_iff.2 hb, fun b hb hbl => absurd (hpl.mem_iff.1 hb) hbl⟩ fun r' => ?_
  unfold TableSumcheckPost
  have hne' : ¬ ((((tables.zip rows).zip busForms).zip
      (tableWeightsRust tables.length heights eqp ch.reverse)).foldl (termStep cps fps) (0, 0)).1 = cv :=
    fun h => hne (congrArg Model.limbs h)
  rw [tableSumcheckRust_run hrun hr, termsRust_eq hop hc hnt]
  simp only [hck, hne', ↓reduceIte]
  refine ⟨?_, hpl, ?_, ?_⟩
  · rintro (h | ⟨ch', c', t₁', h, h'⟩)
    · have := sumcheckFail_none _ _ _ h
      simp only [TM.sumcheck] at hrun
      rw [this] at hrun; exact absurd hrun (by simp)
    · rw [hrun] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rcases h' with h' | ⟨rows', t₂', h3, -, h5⟩
      · exact not_rowsFail_some hr h'
      · rw [hr] at h3
        simp only [Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, -⟩ := h3
        exact hnt h5
  · rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.tagOffset = regs .x10 from
      BitVec.add_zero _]
    exact s0
  · unfold ErrWordOk
    rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.f0 = regs .x10 + 8#64 from rfl, s8]
    decide

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.te_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms te_post

end Rv64mc.ProofF.Bus.TableSumcheck
