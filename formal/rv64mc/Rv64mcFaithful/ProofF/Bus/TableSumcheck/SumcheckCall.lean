/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.SumcheckCall

  **`table_sumcheck`'s `sumcheck` call** (labels 85 to 92): `sumcheck(sp + 0x198, tr, target, 4, opts, n)` through
  `SumcheckC` (a hypothesis), its result in the frame's `0x198` to `0x1c0`; to the result's test (label 93).

  ## Main results

  * `sc_call`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Mem
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`sumcheck`'s post** at the slot `sl` and the transcript `trp`, for `count = 4`: `Ok` with the point's
`Vec<E>` (its buffers new and in use) and the claim, the transcript `t'`, its proof's address kept; or an `Err` with
the live set as it was and not at `absorb`'s panic. -/
def ScPost (env : EnvH) (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)) (sl trp : Word)
    (live live' : List Hole) (M M' : MachineState) : Prop :=
  match (Model.TM.sumcheck claim 4 eqs).run t with
  | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      EVecAtH M' (sl + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
      EAtH M' (sl + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
      TranscriptAtH env M' trp t' bs ∧ proofAddr M' trp = proofAddr M trp
  | none => live'.Perm live ∧ M'.getMem (sl + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
      ErrWordOk M' (sl + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧ ¬ sumcheckFail 4 eqs ([], claim) t

set_option maxHeartbeats 125000 in -- one executor run over the call and its pre's and post's facts
set_option rv_sym.heap true in
/-- **Labels 85 to 92**: from `sumcheck`'s arguments (the frame's slot at `0x198`, the transcript `trp` at `top + 24`,
the claim's limbs at `top + 8`, `top + 16`, the options at `q`) to label 93, with `SumcheckC`'s post (`ScPost`) and the
registers the code keeps; the stop is `sumcheck`'s. -/
theorem sc_call (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needS : Nat} (hSC : SumcheckC env p L.sumcheck.idx needS)
    (hroom : env.stackLimit.toNat + 0x240 + needS ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    {t : Model.TState} {bs : List Hole} {claim : E} {eqs : List (Option E)} {trp q : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h26 : r .x26 = q)
    (h16' : r .x16 = BitVec.ofNat 64 eqs.length)
    (m258 : M.getMem (top + 24#64) = trp) (m250 : M.getMem (top + 16#64) = (Model.limbs claim).2)
    (m248 : M.getMem (top + 8#64) = (Model.limbs claim).1)
    (hpre : TranscSlotPre env lv bs (top + 18446744073709551040#64) trp (top + 18446744073709551448#64)
      GenF.Layouts.ResultVecEE.byteSize t M)
    (hin : InputOk env lv (top + 18446744073709551040#64) trp q (GenF.Layouts.OptionE.byteSize * eqs.length))
    (hal : eqs = [] ∨ q.toNat % 8 = 0)
    (hopt : ∀ k (h : k < eqs.length),
      OptEAtH M (q + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) (eqs[k].map Model.limbs))
    (hn : eqs.length ≤ 0x0555555555555555)
    (w258 : inWindow (top + 24#64) 8 = true) (w250 : inWindow (top + 16#64) 8 = true)
    (w248 : inWindow (top + 8#64) 8 = true)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room env.alloc τ' (sumcheckP 4 eqs.length) ∨ sumcheckFail 4 eqs ([], claim) t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' lv' (g' : LHeap), r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x18 = r .x18 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x26 = q →
      FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        (trp.toNat ≤ a.toNat ∧ a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize)) M M' →
      AllocAt env.alloc M' g' lv' → PostRel lv [] τ' (allocP (GenF.Layouts.E.byteSize * eqs.length)) lv' →
      env.Static M' → M'.code = M.code →
      ScPost env t bs claim eqs (top + 18446744073709551448#64) trp lv lv' M M' →
      At p i Q ret top rest 186 r' M') :
    At p i Q ret top rest 170 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -, -, hst, hW, -⟩ := id hM
  have hW' := hW.callee (top' := top + 18446744073709551040#64) (by bv_omega)
  have hlen : (BitVec.ofNat 64 eqs.length).toNat = eqs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : (4#64).toNat = 4 := rfl
  subst m258
  obtain ⟨hbs, ⟨hT, hd0, hr0, hap⟩, hoa, hoq, hd, hal8, hof, hat, haq, hab⟩ := hpre
  obtain ⟨hin1, hin2, hin3⟩ := hin
  have hR := And.intro h2 (And.intro h26 h16')
  unfold At
  rv_introT hR
  rv_symTH hp stop [186] with [hL] using [hSC t bs claim eqs lv [] τ']
  all_goals try first
    | exact w258
    | exact w250
    | exact w248
    | exact hr0
    | exact hoa
    | exact hoq
    | exact hof
    | exact hin1
    | exact hin2
    | exact ⟨g, hA, by simp, hτ⟩
    | (rw [h4, hlen] at hs_2; exact hs_2)
  obtain ⟨g', lv', hA', hP', hpost⟩ := hret1_16
  rw [hlen] at hP'
  simp only [h4] at hpost
  refine hk _ m1 lv' g' rfl rfl rfl rfl rfl rfl hret1_14 hA' hP' hret1_15 hret1_17 ?_
  unfold ScPost
  rcases hrun : (Model.TM.sumcheck claim 4 eqs).run t with _ | ⟨⟨pt, c⟩, t'⟩ <;> simp only [hrun] at hpost ⊢
  · exact hpost
  · obtain ⟨bufs, h1, h2, h3, -, h5⟩ := hpost
    exact ⟨bufs, h1, h2, h3, h5⟩

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.sc_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sc_call

end Rv64mc.ProofF.Bus.TableSumcheck
