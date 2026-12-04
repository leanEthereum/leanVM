/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Closure1

  **`verify_stacked_opening`'s closure 1 keeps its contract** (`Closure1C`, `Whir/Callees.lean`) on any program
  holding its template, from the parts' goals (`Closure1/Parts.lean`), the template's Link facts and its callees'
  contracts. `run` composes the parts from the entry: B1, then the claims' loop by induction on the claims left
  (`loop`, B2), then B3 to the return.

  ## Main results

  * `loop`, `run`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Parts

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The claims' loop**, from claim `k` (CL) to CT, by induction on the claims left. -/
theorem loop (hB2 : B2Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {wp : Word} {bW : List Hole}
    (kT : ∀ ws r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M) :
    ∀ d k, X.cs.length - k = d → ∀ ws r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd ws r M h
    have hk := h.2.2.2.1
    exact hB2 X Q ret top rest wp bW k ws hH (fun ws' => ih _ (by omega) (k + 1) rfl ws') kT r M h

/-- **Closure 1 from its entry**, for one call `X` whose claims own `cb`: B1, the loop, B3. -/
theorem run (hB1 : B1Goal env p i L n need) (hB2 : B2Goal env p i L n need) (hB3 : B3Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest)
    (hcb : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)) :
    AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨-, -, hE, -⟩ := id hH
  obtain ⟨g, hA, -, hτ⟩ := hE.1.2.2.2.1.2
  have kT : ∀ wp ws bW r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M :=
    fun wp ws bW => hB3 X Q ret top rest hH hk wp ws bW
  exact hB1 X Q ret top rest hH (fun wp bW => loop hB2 hH (fun ws => kT wp ws bW) _ 0 rfl []) kT X.regs X.m
    ⟨rfl, rfl, hE.1.2.2.2.1.1.2, hcb, g, hA, hτ⟩

/-- **Closure 1 keeps `Closure1C`**, for every `need` with room for its frame (`0xc0` bytes) and the deepest
callee's `n`, from the parts' goals, the template and its Link facts, the image's allocator and its static, and the
callees' contracts at `n`. -/
theorem total (hB1 : B1Goal env p i L n need) (hB2 : B2Goal env p i L n need) (hB3 : B3Goal env p i L n need)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hA : AffSpecT env p L.allocateFirstFit.idx)
    (hEq : EqEvalC env p L.eqEval.idx n) (hRW : RingEvalC env p L.evaluate.idx n)
    (hAb : EqAboveC env p L.eqAbove.idx n) (hCl : ClmulC env p L.clmul.idx n) (hDot : DotC env p L.dot.idx n)
    (hD : DeallocSpecTC env p L.deallocate.idx n) (hHt : HaltH env p L.halt.idx) (hn : 0xc0 + n ≤ need) :
    Closure1C env p i need := by
  intro cs scales pt live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨-, hstk, -, ⟨⟨hown, hP⟩, -⟩, hal⟩, hwin⟩ := id hpre
  subst hown
  have hcb : cs = [] ∨ ∃ cb, StackClaimsSliceH m (m.getMem (regs .x10)) cs cb ∧
      ∀ b ∈ cb, b ∈ live ∧ InHeapB env b := by
    rcases hP.2.2.2.2.1 with h | ⟨-, -, -, h⟩
    · exact .inl h
    · exact .inr h
  have hcb' : ∃ cb, cs = [] ∨ (StackClaimsSliceH m (m.getMem (regs .x10)) cs cb ∧
      ∀ b ∈ cb, b ∈ live ∧ InHeapB env b) := by
    rcases hcb with h | ⟨cb, h⟩
    · exact ⟨[], .inl h⟩
    · exact ⟨cb, .inr h⟩
  obtain ⟨cb, hcb⟩ := hcb'
  let X : Ctx := ⟨env, regs, m, cs, cb, scales, pt, live, τ⟩
  have F : Fx env p i L n top m := ⟨hp, hL, hae, hDA, hA, hEq, hRW, hAb, hCl, hDot, hD, hHt,
    by omega, hal, hwin⟩
  exact run (X := X) hB1 hB2 hB3 ⟨rfl, F, hpre, hstop⟩ hk hcb

end Rv64mc.ProofF.Whir.Closure1

/-- info: 'Rv64mc.ProofF.Whir.Closure1.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.Closure1.total
