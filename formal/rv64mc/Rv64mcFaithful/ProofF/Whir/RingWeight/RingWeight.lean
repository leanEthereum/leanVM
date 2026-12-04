/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.RingWeight

  **`RingWeight::evaluate` keeps its contract** (`RingEvalC`, `Contract.lean`) on any program holding its faithful
  template, from the parts' goals (`Parts.lean`), the template's Link facts and its callees' contracts. `run` composes
  the parts from the entry: P0, then the coefficients by induction on the coefficients left (`coefs`), each one's
  inner loop by induction on the coordinates left (`inner`, P1 to P7), then PX and PR; or, for the empty point, the
  empty point's loop by induction on the coefficients left (`empty`, PL), then PR. Every label is in some part: no
  code is proved here.

  ## Main results

  * `inner`, `coefs`, `empty`: the loops
  * `run`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Parts

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **Coefficient `k`'s inner loop**, from coordinate `j` (I0) to the next coefficient's head or X, by induction on
the coordinates left. -/
theorem inner (h1 : P1Goal env p i L n need) (h2 : P2Goal env p i L n need) (h3 : P3Goal env p i L n need)
    (h4 : P4Goal env p i L n need) (h5 : P5Goal env p i L n need) (h6 : P6Goal env p i L n need)
    (h7 : P7Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {k : Nat}
    (kK : ∀ r M, I0At X (k + 1) 0 r M → AtV p i Q ret top rest 240 r M)
    (kX : ∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M) :
    ∀ d j, X.n - j = d → ∀ r M, I0At X k j r M → AtV p i Q ret top rest 240 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hd r M h
    have hj := h.2.1.2.2.2.1
    exact h1 X Q ret top rest k j hH (h2 X Q ret top rest k j hH (h3 X Q ret top rest k j hH
      (h4 X Q ret top rest k j hH (h5 X Q ret top rest k j hH (h6 X Q ret top rest k j hH
        (h7 X Q ret top rest k j hH (fun r M h' => ih _ (by have := h'.2.1.2.2.2.1; omega) (j + 1) rfl r M h')
          kK kX)))))) r M h

/-- **The coefficients**, from coefficient `k`'s head (I0 at `(k, 0)`) to X, by induction on the coefficients
left. -/
theorem coefs (h1 : P1Goal env p i L n need) (h2 : P2Goal env p i L n need) (h3 : P3Goal env p i L n need)
    (h4 : P4Goal env p i L n need) (h5 : P5Goal env p i L n need) (h6 : P6Goal env p i L n need)
    (h7 : P7Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (kX : ∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M) :
    ∀ d k, X.nc - k = d → ∀ r M, I0At X k 0 r M → AtV p i Q ret top rest 240 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd r M h
    have hk := h.2.1.2.2.1
    exact inner h1 h2 h3 h4 h5 h6 h7 hH
      (fun r M h' => ih _ (by have := h'.2.1.2.2.1; omega) (k + 1) rfl r M h') kX _ 0 rfl r M h

/-- **The empty point's loop**, from coefficient `k` (EL) to R, by induction on the coefficients left. -/
theorem empty (hL : PLGoal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (kR : ∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) :
    ∀ d k, X.nc - k = d → ∀ r M, ELAt X k r M → AtV p i Q ret top rest 2046 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd r M h
    have hk := h.2.2.2.1
    exact hL X Q ret top rest k hH (fun r M h' => ih _ (by have := h'.2.2.2.1; omega) (k + 1) rfl r M h') kR r M h

/-- **`RingWeight::evaluate` from its entry**, for one call `X`: the parts composed, the loops by induction on what
is left, to the contract's return (`Rets`, through PR) or its exact stop (`Stops`, in P0). -/
theorem run (h0 : P0Goal env p i L n need) (h1 : P1Goal env p i L n need) (h2 : P2Goal env p i L n need)
    (h3 : P3Goal env p i L n need) (h4 : P4Goal env p i L n need) (h5 : P5Goal env p i L n need)
    (h6 : P6Goal env p i L n need) (h7 : P7Goal env p i L n need) (hX : PXGoal env p i L n need)
    (hL : PLGoal env p i L n need) (hR : PRGoal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (hk : Rets X p Q ret top rest) : AtV p i Q ret top rest 0 X.regs X.m := by
  have kR := hR X Q ret top rest hH hk
  have kX := hX X Q ret top rest hH kR
  obtain ⟨-, -, hE, -⟩ := id hH
  obtain ⟨g, hA, -, hτ⟩ := hE.1.2.2.2.1.2
  exact h0 X Q ret top rest hH (coefs h1 h2 h3 h4 h5 h6 h7 hH kX _ 0 rfl) kX (empty hL hH kR _ 0 rfl) kR
    X.regs X.m ⟨rfl, rfl, hE.1.2.2.2.1.1.2, g, hA, hτ⟩

/-- **`RingWeight::evaluate` keeps `RingEvalC`**, for every `need` with room for its frame (`0x180` bytes) and the
deepest callee's `n`, from the parts' goals, the template and its Link facts, the image's allocator and its static,
and the callees' contracts. -/
theorem total (h0 : P0Goal env p i L n need) (h1 : P1Goal env p i L n need) (h2 : P2Goal env p i L n need)
    (h3 : P3Goal env p i L n need) (h4 : P4Goal env p i L n need) (h5 : P5Goal env p i L n need)
    (h6 : P6Goal env p i L n need) (h7 : P7Goal env p i L n need) (hX : PXGoal env p i L n need)
    (hL' : PLGoal env p i L n need) (hR : PRGoal env p i L n need)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hAff : AffSpecT env p L.allocateFirstFit.idx)
    (hM : MemcpyGH env p L.memcpy.idx n) (hD : DeallocSpecTC env p L.deallocate.idx n)
    (hAF : AbortsH env p L.assertFailedUsizeUsize.idx 0) (hHt : HaltH env p L.halt.idx) (hn : 0x180 + n ≤ need) :
    RingEvalC env p i need := by
  intro w x live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨-, hst, -, ⟨⟨hown, -⟩, -⟩, hal⟩, hwin⟩ := id hpre
  subst hown
  let X : Ctx := ⟨env, regs, m, w, x, live, τ⟩
  have F : Fx env p i L n top m := ⟨hp, hL, hae, hDA, hAff, hM, hD, hAF, hHt, by omega, hal, hwin⟩
  exact run (X := X) h0 h1 h2 h3 h4 h5 h6 h7 hX hL' hR ⟨rfl, F, hpre, hstop⟩ hk

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.total
