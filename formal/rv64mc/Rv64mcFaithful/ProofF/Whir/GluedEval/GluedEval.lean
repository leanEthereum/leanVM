/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.GluedEval

  **`GluedWeight::evaluate` keeps `GluedEvalC`**, from its parts' goals (`Parts.lean`): the parts composed in
  continuation form, the inverses' loop, the queries' loop and each query's coordinates' loop by strong induction on
  what is left, from the entry (G0) to the contract's return (`Rets`, through B8) or its exact stop (`Stops`, in the
  parts). No code is left outside the goals.

  ## Main results

  * `invs`, `coords`, `queries`, `run`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Parts

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Whir.GluedWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The inverses' loop**, from root `i'`'s head (G2) to G3, by induction on the roots left. -/
theorem invs (hB2 : B2Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word}
    {qw : List E} {roots : List K} {bR bI : List Hole}
    (k3 : ∀ r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M) :
    ∀ d i', roots.length - i' = d → ∀ r M, G2At X ml qs qw roots i' bR bI r M → AtV p i Q ret top rest 118 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i' hd r M h
    have hi : i' < roots.length := h.2.1
    exact hB2 X Q ret top rest ml qs qw roots i' bR bI hH
      (fun r M h' => ih _ (by omega) (i' + 1) rfl r M h') k3 r M h

/-- **Query `k`'s coordinates' loop**, from coordinate `j`'s head (G5) to `what`'s free (G7) or the next query (G8),
by induction on the coordinates left. -/
theorem coords (hI1 : I1Goal env p i L n need) (hI2 : I2Goal env p i L n need) (hI3 : I3Goal env p i L n need)
    (hI4 : I4Goal env p i L n need) (hI5 : I5Goal env p i L n need) (hI6 : I6Goal env p i L n need)
    (hI7 : I7Goal env p i L n need) (hI8 : I8Goal env p i L n need) (hI9 : I9Goal env p i L n need)
    (hI10 : I10Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word}
    {qw : List E} {s : Model.SubspaceRust} {k : Nat} {bR bI bW : List Hole}
    (k7 : ∀ r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M)
    (k8 : ∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) :
    ∀ d j, min X.x.length (whatK s qs k).length - j = d → ∀ r M, G5At X ml qs qw s k j bR bI bW r M →
      AtV p i Q ret top rest 380 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hd r M h
    have hj : j < min X.x.length (whatK s qs k).length := h.1.2.2.1
    refine hI1 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h1 => ?_) r M h
    refine hI2 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h2 => ?_) r M h1
    refine hI3 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h3 => ?_) r M h2
    refine hI4 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h4 => ?_) r M h3
    refine hI5 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h5 => ?_) r M h4
    refine hI6 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h6 => ?_) r M h5
    refine hI7 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h7 => ?_) r M h6
    refine hI8 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h8 => ?_) r M h7
    refine hI9 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h9 => ?_) r M h8
    exact hI10 X Q ret top rest ml qs qw s k j bR bI bW hH (fun r M h' => ih _ (by omega) (j + 1) rfl r M h') k7 k8
      r M h9

/-- **The queries' loop**, from query `k`'s body (G4) to GE, by induction on the queries left. -/
theorem queries (hB4 : B4Goal env p i L n need) (hB5 : B5Goal env p i L n need) (hB6 : B6Goal env p i L n need)
    (hI1 : I1Goal env p i L n need) (hI2 : I2Goal env p i L n need) (hI3 : I3Goal env p i L n need)
    (hI4 : I4Goal env p i L n need) (hI5 : I5Goal env p i L n need) (hI6 : I6Goal env p i L n need)
    (hI7 : I7Goal env p i L n need) (hI8 : I8Goal env p i L n need) (hI9 : I9Goal env p i L n need)
    (hI10 : I10Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word}
    {qw : List E} {s : Model.SubspaceRust} {bR bI : List Hole}
    (kE : ∀ r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M) :
    ∀ d k, min qw.length qs.length - k = d → ∀ r M, G4At X ml qs qw s k bR bI r M →
      AtV p i Q ret top rest 316 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd r M h
    have hk : k < min qw.length qs.length := h.2.2.1
    have k8 : ∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M :=
      fun r M h8 => hB6 X Q ret top rest ml qs qw s k bR bI hH (fun r M h' => ih _ (by omega) (k + 1) rfl r M h')
        kE r M h8
    exact hB4 X Q ret top rest ml qs qw s k bR bI hH
      (fun bW r M h5 => coords hI1 hI2 hI3 hI4 hI5 hI6 hI7 hI8 hI9 hI10 hH
        (fun r M h7 => hB5 X Q ret top rest ml qs qw s k bR bI bW hH k8 r M h7) k8 _ 0 rfl r M h5)
      (fun bW r M h7 => hB5 X Q ret top rest ml qs qw s k bR bI bW hH k8 r M h7) k8 r M h

/-- **`GluedWeight::evaluate` from its entry**, for one call `X`: the parts composed, the loops by induction on what
is left, to the contract's return (`Rets`, through B8) or its exact stop (`Stops`, in the parts). -/
theorem run (hB1 : B1Goal env p i L n need) (hB2 : B2Goal env p i L n need) (hB3 : B3Goal env p i L n need)
    (hB4 : B4Goal env p i L n need) (hB5 : B5Goal env p i L n need) (hB6 : B6Goal env p i L n need)
    (hB7 : B7Goal env p i L n need) (hB8 : B8Goal env p i L n need) (hI1 : I1Goal env p i L n need)
    (hI2 : I2Goal env p i L n need) (hI3 : I3Goal env p i L n need) (hI4 : I4Goal env p i L n need)
    (hI5 : I5Goal env p i L n need) (hI6 : I6Goal env p i L n need) (hI7 : I7Goal env p i L n need)
    (hI8 : I8Goal env p i L n need) (hI9 : I9Goal env p i L n need) (hI10 : I10Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest) (h0 : G0At X X.regs X.m) :
    AtV p i Q ret top rest 0 X.regs X.m := by
  have kX : ∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M := hB8 X Q ret top rest hH hk
  have kE : ∀ ml qs qw s bR bI r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M :=
    fun ml qs qw s bR bI => hB7 X Q ret top rest ml qs qw s bR bI hH kX
  have k3 : ∀ ml qs qw roots bR bI r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M :=
    fun ml qs qw roots bR bI => hB3 X Q ret top rest ml qs qw roots bR bI hH
      (fun s r M h4 => queries hB4 hB5 hB6 hI1 hI2 hI3 hI4 hI5 hI6 hI7 hI8 hI9 hI10 hH (kE ml qs qw s bR bI) _ 0 rfl
        r M h4) (fun s => kE ml qs qw s bR bI)
  exact hB1 X Q ret top rest hH kX
    (fun ml qs qw roots bR bI r M h2 => invs hB2 hH (k3 ml qs qw roots bR bI) _ 0 rfl r M h2) k3 X.regs X.m h0

/-- **`GluedWeight::evaluate` keeps `GluedEvalC`**, for every `need` with room for its frame (`0x1c0` bytes) and the
deepest callee's `n`, from the parts' goals, the template and its Link facts, the image's allocator and its static,
and the callees' contracts at `n`. -/
theorem total (hB1 : B1Goal env p i L n need) (hB2 : B2Goal env p i L n need) (hB3 : B3Goal env p i L n need)
    (hB4 : B4Goal env p i L n need) (hB5 : B5Goal env p i L n need) (hB6 : B6Goal env p i L n need)
    (hB7 : B7Goal env p i L n need) (hB8 : B8Goal env p i L n need) (hI1 : I1Goal env p i L n need)
    (hI2 : I2Goal env p i L n need) (hI3 : I3Goal env p i L n need) (hI4 : I4Goal env p i L n need)
    (hI5 : I5Goal env p i L n need) (hI6 : I6Goal env p i L n need) (hI7 : I7Goal env p i L n need)
    (hI8 : I8Goal env p i L n need) (hI9 : I9Goal env p i L n need) (hI10 : I10Goal env p i L n need)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hD8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    (hRoots : SubspaceRootsC env p L.subspaceRoots.idx n) (hAff : AffSpecT env p L.allocateFirstFit.idx)
    (hInv : KInvC env p L.inv.idx n) (hEq : EqEvalC env p L.eqEval.idx n) (hAt : SubspaceAtC env p L.«at».idx n)
    (hD : DeallocSpecTC env p L.deallocate.idx n) (hHt : HaltH env p L.halt.idx) (hn : 0x1c0 + n ≤ need) :
    GluedEvalC env p i need := by
  intro g x live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨-, -, -, ⟨⟨hown, hP⟩, hHP⟩, hal⟩, hwin⟩ := id hpre
  subst hown
  obtain ⟨gb, hgw, hgb⟩ := hP.2.2.2.2.1
  let X : Ctx := ⟨env, regs, m, g, gb, x, live, τ⟩
  have F : Fx env p i L n top m := ⟨hp, hL, hae, hDA, hD8, hRoots, hAff, hInv, hEq, hAt, hD, hHt,
    by have := hpre.1.2.1; omega, hal, hwin⟩
  obtain ⟨h, hA, -, hτ⟩ := hHP
  exact run (X := X) hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hI1 hI2 hI3 hI4 hI5 hI6 hI7 hI8 hI9 hI10 ⟨rfl, F, hpre, hstop⟩
    hk ⟨rfl, rfl, hP, hgw, hgb, h, hA, hτ⟩

end Rv64mc.ProofF.Whir.GluedEval

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.total
