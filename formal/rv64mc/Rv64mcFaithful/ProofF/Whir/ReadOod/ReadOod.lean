/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.ReadOod

  **`read_ood` keeps `ReadOodC`** at the template, from the parts' goals (`Parts.lean`), the template's Link facts and
  its callees' contracts. `run` composes the parts from the entry: R0, then the samples' loop by induction on the
  samples left (`loop`, R1), then R2, which returns through the epilogue (`epi`).

  ## Main results

  * `loop`, `run`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Parts

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The samples' loop**, from sample `k` (R1) to R2, by induction on the samples left. -/
theorem loop (h1 : R1Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (k2 : ∀ zs t' r M, R2At X zs t' r M → AtV p i Q ret top rest 170 r M) :
    ∀ d k zs, X.vars - k = d → ∀ t' r M, R1At X k zs t' r M → AtV p i Q ret top rest 144 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k zs hd t' r M h
    have hk := h.2.2.1
    exact h1 X Q ret top rest k zs hH (fun z t' r M h' => ih _ (by omega) (k + 1) (zs ++ [z]) rfl t' r M h')
      (fun z => k2 (zs ++ [z])) t' r M h

/-- **`read_ood` from its entry**, for one call `X`: R0, the loop, R2, to the contract's return (`Rets`, through
the epilogue) or its exact stop (`Stops`, in the parts). -/
theorem run (h0 : R0Goal env p i L n need) (h1 : R1Goal env p i L n need) (h2 : R2Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest) :
    AtV p i Q ret top rest 0 X.regs X.m := by
  have k2 : ∀ zs t' r M, R2At X zs t' r M → AtV p i Q ret top rest 170 r M :=
    fun zs t' r M h => h2 X Q ret top rest zs hH hk t' r M h
  obtain ⟨hXe, -, hE, -⟩ := id hH
  obtain ⟨g, hA, -, hτ⟩ := hE.1.2.2.2.1.2
  exact h0 X Q ret top rest hH hk (fun t' r M h => loop h1 hH k2 _ 0 [] rfl t' r M h) (k2 []) X.regs X.m
    ⟨rfl, rfl, hE.1.2.2.2.1.1.2, g, hA, hτ⟩

/-- **`read_ood` keeps `ReadOodC`**, for every `need` with room for its frame (`0x60` bytes) and the deepest
callee's `n`, from the parts' goals, the template and its Link facts, the image's allocator and its static, and the
callees' contracts at `n`. -/
theorem total (h0 : R0Goal env p i L n need) (h1 : R1Goal env p i L n need) (h2 : R2Goal env p i L n need)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64)
    (hA : AffSpecT env p L.allocateFirstFit.idx) (hD : DeallocSpecTC env p L.deallocate.idx n)
    (hDx : DuplexC env p L.duplex.idx n) (hGr : GrindCheckC env p L.grindCheck.idx n)
    (hCO : AbortsH env p L.capacityOverflow.idx 0) (hPF : AbortsH env p L.panicFmt.idx 0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hH : HaltH env p L.halt.idx) (hn : 0x60 + n ≤ need) :
    ReadOodC env p i need := by
  intro t bs live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨-, hst, -, ⟨⟨hown, -⟩, -⟩, hal⟩, hwin⟩ := id hpre
  subst hown
  let X : Ctx := ⟨env, regs, m, t, bs, live, τ⟩
  have F : Fx env p i L n top m :=
    ⟨hp, hL, hae, hDA, hDA1, hA, hD, hDx, hGr, hCO, hPF, hPB, hH, by omega, hal, hwin⟩
  exact run (X := X) h0 h1 h2 ⟨rfl, F, hpre, hstop⟩ hk

end Rv64mc.ProofF.Whir.ReadOod

/-- info: 'Rv64mc.ProofF.Whir.ReadOod.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.ReadOod.total
