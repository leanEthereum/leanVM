/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.NovelEval

  **`novel_eval` keeps `NovelEvalC`** from its parts' goals (`Parts.lean`): the prologue P1, the passes (P2 to P5) by
  the values of `what` left, each pass's products (P3, P4) by the products left, the basis done P6, the sum (P7) by
  the coefficients left, the return P8.

  ## Main results

  * `run`: the run from the entry, from the goals
  * `total`: `NovelEvalC` from the goals, the template, the links and the callees' contracts
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Parts

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (DoReserveSpecT)
open Rv64mc.GenF.Verifier.Whir.NovelEval (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The sum** from term `i` on, by the coefficients left. -/
theorem sum_loop (h7 : P7Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {k : Nat} {bB : List Hole}
    (k7 : ∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M) :
    ∀ d j r M, X.count - j = d → N6At X k j bB r M → AtV p i Q ret top rest 888 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j r M hd h6
    have hj := h6.2.1
    exact h7 X Q ret top rest k j bB hH (fun r' M' h => ih _ (by omega) (j + 1) r' M' rfl h) k7 r M h6

/-- **Pass `k`'s products** from product `t` on, by the products left. -/
theorem prod_loop (h3 : P3Goal env p i L n need) (h4 : P4Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top) {k : Nat} {bB bD : List Hole}
    (k4 : ∀ r M, N4At X k bB bD r M → AtV p i Q ret top rest 776 r M) :
    ∀ d t r M, 2 ^ k - t = d → N2At X k t bB bD r M → AtV p i Q ret top rest 352 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t r M hd h2
    have ht := h2.2.2.1
    exact h3 X Q ret top rest k t bB bD hH (fun r' M' h3' =>
      h4 X Q ret top rest k t bB bD hH (fun r₂ M₂ h => ih _ (by omega) (t + 1) r₂ M₂ rfl h) k4 r' M' h3') r M h2

/-- **The passes** from pass `k` on, by the values of `what` left. -/
theorem pass_loop (h2 : P2Goal env p i L n need) (h3 : P3Goal env p i L n need) (h4 : P4Goal env p i L n need)
    (h5 : P5Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (k5 : ∀ k bB r M, N5At X k bB r M → AtV p i Q ret top rest 862 r M) :
    ∀ d k bB r M, X.what.length - k = d → N1At X k bB r M → AtV p i Q ret top rest 182 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k bB r M hd h1
    have hk := h1.1.2.2.2.2.2.1
    exact h2 X Q ret top rest k bB hH (fun bD r' M' h2' => prod_loop h3 h4 hH (fun r₂ M₂ h4' =>
      h5 X Q ret top rest k bB bD hH (fun bB' r₃ M₃ h => ih _ (by omega) (k + 1) bB' r₃ M₃ rfl h)
        (k5 (k + 1)) r₂ M₂ h4') _ 0 r' M' rfl h2') (k5 k bB) r M h1

/-- **`novel_eval` from its entry**, for one call `X`: P1, the passes, the basis done, the sum, the return. -/
theorem run (h1 : P1Goal env p i L n need) (h2 : P2Goal env p i L n need) (h3 : P3Goal env p i L n need)
    (h4 : P4Goal env p i L n need) (h5 : P5Goal env p i L n need) (h6 : P6Goal env p i L n need)
    (h7 : P7Goal env p i L n need) (h8 : P8Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (hk : Rets X p Q ret top rest) : AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨-, -, hE, -⟩ := id hH
  obtain ⟨g, hA, -, hτ⟩ := hE.1.2.2.2.1.2
  have k5 : ∀ k bB r M, N5At X k bB r M → AtV p i Q ret top rest 862 r M := fun k bB =>
    h6 X Q ret top rest k bB hH
      (fun r M h => sum_loop h7 hH (h8 X Q ret top rest k bB hH hk) _ 0 r M rfl h)
      (h8 X Q ret top rest k bB hH hk)
  exact h1 X Q ret top rest hH (fun bB r M h => pass_loop h2 h3 h4 h5 hH k5 _ 0 bB r M rfl h) (k5 0) X.regs X.m
    ⟨rfl, rfl, hE.1.2.2.2.1.1.2, g, hA, hτ⟩

/-- **`novel_eval` keeps `NovelEvalC`**, for every `need` with room for its frame (`0x1c0` bytes) and the deepest
callee's `n`, from the parts' goals, the template and its links, the image's allocator and its static, and the
callees' contracts at `n`. -/
theorem total (h1 : P1Goal env p i L n need) (h2 : P2Goal env p i L n need) (h3 : P3Goal env p i L n need)
    (h4 : P4Goal env p i L n need) (h5 : P5Goal env p i L n need) (h6 : P6Goal env p i L n need)
    (h7 : P7Goal env p i L n need) (h8 : P8Goal env p i L n need)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hD8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    (hA : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx n)
    (hD : DeallocSpecTC env p L.deallocate.idx n) (hR : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx n)
    (hC : ClmulC env p L.clmul.idx n) (hPF : AbortsH env p L.panicFmt.idx n) (hHt : HaltH env p L.halt.idx)
    (hn : 0x1c0 + n ≤ need) : NovelEvalC env p i need := by
  intro cs what live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨-, hstk, -, ⟨⟨hown, -⟩, -⟩, hal⟩, hwin⟩ := id hpre
  subst hown
  let X : Ctx := ⟨env, regs, m, cs, what, live, τ⟩
  have F : Fx env p i L n top m := ⟨hp, hL, hae, hDA, hD8, hA, hM, hD, hR, hC, hPF, hHt, by omega, hal, hwin⟩
  exact run (X := X) h1 h2 h3 h4 h5 h6 h7 h8 ⟨rfl, F, hpre, hstop⟩ hk

end Rv64mc.ProofF.Whir.NovelEval
