/-
  Rv64mcFaithful.ProofF.RingSwitch2.RingSwitch

  **`verifier::ring_switch::ring_switch` keeps its contract** (`RingSwitchC`, `Shared/Contracts/RingSwitch.lean`) on
  any program holding its faithful template, from its callees' contracts and the template's Link facts
  (`LinkOk`). `run` composes the parts (`Defs.lean`'s map) from the entry: A, then B (`Err`) or C to F, the
  coefficients' rows (G, the products H and I, the squarings J) by induction on what is left, K, the images (L, M)
  and the target's loop (N), each by induction on what is left, and O.

  ## Main results

  * `run`, `total`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.A
import Rv64mcFaithful.ProofF.RingSwitch2.E
import Rv64mcFaithful.ProofF.RingSwitch2.K
import Rv64mcFaithful.ProofF.RingSwitch2.L
import Rv64mcFaithful.ProofF.RingSwitch2.N
import Rv64mcFaithful.ProofF.RingSwitch2.O

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- **`ring_switch` from its entry**, for one call `X`: the parts composed, the loops by induction on what is left,
to the contract's return (`Ret`) or its exact stop (`Stp`). -/
theorem run {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hG : GrindCheckC X.env p L.grindCheck.idx GenF.Needs.Verifier.Transcript.Transcript.GrindCheck)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hAff : Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hHalt : HaltH X.env p L.halt.idx)
    (hMc : MemcpyGH X.env p L.memcpy.idx GenF.Needs.CompilerBuiltins.Mem.Memcpy)
    (hF8 : Frobenius8C X.env p L.frobenius8.idx GenF.Needs.Verifier.RingSwitch.Frobenius8)
    (hPE : PolyEvalC X.env p L.polyEval.idx GenF.Needs.Verifier.Multilinear.PolyEval)
    (hC : ClmulC X.env p L.clmul.idx GenF.Needs.Verifier.Field.Clmul)
    (hpre : HoldsTH.pre X.env need (fun regs m => RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ
      regs m ∧ HeapPre X.env.alloc X.live X.bp X.τ m) (X.regs .x1) X.top X.regs X.m)
    (hstop : Stp X p Q) (hRet : Ret X p Q rest) : At X p i Q rest 0 X.regs X.m := by
  -- the target's loop
  have tgt : ∀ n q, 8 - q = n → ∀ r M, TgtAt X q r M → At X p i Q rest 4678 r M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q hn r M hS
      have hq := hS.2.2.1
      exact partN hp hL hX hF8 hPE hC (fun r M h => ih _ (by have := h.2.2.1; omega) (q + 1) rfl r M h)
        (fun r M h => partO hp hL hX hD hRet h) hS
  -- the images
  have psi : ∀ n k b, (X.s.length - k) * 8 + (8 - b) = n → ∀ r M, PsiAt X k b r M →
      At X p i Q rest 2832 r M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k b hn r M hS
      obtain ⟨-, -, -, hb, _, _, _, _, _, -, hImg, -⟩ := id hS
      have hk := hImg.1
      refine partL hp hX (fun r M hE => partM hp hX (fun r M h => ?_) (fun r M h => ?_)
        (fun r M h => tgt _ 0 rfl r M h) hE) hS
      · exact ih _ (by have := h.2.2.2.1; omega) k (b + 1) rfl r M h
      · obtain ⟨-, -, -, -, _, _, _, _, _, -, hImg', -⟩ := id h
        exact ih _ (by have := hImg'.1; omega) (k + 1) 0 rfl r M h
  -- the coefficients' rows
  have row : ∀ n q, 8 - q = n → ∀ r M, CoefAt X q r M → At X p i Q rest 824 r M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q hn r M hS
      have hq := hS.2.2.2.1
      have hrow : ∀ r M, CoefAt X (q + 1) r M → At X p i Q rest 824 r M := fun r M h =>
        ih _ (by have := h.2.2.2.1; omega) (q + 1) rfl r M h
      have hdone : ∀ r M, CoefDone X r M → At X p i Q rest 2686 r M := fun r M h =>
        partK hp hL hX hD hAff hHalt hstop (fun r M h => psi _ 0 0 rfl r M h) (fun r M h => tgt _ 0 rfl r M h) h
      have sq : ∀ m j k, 64 - (8 * j + k) = m → ∀ r M, SqAt X q j k r M → At X p i Q rest 2452 r M := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihs =>
          intro j k hm r M hS
          obtain ⟨-, -, -, -, hj, hk, -⟩ := id hS
          exact partJ hp hX
            (fun r M h => ihs _ (by have := h.2.2.2.2.2.1; omega) j (k + 1) rfl r M h)
            (fun r M h => ihs _ (by have := h.2.2.2.2.1; omega) (j + 1) 0 rfl r M h) hrow hdone hS
      have mul : ∀ m b, 8 - b = m → ∀ r M, MulAt X q b r M → At X p i Q rest 1176 r M := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro b hm r M hS
          obtain ⟨-, -, -, _, _, _, _, _, -, hRw, -⟩ := id hS
          have hb := hRw.2.1
          exact partH hp hX (fun r M hE => partI hp hX
            (fun r M h => by
              obtain ⟨-, -, -, _, _, _, _, _, -, hRw', -⟩ := id h
              exact ihm _ (by have := hRw'.2.1; omega) (b + 1) rfl r M h)
            (fun r M h => sq _ 0 0 rfl r M h) hE) hS
      exact partG hp hX (fun r M h => mul _ 0 rfl r M h) hS
  refine partA hp hL hX hG hpre hstop fun r M hGr => ?_
  by_cases heq : r .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag
  · exact partC hp hL hLk hX hAff hDup hHalt hstop (fun r M h => partD hp hL hX hDup (fun r M h =>
      partE hp hL hX hDup (fun r M h => partF hp hL hLk hX hAff hDup hMc hHalt hstop
        (fun r M h => row _ 0 rfl r M h) h) h) h) hGr heq
  · exact partB hp hL hLk hX hD hRet hGr heq

/-- **`ring_switch` keeps `RingSwitchC`**, for every `need` at least the generated one, given the image's allocator,
the two static words the code loads, the template's Link facts and its callees' contracts. -/
theorem total {env : EnvH} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L)
    (hn : GenF.Needs.Verifier.RingSwitch.RingSwitch ≤ need) (hae : env.alloc = AllocEnv.image)
    (h1 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (h2 : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hG : GrindCheckC env p L.grindCheck.idx GenF.Needs.Verifier.Transcript.Transcript.GrindCheck)
    (hD : Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hAff : Alloc.AllocateFirstFit.AffSpecT env p L.allocateFirstFit.idx)
    (hDup : DuplexC env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hHalt : HaltH env p L.halt.idx)
    (hMc : MemcpyGH env p L.memcpy.idx GenF.Needs.CompilerBuiltins.Mem.Memcpy)
    (hF8 : Frobenius8C env p L.frobenius8.idx GenF.Needs.Verifier.RingSwitch.Frobenius8)
    (hPE : PolyEvalC env p L.polyEval.idx GenF.Needs.Verifier.Multilinear.PolyEval)
    (hC : ClmulC env p L.clmul.idx GenF.Needs.Verifier.Field.Clmul) :
    RingSwitchC env p i need := by
  intro t bs point s bp live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hr1, -⟩, -, -, ⟨⟨hown, -⟩, -⟩, -⟩, -⟩ := id hpre
  subst hown hr1
  let X : Ctx := ⟨env, regs, m, top, t, bs, point, s, own, live, τ⟩
  exact run (X := X) hp hL hLk (Ctx.Ok.of_entry hpre hn hae h1 h2) hG hD hAff hDup hHalt hMc hF8 hPE hC hpre
    hstop hk

end Rv64mc.ProofF.RingSwitch2

/-- info: 'Rv64mc.ProofF.RingSwitch2.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch2.total
