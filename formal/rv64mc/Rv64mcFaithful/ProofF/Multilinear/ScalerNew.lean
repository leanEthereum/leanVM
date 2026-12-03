/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew

  **`<verifier::multilinear::Scaler>::new` meets `ScalerNewC`** over any program holding its template, on the image's
  allocator, from `allocate_first_fit`'s, `memset`'s and `halt`'s contracts. The parts: `entry` (the plain path),
  `entryT` (the allocation), then per limb `outer48` and per table `unrolled`, `loop227`, `tail240` (`limb`, by
  recursion on the tables left), and `fin265`.

  ## Main results

  * `limb`, `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Entry
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.EntryT
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Outer
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Unrolled
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Inner
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Tail
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Fin

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.BytecodeNew (MemsetH)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **A limb's tables**, from table `j` (label 57) on: each table's first 32 entries, the inner loop, the tail. -/
theorem limb (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t : Nat}
    (h2r : regs .x2 = top)
    (h48 : ∀ R M, I48 env top live τ regs m0 P r (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩)
    (h265 : ∀ R M, I265 env top live τ regs m0 P r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, M⟩) :
    ∀ k j, j + k = 10 → ∀ R M, I57 env top live τ regs m0 P r t j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩
  | 0, _, _ => unrolled F h2r fun R' M' h => loop227 F h2r
      (tail240 F (fun _ _ h => absurd h.2.1 (by omega)) h48 h265) 31 0 R' M' rfl h
  | k + 1, j, hk => unrolled F h2r fun R' M' h => loop227 F h2r
      (tail240 F (limb F h2r h48 h265 k (j + 1) (by omega)) h48 h265) 31 0 R' M' rfl h

/-- **`Scaler::new` meets `ScalerNewC`**, with its 208 bytes of frame above `memset`'s need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hM : MemsetH env p L.memset.idx needM) (hH : HaltH env p L.halt.idx) :
    ScalerNewC env p i (208 + needM) := by
  intro re live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hHP⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  obtain ⟨g, hAg, -, hτ⟩ := hHP
  have F : Fx env p i L needM top m := ⟨hp, hL, hA, hae, hF, hM, hH, by omega, hal, hW⟩
  refine entry F hra hsp hP hAg hst hk fun R M hu h2 h19 h18 h10 hM' => ?_
  subst hM'
  refine entryT F hsp hP hAg hτ hst hstop (fun P R M hI => ?_) hu R h2 h19 h18 h10
  have hfin := fin265 F hra hsp hP hu hk (P := P)
  have H1 := outer48 F hsp (t := 1) (limb F hsp (t := 1) (fun _ _ h => absurd h.1 (by omega)) hfin 10 0 rfl)
  exact outer48 F hsp (t := 0) (limb F hsp (t := 0) H1 hfin 10 0 rfl) R M hI

end Rv64mc.ProofF.Multilinear.ScalerNew
