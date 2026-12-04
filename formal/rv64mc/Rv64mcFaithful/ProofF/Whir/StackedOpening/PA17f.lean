import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17c
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17e
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17x

/-!
# A17 (labels 1804 to 1898), composed

From C14: `a17_r1` (`vec![None; μ]`, to `S1810`), `a17_sc` (`sumcheck`, to `S1828` or its `Err` at 1944),
`a17_fr` (the Option vec freed, the checked test, to `S1846` or unchecked at 1961), `a17_d` (the concats, closure 1,
the rotated point freed, to C15); the exits by `e1944_ok` and `u1961_ok` to `D1` or `D2`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

theorem a17_proof : A17Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub F hH k15 k1 k2 t' r M hC
  obtain ⟨hFN, r19, r20, r21, r23, r25, hRs, hPRs⟩ := hC
  obtain ⟨⟨g, lv, hK⟩, hP7, hTr, hE⟩ := k17_of_fn hFN
  exact a17_r1 hH hP7
    (fun _ _ h => a17_sc hH hP7 hRs hPRs
      (fun tail c' t2 _ _ h => a17_fr hH (fun _ _ h => a17_d hH hP7 (fun w0 => k15 tail c' w0 t2) h)
        (fun _ _ h => u1961_ok hH k1 k2 h) h)
      (fun _ _ h => e1944_ok hH k1 k2 h) h)
    hK hTr hE ⟨r19, r20, r21, r23, r25⟩

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_proof

end Rv64mc.ProofF.Whir.StackedOpening
