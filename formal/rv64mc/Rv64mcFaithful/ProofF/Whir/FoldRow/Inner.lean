/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Inner

  **`fold_row`'s inner loop** (`Total.loop` on the pairs left, `body` each pass): from its head at pair `j` to the
  exit (label 919) with every pair of the round folded.

  ## Main results

  * `inner`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Body

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

theorem inner {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top rend P rc : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {n0 : Nat} {xs : List E} {aff : E} (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : WindowsH env top m) (hP8 : P.toNat % 8 = 0)
    (hPb : env.alloc.bottom ≤ P.toNat) (hn0 : xs.length ≤ n0) (hPt : P.toNat + 16 * n0 ≤ env.alloc.top)
    (hexit : ∀ R M, InX env top ret rend P rc regs m n0 xs aff R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1838, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = xs.length / 2 ∧ InI env top ret rend P rc regs m n0 xs aff j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 564, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun d R M hI ih => ?_
  obtain ⟨j, hjd, hI⟩ := hI
  have hj := hI.2.2.2.2.1
  exact body hp hlim hal hW hP8 hPb hn0 hPt
    (fun R' M' h => ih (d - 1) R' M' (by omega) ⟨j + 1, by omega, h⟩) hexit hI

end Rv64mc.ProofF.Whir.FoldRow

/-- info: 'Rv64mc.ProofF.Whir.FoldRow.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.FoldRow.inner
