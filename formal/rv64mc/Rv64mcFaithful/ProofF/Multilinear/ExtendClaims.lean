/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims

  **`walk`'s claim loop meets `ExtendClaimsC`** (`<Vec<(StackWeight, E)>>::extend_desugared` over the claims'
  `FilterMap`) over any program holding its template, on the image's allocator, from `stack_point`'s (`StackPointC`),
  `memcpy`'s (`MemcpyGH`), `do_reserve_and_handle`'s (`DoReserveSpecT`) and `panic_bounds_check`'s (`AbortsH`)
  contracts. The parts: `entry` (the prologue, no claim), `head17` and `skip33` (a claim's placement looked up),
  `call47` (`stack_point`), `push58` (the claim built, the vector regrown), `copy66` (the claim pushed) and `exit86`
  (the return); the loop by induction on the claims left.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Exit

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared.Contracts (StackPointC ExtendClaimsC extendP ExtendClaimsFail)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The loop**, from label 17 or label 33 at claim `j`, `n` claims left. -/
theorem loop (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ)
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m0 (R0 .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, Iexit env top R0 m0 cs claims l live own τ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    ∀ n j, claims.length = j + n →
      (∀ R M, I17 env top R0 m0 cs claims l live own τ j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩) ∧
      (∀ R M, I33 env top R0 m0 cs claims l live own τ j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩) := by
  intro n
  induction n with
  | zero => exact fun j hn => ⟨fun R M hI => absurd hI.1 (by omega), fun R M hI => absurd hI.1 (by omega)⟩
  | succ n ih =>
    intro j hn
    obtain ⟨h17, h33⟩ := ih (j + 1) (by omega)
    have h47 : ∀ c pl R M, I47 env top R0 m0 cs claims l live own τ j c pl R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := fun c pl R M hI =>
      call47 F hI hstop fun R M hI => push58 F hI hstop fun R M hI => copy66 F hI h17 hx
    exact ⟨fun R M hI => head17 F hI hstop h47 h33 hx, fun R M hI => skip33 F hI hstop h47 h33 hx⟩

/-- **`walk`'s claim loop meets `ExtendClaimsC`**, with its 160 bytes of frame above its callees' need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hS : StackPointC env p L.stackPoint.idx needE) (hM : MemcpyGH env p L.memcpy.idx needE)
    (hR : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needE)
    (hO : AbortsH env p L.panicBoundsCheck.idx needE) :
    ExtendClaimsC env p i (160 + needE) := by
  intro cs claims l cbs bc lbs live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hP, hal⟩, hW⟩ := hpre
  have F : Fx env p i L needE top regs m cs claims l cbs bc lbs live own τ :=
    ⟨hp, hL, hae, hS, hM, hR, hO, by omega, hal, hW, hsp, hP.1, hP.2, hst⟩
  have hstop' : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m (regs .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ :=
    fun fr st r' m' h0 h1 => hstop fr st r' m' ⟨h0, h1⟩
  have hx : ∀ R M, Iexit env top regs m cs claims l live own τ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩ := fun R M hI => exit86 F hra hk hI
  exact entry F (loop F hstop' hx claims.length 0 (by omega)).1 hx

end Rv64mc.ProofF.Multilinear.ExtendClaims

/-- info: 'Rv64mc.ProofF.Multilinear.ExtendClaims.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.ExtendClaims.total
