/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Loop

  **The two loops of `spec_extend`**: the inner loop (pc 184, label 92) by induction over the terms left, from `Cl k j`
  to `Sf k` (`inner_ok` per term), and the outer loop (pc 100, label 50) by induction over the forms left, from `Ou k`
  to the exit (`head_ok`, the inner loop, `store_ok`), then `exit_ok` to the return.

  ## Main results

  * `inner_loop`, `outer_loop`, `loops_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Inner
import Rv64mcFaithful.ProofF.Layout.SpecExtend.Head
import Rv64mcFaithful.ProofF.Layout.SpecExtend.Store
import Rv64mcFaithful.ProofF.Layout.SpecExtend.Exit

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
  {ebsL : List (List Hole)} {sbs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The inner loop**: from `Cl k j` at pc 184, with at most `d` terms left, to the store (`Sf k`, pc 76). -/
theorem inner_loop (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {k : Nat}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hsf : ∀ R M, Sf env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩) :
    ∀ d j R M, Cl env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k j R M → (∀ f, src[k]? = some f → f.terms.length ≤ j + d) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  intro d
  induction d with
  | zero =>
    intro j R M hC hd
    obtain ⟨-, -, -, -, -, -, -, f, -, -, -, -, -, -, -, hf, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hC
    exact absurd (hd f hf) (by omega)
  | succ d ih =>
    intro j R M hC hd
    exact inner_ok F hstop hsf (fun R' M' hC' => ih (j + 1) R' M' hC' fun f hf => by have := hd f hf; omega) R M hC

/-- **The outer loop**: from `Ou k` at pc 100 (`k < n`, at most `d + 1` forms left) to the exit's continuation. -/
theorem outer_loop (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hexit : ∀ R M, Ou env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs
      src ebsL sbs src.length R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩) :
    ∀ d k R M, Ou env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k R M → R .x25 = BitVec.ofNat 64 k → k < src.length → src.length ≤ k + 1 + d →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro d
  induction d with
  | zero =>
    intro k R M hO h25 hk hd
    refine head_ok F hstop (fun R' M' hS => store_ok F hexit (fun _ _ _ _ hk1 => absurd hk1 (by omega)) R' M' hS)
      (fun R' M' hC => inner_loop F hstop (fun R'' M'' hS => store_ok F hexit
        (fun _ _ _ _ hk1 => absurd hk1 (by omega)) R'' M'' hS) ((src[k]?.map (·.terms.length)).getD 0) 0 R' M' hC
        fun f hf => by simp [hf]) R M hO h25 hk
  | succ d ih =>
    intro k R M hO h25 hk hd
    have hn : ∀ R' M', Ou env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length)
        fs src ebsL sbs (k + 1) R' M' → R' .x25 = BitVec.ofNat 64 (k + 1) → k + 1 < src.length →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R', M'⟩ :=
      fun R' M' hO' h25' hk' => ih (k + 1) R' M' hO' h25' hk' (by omega)
    exact head_ok F hstop (fun R' M' hS => store_ok F hexit hn R' M' hS)
      (fun R' M' hC => inner_loop F hstop (fun R'' M'' hS => store_ok F hexit hn R'' M'' hS)
        ((src[k]?.map (·.terms.length)).getD 0) 0 R' M' hC
        fun f hf => by simp [hf]) R M hO h25 hk

/-- **Both loops and the exit**: from `Ou 0` at pc 100 (some form to clone) to the return with the post. -/
theorem loops_ok (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (specExtendP fs src (memNat m (regs .x10).toNat))
        (SpecExtendPost fs src ebsL.flatten live own τ regs m r' m') m')
        (HeapW env live own FormOut) ret top R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState)
    (hO : Ou env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL sbs
      0 R M) (h25 : R .x25 = 0#64) (hn : 0 < src.length) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ :=
  outer_loop F hstop (fun R M h => exit_ok F hk R M h.toE) src.length 0 R M hO h25 hn (by omega)

end Rv64mc.ProofF.Layout.SpecExtend
