/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Run

  **`sumcheck` composed from its parts**: the round loop by strong induction on the rounds left (`loop_ok`), and the
  whole call over a fixed ghost allocator (`run`), from the entry (`entry_ok`), the error exit (`err_ok`), the
  epilogue (`exit_ok`), and the round's parts 2 to 5 stated as `Parts` (`round`: parts 2 and 3, dispatching on the
  equality's tag at label 74; `grind`: part 4 from `Gd` or `Gd0`; `push`: part 5), which `Sumcheck.lean` supplies.

  ## Main definitions

  * `At`: the executor's goal at a label of the call
  * `Parts`: what parts 2 to 5 prove, over one call

  ## Main results

  * `loop_ok`, `slot_off`, `run`, `total_of`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Entry
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Err

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Runtime.FromElemOpt (Unwritten unwritten_of)
open LeanVM.Parameters (E)

/-- **The executor's goal** at program counter `pc` of the call. -/
abbrev At (X : Ctx) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (rest : List Frame) (pc : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, X.regs .x1, X.top⟩ :: rest, R, M⟩

/-- **What parts 2 to 5 prove** over one call, each from its cut to the next cuts' continuations: `round` (parts 2
and 3) from `Rd k` (label 72) to `Gd k` (333), `Gd0 k` (212) or `Er` (497); `grind` (part 4) from `Gd k` or
`Gd0 k` to `Smp k` (415) or `Er`; `push` (part 5) from `Smp k` to `Rd (k + 1)` or `RetS` (513). -/
structure Parts (X : Ctx) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (rest : List Frame) :
    Prop where
  round : ∀ k, (∀ R M, Gd X k R M → At X p i Q rest 666 R M) → (∀ R M, Gd0 X k R M → At X p i Q rest 424 R M) →
    (∀ R M, Er X R M → At X p i Q rest 994 R M) → ∀ R M, Rd X k R M → At X p i Q rest 144 R M
  grind : ∀ k, (∀ R M, Smp X k R M → At X p i Q rest 830 R M) → (∀ R M, Er X R M → At X p i Q rest 994 R M) →
    (∀ R M, Gd X k R M → At X p i Q rest 666 R M) ∧ ∀ R M, Gd0 X k R M → At X p i Q rest 424 R M
  push : ∀ k, (∀ R M, Rd X (k + 1) R M → At X p i Q rest 144 R M) →
    (∀ R M, RetS X R M → At X p i Q rest 1026 R M) → ∀ R M, Smp X k R M → At X p i Q rest 830 R M

/-- `Rd k` has `k < n`. -/
theorem Rd.lt {X : Ctx} {k : Nat} {R : Reg → Word} {M : MachineState} (h : Rd X k R M) : k < X.n := by
  obtain ⟨_, _, _, _, ⟨-, -, -, -, hk, -⟩, -⟩ := h
  exact hk

/-- **The round loop**, by strong induction on the rounds left. -/
theorem loop_ok {X : Ctx} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (P : Parts X p i Q rest) (her : ∀ R M, Er X R M → At X p i Q rest 994 R M)
    (hret : ∀ R M, RetS X R M → At X p i Q rest 1026 R M) :
    ∀ k R M, Rd X k R M → At X p i Q rest 144 R M := by
  suffices h : ∀ d k, X.n - k = d → ∀ R M, Rd X k R M → At X p i Q rest 144 R M from fun k => h _ k rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd R M hR
    have hk := hR.lt
    have hS : ∀ R M, Smp X k R M → At X p i Q rest 830 R M :=
      P.push k (fun R' M' hR' => ih _ (by omega) (k + 1) rfl R' M' hR') hret
    exact P.round k (P.grind k hS her).1 (P.grind k hS her).2 her R M hR

/-- `TranscSlotPre`'s slot of `n` bytes is on the caller's stack or below the stack limit. -/
theorem slot_off {env : EnvH} {live bs : List Hole} {sp a slot : Word} {n : Nat} {t : Model.TState}
    {m : MachineState} (h : TranscSlotPre env live bs sp a slot n t m) (hn : 0 < n) :
    slot.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ slot.toNat := by
  obtain ⟨-, -, -, -, hdS, -, -, -, -, -⟩ := h
  have := env.layout
  have := env.alloc_ok
  unfold DstOk at hdS
  omega

/-- **`sumcheck` over a fixed ghost allocator `g`**: from `Pre` and `g` in memory below `τ`, the contract's post,
write set and stops, given its parts. -/
theorem run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hLk : LinkOk L) (hae : env.alloc = AllocEnv.image) {need needF : Nat}
    (hneed : GenF.Needs.Verifier.Transcript.Sumcheck ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    (hparts : ∀ (X : Ctx) (Q : State rvIsa → Prop) (rest : List Frame), X.env = env → X.Ok need →
      Cx X.env X.live X.bs X.top X.regs X.m → Unwritten X.env X.live X.regs X.m (X.regs .x10) 40 → Stop X p Q →
      Parts X p i Q rest)
    (g : LHeap) (live bs : List Hole) (τ : Nat) (t : Model.TState) (claim : E) (eqs : List (Option E)) :
    HoldsTH env p i need
      (fun regs m => Pre env t bs claim eqs live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m _ m' => HeapPost env.alloc live [] τ (allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
        (Spec env t bs claim eqs live regs m m') m')
      (HeapW env live [] Out)
      (fun regs _ r' _ => r' .x10 = 2 ∧ (¬ Room env.alloc τ (sumcheckP (regs .x14).toNat (regs .x16).toNat) ∨
        sumcheckFail (regs .x14).toNat eqs ([], claim) t)) := by
  intro Q ret top rest regs m ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨hP, hAM, hτ⟩, hal⟩, hW⟩ hstop hk
  subst h1
  let X : Ctx := ⟨env, regs, m, top, t, bs, claim, eqs, live, τ⟩
  have O : X.Ok need := ⟨hneed, hstk, hal, hW, hae⟩
  have hroom := O.room'
  have C : Cx X.env X.live X.bs X.top X.regs X.m :=
    NextScalars.cx_of hW (by omega) hal h2 hAM.1 (slotPre_shrink hP.2.1)
  have U : Unwritten X.env X.live X.regs X.m (X.regs .x10) 40 :=
    unwritten_of hAM.1 (slot_off hP.2.1 (by decide)) hP.2.1.2.2.2.2.2.2.1
  have hx16 : (regs .x16).toNat = X.n := by
    rw [hP.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · rfl
    · have := eqs_win (X := X) hP
      change eqs.length = 0 ∨ (regs .x15).toNat + 24 * eqs.length ≤ 0xc0000000 at this
      omega
  have hS : Stop X p Q := fun fr st r' m' h hacc => hstop fr st r' m' (by
    show r' .x10 = 2 ∧ (¬ Room env.alloc τ (sumcheckP (regs .x14).toNat (regs .x16).toNat) ∨ _)
    rw [hx16]; exact h) hacc
  have P := hparts X Q rest rfl O C U hS
  have hret : ∀ R M, RetS X R M → At X p i Q rest 1026 R M := fun R M hR => exit_ok hp O hk hR
  exact entry_ok hp hL hLk O C U hF hH hP hAM hτ h2 hst hS hret
    (loop_ok P (fun R M hE => err_ok hp hL O C hDe hnF hret hE) hret 0)

/-- **`sumcheck` keeps its contract, given its parts** (`run` over every ghost allocator). -/
theorem total_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hLk : LinkOk L) (hae : env.alloc = AllocEnv.image) {need needF : Nat}
    (hneed : GenF.Needs.Verifier.Transcript.Sumcheck ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    (hparts : ∀ (X : Ctx) (Q : State rvIsa → Prop) (rest : List Frame), X.env = env → X.Ok need →
      Cx X.env X.live X.bs X.top X.regs X.m → Unwritten X.env X.live X.regs X.m (X.regs .x10) 40 → Stop X p Q →
      Parts X p i Q rest) :
    SumcheckC env p i need := by
  rw [sumcheckC_iff]
  intro t bs claim eqs live own τ
  refine HoldsTH.of_forall (fun g => run hp hL hLk hae hneed hF hH hDe hnF hparts g live bs τ t claim eqs)
    fun _ _ _ _ ⟨⟨hown, hpre⟩, g, hat, _, hτ⟩ => ?_
  subst hown
  exact ⟨g, ⟨⟨rfl, hpre⟩, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

end Rv64mc.ProofF.Transcript.Sumcheck
