/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Parts

  **`multilinear_eval::<E>`'s parts as statements, and their composition**: each part a `def …Goal : Prop`, proved
  later as a theorem of that type; `total_of_parts` proves `MultilinearEvalEC` from them. Each goal runs from one cut
  predicate of `MultilinearEvalE/Cut.lean` to the next, in the continuation form: from the cut's state at its pc,
  given a continuation from each state it may reach, the run is total.

  | goal | labels | calls |
  | --- | --- | --- |
  | `EntryGoal` | 0 to 111, 967 or 980 | `allocate_first_fit`, `halt` |
  | `HeadGoal` | 111 to 138 or 161 | `Scaler::new` |
  | `TabGoal` | 138 to 138 or 105 | `Scaled::mul`, `deallocate`, `panic_bounds_check` |
  | `SpreadGoal` | 161 to 333 | |
  | `InnerGoal` | 333 to 333 or 105 | `panic_bounds_check` |
  | `LatchGoal` | 105 to 111 or 967 | `panic_bounds_check` |
  | `FinGoal` | 967 to 980 | `deallocate` |
  | `RetGoal` | 980 to the return | |

  The `panic_bounds_check` calls are never reached (the loop's index below its length, the last length `1`).
  `InnerGoal` covers 613 straight-line instructions (three inlined carry-less products by integer multiplication,
  Karatsuba, the reduction, the two stores) and `SpreadGoal` 172 (the bit reversals and masked pieces of `r`): their
  proofs cut them further, naming the intermediate products there.

  **Charges** (the heap's top over the parts, `multilinearEvalEP`): the entry's allocation charges `D` (`Hp … D`
  from then on); a table pass's `Scaler::new` places the table `bT` (`ScalerNewC` at `τ + D`, whose stop is
  `HeapStop` at `τ + D + tabT`, so at `multilinearEvalEP` from `τ`, since a table pass's half length is at most the
  first's), and `TlAt` states only the allocator with `bT` in use; the free brings the top back to `τ + D`
  (`Canon.hi_le`, or `Canon.hi_le_top` when `τ + D` passes the heap's top). The last free leaves the entry's blocks
  in use, the scoped post (drift `0`, no top bound in `HeapPost`).

  ## Main definitions

  * `AtO`, `Stops`, `Rets`, `Entry`, `EntryGoal`, `HeadGoal`, `TabGoal`, `SpreadGoal`, `InnerGoal`, `LatchGoal`,
    `FinGoal`, `RetGoal`

  ## Main results

  * `total_of_parts`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Cut

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (multilinearEvalEP MultilinearEvalEPre MultilinearEvalEPost MultilinearEvalEC)
open Rv64mc.GenF.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtO (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `MultilinearEvalEC` gives: `a0 = 2` without `Room` for `multilinearEvalEP t n`. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', HeapStop X.env.alloc X.τ (multilinearEvalEP X.mle.length X.pt.length) X.regs X.m r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `MultilinearEvalEC` gives: `MultilinearEvalEPost` with the entry's blocks in use
under `HeapPost` at drift `0`, the frame `HeapW` with the slot. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ MultilinearEvalEPost X.env X.mle X.pt X.live X.τ regs m r' m') m')
      (HeapW X.env X.live [] (SlotOut GenF.Layouts.ResultE.byteSize)) ret X.top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `MultilinearEvalEC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    MultilinearEvalEPre X.env X.mle X.pt X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret X.top
    X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (nN nM need : Nat)

/-- **The entry** (labels 0 to 104, 959 to 961, the stub 1001, 1002): the size check (the `Err` result, to the
epilogue), the copy's allocation (`halt` without room), the copy, the prologue's words; to the first pass, or to the
result's read for an empty point. -/
def EntryGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret → Stops X p Q →
    (∀ bO r M, HdAt X bO 0 r M → AtO p i Q ret X.top rest 222 r M) →
    (∀ r M, FnAt X r M → AtO p i Q ret X.top rest 1934 r M) →
    (∀ r M, RetAt X r M → AtO p i Q ret X.top rest 1960 r M) → AtO p i Q ret X.top rest 0 X.regs X.m

/-- **The pass head** (labels 111 to 137): `Scaler::new(point[k], len / 2)`, the half length's test (never taken),
the tag's; to the table loop or to the plain pass. -/
def HeadGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret → Stops X p Q →
    HdAt X bO k r M →
    (∀ bT r' M', TlAt X bO bT k 0 r' M' → AtO p i Q ret X.top rest 276 r' M') →
    (∀ r' M', PlAt X bO k r' M' → AtO p i Q ret X.top rest 322 r' M') → AtO p i Q ret X.top rest 222 r M

/-- **One step of a table pass** (labels 138 to 159, then 946 to 958 after the last, the stub 995 to 1000): the
bound's check (never taken), `Scaled::mul`, the store; after the last step the table freed. -/
def TabGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO bT k j r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    Stops X p Q → TlAt X bO bT k j r M →
    (∀ r' M', TlAt X bO bT k (j + 1) r' M' → AtO p i Q ret X.top rest 276 r' M') →
    (∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 210 r' M') → AtO p i Q ret X.top rest 276 r M

/-- **The plain pass's spread** (labels 161 to 332): `r`'s pieces and the loop's bounds. -/
def SpreadGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    PlAt X bO k r M → (∀ r' M', InAt X bO k 0 r' M' → AtO p i Q ret X.top rest 666 r' M') →
    AtO p i Q ret X.top rest 322 r M

/-- **One step of a plain pass** (labels 333 to 945, then 946, 947 after the last, the stub 995 to 1000): the
bound's check (never taken), `v · r` by the inlined product, the store. -/
def InnerGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k j r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    InAt X bO k j r M →
    (∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 666 r' M') →
    (∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 210 r' M') → AtO p i Q ret X.top rest 666 r M

/-- **The pass latch** (labels 105 to 110, 962 to 966, the stub 1003 to 1008): to the next pass, or after the last
to the result's read (its length check never taken). -/
def LatchGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    LtAt X bO k r M →
    (∀ r' M', HdAt X bO (k + 1) r' M' → AtO p i Q ret X.top rest 222 r' M') →
    (∀ r' M', FnAt X r' M' → AtO p i Q ret X.top rest 1934 r' M') → AtO p i Q ret X.top rest 210 r M

/-- **The result** (labels 967 to 979): `Ok(cur[0])` at the slot, the copy freed. -/
def FinGoal : Prop :=
  ∀ (X : Ctx) Q ret rest r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    FnAt X r M → (∀ r' M', RetAt X r' M' → AtO p i Q ret X.top rest 1960 r' M') →
    AtO p i Q ret X.top rest 1934 r M

/-- **The epilogue** (labels 980 to 994): the saves restored, the return. -/
def RetGoal : Prop :=
  ∀ (X : Ctx) Q ret rest r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    Rets X p Q ret rest → RetAt X r M → AtO p i Q ret X.top rest 1960 r M

variable {env p i L nN nM need}

/-- **`MultilinearEvalEC` from the goals**, at every `need` with room for the frame and the callees (`Fx`'s
`room…`). The passes by the coordinates left, each pass's loop by the steps left. -/
theorem total_of_parts (hE : EntryGoal env p i L nN nM need) (hH : HeadGoal env p i L nN nM need)
    (hT : TabGoal env p i L nN nM need) (hS : SpreadGoal env p i L nN nM need)
    (hI : InnerGoal env p i L nN nM need) (hL : LatchGoal env p i L nN nM need)
    (hF : FinGoal env p i L nN nM need) (hR : RetGoal env p i L nN nM need)
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L nN nM top m) :
    MultilinearEvalEC env p i need := by
  intro mle pt live own τ Q ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let X : Ctx := ⟨env, regs, m, top, mle, pt, live, τ⟩
  have hEn : Entry X need ret := hpre
  have F : Fx env p i L nN nM top m := hfx top m hpre.2 hpre.1.2.2.2.2 hpre.1.2.1
  have hst : Stops X p Q := hstop
  have hrt : Rets X p Q ret rest := hk
  have hret : ∀ r M, RetAt X r M → AtO p i Q ret top rest 1960 r M :=
    fun r M h => hR X Q ret rest r M rfl F hEn hrt h
  have hfin : ∀ r M, FnAt X r M → AtO p i Q ret top rest 1934 r M :=
    fun r M h => hF X Q ret rest r M rfl F hEn h hret
  refine hE X Q ret rest rfl F hEn hst (fun bO r M h0 => ?_) hfin hret
  -- the passes, by the coordinates left
  have pass : ∀ d k r M, X.n - k = d → HdAt X bO k r M → AtO p i Q ret top rest 222 r M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k r M hd hhd
      have hk := hhd.2.2.2.2.2.1
      have latch : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret top rest 210 r' M' := fun r' M' hlt =>
        hL X Q ret rest bO k r' M' rfl F hEn hlt (fun r₂ M₂ h => ih _ (by omega) (k + 1) r₂ M₂ rfl h) hfin
      refine hH X Q ret rest bO k r M rfl F hEn hst hhd (fun bT r₁ M₁ h1 => ?_) fun r₁ M₁ h1 => ?_
      · -- the table loop, by the steps left
        have tab : ∀ e j r M, 2 ^ (X.n - k - 1) - j = e → TlAt X bO bT k j r M →
            AtO p i Q ret top rest 276 r M := by
          intro e
          induction e using Nat.strong_induction_on with
          | _ e ihe =>
            intro j r M he htl
            have hj := htl.2.2.1
            exact hT X Q ret rest bO bT k j r M rfl F hEn hst htl
              (fun r' M' h => ihe _ (by omega) (j + 1) r' M' rfl h) latch
        exact tab _ 0 r₁ M₁ rfl h1
      · -- the plain loop, by the steps left
        refine hS X Q ret rest bO k r₁ M₁ rfl F hEn h1 fun r₂ M₂ h2 => ?_
        have inner : ∀ e j r M, 2 ^ (X.n - k - 1) - j = e → InAt X bO k j r M →
            AtO p i Q ret top rest 666 r M := by
          intro e
          induction e using Nat.strong_induction_on with
          | _ e ihe =>
            intro j r M he hin
            have hj := hin.2.2.1
            exact hI X Q ret rest bO k j r M rfl F hEn hin
              (fun r' M' h => ihe _ (by omega) (j + 1) r' M' rfl h) latch
        exact inner _ 0 r₂ M₂ rfl h2
  exact pass _ 0 r M rfl h0

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/--
info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.total_of_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.total_of_parts
