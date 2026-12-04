/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Parts

  **`eq_kernel`'s parts as statements, and their composition**: each part a `def …Goal : Prop`, proved later as a
  theorem of that type; `total_of_parts` proves `EqKernelC` from them. Each goal runs from one cut predicate of
  `EqKernel/Cut.lean` to the next, in the continuation form: from the cut's state at its pc, given a continuation from
  each state it may reach, the run is total.

  | goal | labels | calls |
  | --- | --- | --- |
  | `EntryGoal` | 0 to 116 or 982 | `capacity_overflow`, `allocate_first_fit`, `memset`, `halt` |
  | `HeadGoal` | 116 to 150 or 180 | `Scaler::new`, `slice_index_fail`, `panic_fmt` |
  | `TabGoal` | 150 to 150 or 110 | `Scaled::mul`, `deallocate` |
  | `SpreadGoal` | 180 to 357 | |
  | `InnerGoal` | 357 to 357 or 110 | |
  | `LatchGoal` | 110 to 116 or 982 | |
  | `RetGoal` | 982 to the return | |

  `InnerGoal` covers 625 straight-line instructions (three inlined carry-less products, Karatsuba, the reduction, the
  two stores) and `SpreadGoal` 177 (the bit reversals and masked pieces of `r`): their proofs cut them further at the
  map's labels, naming the intermediate products there.

  **Charges** (the heap's top over the parts, `eqKernelP`): the entry's allocation charges `D` (`Hp … D` from then
  on); a table pass's `Scaler::new` places the table `bT` (`ScalerNewC` at `τ + D`, whose stop is `HeapStop` at
  `τ + D + tabT`, so at `eqKernelP n` from `τ`), and `TlAt` states only the allocator with `bT` in use; the free
  brings the top back to `τ + D` (`Canon.hi_le`, or `Canon.hi_le_top` when `τ + D` passes the heap's top: every block
  in use then ends by `τ + D`, by `Ob` and the entry's `HeapPre`). So the stops are charged `D + tabT` where a table
  pass exists (`n ≥ 9`) and `D` otherwise, `eqKernelP n`.

  ## Main definitions

  * `AtO`, `Stops`, `Rets`, `Entry`, `EntryGoal`, `HeadGoal`, `TabGoal`, `SpreadGoal`, `InnerGoal`, `LatchGoal`,
    `RetGoal`

  ## Main results

  * `total_of_parts`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Cut

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (eqKernelD eqKernelP EqKernelPre EqKernelPost EqKernelC)
open Rv64mc.GenF.Verifier.Multilinear.EqKernel (Link tmpl)

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtO (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `EqKernelC` gives: `a0 = 2` without `Room` for `eqKernelP n`. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', HeapStop X.env.alloc X.τ (eqKernelP X.pt.length) X.regs X.m r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `EqKernelC` gives: `EqKernelPost` under `HeapPost` at `eqKernelD n`, the frame
`HeapW` with the slot. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m r' m' => HeapPost X.env.alloc X.live [] X.τ (eqKernelD X.pt.length)
        (EqKernelPost X.env X.pt X.live [] X.τ regs m r' m') m')
      (HeapW X.env X.live [] (SlotOut GenF.Layouts.Vec.byteSize)) ret X.top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `EqKernelC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => EqKernelPre X.env X.pt X.live [] X.τ regs m ∧
    HeapPre X.env.alloc X.live [] X.τ m) ret X.top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (nN nM need : Nat)

/-- **The entry** (labels 0 to 109, the stubs 26, 27 and 1010, 1011): the capacity check, the buffer's allocation
(`halt` without room), `memset`, the header, `out[0] = ONE`, the masks; to the first pass, or to the epilogue for an
empty point. -/
def EntryGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret → Stops X p Q →
    (∀ bO r M, HdAt X bO 0 r M → AtO p i Q ret X.top rest 232 r M) →
    (∀ r M, RetAt X r M → AtO p i Q ret X.top rest 1964 r M) → AtO p i Q ret X.top rest 0 X.regs X.m

/-- **The pass head** (labels 116 to 149, the stubs 997 to 1009): the slice's bound and the shift's checks (never
taken), `Scaler::new(point[k], 1 << k)`; to the table loop or to the plain pass. -/
def HeadGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret → Stops X p Q →
    HdAt X bO k r M →
    (∀ bT r' M', TlAt X bO bT k 0 r' M' → AtO p i Q ret X.top rest 300 r' M') →
    (∀ r' M', PlAt X bO k r' M' → AtO p i Q ret X.top rest 360 r' M') → AtO p i Q ret X.top rest 232 r M

/-- **One step of a table pass** (labels 150 to 166, then 167 to 179 after the last): `Scaled::mul`, the two stores;
after the last step the table freed. -/
def TabGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO bT k j r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    Stops X p Q → TlAt X bO bT k j r M →
    (∀ r' M', TlAt X bO bT k (j + 1) r' M' → AtO p i Q ret X.top rest 300 r' M') →
    (∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M') → AtO p i Q ret X.top rest 300 r M

/-- **The plain pass's spread** (labels 180 to 356): `r`'s pieces and the loop's bounds. -/
def SpreadGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    PlAt X bO k r M → (∀ r' M', InAt X bO k 0 r' M' → AtO p i Q ret X.top rest 714 r' M') →
    AtO p i Q ret X.top rest 360 r M

/-- **One step of a plain pass** (labels 357 to 981): `h = v · r` by the inlined product, the two stores. -/
def InnerGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k j r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    InAt X bO k j r M →
    (∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M') →
    (∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M') → AtO p i Q ret X.top rest 714 r M

/-- **The pass latch** (labels 110 to 115): to the next pass, or to the epilogue after the last. -/
def LatchGoal : Prop :=
  ∀ (X : Ctx) Q ret rest bO k r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    LtAt X bO k r M →
    (∀ r' M', HdAt X bO (k + 1) r' M' → AtO p i Q ret X.top rest 232 r' M') →
    (∀ r' M', RetAt X r' M' → AtO p i Q ret X.top rest 1964 r' M') → AtO p i Q ret X.top rest 220 r M

/-- **The epilogue** (labels 982 to 996): the saves restored, the return. -/
def RetGoal : Prop :=
  ∀ (X : Ctx) Q ret rest r M, X.env = env → Fx env p i L nN nM X.top X.m → Entry X need ret →
    Rets X p Q ret rest → RetAt X r M → AtO p i Q ret X.top rest 1964 r M

variable {env p i L nN nM need}

/-- **`EqKernelC` from the goals**, at every `need` with room for the frame and the callees (`Fx`'s `room…`). The
passes by the coordinates left, each pass's loop by the steps left. -/
theorem total_of_parts (hE : EntryGoal env p i L nN nM need) (hH : HeadGoal env p i L nN nM need)
    (hT : TabGoal env p i L nN nM need) (hS : SpreadGoal env p i L nN nM need)
    (hI : InnerGoal env p i L nN nM need) (hL : LatchGoal env p i L nN nM need)
    (hR : RetGoal env p i L nN nM need)
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L nN nM top m) :
    EqKernelC env p i need := by
  intro pt live own τ Q ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let X : Ctx := ⟨env, regs, m, top, pt, live, τ⟩
  have hEn : Entry X need ret := hpre
  have F : Fx env p i L nN nM top m := hfx top m hpre.2 hpre.1.2.2.2.2 hpre.1.2.1
  have hst : Stops X p Q := hstop
  have hrt : Rets X p Q ret rest := hk
  have hret : ∀ r M, RetAt X r M → AtO p i Q ret top rest 1964 r M :=
    fun r M h => hR X Q ret rest r M rfl F hEn hrt h
  refine hE X Q ret rest rfl F hEn hst (fun bO r M h0 => ?_) hret
  -- the passes, by the coordinates left
  have pass : ∀ d k r M, X.n - k = d → HdAt X bO k r M → AtO p i Q ret top rest 232 r M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k r M hd hhd
      have hk := hhd.2.2.2.2.2.1
      have latch : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret top rest 220 r' M' := fun r' M' hlt =>
        hL X Q ret rest bO k r' M' rfl F hEn hlt (fun r₂ M₂ h => ih _ (by omega) (k + 1) r₂ M₂ rfl h) hret
      refine hH X Q ret rest bO k r M rfl F hEn hst hhd (fun bT r₁ M₁ h1 => ?_) fun r₁ M₁ h1 => ?_
      · -- the table loop, by the steps left
        have tab : ∀ e j r M, 2 ^ k - j = e → TlAt X bO bT k j r M → AtO p i Q ret top rest 300 r M := by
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
        have inner : ∀ e j r M, 2 ^ k - j = e → InAt X bO k j r M → AtO p i Q ret top rest 714 r M := by
          intro e
          induction e using Nat.strong_induction_on with
          | _ e ihe =>
            intro j r M he hin
            have hj := hin.2.2.1
            exact hI X Q ret rest bO k j r M rfl F hEn hin
              (fun r' M' h => ihe _ (by omega) (j + 1) r' M' rfl h) latch
        exact inner _ 0 r₂ M₂ rfl h2
  exact pass _ 0 r M rfl h0

end Rv64mc.ProofF.Multilinear.EqKernel

/--
info: 'Rv64mc.ProofF.Multilinear.EqKernel.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.total_of_parts
