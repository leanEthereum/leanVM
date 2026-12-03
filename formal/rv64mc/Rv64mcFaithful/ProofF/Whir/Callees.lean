/-
  Rv64mcFaithful.ProofF.Whir.Callees

  **Wave W2's callee contracts of `verify_stacked_opening`** (`waves.md` 3.3) that no other track consumes, frozen
  with VSO's contract and cuts (`StackedOpening/Contract.lean`, `Cuts.lean`); `read_ood`'s, which `walk` consumes
  too, is in `Shared/Contracts/Whir.lean`. Each is a `ScopedXTH` (`scoped`: it owns nothing, returns with the live
  set it was given) whose stop is exactly the Model's `none` (a panic) or no `Room`. Peaks follow W1's convention:
  the sum of every allocation of the call, each `alignSize`-charged (`allocP`), so a peak is a function of the
  arguments alone.

  * `NovelEvalC`: `novel_eval(coefficients, what)` (`novel_basis` inlined): the coefficients' slice at `(a0, a1)`,
    `what`'s at `(a2, a3)`; `Model.novelEvalRust`'s limbs in `a0`, `a1`. It stops at `novel_basis`'s `assert!`, where
    the Model is `none`.
  * `GluedEvalC`: `GluedWeight::evaluate(&self, x) -> Result<E, VerifierError>` (`induced_weight` inlined): the
    `sret` slot in `a0`, the weight at `a1` (`GluedWeightAtH`), `x` at `(a2, a3)`; `Ok` with
    `Model.GluedWeightRust.evaluate`'s value, or `Err` where the Model is `none` but for `eq_eval`'s `assert_eq!`
    (`gluedFail`), where it stops.
  * `Closure1C`: `verify_stacked_opening`'s `evaluate_basis` closure (`StackWeight::evaluate` inlined): the closure's
    environment at `a0` (the claims' pointer and length, then a reference to `scales`), the point at `(a1, a2)`;
    `basisRust`'s limbs in `a0`, `a1`. It stops where the Model is `none` (a weight's or `dot`'s assertion), never at
    `&x[..variables]` (excluded by `PlacedFits`, a precondition: the Model's `take` does not panic there).

  ## Main definitions

  * `KListAtH`, `KSliceH`, `novelGrowP`, `novelP`, `NovelEvalPre`, `NovelEvalC`
  * `GluedWeightAtH`, `gluedFail`, `rootsLen`, `subspaceP`, `gluedP`, `GluedEvalPre`, `GluedEvalC`
  * `StackClaimsSliceH`, `PlacedFits`, `basisRust`, `ringEvalP`, `stackWeightP`, `closure1P`, `Closure1Pre`,
    `Closure1C`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Repr.Transcript
import Rv64mc.CoreH.Contract
import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.ProofF.Shared.Contracts (eqAboveP)

/-! ## `novel_eval` -/

/-- **The `K` words `ks` from `ptr`**, the end below `2^64`. -/
def KListAtH (m : MachineState) (ptr : Word) (ks : List Word) : Prop :=
  ptr.toNat + GenF.Layouts.K.byteSize * ks.length < 2 ^ 64 ∧
    ∀ k (h : k < ks.length), m.getMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k)) = ks[k]

/-- **A slice `&[K]` at `(ptr, len)`** for a callee whose stack pointer is `sp` (`ESliceH`'s shape): `len` the
length, the words from `ptr`, and a nonempty slice's pointer 8-aligned and its bytes in a window and outside the
callee's stack. -/
def KSliceH (env : EnvH) (sp ptr len : Word) (ks : List Word) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 ks.length ∧ KListAtH m ptr ks ∧
    (ks = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (GenF.Layouts.K.byteSize * ks.length) = true ∧
      (ptr.toNat + GenF.Layouts.K.byteSize * ks.length ≤ env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat)))

/-- **`novel_basis`'s growth** for `count` coefficients, over the `what` left, the basis of `len` elements in a
buffer of `cap`: per pass (while `len < count`), the products' `Vec` of `len` elements, then `extend`'s
`do_reserve_and_handle` where `cap < 2 len`, to `max (2 cap) (2 len) 4` elements (`RawVec`'s amortized growth, at
least `4` for an 8-byte element). -/
def novelGrowP (count : Nat) : List Word → Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: what, len, cap =>
    if count ≤ len then 0 else
      let cap' := if cap < 2 * len then max (max (2 * cap) (2 * len)) 4 else cap
      allocP (GenF.Layouts.K.byteSize * len) +
        (if cap < 2 * len then allocP (GenF.Layouts.K.byteSize * cap') else 0) + novelGrowP count what (2 * len) cap'

/-- **`novel_eval`'s peak**: `vec![K(1)]`, then `novel_basis`'s growth. -/
def novelP (count : Nat) (what : List Word) : Nat := allocP GenF.Layouts.K.byteSize + novelGrowP count what 1 1

/-- **`novel_eval`'s arguments**: both slices readable by it and kept. -/
def NovelEvalPre (env : EnvH) (cs : List E) (what : List Word) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  ESliceH env (regs .x2) (regs .x10) (regs .x11) cs m ∧
    KeptH env live [] (regs .x2) (regs .x10) (GenF.Layouts.E.byteSize * cs.length) ∧
    KSliceH env (regs .x2) (regs .x12) (regs .x13) what m ∧
    KeptH env live [] (regs .x2) (regs .x12) (GenF.Layouts.K.byteSize * what.length)

/-- **`novel_eval(coefficients, what) -> E`**, for every coefficients `cs` and `what`: where
`Model.novelEvalRust cs what` has a value, its limbs in `a0`, `a1`; it stops only without `Room` for
`novelP cs.length what` or where the Model is `none` (`novel_basis`'s `assert!`). It writes its stack, the allocator's
static and the heap outside the blocks in use. -/
def NovelEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (cs : List E) (what : List Word), ScopedXTH env p i need (NovelEvalPre env cs what)
    (fun _ _ _ _ r' _ => ∃ v, Model.novelEvalRust cs (what.map BF64.ofBitVec) = some v ∧
      r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => novelP cs.length what)
    (fun _ _ _ _ => Model.novelEvalRust cs (what.map BF64.ofBitVec) = none)

/-! ## `GluedWeight::evaluate` -/

/-- **A `GluedWeight` at `a` is `g`, owning `bs`** (`GenF.Layouts.GluedWeight`, niche-encoded): `Ood(point)` the
niche `2^64 - 1` in its first word and the point's `Vec<E>` at its field; `Queries` its `queries`' `Vec<u64>`, its
`query_weights`' `Vec<E>` (owning the blocks after the queries'), and `message_log` (below `2^64`). The `Queries`
first word, the queries' capacity, is below `2^61` (`VecAtH`), so never the niche. -/
def GluedWeightAtH (M : MachineState) (a : Word) : Model.GluedWeightRust → List Hole → Prop
  | .ood point, bs =>
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.GluedWeight.Ood.tag ∧
        EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Ood.f0) (point.map Model.limbs) bs
  | .queries ml qs qw, bs => ml < 2 ^ 64 ∧ ∃ bq bw, bs = bq ++ bw ∧
      U64VecAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Queries.queries) qs bq ∧
      EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Queries.query_weights) (qw.map Model.limbs) bw ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.GluedWeight.Queries.message_log) = BitVec.ofNat 64 ml

/-- **`GluedWeight::evaluate`'s panic**: `eq_eval`'s `assert_eq!` on an `Ood` point of another length. -/
def gluedFail (g : Model.GluedWeightRust) (x : List E) : Prop :=
  ∃ pt, g = .ood pt ∧ pt.length ≠ x.length

/-- **The number of `Subspace::new(mu)`'s roots** (`Model.subspaceRootsRust`'s length), so of its inverses and of
every `Subspace::at`'s values. -/
def rootsLen (mu : Nat) : Nat := ((Model.subspaceRootsRust mu).map List.length).getD 0

/-- **`Subspace::new(mu)` and `q` of its `at`s**: `subspace_roots`' peak (W1's `rootsP`), the inverses' buffer, one
`at` buffer per query. -/
def subspaceP (mu q : Nat) : Nat :=
  (48 * mu + 128) + allocP (GenF.Layouts.K.byteSize * rootsLen mu) +
    q * allocP (GenF.Layouts.K.byteSize * rootsLen mu)

/-- **`GluedWeight::evaluate`'s peak**: none for `Ood`; for `Queries` where `message_log` is `x`'s length,
`Subspace::new` and one `Subspace::at` per query weight zipped with a query (`subspaceP`); none where
`induced_weight` returns its `Err` first. -/
def gluedP (g : Model.GluedWeightRust) (x : List E) : Nat :=
  match g with
  | .ood _ => 0
  | .queries ml qs qw => if ml = x.length then subspaceP ml (min qs.length qw.length) else 0

/-- **`GluedWeight::evaluate`'s arguments**: the `sret` slot (F's `SlotH`) of a `Result<E, _>`; the weight `g` at
`a1`, 8-aligned, readable and kept, owning blocks in use in the heap; `x` at `(a2, a3)` readable and kept; the slot
apart from the weight and from a nonempty `x`. -/
def GluedEvalPre (env : EnvH) (g : Model.GluedWeightRust) (x : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    (regs .x11).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x11) GenF.Layouts.GluedWeight.byteSize ∧
    KeptH env live [] (regs .x2) (regs .x11) GenF.Layouts.GluedWeight.byteSize ∧
    (∃ gb, GluedWeightAtH m (regs .x11) g gb ∧ ∀ b ∈ gb, b ∈ live ∧ InHeapB env b) ∧
    ESliceH env (regs .x2) (regs .x12) (regs .x13) x m ∧
    KeptH env live [] (regs .x2) (regs .x12) (GenF.Layouts.E.byteSize * x.length) ∧
    Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11)
      GenF.Layouts.GluedWeight.byteSize ∧
    (x = [] ∨ Rv64mc.Spec.Transcript.Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x12)
      (GenF.Layouts.E.byteSize * x.length))

/-- **`GluedWeight::evaluate(&self, x) -> Result<E, VerifierError>`**, for every weight `g` and point `x`: the
Model's `Option E` in the slot (`ResultEAtH`), its `none` only without a panic and with a variant's discriminant at
`Err.f0` (`ErrWordOk`); it stops only without `Room` for
`gluedP g x` or at `eq_eval`'s assertion (`gluedFail`). It writes its stack, the slot, the allocator's static and
the heap outside the blocks in use. -/
def GluedEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (g : Model.GluedWeightRust) (x : List E), ScopedXTH env p i need (GluedEvalPre env g x)
    (fun _ _ regs _ _ m' => match g.evaluate x with
      | some v => ResultEAtH m' (regs .x10) (some v)
      | none => ResultEAtH m' (regs .x10) none ∧
          ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ gluedFail g x)
    (SlotOut GenF.Layouts.ResultE.byteSize) (fun _ _ => gluedP g x) (fun _ _ _ _ => gluedFail g x)

/-! ## `verify_stacked_opening`'s closure 1, `evaluate_basis` -/

/-- **The `n` claims `cs` from `ptr`** (`&[(StackWeight, E)]`), owning `bs`: claim `k`'s weight at `ptr + 80 k`
owning the `k`-th group of `bs` (`StackWeightAtH`, F's), its value at `+ 64`; the end below `2^64`. -/
def StackClaimsSliceH (M : MachineState) (ptr : Word) (cs : List (Model.StackWeightRust × E)) (bs : List Hole) :
    Prop :=
  ptr.toNat + GenF.Layouts.StackClaim.byteSize * cs.length < 2 ^ 64 ∧
    ∃ ebs : List (List Hole), ebs.length = cs.length ∧ bs = ebs.flatten ∧
      ∀ k (h : k < cs.length) (h' : k < ebs.length),
        StackWeightAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k + GenF.Layouts.StackClaim.f0))
          cs[k].1 ebs[k] ∧
        EAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k + GenF.Layouts.StackClaim.f1))
          (Model.limbs cs[k].2)

/-- **Every placed ring weight fits the point**: `variables` at most `n`, so `&x[..variables]` and `eq_above`'s
`len - variables` never panic. Where it fails the Rust panics and the Model (`take`, `drop`) does not. -/
def PlacedFits (n : Nat) (cs : List (Model.StackWeightRust × E)) : Prop :=
  ∀ c ∈ cs, ∀ pl w, c.1 = .placedRing pl w → pl.variableCount ≤ n

/-- **`evaluate_basis(point)`**, the Model's closure in `verifyStackedOpeningRust`, verbatim. -/
def basisRust (cs : List (Model.StackWeightRust × E)) (scales : List E) (point : List E) : Option E := do
  let weights ← cs.mapM fun c ↦ c.1.evaluate point
  Model.dotRust scales weights

/-- **`RingWeight::evaluate`'s peak** at a point it accepts: `ring_weight`'s copy of its point, after its
`assert_eq!` of the lengths. -/
def ringEvalP (w : Model.RingWeightRust) : Nat := allocP (GenF.Layouts.E.byteSize * w.point.length)

/-- **One weight's peak** at a point of `n` coordinates: `eq_eval` none; a ring weight's evaluation; a placed one's
`eq_above` (F's `eqAboveP`) and evaluation. -/
def stackWeightP (n : Nat) : Model.StackWeightRust → Nat
  | .eq _ => 0
  | .ring w => ringEvalP w
  | .placedRing pl w => eqAboveP (n - pl.variableCount) + ringEvalP w

/-- **The closure's peak**: the weights' buffer, then every weight's evaluation. -/
def closure1P (n : Nat) (cs : List (Model.StackWeightRust × E)) : Nat :=
  allocP (GenF.Layouts.E.byteSize * cs.length) + (cs.map fun c => stackWeightP n c.1).sum

/-- **The closure's arguments**: its environment at `a0` (8-aligned, readable, kept): the claims' pointer and their
count, then the address of `scales`' `Vec` header, whose pointer and length give `scales` (`ESliceH`, kept); the
claims (`StackClaimsSliceH`, readable and kept, their blocks in use in the heap); the point at `(a1, a2)`, readable
and kept; every placed ring weight fitting it. -/
def Closure1Pre (env : EnvH) (cs : List (Model.StackWeightRust × E)) (scales pt : List E) (live : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x10) 24 ∧ KeptH env live [] (regs .x2) (regs .x10) 24 ∧
    m.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 cs.length ∧
    (cs = [] ∨ ((m.getMem (regs .x10)).toNat % 8 = 0 ∧
      ReadOk env (regs .x2) (m.getMem (regs .x10)) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      KeptH env live [] (regs .x2) (m.getMem (regs .x10)) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      ∃ cb, StackClaimsSliceH m (m.getMem (regs .x10)) cs cb ∧ ∀ b ∈ cb, b ∈ live ∧ InHeapB env b)) ∧
    (m.getMem (regs .x10 + 16#64)).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (m.getMem (regs .x10 + 16#64)) 24 ∧
    KeptH env live [] (regs .x2) (m.getMem (regs .x10 + 16#64)) 24 ∧
    ESliceH env (regs .x2) (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64))
      (m.getMem (m.getMem (regs .x10 + 16#64) + 16#64)) scales m ∧
    KeptH env live [] (regs .x2) (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64))
      (GenF.Layouts.E.byteSize * scales.length) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * pt.length) ∧
    PlacedFits pt.length cs

/-- **`evaluate_basis(point) -> E`**, for every claims `cs`, scales and point: where `basisRust` has a value, its
limbs in `a0`, `a1`; it stops only without `Room` for `closure1P` or where `basisRust` is `none` (a weight's
assertion, or `dot`'s). It writes its stack, the allocator's static and the heap outside the blocks in use. -/
def Closure1C (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (cs : List (Model.StackWeightRust × E)) (scales pt : List E), ScopedXTH env p i need
    (Closure1Pre env cs scales pt)
    (fun _ _ _ _ r' _ => ∃ v, basisRust cs scales pt = some v ∧
      r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => closure1P pt.length cs) (fun _ _ _ _ => basisRust cs scales pt = none)

end Rv64mc.ProofF.Whir
