/-
  Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims

  **Track F's contract of `walk`'s claim loop** (wave F3, draft until a statement review):
  `<Vec<(StackWeight, E)>>::extend_desugared` over `column_claims.iter().filter_map(|c| c.on_stack(&layout))`
  (`GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45`, 100 instructions), in the exact-stop total
  shape `ContractXTH` (`WFcommon.md` sections 2 to 4).

  The code: the iterator `(ptr, end, &layout)` at `a1`, read at entry; for each 48-byte `ColumnClaim` from `ptr` to
  `end`, `layout.placements[column]` (`panic_bounds_check` past its length), skipped when `None`; else
  `stack_point(&placement, &claim.point, layout.stack_log)` into its frame, the `Eq` weight with the claim's value
  pushed (`do_reserve_and_handle(self, len, 1, 80)` when full, then `memcpy` of the 80 bytes). The Model's step is
  `claims.filterMap (Model.onStackRust layout)` (`walkRust`'s claim loop).

  **Rust-only panics.** `panic_bounds_check` where a claim's column is past `placements.len()`, where the Model's
  `getD` skips the claim: stated as `Fail` (exactly the code's condition; the post carries its negation), with the
  Model lemma that it is unreachable on decodable input owed by track E (`status.md`). `stack_point`'s
  `capacity_overflow` where a placement's `variables` exceeds `stack_log`: excluded in `Pre` (every committed
  placement fits the stack), owed likewise.

  L's `LayoutAtH`, `HdrH`, `growsP`, `capTo` come from `Multilinear/Pending.lean` until L merges.

  ## Main definitions

  * `claimCost`, `extendP`, `ClaimArrH`, `ExtendClaimsPre`, `ExtendClaimsPost`, `ExtendClaimsFail`,
    `ExtendClaimsC`

  ## Main results

  * `EVecAtH.offFree`, `ExtendClaimsPre.point_offFree`: each claim's point is `OffFree` (one block in use), as
    `StackPointPre` asks at the inner call.
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.StackPoint
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mcFaithful.ProofF.Multilinear.Pending
import Rv64mc.Model.Walk

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.Heap
  Rv64mc.Heap.Llff
open Rv64mc.ProofF.Multilinear.Pending (LayoutAtH HdrH growsP capTo)

/-- **One claim's allocations**: `stack_point`'s peak for the claim's point and its placement's selector bits, none
when the column has no placement. -/
def claimCost (l : Model.LayoutRust) (c : ColumnClaim) : Nat :=
  match l.placements.getD c.column none with
  | some p => stackPointP c.point.length (l.stackLog - p.variableCount)
  | none => 0

/-- **The loop's peak and drift** from `self`'s capacity `cap` and length `len`: the vector's regrowths to the
pushed claims and every claim's allocations (the selector points are freed, the stacked points kept). -/
def extendP (l : Model.LayoutRust) (claims : List ColumnClaim) (cap len : Nat) : Nat :=
  growsP GenF.Layouts.StackClaim.byteSize cap (len + (claims.filterMap (Model.onStackRust l)).length) +
    (claims.map (claimCost l)).sum

/-- **The claims' array from `p`**: `claims.length` 48-byte `ColumnClaim`s, each owning its point's blocks
`cbs[k]`. -/
def ClaimArrH (M : MachineState) (p : Word) (claims : List ColumnClaim) (cbs : List (List Hole)) : Prop :=
  p.toNat + GenF.Layouts.ColumnClaim.byteSize * claims.length < 2 ^ 64 ∧ cbs.length = claims.length ∧
    ∀ k (h : k < claims.length) (h' : k < cbs.length),
      ColumnClaimAtH M (p + BitVec.ofNat 64 (GenF.Layouts.ColumnClaim.byteSize * k)) claims[k] cbs[k]

/-- **The loop's arguments**: `self` the claims `cs` at `a0`, owning exactly `own` (distinct), its header where
`HdrH` says; the iterator at `a1` (8-aligned, readable): the claims' array from `ptr` to `end = ptr + 48 n`
(`ClaimArrH`, owning `cbs`), readable and kept when nonempty, each claim's point in blocks in use the call does not
own, and `&layout` with `layout` at it (8-aligned, readable, kept; `LayoutAtH`, owning `bc` and `lbs`, its blocks in
use and not owned); `self`'s header apart from the array, the layout and every block they own; every placement a claim
names fits `stack_log`. -/
def ExtendClaimsPre (env : EnvH) (cs : List (Model.StackWeightRust × E)) (claims : List ColumnClaim)
    (l : Model.LayoutRust) (cbs : List (List Hole)) (bc : Word) (lbs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize ∧ StackClaimsAtH m (regs .x10) cs own ∧
    own.Nodup ∧ (regs .x11).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x11) 24 ∧
    let ptr := m.getMem (regs .x11)
    let lp := m.getMem (regs .x11 + 16#64)
    m.getMem (regs .x11 + 8#64) = ptr + BitVec.ofNat 64 (GenF.Layouts.ColumnClaim.byteSize * claims.length) ∧
    ClaimArrH m ptr claims cbs ∧
    (claims = [] ∨ ptr.toNat % 8 = 0 ∧
      ReadOk env (regs .x2) ptr (GenF.Layouts.ColumnClaim.byteSize * claims.length) ∧
      KeptH env live own (regs .x2) ptr (GenF.Layouts.ColumnClaim.byteSize * claims.length) ∧
      ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ ptr.toNat ∨
        ptr.toNat + GenF.Layouts.ColumnClaim.byteSize * claims.length ≤ (regs .x10).toNat)) ∧
    lp.toNat % 8 = 0 ∧ ReadOk env (regs .x2) lp GenF.Layouts.Layout.byteSize ∧
    KeptH env live own (regs .x2) lp GenF.Layouts.Layout.byteSize ∧ LayoutAtH m lp l bc lbs ∧
    ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ lp.toNat ∨
      lp.toNat + GenF.Layouts.Layout.byteSize ≤ (regs .x10).toNat) ∧
    (∀ b ∈ cbs.flatten ++ lbs, b ∈ live ∧ b ∉ own ∧
      ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)) ∧
    ∀ c ∈ claims, ∀ p, l.placements.getD c.column none = some p → p.variableCount ≤ l.stackLog

/-- **The loop's failure**: a claim whose column is past the placements, where the code calls
`panic_bounds_check`. -/
def ExtendClaimsFail (claims : List ColumnClaim) (l : Model.LayoutRust) : Prop :=
  ∃ c ∈ claims, l.placements.length ≤ c.column

/-- **The loop's result, exact**: no claim's column is past the placements (`¬ ExtendClaimsFail`); `self` is `cs`
then `claims.filterMap (Model.onStackRust l)`, owning `bufs`, fresh or recycled; the live set is `bufs` and the
entry's without `own`, up to order; the capacity is `capTo`'s from the entry's for the result's length; the claims'
array and the layout unchanged (`walk` reads the layout and drops the claims afterwards). -/
def ExtendClaimsPost (cs : List (Model.StackWeightRust × E)) (claims : List ColumnClaim) (l : Model.LayoutRust)
    (cbs : List (List Hole)) (bc : Word) (lbs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ¬ ExtendClaimsFail claims l ∧
    (∃ bufs, StackClaimsAtH m' (regs .x10) (cs ++ claims.filterMap (Model.onStackRust l)) bufs ∧
      live'.Perm (bufs ++ live.diff own) ∧ (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧
      memNat m' (regs .x10).toNat = capTo (memNat m (regs .x10).toNat)
        (cs.length + (claims.filterMap (Model.onStackRust l)).length)) ∧
    ClaimArrH m' (m.getMem (regs .x11)) claims cbs ∧ LayoutAtH m' (m.getMem (regs .x11 + 16#64)) l bc lbs

/-- **`walk`'s claim loop**, total with exact stops, for every vector of claims, column claims and layout (and the
blocks the claims and the layout own): the
`ContractXTH` with `ExtendClaimsPre`, `ExtendClaimsPost`, `self`'s header (`a0`, 24 bytes) as `Out`, peak and drift
`extendP` from `self`'s capacity and length at entry, and the stop `a0 = 2` only without `Room` or where
`ExtendClaimsFail`. The owner's theorem: `Multilinear.ExtendClaims.total_image`. -/
def ExtendClaimsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs claims l cbs bc lbs, ContractXTH env p i need (ExtendClaimsPre env cs claims l cbs bc lbs)
    (ExtendClaimsPost cs claims l cbs bc lbs)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize)
    (fun regs m => extendP l claims (memNat m (regs .x10).toNat) cs.length)
    (fun regs m => extendP l claims (memNat m (regs .x10).toNat) cs.length)
    (fun _ _ _ _ _ => ExtendClaimsFail claims l)

/-- **A `Vec<E>`'s elements lie in one block of `live`** when every block it owns is in `live`: its buffer. -/
theorem EVecAtH.offFree {env : EnvH} {M : MachineState} {a : Word} {es : List (Word × Word)} {bs live : List Hole}
    (h : EVecAtH M a es bs) (hl : ∀ b ∈ bs, b ∈ live) :
    OffFree env live (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) (GenF.Layouts.E.byteSize * es.length) := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hlen, -, -, hbuf, -, -, hbs⟩ := h
  rw [hp]
  rcases Nat.eq_zero_or_pos es.length with h0 | h0
  · exact .inl (by rw [h0]; rfl)
  rcases hbuf with ⟨hz, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · simp [GenF.Layouts.E.byteSize] at hz; omega
  refine .inr (.inr ⟨b, hl b (by rw [hbs]; simp), by omega, ?_⟩)
  have := le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at this hbsz ⊢
  omega

/-- **Each claim's point is `OffFree` at entry** under `ExtendClaimsPre`: the claim's `Vec<E>` owns `cbs[k]`, whose
blocks are in use. The entry-state instance of `StackPointPre`'s `OffFree` conjunct for claim `k`; the loop's proof
applies `EVecAtH.offFree` at each iteration's state instead, where after a regrowth the live set is
`bufs ++ live.diff own` (the claims' blocks are not owned, so they stay in it). -/
theorem ExtendClaimsPre.point_offFree {env : EnvH} {cs : List (Model.StackWeightRust × E)}
    {claims : List ColumnClaim} {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole}
    {τ : Nat} {regs : Reg → Word} {m : MachineState}
    (h : ExtendClaimsPre env cs claims l cbs bc lbs live own τ regs m) (k : Nat) (hk : k < claims.length) :
    OffFree env live
      (m.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (GenF.Layouts.ColumnClaim.byteSize * k) +
        BitVec.ofNat 64 GenF.Layouts.ColumnClaim.point + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (GenF.Layouts.E.byteSize * claims[k].point.length) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hcl, hcbs⟩, -, -, -, -, -, -, hb, -⟩ := h
  have hk' : k < cbs.length := hcl ▸ hk
  have := EVecAtH.offFree (env := env) (live := live) (hcbs k hk hk').1 fun b hb' =>
    (hb b (List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩))).1
  simpa using this

/-- info: 'Rv64mc.ProofF.Shared.Contracts.ExtendClaimsPre.point_offFree' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExtendClaimsPre.point_offFree

end Rv64mc.ProofF.Shared.Contracts
