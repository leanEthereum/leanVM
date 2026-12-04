/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Layout

  **The frozen cross-track contracts of track L** (`waves.md` 2.3): `AddScaledC`, `Form::add_scaled`, which track B's
  `verify_bus_balance` calls (owner: wave L1, `Layout.AddScaled.total_image`), `TablesC`, `tables`, which
  `build_layout` calls (owner: wave L4, `Layout.Tables.total_image`), and `BuildLayoutC`, `build_layout`, which
  `walk` calls (owner: wave L3, `Layout.BuildLayout.total_image`).

  `self.add_scaled(other, weight)` (`a0` the `&mut Form`, `a1` the `&Form`, `a2`, `a3` the weight's limbs) adds
  `weight · other` into `self` term by term, keeping `self`'s terms sorted by monomial: core's `partition_point`, then
  either the coefficient there updated or `(monomial.clone(), weight · c)` inserted (`grow_one` when full, `memmove`
  to shift). Its value is the Model's `addScaledRust`, which never fails; the Rust stops only on the allocator (an
  allocation failing, or `grow_one`'s capacity overflow), so the stop is `HeapStop` at the peak.

  **Heap.** `self` is owned (`own` is exactly its blocks, `FormAtH`'s list): the call may free its terms' buffer (a
  regrowth) and returns a `Form` whose blocks `bufs` are fresh or recycled (`b ∉ live ∨ b ∈ own`), the live set
  `bufs ++ live.diff own` up to order. `other`'s blocks are in use and not owned (they survive by `PostRel`). The
  peak and drift are what the call allocates at most: each regrowth along `grow_one`'s geometric chain to the
  largest length the result can have (`growsP`), and one clone per term of `other` (`monoCost`), each charged
  `alignSize`; the old buffers it frees are not credited.

  ## Main definitions

  * `HdrH`: where a header the callee reads or writes may lie
  * `growsP`, `bufCost`, `monoCost`, `addScaledP`
  * `AddScaledPre`, `AddScaledPost`, `AddScaledC`
  * `TablesPre`, `TablesPost`, `tablesP`, `TablesC`
  * `buildLayoutErrTag`, `buildLayoutP`, `bytecodeLenAt`, `BuildLayoutPre`, `BuildLayoutPost`, `BuildLayoutC`

  ## Main results

  * `growsP_zero`, `growsP_one` (and `growsP_one_40`, `growsP_one_80`), `capTo_le`: one call's regrowth bounds
  * `le_capTo`, `capTo_full`, `capTo_room`, `growsP_mono`: the chain one push at a time
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Layout
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared

/-- **Where `n` bytes of a header at `a` may lie**: 8-aligned, on the caller's stack (at or above `sp`) or inside a
block in use that the call does not own. -/
def HdrH (live own : List Hole) (sp : Word) (a n : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a ∧ a + n ≤ b.stop)

/-- **The allocations of `grow_one`'s chain** for elements of `sz` bytes, from capacity `c` until it holds `n`: each
step `max (2 c) 4`, charged `alignSize`. -/
def growsP (sz c n : Nat) : Nat :=
  if n ≤ c then 0 else alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

/-- **The capacity `grow_one`'s chain reaches from `c` for `n` elements**: `c` if it holds them, else the chain's
next, `max (2 c) 4`. -/
def capTo (c n : Nat) : Nat := if n ≤ c then c else capTo (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

/-- **No regrowth** when the capacity already holds the length. -/
theorem growsP_zero {sz cap n : Nat} (h : n ≤ cap) : growsP sz cap n = 0 := by
  rw [growsP]; simp only [h, ↓reduceIte]

/-- **At most one regrowth** when the length is at most twice the capacity: the chain's first step,
`max (2 cap) 4`, holds it. -/
theorem growsP_one {sz cap n : Nat} (h : n ≤ 2 * cap) : growsP sz cap n ≤ alignSize (sz * max (2 * cap) 4) := by
  rw [growsP]
  split
  · exact Nat.zero_le _
  · rw [growsP_zero (h.trans (Nat.le_max_left _ _)), Nat.add_zero]

/-- **`growsP_one` for `add_scaled`'s 40-byte terms.** -/
theorem growsP_one_40 {cap len k : Nat} (h : len + k ≤ 2 * cap) :
    growsP 40 cap (len + k) ≤ alignSize (40 * max (2 * cap) 4) :=
  growsP_one h

/-- **`growsP_one_40` from capacity two on**, where the chain's step is the doubling. -/
theorem growsP_one_80 {cap len k : Nat} (hc : 2 ≤ cap) (h : len + k ≤ 2 * cap) :
    growsP 40 cap (len + k) ≤ alignSize (80 * cap) := by
  have e : 40 * max (2 * cap) 4 = 80 * cap := by rw [Nat.max_eq_left (by omega)]; omega
  exact e ▸ growsP_one h

/-- **The capacity `capTo` reaches from at most the length** is at most twice the length, or four. -/
theorem capTo_le {c n : Nat} (h : c ≤ n) : capTo c n ≤ max (2 * n) 4 := by
  induction c using capTo.induct n with
  | case1 c hc =>
    rw [capTo]; simp only [hc, ↓reduceIte]
    exact h.trans ((Nat.le_mul_of_pos_left n (by decide)).trans (Nat.le_max_left _ _))
  | case2 c hc ih =>
    rw [capTo]; simp only [show ¬ n ≤ c by omega, ↓reduceIte]
    by_cases h' : max (2 * c) 4 ≤ n
    · exact ih h'
    · rw [capTo]; simp only [show n ≤ max (2 * c) 4 by omega, ↓reduceIte]
      exact max_le_max (by omega) (le_refl _)

/-! ## The growth chain, one push at a time -/

theorem capTo_le_eq {c n : Nat} (h : n ≤ c) : capTo c n = c := by rw [capTo]; simp only [h, ↓reduceIte]

theorem capTo_gt_eq {c n : Nat} (h : ¬ n ≤ c) : capTo c n = capTo (max (2 * c) 4) n := by
  rw [capTo]; simp only [h, ↓reduceIte]

theorem growsP_gt_eq {sz c n : Nat} (h : ¬ n ≤ c) :
    growsP sz c n = alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n := by
  rw [growsP]; simp only [h, ↓reduceIte]

/-- **`capTo` holds the length.** -/
theorem le_capTo (c n : Nat) : n ≤ capTo c n := by
  induction c using capTo.induct n with
  | case1 c hc => rw [capTo_le_eq hc]; exact hc
  | case2 c hc ih => rw [capTo_gt_eq hc]; exact ih

/-- **A push onto a full vector**: one more step of the chain, from `n` to `max (2 n) 4`. -/
theorem capTo_full (sz : Nat) {c n : Nat} (h : capTo c n = n) :
    capTo c (n + 1) = max (2 * n) 4 ∧ growsP sz c (n + 1) = growsP sz c n + alignSize (sz * max (2 * n) 4) := by
  induction c using capTo.induct n with
  | case1 c hc =>
    rw [capTo_le_eq hc] at h
    subst h
    have h1 : ¬ c + 1 ≤ c := by omega
    have h2 : c + 1 ≤ max (2 * c) 4 := by omega
    refine ⟨?_, ?_⟩
    · rw [capTo_gt_eq h1, capTo_le_eq h2]
    · rw [growsP_gt_eq h1, growsP_zero h2, growsP_zero (le_refl c), Nat.add_zero, Nat.zero_add]
  | case2 c hc ih =>
    rw [capTo_gt_eq hc] at h
    obtain ⟨ih1, ih2⟩ := ih h
    have h1 : ¬ n + 1 ≤ c := by omega
    refine ⟨?_, ?_⟩
    · rw [capTo_gt_eq h1]; exact ih1
    · rw [growsP_gt_eq h1, growsP_gt_eq hc, ih2]; omega

/-- **A push onto a vector with room**: the chain is unchanged. -/
theorem capTo_room (sz : Nat) {c n : Nat} (h : n < capTo c n) :
    capTo c (n + 1) = capTo c n ∧ growsP sz c (n + 1) = growsP sz c n := by
  induction c using capTo.induct n with
  | case1 c hc =>
    rw [capTo_le_eq hc] at h
    have h1 : n + 1 ≤ c := by omega
    exact ⟨by rw [capTo_le_eq h1, capTo_le_eq hc], by rw [growsP_zero h1, growsP_zero hc]⟩
  | case2 c hc ih =>
    rw [capTo_gt_eq hc] at h
    obtain ⟨ih1, ih2⟩ := ih h
    have h1 : ¬ n + 1 ≤ c := by omega
    exact ⟨by rw [capTo_gt_eq h1, capTo_gt_eq hc, ih1], by rw [growsP_gt_eq h1, growsP_gt_eq hc, ih2]⟩

/-- **The chain's allocations grow with the length.** -/
theorem growsP_mono (sz c : Nat) {n n' : Nat} (h : n ≤ n') : growsP sz c n ≤ growsP sz c n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    rcases Nat.lt_or_ge k (capTo c k) with hk | hk
    · rw [(capTo_room sz hk).2]; exact ih
    · have := le_capTo c k
      rw [(capTo_full sz (show capTo c k = k by omega)).2]; omega

/-- **A buffer of `n` elements of `sz` bytes**: none when `n = 0`, else `alignSize (sz n)`. -/
def bufCost (sz n : Nat) : Nat := if n = 0 then 0 else alignSize (sz * n)

/-- **The monomials `add_scaled` may clone**: one per term of `other`. -/
def monoCost (g : Form) : Nat := (g.terms.map fun t => bufCost 8 t.1.length).sum

/-- **`add_scaled`'s peak and drift**: the regrowths from capacity `cap` to `f`'s and `g`'s lengths together, and
the clones. -/
def addScaledP (f g : Form) (cap : Nat) : Nat :=
  growsP GenF.Layouts.VecUsizeE.byteSize cap (f.terms.length + g.terms.length) + monoCost g

/-- **`add_scaled`'s precondition**: `self` the `Form` `f` at `a0`, owning exactly `own`, its header where `HdrH`
says, its blocks distinct; `other` the `Form` `g` at `a1`, its header where `HdrH` says, its blocks in use, not
owned, and apart from `self`'s header. -/
def AddScaledPre (f g : Form) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x10) f own ∧ own.Nodup ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧
    ∃ gbs, FormAtH m (regs .x11) g gbs ∧ ∀ b ∈ gbs, b ∈ live ∧ b ∉ own ∧
      ((regs .x10).toNat + GenF.Layouts.Form.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)

/-- **`add_scaled`'s postcondition, exact**: `self` is `addScaledRust f g w` (`w` the weight, `a2`, `a3`), owning
`bufs`, fresh or recycled; the live set is `bufs` and the entry's without `own`, up to order; the capacity is
`capTo`'s from the entry's for the result's length. -/
def AddScaledPost (f g : Form) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FormAtH m' (regs .x10) (Model.addScaledRust f g (Model.ofLimbsW (regs .x12, regs .x13))) bufs ∧
    live'.Perm (bufs ++ live.diff own) ∧ (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧
    memNat m' (regs .x10).toNat = capTo (memNat m (regs .x10).toNat)
      (Model.addScaledRust f g (Model.ofLimbsW (regs .x12, regs .x13))).terms.length

/-- **The frozen contract of `Form::add_scaled`** (track L, wave L1), function `i` of `p` with `need` bytes of
stack: for every `f`, `g`, the total contract with `AddScaledPre`, `AddScaledPost`, `self`'s header (`a0`, 24
bytes) as `Out`, and peak and drift `addScaledP f g cap`, `cap` `self`'s capacity at entry. Owner's theorem:
`Layout.AddScaled.total_image : AddScaledC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Form.AddScaled need`
for `need ≥ GenF.Needs.Verifier.Layout.Form.AddScaled`. -/
def AddScaledC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g : Form, ContractTH env p i need (AddScaledPre f g) (AddScaledPost f g)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize)
    (fun regs m => addScaledP f g (memNat m (regs .x10).toNat))
    (fun regs m => addScaledP f g (memNat m (regs .x10).toNat))

/-! ## `tables` -/

/-- **`tables`' precondition** (the map's section 0): owning nothing, the result's slot `a0` where `HdrH` says. -/
def TablesPre (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize

/-- **`tables`' postcondition, exact**: the slot holds the `Vec<Table>` `Model.tablesRust` (a constant: `tables`
takes no argument and the Model never fails), owning `bs`, fresh; the live set is `bs` and the entry's up to order.
-/
def TablesPost (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bs, VecAtH GenF.Layouts.Table.byteSize TableAtH m' (regs .x10) Model.tablesRust bs ∧ (∀ b ∈ bs, b ∉ live) ∧
    live'.Perm (bs ++ live)

/-- **`tables`' peak and drift**: a closed constant, since every allocation's size is fixed by the code (the six
tables of `tablesRust`, their paddings, the temporaries of the inlined `Form` sums and `memory` calls, and the
callees' growths on constant arguments). The proof bounds the call's allocations (`alignSize`-charged, frees not
credited, the callees' peaks included) by it. -/
def tablesP : Nat := 2 ^ 18

/-- **The frozen contract of `verifier::layout::tables`** (track L, wave L4; `build_layout`'s callee), function `i`
of `p` with `need` bytes of stack: the total contract with `TablesPre`, `TablesPost`, the slot (`a0`, a `Vec`'s 24
bytes) as `Out`, peak and drift `tablesP`. It stops only on the allocator (`HeapStop`): the Rust has no other panic
reachable (the bounds checks are on constant arrays the code loops over). Owner's theorem:
`Layout.Tables.total_image : TablesC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Tables need` for
`need ≥ GenF.Needs.Verifier.Layout.Tables`. -/
def TablesC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need TablesPre TablesPost
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize)
    (fun _ _ => tablesP) (fun _ _ => tablesP)

/-! ## `build_layout` -/

/-- **`Err`'s tag in `Result<Layout, VerifierError>`**: `GenF.Layouts` prints no layout of that type. Read off the
code (legacy `Spec/Layout/BuildLayout.lean`'s `errNiche`), it is niche-encoded in the first word, `Layout.tables`'
capacity: `Err` is the word `2^64 - 1` there, its payload (the `VerifierError`'s discriminant) the next word, `Ok`
the `Layout` itself at the slot. -/
def buildLayoutErrTag : Word := 0xffffffffffffffff#64

/-- **`build_layout`'s peak and drift**: `2 ^ 22 = 4,194,304` bytes, above `waves.md` section 6's allowance for it
(`cP45`, 4,000,000 bytes), whose row now cites this constant: `walk`'s budget (E0) sums this constant, not the
allowance. It is a constant because `BuildLayoutPre` fixes the rows' count at six, and with it every allocation's
size: the heights (six words), `tables()`'s value (`Model.tablesRust`, a constant), the bus blocks and their
coordinates' clones (one per flush and count column of `tablesRust`), the 158 column sizes, the stack's offsets
and the placements; the arguments' values change only the words stored. The proof bounds the call's allocations
(`alignSize`-charged, frees not credited, `tablesP` and `stack_offsets`' peak included) by it. -/
def buildLayoutP : Nat := 2 ^ 22

/-- **The bytecode's length**: the `len` word of the `Bytecode` at `bc` (`Bytecode::len`). -/
def bytecodeLenAt (m : MachineState) (bc : Word) : Nat :=
  (m.getMem (bc + BitVec.ofNat 64 GenF.Layouts.Bytecode.len)).toNat

/-- **`build_layout`'s precondition**: owning nothing; six rows (`N_TABLES`; `walk` passes
`announced[1..1 + N_TABLES]`; two of the code's seven bounds checks index the heights and need six) as the slice
`a3`, `a4`; the result's slot (`a0`, 192 bytes), the `Bytecode` (`a1`, 64 bytes) and the rows where `HdrH` says (on
the caller's stack or inside a block in use, so off the free heap the call allocates from); the slot apart from the
bytecode and from the rows. -/
def BuildLayoutPre (rows : List (BitVec 64)) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ rows.length = 6 ∧ regs .x14 = BitVec.ofNat 64 rows.length ∧ WordsAt m (regs .x13) rows ∧
    HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Layout.byteSize ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Bytecode.byteSize ∧
    HdrH live own (regs .x2) (regs .x13).toNat (8 * rows.length) ∧
    ((regs .x10).toNat + GenF.Layouts.Layout.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.Bytecode.byteSize ≤ (regs .x10).toNat) ∧
    ((regs .x10).toNat + GenF.Layouts.Layout.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + 8 * rows.length ≤ (regs .x10).toNat)

/-- **`build_layout`'s postcondition, exact**: where `Model.buildLayoutRust` (on the bytecode's length, `log_memory`
in `a2`, the rows) gives `l`, the slot holds `Ok(l)`: its first word not `Err`'s tag, the `Layout` `l` borrowing
the bytecode at `a1` and owning `bs`, fresh, the live set `bs` and the entry's up to order; where it is `none`, the
slot's first word is `Err`'s tag, the word after it (the `VerifierError`'s discriminant, which `walk` forwards)
names a variant (`ErrWordOk`), and the live set is the entry's up to order. -/
def BuildLayoutPost (rows : List (BitVec 64)) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  (∃ l bs, Model.buildLayoutRust (bytecodeLenAt m (regs .x11)) (regs .x12) rows = some l ∧
      m'.getMem (regs .x10) ≠ buildLayoutErrTag ∧ LayoutAtH m' (regs .x10) l (regs .x11) bs ∧
      live'.Perm (bs ++ live) ∧ ∀ b ∈ bs, b ∉ live) ∨
    (Model.buildLayoutRust (bytecodeLenAt m (regs .x11)) (regs .x12) rows = none ∧
      m'.getMem (regs .x10) = buildLayoutErrTag ∧ ErrWordOk m' (regs .x10 + 8#64) ∧ live'.Perm live)

/-- **The frozen contract of `verifier::layout::build_layout`** (track L, wave L3; `walk`'s callee), function `i` of
`p` with `need` bytes of stack: for every list of rows, the total contract with `BuildLayoutPre`,
`BuildLayoutPost`, the slot (`a0`, 192 bytes) as `Out`, peak and drift `buildLayoutP`. It stops only on the
allocator (`HeapStop`): `buildLayoutRust`'s `none` is the Rust's `Err`, never a panic, and `BuildLayoutPre`
excludes every panic with the callee's post: of the seven `panic_bounds_check` sites, two index the heights (by
`OP_KECCAK` and by a table's opcode) and need `rows.length = 6`, two index by a table's opcode (that one and the
count columns' array of six) and need `tablesRust`'s opcodes below 6, which `TablesC`'s exact post gives, and the
other four are dead by loop invariants or constants, as is `capacity_overflow`. Owner's theorem:
`Layout.BuildLayout.total_image : BuildLayoutC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.BuildLayout need`
for `need ≥ GenF.Needs.Verifier.Layout.BuildLayout`. -/
def BuildLayoutC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ rows : List (BitVec 64), ContractTH env p i need (BuildLayoutPre rows) (BuildLayoutPost rows)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Layout.byteSize)
    (fun _ _ => buildLayoutP) (fun _ _ => buildLayoutP)

end Rv64mc.ProofF.Shared.Contracts
