module

public import X86.Pilot.StackOpenModel
public import X86.Model.LeanVmCore.Layout
public import X86.Model.Pcs.StackOpen
public import X86.Model.Pcs.Whir
public import X86.Model.Primitives.Multilinear

/-!
# `StableProver::prove`: the Rust as a Lean program of transcript moves

`<StableProver as isa::Prover>::prove(program, witness, public_input, log_inv_rate)`
(`crates/stable_prover/lean_vm_core/src/prover.rs`) is `cpu::prove_scalars` (`cpu/mod.rs`) with everything the
binary inlines into it: the rate check, `log2_strict_usize`, `Trace::row_counts`, `Layout::committed_size`, the
`Stats`, `drop(exec)`, `ProverState::new` (one `keccak_f`), `announce_public`, `Witness::columns`, `n_xi_powers` and
`grinding_bits`, `airs`, `keccak_output_claim`, `Reduction::prove`'s `Witness::from_committed` (the pool's
`run_blocks`), `Openings::into_pcs_claims` and `into_proof`.

The model is a program of the transcript's moves (`StackOpenModel.Mv`, run by `StackOpenModel.Runs` against `PS`),
so that `stack_open::open`'s contract composes with it unchanged. A panic (a failed assertion, an execution error
`execute_scalars`' contract does not cover) is `panicM`, a program with no run: the contract's precondition, which
asks that the model's run end, excludes it.

`prove`'s own control flow and arithmetic are written out; the objects it passes between its phase callees
(`Execution`, `Witness`, `Committed`, `BusProof`, `Claims`) are abstract types of a `Callees` record, with the phase
callees' meanings (each to be fixed by that callee's contract) and the fields of each object `prove` reads itself.
Two parts are the Rust models already: the layout (`Callees.La` is `Layout.LayoutV`, `Callees.layoutOf` is
`Layout.layoutOf`) and `pcs::commit` (`Callees.commit`: `add_root` of `whir::commit`'s root `Whir.root`, then
`StackOpen.ood` over `eq_sums`' model `Multilinear.eqSums`).
-/

namespace X86.Pilot.Prove2Model

open X86.Model X86.Model.Keccak X86.Pilot.ProverTr X86.Pilot.StackOpenModel

@[expose] public section

/-! ## Panics -/

/-- A panic: a grind of 64 bits, which no run takes (`Runs.grindN` asks `bits < 64`). -/
def panicM {α : Type} [Inhabited α] : Mv α := .grind 64 (.ret default)

theorem panicM_noRun {α : Type} [Inhabited α] {s s' : PS} {a : α} : ¬Runs (panicM (α := α)) s a s' := by
  intro h
  cases h with
  | grindN _ hb64 _ _ _ => exact absurd hb64 (by decide)

/-! ## The objects and the phase callees -/

/-- `keccak_gkr::Openings`: the ring-switched claim's point, and the point claim's, if any. -/
structure Openings where
  inputs : List V
  outputs : Option (List V)

/-- `Openings::into_pcs_claims(offset)`: the point claims (the outputs', if any), then the ring claim. -/
def intoPcs (o : Openings) (off : Nat) : List Claim × RingOpen :=
  ((o.outputs.map fun p => [(⟨off, p⟩ : Claim)]).getD [], ⟨off, [o.inputs]⟩)

/-- **The phase callees and the objects between them.** Each meaning is to be fixed by its callee's contract (and
by `prove`'s inline code where it builds the callee's arguments: `columns` in `balance`, `powers` and `airs` in
`table`, `keccak_output_claim`, `from_committed` and `into_pcs_claims` in `keccak`). -/
structure Callees where
  /-- The program and the witness, as `execute_scalars` and `build` read them. -/
  In : Type
  /-- `cpu::execute::Execution`. -/
  Ex : Type
  /-- `witness::Witness`. -/
  Wt : Type
  /-- `pcs::Committed`. -/
  Cm : Type
  /-- `leaf::BusProof`. -/
  Bu : Type
  /-- `constraints::Claims`. -/
  Cl : Type
  /-- `execute_scalars(program, witness, public_input)`: `none` for an execution error. -/
  exec : In → V × V → Option Ex
  /-- `exec.unconstrained_reads`. -/
  unread : Ex → List Nat
  /-- `exec.mem.len()`. -/
  memLen : Ex → Nat
  /-- `exec.trace.rows[t].len()`, `t < 6`. -/
  rowLens : Ex → List Nat
  /-- `exec.cycles`. -/
  cycles : Ex → Nat
  /-- `exec.mem_used`. -/
  memUsed : Ex → Nat
  /-- `build(program, &exec, layout)`. -/
  build : In → Ex → X86.Model.LeanVmCore.Layout.LayoutV → Wt
  /-- `w.q`, the stacked witness's words. -/
  q : Wt → List (BitVec 64)
  /-- `Committed` of the witness, `log_n`, the rate and the out-of-domain point. -/
  cmOf : Wt → Nat → Nat → List V → Cm
  /-- `w.columns(program.stacked_bytecode())`, then `leaf::prove_balance`. -/
  balance : In → Wt → Mv Bu
  /-- `powers(xi, n_xi_powers())`, `airs(...)`, then `constraints::prove(airs, &bus.point, ps)`. -/
  table : Wt → Bu → V → Mv Cl
  /-- `w` after `std::mem::take(&mut w.virt)`. -/
  noVirt : Wt → Wt
  /-- `finish_claims(&w.layout, &bus, &table_claims, r_pi)`. -/
  slots : Wt → Bu → Cl → V → List Claim
  /-- `w.layout.placements[QKECCAK].offset`. -/
  qOff : Wt → Nat
  /-- `keccak_output_claim`, then `w.keccak_reduction.prove(ps, q_keccak, &output)` (`from_committed`, the pool's
  `run_blocks`, `Witness::prove`). -/
  keccak : Wt → Cl → Mv Openings
  /-- `pcs::open(ps, committed, w.q, &slots, &ring)`. -/
  openM : Cm → Wt → List Claim → RingOpen → Mv Unit

namespace Callees

open X86.Model.LeanVmCore.Layout (LayoutV)

/-- `cpu::layout::Layout`, the fields `prove` reads. -/
abbrev La (_ : Callees) : Type := LayoutV

/-- `layout_of(log_bytecode, log_mem, rows)`. -/
def layoutOf (_ : Callees) (lb lm : Nat) (rows : List Nat) : LayoutV :=
  X86.Model.LeanVmCore.Layout.layoutOf lb lm rows

/-- `layout.shape.mu`. -/
def mu (_ : Callees) (la : LayoutV) : Nat := la.mu

/-- `layout.rows`. -/
def rows (_ : Callees) (la : LayoutV) : List Nat := la.rows

/-- `layout.placements[i].n_vars` (`None` for a virtual column). -/
def places (_ : Callees) (la : LayoutV) : List (Option Nat) := la.places

/-- `whir::commit(&w.q, log_n, log_inv_rate).root()` (`Whir.root`). -/
def root (C : Callees) (w : C.Wt) (mu r : Nat) : Hash := X86.Model.Pcs.Whir.root (C.q w) mu r

/-- **`pcs::commit(ps, &w.q, mu, log_inv_rate)`**: `add_root` of `whir::commit`'s root, then the out-of-domain
sample over `eq_sums`' model. -/
def commit (C : Callees) (w : C.Wt) (mu r : Nat) : Mv C.Cm :=
  (Mv.sendAll (hashToScalars (C.root w mu r))).bind fun _ =>
    X86.Model.Pcs.StackOpen.ood X86.Model.Primitives.Multilinear.eqSums (C.cmOf w mu r) (C.q w) mu

theorem mu_layoutOf (C : Callees) (lb lm : Nat) (rs : List Nat) :
    C.mu (C.layoutOf lb lm rs) = (X86.Model.LeanVmCore.Layout.layoutOf lb lm rs).mu := rfl

theorem rows_layoutOf (C : Callees) (lb lm : Nat) (rs : List Nat) :
    C.rows (C.layoutOf lb lm rs) = (X86.Model.LeanVmCore.Layout.layoutOf lb lm rs).rows := rfl

theorem places_layoutOf (C : Callees) (lb lm : Nat) (rs : List Nat) :
    C.places (C.layoutOf lb lm rs) = (X86.Model.LeanVmCore.Layout.layoutOf lb lm rs).places := rfl

end Callees

/-! ## `prove`'s own arithmetic -/

/-- `tables::row_len(t)`, the switch table at `prove`'s label: the six tables' widths. -/
def widths : List Nat := [6, 6, 4, 6, 6, 29]

/-- `Trace::row_counts`: each table's rows, its words over its width. -/
def rowCounts (lens : List Nat) : List Nat := (List.range 6).map fun t => lens.getD t 0 / widths.getD t 1

/-- `Layout::committed_size`: the sum of `1 << n_vars` over the committed placements, as the binary computes it
(`shlx` takes the count mod 64, the sum wraps). -/
def committedSize (ps : List (Option Nat)) : Nat :=
  ps.foldl (fun acc o => (acc + o.elim 0 fun n => 2 ^ (n % 64) % 2 ^ 64) % 2 ^ 64) 0

/-- `xi_form_base()`: the tables' constraint count (its contract: RAX 2). -/
def xiBase : Nat := 2

/-- `grinding_bits(n)`: the bit length of `n - 1`, less three, zero for `n ≤ 1`. -/
def grindBits (n : Nat) : Nat := (if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1) - 3

/-- `isa::Stats`. -/
structure Stats where
  cycles : Nat
  heights : List Nat
  committed : Nat
  memUsed : Nat

/-- What `prove` returns: `Ok((proof, stats))`, the proof the transcript's (`into_proof`), or a `ProveError`. -/
inductive Res where
  | invalidRate (r : Nat)
  | unread (cells : List Nat)
  | outOfRange (mu : Nat)
  | ok (stats : Stats)

instance : Inhabited Res := ⟨.invalidRate 0⟩

/-- `announce_public`'s scalars: `log_mem`, the six row counts, `log_inv_rate`, each `F128::new(n, 0)`. -/
def announce (logMem : Nat) (rows : List Nat) (rate : Nat) : List V :=
  ((logMem :: (List.range 6).map fun t => rows.getD t 0) ++ [rate]).map fun n => pair 0 (BitVec.ofNat 64 n)

/-- `ProverState::new(iv, public_input)`: the sponge's first eight lanes the IV's words then the statement's,
permuted, its rate (lanes 0 to 15) zeroed, nothing pending, nothing held, the stream and the hints empty. -/
def seed (iv pw : List (BitVec 64)) : PS :=
  let K := keccakF1600 (stT ⟨fun j => if j < 4 then iv.getD j 0 else if j < 8 then pw.getD (j - 4) 0 else 0, 0⟩)
  ⟨⟨fun j => if j < 16 then 0 else (lane K j).toBitVec, 0⟩, none, [], []⟩

/-! ## The program -/

variable (C : Callees)

/-- From `slots` built on (after the Keccak reduction): the opening, then `Ok`. -/
def restOpen (cm : C.Cm) (w : C.Wt) (cls : List Claim) (ring : RingOpen) (st : Stats) : Mv Res := do
  C.openM cm w cls ring
  pure (.ok st)

/-- From the slots: the Keccak reduction, the opening. -/
def restSlots (cm : C.Cm) (w : C.Wt) (cl : C.Cl) (sl : List Claim) (st : Stats) : Mv Res := do
  let o ← C.keccak w cl
  restOpen C cm w (sl ++ (intoPcs o (C.qOff w)).1) (intoPcs o (C.qOff w)).2 st

/-- From the table sumcheck's claims (`w`'s virtual columns dropped): `r_pi`, the slots, the Keccak reduction, the
opening. -/
def restClaims (cm : C.Cm) (w : C.Wt) (bu : C.Bu) (cl : C.Cl) (st : Stats) : Mv Res := do
  let rpi ← Mv.sampleE
  restSlots C cm w cl (C.slots w bu cl rpi) st

/-- From `xi`: the table sumcheck, then (`w`'s virtual columns dropped) the claims. -/
def restXi (cm : C.Cm) (w : C.Wt) (bu : C.Bu) (xi : V) (st : Stats) : Mv Res := do
  let cl ← C.table w bu xi
  restClaims C cm (C.noVirt w) bu cl st

/-- From the bus proof: the grind of `grinding_bits(n_xi_powers() - 1)` bits, `xi`, the table sumcheck. -/
def restBus (cm : C.Cm) (w : C.Wt) (bu : C.Bu) (st : Stats) : Mv Res := do
  Mv.grindE (grindBits (xiBase + 3 - 1))
  let xi ← Mv.sampleE
  restXi C cm w bu xi st

/-- From the commitment: the bus. -/
def restCommit (x : C.In) (cm : C.Cm) (w : C.Wt) (st : Stats) : Mv Res := do
  let bu ← C.balance x w
  restBus C cm w bu st

/-- From the witness built: the announcement and the commitment. -/
def restBuild (x : C.In) (w : C.Wt) (la : C.La) (logMem rate : Nat) (st : Stats) : Mv Res := do
  Mv.sendAll (announce logMem (C.rows la) rate)
  let cm ← C.commit w (C.mu la) rate
  restCommit C x cm w st

/-- `log2_strict_usize`: a power of two. -/
def IsPow2 (n : Nat) : Prop := n ≠ 0 ∧ 2 ^ Nat.log2 n = n

instance (n : Nat) : Decidable (IsPow2 n) := inferInstanceAs (Decidable (_ ∧ _))

/-- **`prove`** on the program and witness `x`, the statement `pi`, the bytecode's length `progLen` and the rate:
the rate checked, the run, its unconstrained reads refused, the layout and its size checked, the witness built, then
the transcript (run from `seed`). -/
def proveM (x : C.In) (pi : V × V) (progLen rate : Nat) : Mv Res :=
  if ¬(1 ≤ rate ∧ rate ≤ 4) then .ret (.invalidRate rate) else
  match C.exec x pi with
  | none => panicM
  | some e =>
    if C.unread e ≠ [] then .ret (.unread (C.unread e)) else
    if ¬(IsPow2 (C.memLen e) ∧ IsPow2 progLen) then panicM else
    let la := C.layoutOf (Nat.log2 progLen) (Nat.log2 (C.memLen e)) (rowCounts (C.rowLens e))
    if 30 < C.mu la then .ret (.outOfRange (C.mu la)) else
    restBuild C x (C.build x e la) la (Nat.log2 (C.memLen e)) rate
      ⟨C.cycles e, C.rows la, committedSize (C.places la), C.memUsed e⟩

end

end X86.Pilot.Prove2Model
