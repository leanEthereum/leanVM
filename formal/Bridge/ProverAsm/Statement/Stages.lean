module

public import Bridge.ProverAsm.Statement.Prove

/-!
# The byte layouts of the prover's stage boundaries

The values `cpu::prove_execution` hands from one stage to the next, at the pinned compiler's
offsets (`-Zprint-type-sizes` on the pinned build of every crate the shim reaches, and the pinned
compiler's tuple and niche choices): the execution (`cpu::Execution`), the witness
(`cpu::layout::Witness` with its `Layout`), the bus's result (`leaf::BusProof`, its `ColumnClaim`s
and `BusForm`s), the table sumcheck's claims (`table_sumcheck::Claims`), the Keccak reduction's
output claim and opening (`keccak_gkr::OutputClaim`, `keccak_gkr::Opening`), the PCS's claims
(`pcs::StackClaim`, `pcs::RingSwitchClaim`, `pcs::RingSwitchOpen`), and the transcript
(`fiat_shamir_prover::ProverState`, `FiatShamirState`).

Each predicate takes the value its Rust type holds field by field, as plain Lean data (`Nat` for
`usize`, `K` for `F64`, `E` for `F192`, lists for `Vec`s), so that the Rust-shaped model of each
stage can state its values in these terms. `Coord` mirrors `leaf::Coord`, the one enum a value
holds. The rows of the trace (`cpu::trace::Trace`) are not laid out here: `TraceAt` is a
parameter of `ExecutionAt`.
-/

namespace ProverAsm.Statement

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## Common pieces -/

/-- A `usize`. -/
abbrev UsizeAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  NatAt R d a 8 n

/-- A `Vec<F192>`. -/
abbrev VecEAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  VecAt R 24 8 (F192At R) d a xs

/-- A `Vec<F64>`. -/
abbrev VecKAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (xs : List K) : Prop :=
  VecAt R 8 8 (KAt R) d a xs

/-- A `Vec<usize>`, or the `usize`s of an array `[usize; n]` given by `ElemsAt`. -/
abbrev VecUsizeAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (xs : List Nat) : Prop :=
  VecAt R 8 8 (UsizeAt R) d a xs

/-- An array `[usize; xs.length]` at `a`. -/
def UsizesAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (xs : List Nat) : Prop :=
  ElemsAt 8 (UsizeAt R) d a.toNat xs

/-- The first word of an `Option<Vec<T>>`, the `Vec`'s capacity, holds this for `None`. -/
def vecNoneTag : Nat := 2 ^ 64 - 1

/-! ## The execution -/

/-- `cpu::Execution` at `a`, 296 bytes: the memory image at `0` (`MemoryAt`), the unconstrained
reads, a `Vec<u32>`, at `32`, the trace at `56` (as `TraceAt` says), the step count `cycles` at
`280`, and the cells touched `mem_used` at `288`. -/
def ExecutionAt (TraceAt : DataMem → BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (κ : Nat)
    (img : MemoryImage κ) (unconstrainedReads : List Nat) (cycles memUsed : Nat) : Prop :=
  MemoryAt d a κ img ∧
    VecAt (fun _ ↦ True) 4 4 (U32At (fun _ ↦ True)) d (at' a 32) unconstrainedReads ∧
    TraceAt d (at' a 56) ∧ UsizeAt (fun _ ↦ True) d (at' a 280) cycles ∧
    UsizeAt (fun _ ↦ True) d (at' a 288) memUsed

/-! ## The witness and its layout -/

/-- `leaf::Coord`: one coordinate of a bus tuple as a function of the row. -/
inductive Coord where
  | const (v : K)
  | col (i : Nat)
  | scaled (i : Nat) (c : K)
  | prod (i j : Nat) (c : K)
  | index
  | publicCol (s : Nat)
  | sum (cs : List Coord)

/-- `leaf::Coord` at `a`, 32 bytes: its variant in the `usize` at `0` (`Const`, `Col`, `Scaled`,
`Prod`, `Index`, `Public`, `Sum` in that order), its fields from `8`, a `Sum`'s terms a
`Vec<Coord>` at `8`. -/
def CoordAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : Coord → Prop
  | .const v => UsizeAt R d a 0 ∧ KAt R d (at' a 8) v
  | .col i => UsizeAt R d a 1 ∧ UsizeAt R d (at' a 8) i
  | .scaled i c => UsizeAt R d a 2 ∧ UsizeAt R d (at' a 8) i ∧ KAt R d (at' a 16) c
  | .prod i j c => UsizeAt R d a 3 ∧ UsizeAt R d (at' a 8) i ∧ UsizeAt R d (at' a 16) j ∧
      KAt R d (at' a 24) c
  | .index => UsizeAt R d a 4
  | .publicCol s => UsizeAt R d a 5 ∧ UsizeAt R d (at' a 8) s
  | .sum cs => UsizeAt R d a 6 ∧
      ∃ cap ptr, UsizeAt R d (at' a 8) cap ∧ UsizeAt R d (at' a 16) ptr ∧
        UsizeAt R d (at' a 24) cs.length ∧ cs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0 ∧
        ptr % 8 = 0 ∧ ptr + 32 * cs.length ≤ 2 ^ 64 ∧
        ∀ i (h : i < cs.length), CoordAt R d (BitVec.ofNat 64 (ptr + 32 * i)) cs[i]
termination_by c => c
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem h)
  simp_wf
  omega

/-- `leaf::Block` at `a`, 40 bytes: its coordinates, a `Vec<Coord>`, at `0`, `kappa` at `24`,
`rows` at `32`. -/
def BlockAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (coords : List Coord)
    (kappa rows : Nat) : Prop :=
  VecAt R 32 8 (CoordAt R) d a coords ∧ UsizeAt R d (at' a 24) kappa ∧ UsizeAt R d (at' a 32) rows

/-- A `Vec<Block>`, each block given by its coordinates, `kappa` and `rows`. -/
abbrev BlocksAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (bs : List (List Coord × Nat × Nat)) : Prop :=
  VecAt R 40 8 (fun d p b ↦ BlockAt R d p b.1 b.2.1 b.2.2) d a bs

/-- `Option<verifier::Placement>` at `a`, 24 bytes: its tag in the `usize` at `0` (`None`, `Some`),
then the placement's `variables` at `8` and `index` at `16`. -/
def PlacementAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : Option (Nat × Nat) → Prop
  | none => UsizeAt R d a 0
  | some (variables, index) => UsizeAt R d a 1 ∧ UsizeAt R d (at' a 8) variables ∧
      UsizeAt R d (at' a 16) index

/-- `cpu::layout::Layout` at `a`, 208 bytes: the `push`, `pull` and `count` blocks at `0`, `24`,
`48`, the columns' placements at `72`, the stack's shape (`StackShape`: `mu`, `n_lanes`) at `96`,
the tables' `taus` at `112` and `rows` at `160` (six `usize`s each). -/
def LayoutAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (push pull count : List (List Coord × Nat × Nat)) (placements : List (Option (Nat × Nat)))
    (mu nLanes : Nat) (taus rows : List Nat) : Prop :=
  BlocksAt R d a push ∧ BlocksAt R d (at' a 24) pull ∧ BlocksAt R d (at' a 48) count ∧
    VecAt R 24 8 (PlacementAt R) d (at' a 72) placements ∧
    UsizeAt R d (at' a 96) mu ∧ UsizeAt R d (at' a 104) nLanes ∧
    taus.length = 6 ∧ UsizesAt R d (at' a 112) taus ∧
    rows.length = 6 ∧ UsizesAt R d (at' a 160) rows

/-- `cpu::layout::Witness` at `a`, 312 bytes: the stacked witness `q`, a `Vec<F64>`, at `0`; the
`KECCAK` table's virtual columns, two `Vec<Vec<F64>>` (the output words, then the input words), at
`24` and `48`; the layout at `72` (as `layout` says); `log_mem` at `280`; and the Keccak
reduction's parameters (`keccak::Reduction`: its `Shape`'s `n_log` and `depth`, then `steps`) at
`288`. -/
def WitnessAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (q : List K)
    (virtOut virtIn : List (List K)) (layout : DataMem → BitVec 64 → Prop) (logMem : Nat)
    (nLog depth steps : Nat) : Prop :=
  VecKAt R d a q ∧ VecAt R 24 8 (VecKAt R) d (at' a 24) virtOut ∧
    VecAt R 24 8 (VecKAt R) d (at' a 48) virtIn ∧ layout d (at' a 72) ∧
    UsizeAt R d (at' a 280) logMem ∧ UsizeAt R d (at' a 288) nLog ∧ UsizeAt R d (at' a 296) depth ∧
    UsizeAt R d (at' a 304) steps

/-! ## The bus and the table sumcheck -/

/-- `leaf::ColumnClaim` at `a`, 56 bytes: the point, a `Vec<F192>`, at `0`, the column at `24`,
the value at `32`. -/
def ColumnClaimAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (col : Nat)
    (point : List E) (value : E) : Prop :=
  VecEAt R d a point ∧ UsizeAt R d (at' a 24) col ∧ F192At R d (at' a 32) value

/-- A `Vec<ColumnClaim>`, each claim its column, point and value. -/
abbrev ColumnClaimsAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (cs : List (Nat × List E × E)) : Prop :=
  VecAt R 56 8 (fun d p c ↦ ColumnClaimAt R d p c.1 c.2.1 c.2.2) d a cs

/-- `(usize, usize, F192)`, 40 bytes: the fields in order. -/
def ProdTermAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (t : Nat × Nat × E) : Prop :=
  UsizeAt R d a t.1 ∧ UsizeAt R d (at' a 8) t.2.1 ∧ F192At R d (at' a 16) t.2.2

/-- `leaf::BusForm` at `a`, 72 bytes: `coeffs` at `0`, `prods` (a `Vec<(usize, usize, F192)>`) at
`24`, `constant` at `48`. -/
def BusFormAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (coeffs : List E)
    (prods : List (Nat × Nat × E)) (constant : E) : Prop :=
  VecEAt R d a coeffs ∧ VecAt R 40 8 (ProdTermAt R) d (at' a 24) prods ∧
    F192At R d (at' a 48) constant

/-- The trees of the bus (`leaf::N_BUS_TREES`). -/
def busTrees : Nat := 3

/-- `leaf::BusProof` at `a`, 120 bytes: the column claims at `0`, the GKR point at `24`, and the
forms of each of the three trees, a `Vec<BusForm>` each, at `48`, `72`, `96`. -/
def BusProofAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (claims : List (Nat × List E × E)) (point : List E)
    (forms : Fin busTrees → List (List E × List (Nat × Nat × E) × E)) : Prop :=
  ColumnClaimsAt R d a claims ∧ VecEAt R d (at' a 24) point ∧
    ∀ t : Fin busTrees, VecAt R 72 8 (fun d p f ↦ BusFormAt R d p f.1 f.2.1 f.2.2) d
      (at' a (48 + 24 * t.val)) (forms t)

/-- `table_sumcheck::Claims` at `a`, 48 bytes: the point `chi` at `0`, the columns' `evals` at
`24`. -/
def TableClaimsAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (chi evals : List E) :
    Prop :=
  VecEAt R d a chi ∧ VecEAt R d (at' a 24) evals

/-! ## The Keccak reduction -/

/-- `keccak_gkr::OutputClaim` at `a`, 96 bytes: `instance` at `0`, `weights` at `24`,
`block_weights` at `48`, `value` at `72`. -/
def OutputClaimAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (inst weights blockWeights : List E) (value : E) : Prop :=
  VecEAt R d a inst ∧ VecEAt R d (at' a 24) weights ∧ VecEAt R d (at' a 48) blockWeights ∧
    F192At R d (at' a 72) value

/-- `keccak_gkr::Opening` at `a`, 48 bytes: the point at `0`, the 64 slices at `24`. -/
def KeccakOpeningAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (point slices : List E) :
    Prop :=
  VecEAt R d a point ∧ VecEAt R d (at' a 24) slices

/-! ## The PCS's claims -/

/-- `pcs::StackClaim` at `a`, 56 bytes (its one variant `Point`): `low_point` at `0`, the offset
at `24`, the value at `32`. -/
def StackClaimAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (lowPoint : List E)
    (offset : Nat) (value : E) : Prop :=
  VecEAt R d a lowPoint ∧ UsizeAt R d (at' a 24) offset ∧ F192At R d (at' a 32) value

/-- `pcs::RingSwitchClaim` at `a`, 48 bytes: `suffix_point` at `0`, then `s_hat_v`, an
`Option<Vec<F192>>` at `24`: `None` is the first word `vecNoneTag`. -/
def RingSwitchClaimAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (suffixPoint : List E) (sHatV : Option (List E)) : Prop :=
  VecEAt R d a suffixPoint ∧
    match sHatV with
    | none => UsizeAt R d (at' a 24) vecNoneTag
    | some vs => VecEAt R d (at' a 24) vs

/-- `pcs::RingSwitchOpen` at `a`, 32 bytes: the claims, a `Vec<RingSwitchClaim>`, at `0`, the
offset of `q_keccak` in the stack at `24`. -/
def RingSwitchOpenAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (claims : List (List E × Option (List E))) (offset : Nat) : Prop :=
  VecAt R 48 8 (fun d p c ↦ RingSwitchClaimAt R d p c.1 c.2) d a claims ∧
    UsizeAt R d (at' a 24) offset

/-! ## The transcript -/

/-- The lanes of a Keccak state. -/
def stateLanes : Nat := 25

/-- `fiat_shamir_prover::FiatShamirState` at `a`, 240 bytes: `ground`, an `Option<F192>` (its tag
in the `usize` at `0`, `None` then `Some`, the challenge at `8`), at `0`; the permutation's next
input, 25 lanes, at `32`; `n_pending` at `232`. -/
def FiatShamirStateAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (ground : Option E)
    (state : List Nat) (nPending : Nat) : Prop :=
  (match ground with
    | none => UsizeAt R d a 0
    | some x => UsizeAt R d a 1 ∧ F192At R d (at' a 8) x) ∧
    state.length = stateLanes ∧ ElemsAt 8 (UsizeAt R) d (at' a 32).toNat state ∧
    UsizeAt R d (at' a 232) nPending

/-- `fiat_shamir_prover::ProverState` at `a`, 288 bytes: the sponge (`FiatShamirState`) at `0`,
as `fs` says; the proof's bytes so far, a `Vec<u8>`, at `240`; the Merkle openings so far, a
`Vec<Vec<u8>>` in protocol order, at `264`. -/
def ProverStateAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (fs : DataMem → BitVec 64 → Prop) (proof : List UInt8) (openings : List (List UInt8)) : Prop :=
  fs d a ∧ VecAt R 1 1 (fun d p b ↦ BytesIn R d p [b]) d (at' a 240) proof ∧
    VecAt R 24 8 (VecAt R 1 1 (fun d p b ↦ BytesIn R d p [b])) d (at' a 264) openings

end

end ProverAsm.Statement
