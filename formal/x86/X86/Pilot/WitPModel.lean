module

public import X86.Pilot.Prove2Model

/-!
# `Witness::prove`: the Rust as a Lean program of transcript moves

`keccak_gkr::Witness::prove(&self, ps, committed, output)` (`crates/stable_prover/keccak_gkr/src/lib.rs`), with
everything the binary inlines into it: the two size assertions, the grind of `grinding_bits(seg_log + LANE_BITS)`
bits, `sample_vec(seg_log)` and `sample_vec(LANE_BITS)`, `first_claim`, `open::word_weights`, `open::output_words`
and its `add_scalar`, `Tables::new`, `depth` layers of `layer::prove_layer`, `open_outputs` (when a segment's output
is committed) and `open_inputs`.

The model is a program of `StackOpenModel.Mv` moves, as `StableProver::prove`'s (`Prove2Model`), so that its
`keccak` phase composes with this contract. `prove`'s control flow (the assertions, the segment count's tests, the
layer loop) and the transcript moves it makes itself are written out; the objects it passes between its inlined
phases (`Claim`, `Tables`, the witness's blocks) are abstract types of a `Callees` record, with the phases' meanings,
each to be fixed by the proof of the step that runs it. `OutputClaim::lanes` is never read: the binary passes only
`output.instance` (its pointer and length).
-/

namespace X86.Pilot.WitPModel

open X86.Model X86.Pilot.StackOpenModel
open X86.Pilot.Prove2Model (Openings panicM grindBits)

@[expose] public section

/-- `ceil(log2 n)`, `n.next_power_of_two().ilog2()` (zero for `n <= 1`). -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- `verifier::keccak::LANE_BITS`: a lane index's variables. -/
def laneBits : Nat := 5

/-- `keccak_gkr::Shape`: `n_log` (at 24 of the witness), `depth` (32), `segments` (40). -/
structure Shape where
  nLog : Nat
  depth : Nat
  segments : Nat

/-- `Shape::seg_log`. -/
def Shape.segLog (s : Shape) : Nat := clog2 s.segments
/-- `Shape::slot_log`: `slots() = 25 segments`. -/
def Shape.slotLog (s : Shape) : Nat := clog2 (25 * s.segments)
/-- `Shape::stack_log`. -/
def Shape.stackLog (s : Shape) : Nat := s.nLog + s.slotLog

/-- What `Shape::new` guarantees: at least 512 instances, `depth` dividing 24 into `segments`, the stack's log below
64. -/
structure Shape.Ok (s : Shape) : Prop where
  nLog : 9 ≤ s.nLog
  depth : 0 < s.depth
  seg : s.depth * s.segments = 24
  stack : s.stackLog < 64

/-- **The inlined phases and the objects between them.** -/
structure Callees where
  /-- `Witness`'s blocks and `written` (what the layers read). -/
  Wt : Type
  /-- `protocol::Claim`. -/
  Cl : Type
  /-- `table::Tables`. -/
  Tb : Type
  /-- `first_claim(&output.instance, &segment, &r_lane)`. -/
  first : List V → List V → List V → Cl
  /-- `open::word_weights(shape, &first)`. -/
  wordWeights : Shape → Cl → List V
  /-- `open::output_words(shape, committed, &output.instance, &weights)`: every slot's word at the instance point,
  and the committed outputs' value. -/
  outputWords : Shape → List (BitVec 64) → List V → List V → List V × V
  /-- `Tables::new(shape)`. -/
  tables : Shape → Tb
  /-- `layer::prove_layer(ps, self, step, &claim, &mut tables)`: the next claim, the tables after. -/
  layer : Wt → Shape → Nat → Cl → Tb → Mv (Cl × Tb)
  /-- `open::open_outputs(ps, &output.instance, words, weights)`: the outputs' opening point. -/
  openOutputs : List V → List V → List V → Mv (List V)
  /-- `open::open_inputs(ps, shape, committed, &claim)`: the inputs' opening point. -/
  openInputs : Shape → List (BitVec 64) → Cl → Mv (List V)

variable (C : Callees)

instance : Inhabited Openings := ⟨⟨[], none⟩⟩

/-! ## The program -/

/-- The layer loop from step `i`, `n` layers left: the claim it ends with. -/
def layers (w : C.Wt) (sh : Shape) : Nat → Nat → C.Cl → C.Tb → Mv C.Cl
  | 0, _, c, _ => .ret c
  | n + 1, i, c, t => (C.layer w sh i c t).bind fun ct => layers w sh n (i + 1) ct.1 ct.2

/-- **After the layers**: `open_outputs` if a segment's output is committed, then `open_inputs`. -/
def finish (sh : Shape) (cm : List (BitVec 64)) (inst words ws : List V) (c : C.Cl) : Mv Openings :=
  (if 1 < sh.segments then (C.openOutputs inst words ws).bind fun p => .ret (some p) else .ret none).bind fun o =>
    (C.openInputs sh cm c).bind fun q => .ret ⟨q, o⟩

/-- From the layer loop's head at step `i` with claim `c` and tables `t`: the remaining layers, then `finish`. -/
def fromHead (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst words ws : List V) (i : Nat) (c : C.Cl)
    (t : C.Tb) : Mv Openings :=
  (layers C w sh (sh.depth - i) i c t).bind (finish C sh cm inst words ws)

/-- From the challenges: the first claim, the committed outputs' words and value (sent when there is more than one
segment), the tables, the layer loop. -/
def fromFirst (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst seg rl : List V) : Mv Openings :=
  let c0 := C.first inst seg rl
  let ws := C.wordWeights sh c0
  let ow := C.outputWords sh cm inst ws
  (if 1 < sh.segments then Mv.sendE ow.2 else .ret ()).bind fun _ =>
    fromHead C w sh cm inst ow.1 ws 0 c0 (C.tables sh)

/-- **`Witness::prove`** on the witness `w` of shape `sh`, the committed words `cm` and the instance point `inst`:
the assertions (a panic otherwise), the grind, the segment's and the lane's challenges, then `fromFirst`. -/
def proveM (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst : List V) : Mv Openings :=
  if inst.length ≠ sh.nLog ∨ cm.length ≠ 2 ^ sh.stackLog then panicM else
  (Mv.grindE (grindBits (sh.segLog + laneBits))).bind fun _ =>
    (Mv.sampleN sh.segLog).bind fun seg =>
      (Mv.sampleN laneBits).bind fun rl => fromFirst C w sh cm inst seg rl

/-! ## The loop's equations -/

theorem bind_assoc {α β γ : Type} (P : Mv α) (f : α → Mv β) (g : β → Mv γ) :
    (P.bind f).bind g = P.bind fun a => (f a).bind g := by
  induction P with
  | ret a => rfl
  | send x k ih => simp only [Mv.bind, ih]
  | sample k ih => simp only [Mv.bind, ih]
  | grind b k ih => simp only [Mv.bind, ih]
  | grindS b k ih => simp only [Mv.bind, ih]
  | hint ps k ih => simp only [Mv.bind, ih]

theorem layers_succ (w : C.Wt) (sh : Shape) (n i : Nat) (c : C.Cl) (t : C.Tb) :
    layers C w sh (n + 1) i c t = (C.layer w sh i c t).bind fun ct => layers C w sh n (i + 1) ct.1 ct.2 := rfl

/-- At the head with a layer left: one layer, then the head at the next step. -/
theorem fromHead_step (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst words ws : List V) (i : Nat)
    (c : C.Cl) (t : C.Tb) (hi : i < sh.depth) :
    fromHead C w sh cm inst words ws i c t =
      (C.layer w sh i c t).bind fun ct => fromHead C w sh cm inst words ws (i + 1) ct.1 ct.2 := by
  obtain ⟨n, hn⟩ : ∃ n, sh.depth - i = n + 1 := ⟨sh.depth - i - 1, by omega⟩
  have hn' : sh.depth - (i + 1) = n := by omega
  unfold fromHead
  rw [hn, layers_succ, hn', bind_assoc]

/-- At the head with no layer left: `finish`. -/
theorem fromHead_done (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst words ws : List V) (i : Nat)
    (c : C.Cl) (t : C.Tb) (hi : sh.depth ≤ i) :
    fromHead C w sh cm inst words ws i c t = finish C sh cm inst words ws c := by
  unfold fromHead
  rw [show sh.depth - i = 0 by omega]
  rfl

end

end X86.Pilot.WitPModel
