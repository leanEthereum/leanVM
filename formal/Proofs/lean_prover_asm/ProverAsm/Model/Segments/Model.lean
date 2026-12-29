module

/-!
# A model of `cpu/segments.rs`: a loop's iterations as speculative segments

The Rust-shaped model of the segment executor of `crates/prover/lean_vm_core/src/cpu/segments.rs`
and of its callers in `cpu/execute.rs`, at leanVM commit `2905b462a7`.

The interpreter `walk` (`execute.rs:938`) is generic over its machine: memory (`walk::<Mem>`) or a
segment (`walk::<Segment>`). Here it is `Walk` over an `Interp`, a machine given by the test at the
loop's head and one step of the loop's body; the serial run is `Walk` to `Stop.never` from the
state `execute_once` builds. The driver `segments::run` (`segments.rs:192`) is `Loops`, one pass of
its loop is `body`, and its tests before a dispatch are `prep`. A dispatch (`segments.rs:282`)
runs the segments, which the pool runs in parallel, as a sequential loop over the chunks
(`RunSegs`), then merges them in serial order (`mergeAll`) and appends their rows (`finish`).
`execute_as` (`execute.rs:800`) is `ExecuteAs`: a run with segments, and a serial rerun when a
segment's check failed.

What a machine does to a cell (the overlay, the links, the merge's checks, the in-place writes of
a segment's own cells) is a parameter: `Driver` for memory, `SegMachine` for a segment. The
arithmetic of the prediction (`Prediction.start`, `Prediction.own`), the number of segments as a
function of the thread count (`segmentCount`, `segments.rs:220`) and their bounds (`bounds`,
`segments.rs:242`) are concrete.
-/

namespace ProverAsm.Model.Segments

@[expose] public section

/-- `LOW` (`segments.rs:35`): the cells a range check reaches, which no segment owns. -/
def low : Nat := 2 ^ 16

/-- `MIN_ITERATIONS` (`segments.rs:37`): the fewest iterations per segment. -/
def minIterations : Nat := 8

/-- `FIRST` (`segments.rs:45`): the first iteration a segment runs. -/
def firstIter : Nat := 5

/-- `may_be_loop` (`segments.rs:49`): whether a stream of `entries` may be a loop's. -/
def mayBeLoop (entries : Nat) : Bool := Nat.blt (firstIter + 2 * minIterations) entries

/-- `Start` (`segments.rs:53`): an iteration's start, at the loop's pc: the frame, `next_free`
and the streams' cursors. -/
structure Start where
  fp : Nat
  nextFree : Nat
  cursors : List Nat
deriving DecidableEq

/-- `Stop` (`execute.rs`): where a walk stops early, before the hints of a pc. -/
inductive Stop where
  /-- Never: the walk runs to the program's end. -/
  | never
  /-- At a marked pc whose stream has popped nothing yet. -/
  | first
  /-- At `pc` once stream `stream` has popped `pops` entries. -/
  | at (pc stream pops : Nat)

/-- `Prediction` (`segments.rs:68`): the loop at `pc`, which pops `stream`, every iteration's
start linear in its index from iteration 2's. `args` are the argument cells, whose type is the
machine's. -/
structure Prediction (A : Type) where
  pc : Nat
  stream : Nat
  at2 : Start
  stride : Nat
  dnf : Nat
  dcur : List Nat
  args : List A

namespace Prediction

variable {A : Type}

/-- `Prediction::start` (`segments.rs:83`): iteration `k`'s predicted start. Its cursors are the release
build's `usize` arithmetic, modulo `2 ^ 64`: nothing bounds the entries a step pops. The frame and
`next_free` are below `2 ^ 28` where the executor uses them (`qualifies`). -/
def start (p : Prediction A) (k : Nat) : Start where
  fp := p.at2.fp + (k - 2) * p.stride
  nextFree := p.at2.nextFree + (k - 2) * p.dnf
  cursors := List.zipWith (fun c d => (c + (k - 2) * d) % 2 ^ 64) p.at2.cursors p.dcur

/-- `Prediction::own` (`segments.rs:116`) as `Segment::own` (`segments.rs:531`) reads it: cell `x`
is one of the frames or the heap of iterations `a..b`, at and above `low`. -/
def Owns (p : Prediction A) (a b x : Nat) : Prop :=
  (max (p.start a).fp low ≤ x ∧ x < max (p.start b).fp low) ∨
    (max (p.start a).nextFree low ≤ x ∧ x < max (p.start b).nextFree low)

/-- `Segment::next` (`segments.rs:315`): cell `x` is in the first frame of the iteration `b` that
the next segment starts with, at and above `low`. -/
def InNext (p : Prediction A) (b x : Nat) : Prop :=
  max (p.start b).fp low ≤ x ∧ x < (p.start b).fp + p.stride

/-- `Prediction::stop` (`segments.rs:126`): the stop once the loop's stream popped `pops`. -/
def stop (p : Prediction A) (pops : Nat) : Stop := .at p.pc p.stream pops

end Prediction

/-- `predict` (`segments.rs:138`) but for its loop over the frame's offsets, whose result `args`
is given: the prediction of the loop at `pc`, which pops `stream`, from iterations 1 and 2, whose
first frame has `frameLen` cells. -/
def predict {A : Type} (pc stream : Nat) (at1 : Start) (frameLen : Nat) (at2 : Start)
    (args : Option (List A)) : Option (Prediction A) :=
  if at2.fp ≤ at1.fp ∨ at2.nextFree < at1.nextFree then none
  else if (List.zip at2.cursors at1.cursors).all (fun c => Nat.ble c.2 c.1) = false then none
  else
    let dcur := List.zipWith (· - ·) at2.cursors at1.cursors
    if dcur.getD stream 0 ≠ 1 ∨ at2.fp - at1.fp ≠ frameLen then none
    else args.map fun args =>
      { pc, stream, at2, stride := at2.fp - at1.fp, dnf := at2.nextFree - at1.nextFree, dcur, args }

/-- The number of segments (`segments.rs:220`): one per pool thread, each of at least
`minIterations` of the iterations `firstIter..n-1`. -/
def segmentCount (n threads : Nat) : Nat := min ((n - 1 - firstIter) / minIterations) threads

/-- Segment `c`'s first iteration (`segments.rs:242`): `segs` segments split `firstIter..n-1`. -/
def bound (n segs c : Nat) : Nat := firstIter + c * (n - 1 - firstIter) / segs

/-- `bounds` (`segments.rs:242`): the `segs + 1` bounds of the segments. -/
def bounds (n segs : Nat) : List Nat := (List.range (segs + 1)).map (bound n segs)

/-- `reach` (`segments.rs:227`): iteration `n-1`'s predicted `next_free`. -/
def reach {A : Type} (p : Prediction A) (n : Nat) : Nat := p.at2.nextFree + (n - 3) * p.dnf

/-- `reserved` (`segments.rs:226`): every iteration's frame, the last's included, lies below
`nf0`, the heap's start when the loop started. -/
def Reserved {A : Type} (p : Prediction A) (n nf0 : Nat) : Prop :=
  p.at2.fp + (n - 3 + 1) * p.stride ≤ nf0

/-- The test before the checked iterations (`segments.rs:228`): at least two segments, frames
reserved before the loop, a heap that grew alike in iterations 0 and 1, and a heap that the last
iteration leaves below `maxCells`. -/
def qualifies {A : Type} (p : Prediction A) (n nf0 heap0 segs maxCells : Nat) : Bool :=
  Nat.ble 2 segs && Nat.ble (p.at2.fp + (n - 3 + 1) * p.stride) nf0 && Nat.beq p.dnf heap0 &&
    Nat.blt (reach p n) maxCells

/-- One machine of `walk` (`execute.rs:938`): its loop's head and body, and what the stop test
reads. -/
structure Interp (S E : Type) where
  /-- The test at the loop's head (`execute.rs:960`): `ok true` halts in the final state, an
  error past the last slot, `ok false` goes on. -/
  head : S → Except E Bool
  /-- One pass of the loop's body after the stop test: the step limit and a segment giving up
  (`execute.rs:983`), the hints at the pc, then the instruction. -/
  step : S → Except E S
  /-- The pc. -/
  pc : S → Nat
  /-- The streams' cursors (`Stream::next`). -/
  cursors : S → List Nat
  /-- `plan.at[pc] != 0`: the pc has hints. -/
  hasHints : Nat → Bool
  /-- `Plan::mark`: the loop stream marked at a pc. -/
  mark : Nat → Option Nat

variable {S E C A G : Type}

/-- The stop test of `walk` (`execute.rs:971`): a stream's cursor read as `streams[s].next`, none
past the streams. -/
def reached (I : Interp S E) : Stop → S → Bool
  | .never, _ => false
  | .first, s => I.hasHints (I.pc s) &&
      (match I.mark (I.pc s) with
        | some st => (I.cursors s)[st]? == some 0
        | none => false)
  | .at pc st pops, s => I.hasHints (I.pc s) && (I.pc s == pc) &&
      ((I.cursors s)[st]? == some pops)

/-- `walk` (`execute.rs:938`): the run from `s` to the program's end (`ok (false, t)`), to `stop`
(`ok (true, t)`), or to an error. -/
inductive Walk (I : Interp S E) (stop : Stop) : S → Except E (Bool × S) → Prop
  | halt {s : S} : I.head s = .ok true → Walk I stop s (.ok (false, s))
  | fault {s : S} {e : E} : I.head s = .error e → Walk I stop s (.error e)
  | stopped {s : S} : I.head s = .ok false → reached I stop s = true →
      Walk I stop s (.ok (true, s))
  | fail {s : S} {e : E} : I.head s = .ok false → reached I stop s = false → I.step s = .error e →
      Walk I stop s (.error e)
  | next {s t : S} {r : Except E (Bool × S)} : I.head s = .ok false → reached I stop s = false →
      I.step s = .ok t → Walk I stop t r → Walk I stop s r

/-- The serial run goes from `s` through `t`: steps that neither halt nor fail. -/
inductive Reaches (I : Interp S E) : S → S → Prop
  | refl (s : S) : Reaches I s s
  | step {s t u : S} : I.head s = .ok false → I.step s = .ok t → Reaches I t u → Reaches I s u

/-- What `segments::run` reads and does to memory and the run (`Mem`, `Run`), beyond `walk`. -/
structure Driver (S E C A : Type) extends Interp S E where
  /-- `run.fp`. -/
  fp : S → Nat
  /-- `run.next_free`. -/
  nextFree : S → Nat
  /-- `run.streams[s].len()`. -/
  streamLen : S → Nat → Nat
  /-- `m.cell(c)` for the cells `lo..hi`. -/
  cells : S → Nat → Nat → List C
  /-- `predict`'s loop over the frame's offsets (`segments.rs:150`): the argument cells from
  iteration 1's start, its frame and iteration 2's start. -/
  predictArgs : S → Start → List C → Start → Option (List A)
  /-- Memory holds iteration `k`'s predicted arguments (`segments.rs:237`). -/
  argsHold : S → Prediction A → Nat → Bool
  /-- `unseen_is_empty` (`segments.rs:261`). -/
  unseenIsEmpty : S → Prediction A → List Nat → Bool
  /-- `m.reserve(reach)` and `m.g.grow_to(reach)` (`segments.rs:246`). -/
  prepare : S → Nat → S
  /-- `MAX_CELLS`. -/
  maxCells : Nat

/-- `start_of` (`segments.rs:61`). -/
def Driver.startOf (D : Driver S E C A) (s : S) : Start :=
  { fp := D.fp s, nextFree := D.nextFree s, cursors := D.cursors s }

/-- A segment's machine (`Segment`, `segments.rs:510`) and the merge. Its state `G` is a segment's
`Out` (`segments.rs:279`): its `Run`, its `Segment` and its Keccak steps; it walks on memory's
shared pages, which the segments' own cells are, and on its own state. -/
structure SegMachine (S E A G : Type) where
  /-- `walk::<Segment>`. -/
  interp : Interp (S × G) E
  /-- The seeds in place and the segment's start (`segments.rs:305`): segment `c` of those the
  bounds delimit, which runs iterations `bs[c]..bs[c+1]`; the first and last bounds give where
  the segments' own cells begin (`par_lo`, `segments.rs:296`). -/
  init : S → Prediction A → List Nat → Nat → S × G
  /-- `Segment::abandoned`. -/
  abandoned : G → Bool
  /-- `merge` (`segments.rs:370`) of a segment that ran to iteration `b`, the last one or not. -/
  merge : S → G → Prediction A → Nat → Bool → Option S
  /-- `finish` (`segments.rs:448`). -/
  finish : S → List G → S

/-- A segment's result (`segments.rs:348`): its out if its walk stopped where it should and it
did not give up. -/
def segOut (M : SegMachine S E A G) : Except E (Bool × (S × G)) → Option (S × G)
  | .ok (true, (s, g)) => if M.abandoned g then none else some (s, g)
  | _ => none

/-- The segments' runs (`segments.rs:299`, `parallel::map_collect`) as a sequential loop over the
chunks, from segment `c`: the shared memory and every out, or `none` if a segment failed. -/
inductive RunSegs (M : SegMachine S E A G) (p : Prediction A) (bs : List Nat) :
    Nat → S → Option (S × List G) → Prop
  | done {c : Nat} {s : S} : bs.length ≤ c + 1 → RunSegs M p bs c s (some (s, []))
  | failed {c : Nat} {s : S} {r : Except E (Bool × (S × G))} : c + 1 < bs.length →
      Walk M.interp (p.stop (bs.getD (c + 1) 0)) (M.init s p bs c) r →
      segOut M r = none → RunSegs M p bs c s none
  | ran {c : Nat} {s s' : S} {g : G} {r : Except E (Bool × (S × G))}
      {rest : Option (S × List G)} : c + 1 < bs.length →
      Walk M.interp (p.stop (bs.getD (c + 1) 0)) (M.init s p bs c) r →
      segOut M r = some (s', g) → RunSegs M p bs (c + 1) s' rest →
      RunSegs M p bs c s (rest.map fun x => (x.1, g :: x.2))

/-- The merges in serial order (`segments.rs:352`), from segment `c` of `segs`, of the outs
`gs`. -/
def mergeAll (M : SegMachine S E A G) (p : Prediction A) (bs : List Nat) (segs : Nat) :
    Nat → S → List G → Option S
  | _, s, [] => some s
  | c, s, g :: gs =>
    (M.merge s g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs)).bind fun s' =>
      mergeAll M p bs segs (c + 1) s' gs

/-- `dispatch` (`segments.rs:282`): the merged state, or `none` if a check failed. -/
inductive Dispatch (M : SegMachine S E A G) (p : Prediction A) (bs : List Nat) :
    S → Option S → Prop
  | failed {s : S} : RunSegs M p bs 0 s none → Dispatch M p bs s none
  | ran {s s' : S} {gs : List G} : RunSegs M p bs 0 s (some (s', gs)) →
      Dispatch M p bs s ((mergeAll M p bs (bs.length - 1) 0 s' gs).map (M.finish · gs))

/-- How a pass of `segments::run`'s loop ends. -/
inductive Outcome (S E : Type) where
  /-- An error, which `run` returns. -/
  | err (e : E)
  /-- The program halted (`break`, `break 'loops`): `run` returns `Ok(true)`. -/
  | brk (s : S)
  /-- `continue 'loops`, or a merged dispatch. -/
  | cont (s : S)
  /-- A failed dispatch: `run` returns `Ok(false)`. -/
  | abort

/-- Where the tests before a dispatch lead. -/
inductive Prep (S E A : Type) where
  /-- Out of the pass. -/
  | exit (o : Outcome S E)
  /-- A dispatch of the loop predicted by `p`, whose stream has `n` entries, from `v`. -/
  | ready (p : Prediction A) (n : Nat) (v : S)

/-- `walk(...)?` to `stop`, then `k` if it stopped there; out of the pass on an error or a halt. -/
def walkThen (I : Interp S E) (stop : Stop) (s : S) (k : S → Prep S E A → Prop)
    (q : Prep S E A) : Prop :=
  ∃ r, Walk I stop s r ∧
    match r with
    | .error e => q = .exit (.err e)
    | .ok (false, t) => q = .exit (.brk t)
    | .ok (true, t) => k t q

/-- The checked iterations `ks` (`segments.rs:233`): each starts where `p` predicts, with its
predicted arguments; then `k`. -/
def checks (D : Driver S E C A) (p : Prediction A) (k : S → Prep S E A → Prop) :
    List Nat → S → Prep S E A → Prop
  | [], s, q => k s q
  | i :: is, s, q => walkThen D.toInterp (p.stop i) s (fun t q =>
      if D.startOf t = p.start i ∧ D.argsHold t p i = true then checks D p k is t q
      else q = .exit (.cont t)) q

/-- The tests of a pass of `segments::run`'s loop before its dispatch (`segments.rs:200-245`),
from `s`, where `walk` stopped at a marked pc whose stream has popped nothing. -/
def prep (D : Driver S E C A) (threads : Nat) (s : S) (q : Prep S E A) : Prop :=
  match D.mark (D.pc s) with
  | none => False
  | some st =>
    let pc := D.pc s
    let n := D.streamLen s st
    let fp0 := D.fp s
    let nf0 := D.nextFree s
    walkThen D.toInterp (.at pc st 1) s (fun t q =>
      let at1 := D.startOf t
      if low < at1.fp - fp0 then q = .exit (.cont t) else
      let frame1 := D.cells t at1.fp (at1.fp + (at1.fp - fp0))
      walkThen D.toInterp (.at pc st 2) t (fun u q =>
        match predict pc st at1 frame1.length (D.startOf u)
            (D.predictArgs u at1 frame1 (D.startOf u)) with
        | none => q = .exit (.cont u)
        | some p =>
          if qualifies p n nf0 (at1.nextFree - nf0) (segmentCount n threads) D.maxCells = false
          then q = .exit (.cont u)
          else checks D p (fun v q =>
            if D.unseenIsEmpty v p (bounds n (segmentCount n threads)) = true then
              q = .ready p n v
            else q = .exit (.cont v)) (List.range' 3 (firstIter - 2)) u q) q) q

/-- A pass of `segments::run`'s loop (`segments.rs:199`) from `s`: its tests, then the dispatch. -/
def body (D : Driver S E C A) (M : SegMachine S E A G) (threads : Nat) (s : S)
    (o : Outcome S E) : Prop :=
  ∃ q, prep D threads s q ∧
    match q with
    | .exit o' => o = o'
    | .ready p n v =>
      ∃ d, Dispatch M p (bounds n (segmentCount n threads)) (D.prepare v (reach p n)) d ∧
        o = match d with
          | none => .abort
          | some w => .cont w

/-- `segments::run` (`segments.rs:192`): `ok (some t)` ran to the end in `t`, `ok none` needs a
serial rerun. -/
inductive Loops (D : Driver S E C A) (M : SegMachine S E A G) (threads : Nat) :
    S → Except E (Option S) → Prop
  | fault {s : S} {e : E} : Walk D.toInterp .first s (.error e) → Loops D M threads s (.error e)
  | done {s t : S} : Walk D.toInterp .first s (.ok (false, t)) → Loops D M threads s (.ok (some t))
  | err {s t : S} {e : E} : Walk D.toInterp .first s (.ok (true, t)) → body D M threads t (.err e) →
      Loops D M threads s (.error e)
  | brk {s t u : S} : Walk D.toInterp .first s (.ok (true, t)) → body D M threads t (.brk u) →
      Loops D M threads s (.ok (some u))
  | abort {s t : S} : Walk D.toInterp .first s (.ok (true, t)) → body D M threads t .abort →
      Loops D M threads s (.ok none)
  | cont {s t u : S} {r : Except E (Option S)} : Walk D.toInterp .first s (.ok (true, t)) →
      body D M threads t (.cont u) → Loops D M threads u r → Loops D M threads s r

/-- `execute_once`'s run (`execute.rs:860`) from the state `s0` it builds: with segments, or
`walk` to the end. -/
def ExecuteOnce (D : Driver S E C A) (M : SegMachine S E A G) (threads : Nat) (segments : Bool)
    (s0 : S) (r : Except E (Option S)) : Prop :=
  if segments then Loops D M threads s0 r
  else ∃ w, Walk D.toInterp .never s0 w ∧ r = w.map fun x => some x.2

/-- `execute_as` (`execute.rs:800`): a run, and a serial rerun when a segment's check failed. -/
def ExecuteAs (D : Driver S E C A) (M : SegMachine S E A G) (threads : Nat) (segments : Bool)
    (s0 : S) (r : Except E S) : Prop :=
  ∃ o, ExecuteOnce D M threads segments s0 o ∧
    match o with
    | .error e => r = .error e
    | .ok (some t) => r = .ok t
    | .ok none => ExecuteOnce D M threads false s0 (r.map some)

end

end ProverAsm.Model.Segments
