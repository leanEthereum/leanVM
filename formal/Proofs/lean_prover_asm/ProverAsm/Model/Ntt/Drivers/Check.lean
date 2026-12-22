import ProverAsm.Model.Ntt.Drivers.Rebuild
import ProverAsm.Model.Ntt.Check

/-!
# The NTT drivers on concrete inputs

The encodes and the rows read back against the codewords of the layers (`transformFrom`) on `standard`,
which `transformFrom_col` and `stackCodes_eq` equate with the specification's `ntt` and `stackCodes`; one
check compares the layers' codewords on `2^6` rows with `ntt` itself:

- on `2^6` rows (`2^4` message rows at rate `2^-2`), for pools of one and of three workers: the
  in-place encode (a deep pass only), the encode of a message held apart kept whole (with the rows
  handed to the sink) and deferred (every layer deep, the rows finished on read);
- on `2^12` rows of `8` lanes (a stack of three lanes of `2^11` cells at rate `2^-1`), the smallest
  lane-major plan with a gathered pass reading the message followed by deep layers: `par_log` makes
  them from `2^12` rows on, here with `256` workers (`deep_start = 4`, one gathered pass of three
  layers, five deep tasks' worth of layers below it). It is checked kept whole and kept as nothing
  (by halves, rows rebuilt from the message), and with one worker, where the plan is a deep pass
  only and the message is transposed first. Rows are sampled across both halves of the cosets, all
  eight lanes (five of them padding).

Each check takes the codewords as an argument, so that they are computed once, on the copies of the
specification (`ProverAsm.Fast`), of the NTT model (`ProverAsm.Model.Ntt.Check`) and of the drivers,
compiled with the fields' fast forms. The `2^12` rows' codewords are not compared with `ntt`: its
twiddles evaluate `hatTable` again at every `hatAt`.
-/

fast_copy_modules_complete ProverAsm.Model.Ntt.Drivers

namespace ProverAsm.Model.Ntt.DriversCheck

open LeanVM.Parameters LeanVM.Prover

/-- A pool of `threads` workers that runs each dispatch as one chunk. -/
def pool (threads : Nat) : Pool :=
  ⟨threads, fun n ↦ [(0, n)], fun n ↦ by simp [IsChunking, List.range_eq_range']⟩

/-- A message of `2^4` rows of `numNtts` words. -/
def msg (v l : Nat) : K := K.ofBits (v * 0x9e3779b97f4a7c15 + l * 77 + 1)

/-- Lane `l` of `msg`. -/
def lane (l : Nat) : Array K := Array.ofFn (n := 2 ^ 4) fun v ↦ msg v.val l

/-- The layers `first, …, first + count - 1` (`layers`) on one lane, each layer's rows kept in an
array: the same values as `layers`, without its closures' fan-out over the layers below. -/
def layersLane (t : AdditiveNtt) (logD first : Nat) : Nat → Array K → Array K
  | 0, a => a
  | count + 1, a =>
    let g := layerPass (t.twiddle first) logD first fun p _ ↦ a.getD p 0
    layersLane t logD (first + 1) count (Array.ofFn (n := 2 ^ logD) fun p ↦ g p.val 0)

/-- The codeword of a message of `2^(logD - R)` words: `transformFrom`'s layers on its `2^R`
replicas, on one lane. -/
def codeOf (t : AdditiveNtt) (logD R : Nat) (m : Array K) : Array K :=
  layersLane t logD R (logD - R) (Array.ofFn (n := 2 ^ logD) fun p ↦ m.getD (p.val % m.size) 0)

/-- The codewords of `msg`'s lanes `0, 1, 2`, from `standard(6)`'s layers. -/
def codes6 (t : AdditiveNtt) : List (Array K) := (List.range 3).map fun l ↦ codeOf t 6 2 (lane l)

/-- The same codewords from the specification's `ntt`: the only check of the layers against it. -/
def codes6Spec : List (Array K) :=
  let tws := nttTwiddles 6 4
  (List.range 3).map fun l ↦ ntt tws 4 2 (lane l)

def colList (N : Nat) (f : Buf) (l : Nat) : List K := (List.range (2 ^ N)).map fun p ↦ f p l

/-- `encode_interleaved_in_place`, three lanes. -/
def inPlace (codes : List (Array K)) (threads : Nat) : Bool :=
  let out := encodeInPlace (pool threads) 6 3 2 (fun p l ↦ if p < 16 then msg p l else 0) (fun _ _ ↦ 0)
  (List.range 3).all fun l ↦ colList 6 out l == (codes.getD l #[]).toList

/-- `encode_interleaved_with`, kept whole: the codeword and the rows handed to the sink. -/
def interleaved (codes : List (Array K)) (threads : Nat) : Bool :=
  let r := encodeInterleavedWith (pool threads) msg 4 2 2 false (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  match r.1 with
  | .whole w _ =>
    (List.range 2).all (fun l ↦ colList 6 w l == (codes.getD l #[]).toList) &&
      r.2.all fun e ↦ (List.range 2).all fun l ↦ (List.range 4).all fun i ↦
        e.2 i l == (codes.getD l #[]).getD (e.1 + i) 0
  | _ => false

/-- `encode_interleaved_with`, deferred: every layer is deep, so only the message is kept, and the
rows read back finish their deep layers. -/
def deferred (codes : List (Array K)) (threads : Nat) : Bool :=
  let r := encodeInterleavedWith (pool threads) msg 4 2 2 true (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  let positions := [1, 5, 6, 17, 40, 63]
  match r.1 with
  | .beforeDeep .. =>
    let rows := rowsOf r.1 positions fun _ _ _ ↦ 0
    rows.length == positions.length &&
      (rows.zip positions).all fun (row, q) ↦ (List.range 2).all fun l ↦ row l == (codes.getD l #[]).getD q 0
  | _ => false

/-- A stack of three lanes of `2^11` cells. -/
def stack : Array K := Array.ofFn (n := 3 * 2 ^ 11) fun i ↦ K.ofBits (i.val * 0x2545f4914f6cdd1d + 3)

/-- The codewords of the stack's three lanes (`stackCodes 17 1`'s lanes `0, 1, 2`, by
`stackCodes_eq`; its other lanes are zero blocks), from `standard(12)`'s layers. -/
def stackLanes (t : AdditiveNtt) : List (Array K) :=
  (List.range 3).map fun u ↦
    codeOf t 12 1 (Array.ofFn (n := 2 ^ 11) fun v ↦ stack.getD (v.val + 2 ^ 11 * u) 0)

/-- Lane `l` of a row of `8` lanes at row `q`: `stackCodes`' lane `7 - l`, zero past the stack's three. -/
def want (codes : List (Array K)) (q l : Nat) : K := (codes.getD (7 - l) #[]).getD q 0

/-- The rows sampled: both halves of the cosets, and both ends. -/
def rows12 : List Nat := [0, 1, 2047, 2048, 3001, 4095]

/-- `encode_lane_major`, kept whole, sampled rows: with `256` workers a gathered pass of three layers
reads the message, then a deep pass of eight; with one, the message is transposed and every layer is
deep. -/
def laneMajor (codes : List (Array K)) (threads : Nat) : Bool :=
  let p := Plan.new threads 12 8 1
  let r := encodeLaneMajor (pool threads) stack 3 8 11 1 .whole (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  (if threads = 256 then p.readsLanes && p.gathered == [(1, 3)] && p.deepStart == 4
    else !p.readsLanes && p.deepStart == 1) &&
    match r.1 with
    | .whole w _ => rows12.all fun q ↦ (List.range 8).all fun l ↦ w q l == want codes q l
    | _ => false

/-- `encode_lane_major` kept as nothing with `256` workers: by halves, the codeword never whole, and
a row rebuilt from the message, in the second half of the cosets. -/
def laneMajorNothing (codes : List (Array K)) : Bool :=
  let p := Plan.new 256 12 8 1
  let r := encodeLaneMajor (pool 256) stack 3 8 11 1 .nothing (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  let positions := [3001]
  p.rebuildsFromLanes && match r.1 with
    | .nothing p' n =>
      let rows := rowsNothing (pool 256) p' stack n positions (fun _ _ ↦ 0) (fun _ _ ↦ 0) fun _ _ _ ↦ 0
      n == 3 && rows.length == positions.length && (rows.zip positions).all fun (row, q) ↦
        (List.range 8).all fun l ↦ row l == want codes q l
    | _ => false

/-- The checks on `2^6` rows, from the specification's codewords. -/
def small (c : List (Array K)) : Bool :=
  inPlace c 1 && inPlace c 3 && interleaved c 1 && interleaved c 3 && deferred c 1 && deferred c 3

/-- The checks on `2^12` rows, from the specification's codewords. -/
def large (c : List (Array K)) : Bool := laneMajor c 256 && laneMajor c 1 && laneMajorNothing c

#guard codes6 (AdditiveNtt.standard 6) == codes6Spec
#guard small (codes6 (AdditiveNtt.standard 6))
#guard large (stackLanes (AdditiveNtt.standard 12))

end ProverAsm.Model.Ntt.DriversCheck
