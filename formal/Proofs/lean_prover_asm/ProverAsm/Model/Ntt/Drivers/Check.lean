import ProverAsm.Model.Ntt.Drivers.Rebuild
import ProverAsm.Model.Ntt.Check

/-!
# The NTT drivers on concrete inputs

The encodes and the rows read back against the specification's `ntt` and `stackCodes`, on small
domains, for pools of one and of three workers: the in-place encode (a deep pass only), the encode of
a message held apart (kept whole, and deferred with its rows finished on read), a lane-major encode
wide enough (`2^14` lanes) that the plan runs a gathered pass reading the message then a deep pass
(kept whole, and kept as nothing by halves), and the rows rebuilt from a lane-major message on a plan
of 8 lanes. Each check runs on the copies of the specification (`ProverAsm.Fast`), of the NTT model
(`ProverAsm.Model.Ntt.Check`) and of the drivers, compiled with the fields' fast forms.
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

def colList (N : Nat) (f : Buf) (l : Nat) : List K := (List.range (2 ^ N)).map fun p ↦ f p l

/-- `encode_interleaved_in_place`, three lanes, `2^4` rows at rate `2^-2`. -/
def inPlace (threads : Nat) : Bool :=
  let out := encodeInPlace (pool threads) 6 3 2 (fun p l ↦ if p < 16 then msg p l else 0) (fun _ _ ↦ 0)
  (List.range 3).all fun l ↦ colList 6 out l == (ntt (nttTwiddles 6 4) 4 2 (lane l)).toList

/-- `encode_interleaved_with`, kept whole: the codeword and the rows handed to the sink. -/
def interleaved (threads : Nat) : Bool :=
  let r := encodeInterleavedWith (pool threads) msg 4 2 2 false (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  let codes := (List.range 2).map fun l ↦ (ntt (nttTwiddles 6 4) 4 2 (lane l)).toList
  match r.1 with
  | .whole w _ =>
    (List.range 2).all (fun l ↦ colList 6 w l == codes.getD l []) &&
      r.2.all fun e ↦ (List.range 2).all fun l ↦ (List.range 4).all fun i ↦
        e.2 i l == (codes.getD l []).getD (e.1 + i) 0
  | _ => false

/-- `encode_interleaved_with`, deferred: every layer is deep, so only the message is kept, and the
rows read back finish their deep layers. -/
def deferred (threads : Nat) : Bool :=
  let r := encodeInterleavedWith (pool threads) msg 4 2 2 true (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  let codes := (List.range 2).map fun l ↦ (ntt (nttTwiddles 6 4) 4 2 (lane l)).toList
  let positions := [1, 5, 6, 17, 40, 63]
  match r.1 with
  | .beforeDeep .. =>
    let rows := rowsOf r.1 positions fun _ _ _ ↦ 0
    rows.length == positions.length &&
      (rows.zip positions).all fun (row, q) ↦ (List.range 2).all fun l ↦ row l == (codes.getD l []).getD q 0
  | _ => false

/-- A stack of three lanes of `2^5` cells. -/
def stack : Array K := Array.ofFn (n := 3 * 2 ^ 5) fun i ↦ K.ofBits (i.val * 0x2545f4914f6cdd1d + 3)

/-- `encode_lane_major` on `2^14` lanes, three of them the stack's: a gathered pass of two layers
reads the message, then a deep pass of three. The padding lane, the last message lane and the first
are checked against `stackCodes` (`μ = 11`). -/
def laneMajor (threads : Nat) : Bool :=
  let numNtts := 2 ^ 14
  let p := Plan.new threads 8 numNtts 3
  let r := encodeLaneMajor (pool threads) stack 3 numNtts 5 3 .whole (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  let codes := stackCodes 11 3 stack
  p.readsLanes && p.gathered == [(3, 2)] && p.deepStart == 5 &&
    match r.1 with
    | .whole w _ => [numNtts - 4, numNtts - 3, numNtts - 1].all fun l ↦
        colList 8 w l == (codes.getD (numNtts - 1 - l) #[]).toList
    | _ => false

/-- `encode_lane_major` kept as nothing: by halves, the codeword never whole. -/
def laneMajorNothing (threads : Nat) : Bool :=
  let numNtts := 2 ^ 14
  let p := Plan.new threads 8 numNtts 3
  let r := encodeLaneMajor (pool threads) stack 3 numNtts 5 3 .nothing (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  p.rebuildsFromLanes && match r.1 with
    | .nothing p' n => n == 3 && p'.logD == 8 && p'.deepStart == p.deepStart
    | _ => false

/-- The rows of a codeword kept as nothing, rebuilt from the message, on a plan of `8` lanes that
rebuilds from lanes (one gathered pass of two layers from layer `3`, then three deep ones). -/
def rebuilt (threads : Nat) : Bool :=
  let p : Plan := ⟨8, 8, 3, 5, 2⟩
  let codes := stackCodes 11 3 stack
  let positions := [0, 9, 10, 77, 200, 255]
  let rows := rowsNothing (pool threads) p stack 3 positions (fun _ _ ↦ 0) (fun _ _ ↦ 0) fun _ _ _ ↦ 0
  p.rebuildsFromLanes && rows.length == positions.length && (rows.zip positions).all fun (row, q) ↦
    (List.range 8).all fun l ↦ row l == (codes.getD (7 - l) #[]).getD q 0

#guard inPlace 1 && inPlace 3
#guard interleaved 1 && interleaved 3
#guard deferred 1 && deferred 3
#guard laneMajor 3
#guard laneMajorNothing 3
#guard rebuilt 1 && rebuilt 3

end ProverAsm.Model.Ntt.DriversCheck
