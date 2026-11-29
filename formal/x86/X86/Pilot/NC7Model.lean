module

public import X86.Model.Keccak
public import X86.Pilot.Transpose64
public import X86.Pilot.Along

/-!
# `New_call_7`'s model: `keccak_gkr::witness::run_block`, as the binary runs it

The state and `u` are word functions: word `8 p + w` is word `w` of position `p = 64 lane + z` (a position's eight
words, 64 instances each). `linear` is θ, ρ and π over the positions (`positions::linear`), stated at each target
position through π's inverse; `chi` is χ word by word over a lane's 512 words, its neighbours at `along`; `iota` flips
the eight words of each position `z` whose bit is set in the round's constant. The output is `u` of every round
(`keep`), or every `depth`-th state, each lane's eight blocks of 64 instances transposed back.
-/

namespace X86.Pilot.NC7Model

open X86.Model.Keccak X86.Pilot.Transpose64

@[expose] public section

/-- A buffer of words. -/
abbrev Buf := Nat → BitVec 64

/-- The blocks' inputs: lane `l` of instance `i`. -/
abbrev Lanes := Nat → Nat → BitVec 64

/-- `transpose64` of 64 words, row `z`. -/
def tr (f : Nat → BitVec 64) (z : Nat) : BitVec 64 := (trans bvOps ((List.range 64).map f)).getD z 0

/-- The state after the inputs' transposes: position `64 lane + z`, word `w`, is row `z` of the transposed lane of
instances `512 g + 64 w ..`. -/
def load (inp : Lanes) (g : Nat) : Buf := fun k =>
  tr (fun i => inp (512 * g + 64 * (k % 8) + i) (k / 8 / 64)) (k / 8 % 64)

/-- θ's column parity `C[x][z]`, word `w`: the fold over `y = 1..4` from `y = 0`. -/
def cOf (a : Buf) (x z w : Nat) : BitVec 64 :=
  (List.range 4).foldl (fun acc y => acc ^^^ a (8 * (64 * (x + 5 * (y + 1)) + z) + w)) (a (8 * (64 * x + z) + w))

/-- θ's `D[x][z]`, word `w`. -/
def dOf (a : Buf) (x z w : Nat) : BitVec 64 := cOf a ((x + 4) % 5) z w ^^^ cOf a ((x + 1) % 5) ((z + 63) % 64) w

/-- The lane π sends to lane `t`. -/
def piInv (t : Nat) : Nat := ((List.range 25).find? fun i => keccakPi i == t).getD 0

/-- `linear`: target position `64 t + z'` of `u` is lane `piInv t`'s position `z' - rho` with `D` added. -/
def linear (a : Buf) : Buf := fun k =>
  let l := piInv (k / 8 / 64)
  let z := (k / 8 % 64 + 64 - keccakRho.getD l 0 % 64) % 64
  a (8 * (64 * l + z) + k % 8) ^^^ dOf a (l % 5) z (k % 8)

/-- χ: lane `k / 512`'s word `k % 512`, its neighbours' words at `along`. -/
def chi (u : Buf) : Buf := fun k =>
  let l := k / 512
  let j := k % 512
  u k ^^^ (~~~u (8 * Along.along (64 * l) 1 + j) &&& u (8 * Along.along (64 * l) 2 + j))

/-- ι of round `r` (from 1): the words of position `z < 64` flipped when bit `z` of the round's constant is set. -/
def iota (r : Nat) (s : Buf) : Buf := fun k =>
  if k / 8 < 64 ∧ ((keccakRC.getD (r - 1) 0).toNat >>> (k / 8)) % 2 = 1 then ~~~s k else s k

/-- Round `r` (from 1). -/
def round (r : Nat) (s : Buf) : Buf := iota r (chi (linear s))

/-- The state after `r` rounds. -/
def stateAt (inp : Lanes) (g : Nat) : Nat → Buf
  | 0 => load inp g
  | r + 1 => round (r + 1) (stateAt inp g r)

/-- The output's length in words: every round's `u`, or every `depth`-th state's 25 lanes of 512 instances. -/
def outLen (depth : Nat) (keep : Bool) : Nat := if keep then 24 * 12800 else 12800 * (24 / depth)

/-- The output's word `j`: round `j / 12800 + 1`'s `u` (`keep`), or segment `m = j / 12800`'s lane `l`, block `w`,
instance `z`: row `z` of the transposed words `w` of lane `l`'s positions after `depth m` rounds. -/
def outWord (depth : Nat) (inp : Lanes) (g : Nat) (keep : Bool) (j : Nat) : BitVec 64 :=
  if keep then linear (stateAt inp g (j / 12800)) (j % 12800)
  else
    let s := stateAt inp g (depth * (j / 12800))
    let o := j % 12800
    tr (fun z => s (8 * (64 * (o / 512) + z) + o / 64 % 8)) (o % 64)

/-! ## The inputs as the binary reads them -/

/-- Committed inputs: `count` instances of words `l * n + i` from `p`. -/
def committed (rd : Nat → BitVec 64) (n count : Nat) : Lanes := fun i l =>
  if i < count then rd (l * n + i) else 0

/-- Rows: `len` instances of 25 words from `p`, 200 bytes apart. -/
def rows (rd : Nat → BitVec 64) (len : Nat) : Lanes := fun i l => if i < len then rd (25 * i + l) else 0

end

end X86.Pilot.NC7Model
