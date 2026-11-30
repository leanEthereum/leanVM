module

public import X86.Pilot.NC3Model
public import X86.Pilot.LayerState
public import X86.Pilot.EmbedRun
public import X86.Pilot.MapSums
public import X86.Pilot.MulUnreduced

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body, its model and its precondition

`polynomial`'s closure #1 (`crates/stable_prover/keccak_gkr/src/product.rs`) for task `j`: `block_sums(&maps,
layer.task(j), bits, &mut block)`, then each chunk `g < 192` of eight `block` entries times `splat(tasks[j])`
(`mul_unreduced`) XORed into `sums[g]`. The model, over the entry's memory:

- `blkT m j`: `layer.task(j)`'s first word, by `Layer::state` at `j / held`, `j % held`.
- `embL m j p n l`: `embed_run(block, p, ..)`'s pack `n` lane `l`, field `n % 4` of word `n / 4` of position `p + l`.
- `chiL`: `chi` of a row's runs `x`, `x + 1`, `x + 2` (mod 5) at `row_positions(r, 8 z)` (`jsN`), lane `l`:
  `ones * (a + c) + b * c`, the low halves of the carry-less products.
- `tw rows k`: word `k` of `transpose_bits(rows)`, bit `8 t + l` bit `8 k + t` of row `l`.
- `bitW m j n w`: word `w` of `bits[n]`, run `n = 40 r + 8 x + z`'s pack `w / 6`, transposed word `w % 6`.
- `sbit m j e b`: bit `b` of `block[e]` (`e = 64 v + n`), by `map_sums` over the maps: bit `b % 8` of the sum over
  maps `i` of `maps[i][b / 8]` (a GF(2) affine byte map) at byte `n` of run `i`'s words from `8 v`.
- `cF m j w`: word `w` of task `j`'s XOR into the sums: `sums[w / 32]`'s word `w % 32`, the Karatsuba product of
  `block[8 (w / 32) + e]` and `tasks[j]` (`MulUnreduced.kar`).
-/

namespace X86.Pilot.NC3BodyModel

open X86.Sym X86.Pilot.NC3Model

@[expose] public section

/-! ## The callees -/

def lsL : Label := "_RNvMNtCs11sAhps5gAM_17stable_keccak_gkr5layerNtB2_5Layer5state"
def erL : Label := "_RNvNtCs11sAhps5gAM_17stable_keccak_gkr7kernels9embed_run"
def msL : Label := "_RNvNtCs11sAhps5gAM_17stable_keccak_gkr7kernels8map_sums"
def muL : Label := "_RNvMs_NtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"

/-! ## The closure: `&maps` (word 0), `&layer` (8), `tasks` (16, its length at 24) -/

def mvP (m : MachineData) : BitVec 64 := word m.dmem (fcP m)
def lyP (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 8)
def tkP (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 16)
def tkN (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 24)
/-- The maps' pointer and count. -/
def mpP (m : MachineData) : BitVec 64 := word m.dmem (mvP m + BitVec.ofNat 64 8)
def mN (m : MachineData) : BitVec 64 := word m.dmem (mvP m + BitVec.ofNat 64 16)
/-- The layer's witness and step, the witness's `held`. -/
def wtP (m : MachineData) : BitVec 64 := word m.dmem (lyP m)
def stp (m : MachineData) : BitVec 64 := word m.dmem (lyP m + BitVec.ofNat 64 8)
def hd (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 16)

/-- Task `j`'s segment and block. -/
def sg (m : MachineData) (j : Nat) : BitVec 64 := BitVec.ofNat 64 j / hd m
def gb (m : MachineData) (j : Nat) : BitVec 64 := BitVec.ofNat 64 j % hd m

/-! ## `Layer::state` at a task, over the entry's memory (`LayerState`'s definitions) -/

def lgW (m : MachineData) : Nat := ((m.dmem.get? (wtP m + BitVec.ofNat 64 24)).getD 0).toNat
def heldW (m : MachineData) : Nat := 2 ^ (lgW m % 64) / 2 ^ 9
def wrW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 48)
def vlW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 16)
def vpW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 8)
def sgW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 32)
def idxT (m : MachineData) (j : Nat) : BitVec 64 := if (gb m j).toNat < (wrW m).toNat then gb m j else wrW m
def rndT (m : MachineData) (j : Nat) : BitVec 64 := (sg m j + 1) * sgW m - stp m
def offT (m : MachineData) (j : Nat) : BitVec 64 := 18446744073709538816#64 + rndT m j * 12800#64
def elT (m : MachineData) (j : Nat) : BitVec 64 := vpW m + (idxT m j + idxT m j * 2) * 8#64
def ilT (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (elT m j + BitVec.ofNat 64 16)
def ipT (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (elT m j + BitVec.ofNat 64 8)
/-- Task `j`'s block: `layer.task(j)`'s first word. -/
def blkT (m : MachineData) (j : Nat) : BitVec 64 := ipT m j + offT m j <<< 3

/-! ## `block_sums` -/

/-- `row_positions(r, 8 z)[c]`. -/
def jsN (r z c : Nat) : Nat := 320 * r + 8 * z + 64 * c

/-- `embed_run(block, p, ..)`'s pack `n` lane `l`. -/
def embL (m : MachineData) (j p n l : Nat) : BitVec 64 :=
  EmbedRunModel.mapField (word m.dmem (blkT m j + BitVec.ofNat 64 (64 * (p + l) + 8 * (n / 4)))) (n % 4)

/-- The low half of a carry-less product. -/
def lo64 (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b).extractLsb' 0 64

/-- `chi(e[x], e[x + 1], e[x + 2])`'s pack `n` lane `l` in row `(r, z)`. -/
def chiL (m : MachineData) (j r z x n l : Nat) : BitVec 64 :=
  lo64 onesV (embL m j (jsN r z x) n l ^^^ embL m j (jsN r z ((x + 2) % 5)) n l) ^^^
    lo64 (embL m j (jsN r z ((x + 1) % 5)) n l) (embL m j (jsN r z ((x + 2) % 5)) n l)

/-- Word `k` of `transpose_bits(rows)`: bit `8 t + l` is bit `8 k + t` of row `l`. -/
def tw (rows : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  BitVec.ofLanes 64 1 fun b => BitVec.ofBool ((rows (b % 8)).getLsbD (8 * k + b / 8))

/-- Word `w` of `bits[n]`, run `n = 40 r + 8 x + z`: pack `w / 6`'s transposed word `w % 6`. -/
def bitW (m : MachineData) (j n w : Nat) : BitVec 64 :=
  tw (fun l => chiL m j (n / 40) (n % 8) (n % 40 / 8) (w / 6) l) (w % 6)

/-- Byte `q` of run `i`'s words from `8 v`, as `map_sums` reads them. -/
def srcB (m : MachineData) (j i v q : Nat) : BitVec 8 := (bitW m j i (8 * v + q / 8)).extractLsb' (8 * (q % 8)) 8

/-- `maps[i][b]`'s matrix. -/
def matW (m : MachineData) (i b : Nat) : BitVec 64 := word m.dmem (mpP m + BitVec.ofNat 64 (128 * i + 8 * b))

/-- Bit `b` of `block[e]`. -/
def sbit (m : MachineData) (j e b : Nat) : Bool :=
  Gf2Affine.xorBits (fun i => Gf2Affine.affBit (matW m i (b / 8)) (srcB m j i (e / 64) (e % 64)) (b % 8)) (mN m).toNat

/-- Word `h` of `block[e]`. -/
def blkW (m : MachineData) (j e h : Nat) : BitVec 64 :=
  BitVec.ofLanes 64 1 fun t => BitVec.ofBool (sbit m j e (64 * h + t))

/-- Word `h` of `tasks[j]`. -/
def tk (m : MachineData) (j h : Nat) : BitVec 64 := word m.dmem (tkP m + BitVec.ofNat 64 (16 * j + 8 * h))

/-- Word `w` of `mul_unreduced(block[8 g ..], splat(tasks[j]))`, `g = w / 32`: element `8 g + 2 (o / 8) + o % 4 / 2`,
coefficient `o % 8 / 4`, half `o % 2` of word `o = w % 32`. -/
def cW (m : MachineData) (j w : Nat) : BitVec 64 :=
  (MulUnreduced.kar (w % 32 % 8 / 4) (blkW m j (8 * (w / 32) + 2 * (w % 32 / 8) + w % 32 % 4 / 2) 0)
    (blkW m j (8 * (w / 32) + 2 * (w % 32 / 8) + w % 32 % 4 / 2) 1) (tk m j 0) (tk m j 1)).extractLsb' (64 * (w % 2)) 64

/-- **The contribution**: word `w` of task `j`'s XOR into the sums. -/
def cF : Cf := fun m j w => cW m j w

/-! ## The order of the runs -/

/-- Run `t = 40 r + 5 z + x`'s index in `bits`, `js[x] / 8 = 40 r + 8 x + z`. -/
def chunkOf (t : Nat) : Nat := 40 * (t / 40) + 8 * (t % 40 % 5) + t % 40 / 5

theorem chunkOf_lt : ∀ t < 200, chunkOf t < 200 := by decide +kernel

theorem chunkOf_inj : ∀ t < 200, ∀ t' < 200, chunkOf t = chunkOf t' → t = t' := by decide +kernel

/-- The run whose index is `n`. -/
def runOf (n : Nat) : Nat := 40 * (n / 40) + 5 * (n % 8) + n % 40 / 8

theorem runOf_ok : ∀ n < 200, runOf n < 200 ∧ chunkOf (runOf n) = n := by decide +kernel

end

end X86.Pilot.NC3BodyModel
