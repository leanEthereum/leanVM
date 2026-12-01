/-
  LeanVM.Guest.Value.Keccak

  The Keccak library of the guest's proof: what chains of `KECCAK` atoms compute.
-/

module

import LeanVM.Guest.Value.KeccakConst
import LeanVM.Guest.Value.KeccakDuplex
public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Value.Tower
public import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Batch.Def

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanes)

/-!
# The Keccak library

The core IR keeps one `Atom.keccak ins outs inOdd outOdd` per `KECCAK` instruction, its meaning,
with thirteen written cells, `KeccakCellsRelation (cells13 (ins.map σ)) inOdd (cells13 (outs.map σ))
outOdd .all` (`keccak_holds_13`; a one- or two-cell write is its first cells, `keccak_holds_full`); the padding `XOR`s and
the zero/padding run are ordinary atoms. What a call of `keccak` or `keccak_cells` computes is
recovered here, on the words `I = cells13 (ins.map σ)`, `O = cells13 (outs.map σ)` of the atoms,
generic in their cells. Namespace `LeanVM.Guest.Value.Keccak`.

## API

**Bytes and layouts** (`KeccakLayout`)
* `cellBytes c`, `cellsBytes cs`: a cell's sixteen bytes, limb `0` then limb `1`, little-endian;
  `cellsLanes cs`, `cellsBytes_eq_lanesBytes`: the same bytes as EthLib's `lanesBytes` of lanes.
* `leLane_cellsBytes : laneAt ⟨(cellsBytes cs).toArray⟩ (8 * l) =
   ((cs.getD (l / 2) 0).limb ⟨l % 2, _⟩).lane` (EthLib's `laneAt`).
* `laneCell odd l`, `laneLimb odd l`, `lane_stateOfCells`, `limb_cellsOfState`: where lane `l`
  sits; `cellsOfState_zero : cellsOfState State.zero odd c = 0`.
* `keccak_block` (one block XORed into a state, EthLib's `absorbBlock`):
  `(∀ c, I c = cellsOfState S inOdd c + if c.val < 9 then blk.getD c 0 else 0) →
   (∀ l < 17, read (start + 8 * l) = ((blk.getD (laneCellIdx inOdd l) 0).limb (laneLimb inOdd l)).lane) →
   KeccakCells I inOdd O outOdd → O = cellsOfState (keccakF (absorbBlock RATE_256 S read start)) outOdd`.

**The sponge** (`KeccakSponge`; `B = len / 136 + 1` blocks; EthLib's `absorbBlocks`, `pad`, `laneAt`)
* `padCells cells len` (`xor_byte` of `0x01` at `len` and `0x80` at `136 B - 1`, cells
  zero-extended to `padRead len = 17 (B - 1) / 2 + 9`), `inLayout k = (k % 2 == 1)`,
  `outLayout B k = (k + 1 != B && k % 2 == 0)`.
* `keccak_chain`: `O 0 = cellsOfState S0 false →
   (∀ k < B, ∀ c : Fin 13, c.val < 9 → I k c = O k c + P.getD (17 * k / 2 + c) 0) →
   (∀ k < B, ∀ c : Fin 13, 9 ≤ c.val → I k c = O k c) →
   (∀ k < B, KeccakCells (I k) (inLayout k) (O (k + 1)) (outLayout B k)) →
   O B = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
     (laneAt ⟨(cellsBytes P).toArray⟩) B 0 S0)) false`.
* `keccak_final_digest` (default `final`, after a prefix `pre` of `n` whole blocks absorbed into
  `O 0`; `pre = []`, `n = 0` from the zero state): with `pre.length = RATE_256 * n`,
  `len ≤ 16 * cells.length`, `∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0`,
  `O 0 = cellsOfState (Id.run (absorbBlocks _ RATE_256 (laneAt ⟨pre.toArray⟩) n 0 State.zero)) false`
  and the three hypotheses of `keccak_chain` for `P = padCells cells len`:
  `(O B 0, O B 1) = digestHalves (keccak256ToLanes ⟨(pre ++ (cellsBytes cells).take len).toArray⟩)`;
  `keccak_final` gives the whole output, the blocks of `pad RATE_256` of that message absorbed.
* `keccak_one` (one `KECCAK` from the zero state, `len < 136`), `keccak_whole` (`final=0` over
  whole blocks, `16 * cells.length = RATE_256 * B`, ready for a `state=` continuation),
  `absorbBlocks_seed` (`verify_sub`'s `keccak_cells(…, final=0)`: one block of the digests' cells is
  `keccakF (seedInput iv pi)`), `padCells_lanes`, `digestHalves_squeezeLanes256`.

**The duplex** (`KeccakDuplex`)
* `rateCell pending c`, `scalarCells x t = (x, E.ofLimbs 0 (K.ofBits t))`, `rateCell_scalar`,
  `rateCell_past`.
* `keccak_duplex`: `(∀ c : Fin 13, c.val < 8 → I c = rateCell pending c) →
   (∀ c : Fin 13, 8 ≤ c.val → I c = cellsOfState S false c) → KeccakCells I false O false →
   O = cellsOfState (keccakF (duplexInput ⟨S, pending⟩)) false`.
* `squeeze_id`, `absorb_id_full`: the Spec's sponge at `Id`, `keccakF`.
* `challengeOf_cells : challengeOf S = cellsOfState S false 0`;
  `powLane_cells : State.getD S 2 = ((cellsOfState S false 1).limb 0).lane`.

**Constants by kernel evaluation** (`KeccakConst`)
* `keccakF_zero : keccakF State.zero = keccakFZero` (the `KECCAK` table's padding row).
* `batchSeed_eq : Batch.batchSeed = batchSeedValue`;
  `aggSeed_cells : litField (aggSeed.getD c 0) = cellsOfState Batch.batchSeed false ⟨8 + c, _⟩`.
* `paddingCell_eq : LeanDa.paddingCellWithHash Da.keccak256Bytes = Lanes4.bytes daPadCellDigest`,
  `paddingBlobRoot_eq` (the zero codeword's blob root, seven levels of `daPadLevel`),
  `daPadBlob_cells` (`DA_PAD_BLOB_0/1 = digestHalves daPadBlobDigest`).
* For new constants: `decide +kernel` on `keccakF` and on Keccak-256 of a short message; a long
  message as the lanes it is (EthLib's `keccak256LanesWith_lanesBytes`, as `paddingCell_eq`
  does); avoid `Vector.ofFn` and `String.toUTF8` in the closed term: their bodies are not exposed
  to a `module`'s kernel, rewrite them first as `seedInput_eq` and `batchLabel_eq` do.
-/
