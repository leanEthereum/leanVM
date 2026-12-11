/-
  LeanVM.Guest.Value.Keccak

  The Keccak library of the guest's proof: what chains of `KECCAK` atoms compute.
-/

module


/-!
# The Keccak library

The core IR keeps one `Atom.keccak msgs tok outs imm flags` per `KECCAK` instruction, its meaning
`KeccakAt` at a position of the `KECCAK` table: Keccak-f[1600] of its message's state (`imm`
added) plus what it carries from the state its token names (`Core.lean`, `CoreKeccak.lean`). What a
call of `keccak` or `keccak_cells` computes is recovered here, one block at a time, on the states
the atoms output. Namespace `LeanVM.Guest.Value.Keccak` (`KeccakEval` for the evaluator).

## API

**Bytes and layouts** (`KeccakLayout`)
* `cellBytes c`, `cellsBytes cs`: a cell's sixteen bytes, limb `0` then limb `1`, little-endian;
  `leLane_cellsBytes`: lane `l` of the bytes of cells is limb `l % 2` of cell `l / 2`.
* `lane_messageState`: where rate lane `l` sits among the nine message cells;
  `messageState_blockMsg`: a block's message state is the block XORed into the zero state's rate.
* `keccak_cont`, `keccak_fresh`: a sponge block continuing `S` outputs
  `absorbBlock S (blockBytes odd blk)`, a fresh one `absorbBlock zeroState …`.

**Atoms** (`KeccakChain`, namespace `LeanVM.Guest.Core`)
* `KeccakAt.out_cont`, `KeccakAt.out_fresh`, `KeccakAt.out_duplex`: a `KECCAK` atom whose message
  cells are a block's (or a sponge's waiting scalars) as a sponge step;
* `KeccakAt.first`, `KeccakAt.second_full`, `KeccakAt.second_trunc`: its output cells.

**Chains** (`KeccakSponge`)
* `absorbChunks n S bytes`; `keccak256_eq_absorbChunks`: Keccak-256 is `absorbChunks` of the
  padded message (`padBytes`) from the zero state;
* `chain_absorb`, `chain_last`: block `k` absorbing the cells of `P` from `17k / 2` into the state
  its predecessor left (`chainPrev`) gives `absorbChunks B S0 (cellsBytes P)`;
* `padCells_bytes`: the compiler's padded cells hold the padded message;
* `final_chain`, `one_block`, `whole_chain`: a `final` chain's state and digest
  (`keccak256 (pre ++ message)`), one block from the zero state, a `final=0` chain of whole blocks;
* `absorbChunks_seed`: the Fiat-Shamir seed block; `digestHalves_digestOf`: a digest's cells.

**The duplex** (`KeccakDuplex`)
* `messageState_duplex`: the duplex step's input is `duplexInput ⟨S, pending⟩`;
* `squeeze_id`, `absorb_id_full`, `challengeOf_cells`, `powLane_cells`, `rateCell_scalar`,
  `rateCell_past`.

**Equal outputs, equal inputs** (`KeccakInj`)
* `cellsOfState_injective`: a state's thirteen cells determine it;
  `keccakHolds_outAll_input_eq` (namespace `LeanVM.Guest.Core`): two `outAll` `KECCAK`s writing
  the same cells in the same layout read the same input (`keccakF1600_injective`,
  `Protocol/Keccak/Inj.lean`).

**Constants** (`KeccakConst`)
* `keccakF_zero` (the `KECCAK` table's padding row), `keccak256_batchLabel`, `batchSeed_eq`,
  LeanDA's padding blob root.
-/
