/-
  LeanVM.Guest.Value.KeccakConst

  The guest's baked constants that are Keccak-f[1600] or Keccak-256 of fixed inputs, checked by
  kernel evaluation.
-/

module

public import LeanVM.Guest.Value.KeccakSponge
import Statement.LeanVmGuest
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import Statement.LeanXmss
public import Statement.LeanSphincs
public import Statement.LeanXmss
import LeanDa.Scheme
public import Statement.Field
public import FastFields.QuadExt
public import FastFields.FieldWords
import LeanVM.Facts.Verifier
public import LeanVM.Guest.Batch.Def
public import LeanDa.WithHash
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import LeanDa.Commitment
public import LeanVM.Guest.WithHash

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanesWith
  keccak256LanesWith_lanesBytes lanesBytes keccak256ToLanes)

/-!
# Baked Keccak constants

The host bakes into the guest (`placeholder_map`,
`crates/rec_aggregation/src/aggregation/placeholders.rs` at leanVM main `40f877dc`)
constants that are permutations or hashes of fixed inputs. Each is an equation between closed
terms, checked here by `decide +kernel` on EthLib's `keccakF` and Keccak-256: no compiled code is
trusted.

* `keccakF_zero`: Keccak-f[1600] of the zero state, the `KECCAK` table's padding row
  (`Table.padding`, the guest's `COORD_PADDING`);
* `batchSeed_eq`, `aggSeed_cells`: the batching transcript's initial state, whose five capacity
  cells are `AGG_SEED_0 .. AGG_SEED_4` (`FiatShamirState::from_label(RECURSION_AGG_LABEL)
  .capacity_cells()`, `crates/aggregation/src/placeholders.rs`);
* `paddingCell_eq`, `paddingBlobRoot_eq`, `daPadBlob_cells`: LeanDA's padding blob root, the root
  of the tree over `128` copies of the zero cell's digest (`root_of_padding_blob`, `blob_merkle_nodes`,
  `crates/lean_da/src/commit.rs`), whose two cells are `DA_PAD_BLOB_0/1` (`hash_to_scalars`,
  `crates/aggregation/src/placeholders.rs`).

Kernel cost: reading a long byte array, the kernel walks it from its start at each byte, so the
2048-byte zero cell is hashed as the 256 lanes it is (EthLib's `keccak256LanesWith_lanesBytes`),
which the kernel reads directly.
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Keccak-f of the zero state -/

/-- Keccak-f[1600] of the zero state. -/
def keccakFZero : State :=
  ⟨17376452488221285863, 9571781953733019530, 15391093639620504046, 13624874521033984333,
    10027350355371872343, 18417369716475457492, 10448040663659726788, 10113917136857017974,
    12479658147685402012, 3500241080921619556, 16959053435453822517, 12224711289652453635,
    9342009439668884831, 4879704952849025062, 140226327413610143, 424854978622500449,
    7259519967065370866, 7004910057750291985, 13293599522548616907, 10105770293752443592,
    10668034807192757780, 1747952066141424100, 1654286879329379778, 8500057116360352059,
    16929593379567477321⟩

/-- **Keccak-f[1600] of the zero state**, the `KECCAK` table's padding row's output. -/
theorem keccakF_zero : keccakF State.zero = keccakFZero := by
  decide +kernel

/-! ## The batching seed (`AGG_SEED_*`) -/

/-- Keccak-256 of the batching label. -/
def batchLabelDigest : Lanes4 :=
  ⟨3225554803577962359, 10440387594429029835, 3141269080130101615, 2858618447650156248⟩

/-- The batching label's bytes. -/
theorem batchLabel_eq : Node.batchingLabel = [108, 101, 97, 110, 118, 109, 47, 114, 101, 99, 117, 114,
    115, 105, 111, 110, 45, 97, 103, 103, 114, 101, 103, 97, 116, 105, 111, 110, 47, 118, 49] := by
  rw [Node.batchingLabel, show "leanvm/recursion-aggregation/v1" = String.ofList ['l', 'e', 'a', 'n',
      'v', 'm', '/', 'r', 'e', 'c', 'u', 'r', 's', 'i', 'o', 'n', '-', 'a', 'g', 'g', 'r', 'e', 'g',
      'a', 't', 'i', 'o', 'n', '/', 'v', '1'] from rfl,
    String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  decide +kernel

theorem keccak256_batchLabel : keccak256ToLanes ⟨Node.batchingLabel.toArray⟩
  = batchLabelDigest := by
  rw [batchLabel_eq]; decide +kernel

/-- The seed input of two digests, lane by lane. -/
theorem seedInput_eq (iv pi : Lanes4) :
    Compile.seedInput iv pi = ⟨iv.w0, iv.w1, iv.w2, iv.w3, pi.w0, pi.w1, pi.w2, pi.w3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :=
  rfl

/-- The batching transcript's initial state. -/
def batchSeedValue : State :=
  ⟨9731470080330201434, 13021276346064953969, 17641262088094796327, 15385747579934674281,
    16767942838229146784, 1929300249522848364, 2670637271811230429, 15973221218815429819,
    3410770349630169017, 12695776346224436678, 784848704834098333, 12002339076772184942,
    14464553134880188447, 12612206758652206804, 18205192014848753121, 1589440240854800282,
    1562680967124014521, 7666384441264927334, 11925545048015809408, 14528471851986820829,
    15194020773630548750, 6704907289165917069, 10885225211858021658, 10587785389206534793,
    159208925504336485⟩

/-- **The batching seed's value.** -/
theorem batchSeed_eq : Batch.batchSeed = batchSeedValue := by
  rw [Batch.batchSeed, keccak256_batchLabel, seedInput_eq]; decide +kernel

/-- `AGG_SEED_0 .. AGG_SEED_4` as the host bakes them (`dsl_u128` of the capacity cells). -/
def aggSeed : List ℕ :=
  [1562680967124014521, 219987477440241922375488438384259330662,
    280280212661789141853795656654516100829, 200796963667835759483519841953162816397,
    2936886303028784551432414362146044553]

/-- **`AGG_SEED_c` is cell `8 + c` of the batching seed** (even layout): the guest's
`seed = [AGG_SEED_0, …, AGG_SEED_4]` (`aggregate_claims`, `lean_ethereum.py`) is the
capacity a `cap=seed` duplex step reads. -/
theorem aggSeed_cells (c : Fin 5) :
    LeanVM.Guest.litField (aggSeed.getD c 0) =
      cellsOfState Batch.batchSeed false ⟨8 + c, by omega⟩ := by
  rw [batchSeed_eq]
  apply E.ext
  intro i
  fin_cases c <;> fin_cases i <;> rfl

/-! ## LeanDA's padding blob root (`DA_PAD_BLOB_*`) -/

/-- The digest of the zero cell. -/
def daPadCellDigest : Lanes4 :=
  ⟨15569472805043175342, 18354418831448413762, 11782766640862828499, 15718207409690975807⟩

/-- **LeanDA's padding cell digest.** -/
theorem paddingCell_eq : LeanDa.paddingCellWithHash Da.keccak256Bytes = Lanes4.bytes daPadCellDigest := by
  have hl : (List.replicate LeanDa.cellSymbols (0 : E)).flatMap E.toBytes =
      lanesBytes (Array.replicate 256 0) := by
    decide +kernel
  rw [LeanDa.paddingCellWithHash, Da.keccak256Bytes, hl]
  change Id.run (Lanes4.bytes <$> keccak256ToLanesWith (fun S ↦ pure (keccakF S)) _) = _
  rw [EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith,
    ← keccak256LanesWith_lanesBytes]
  exact congrArg Lanes4.bytes (by decide +kernel)

/-- The zero codeword's blob root, level `7` of its tree. -/
def daPadBlobDigest : Lanes4 :=
  ⟨8002054802297438051, 4108169256045952147, 12830724869163462953, 1721925254677230945⟩

/-- Level `k` of the zero codeword's blob tree, `k < 7`: every node is the digest of two copies
of the level below; level `0` is the zero cell's digest. -/
def daPadLevel : ℕ → Lanes4
  | 0 => ⟨15569472805043175342, 18354418831448413762, 11782766640862828499, 15718207409690975807⟩
  | 1 => ⟨14369258901718716213, 1148698013832551171, 11114768001093208614, 4024475884843678426⟩
  | 2 => ⟨16384331582733952155, 4872841518684838795, 4963418389712070825, 5657312520029772919⟩
  | 3 => ⟨4325506311329920960, 3990153883492882141, 15991342632079755805, 15556484451381276208⟩
  | 4 => ⟨14516598363330464605, 6536086711024295040, 16323196108830172471, 1631986071079656599⟩
  | 5 => ⟨16566772253878538657, 13661756115384085219, 18376426559722138097, 7791538171676559580⟩
  | 6 => ⟨2520529203033256297, 13966105018950953778, 17342732538992512079, 14513495305663590460⟩
  | _ => daPadBlobDigest

/-- One level up the zero codeword's blob tree. -/
theorem daPadLevel_succ : ∀ k < 7,
    keccak256ToLanes ⟨(LeanDa.pairBytes (daPadLevel k).bytes (daPadLevel k).bytes).toArray⟩ =
      daPadLevel (k + 1) := by
  intro k hk
  interval_cases k <;> decide +kernel

/-- The root of a tree over `2^k` copies of one leaf. -/
theorem merkleRoot_const (H : List UInt8 → Vector UInt8 32) (d : Vector UInt8 32) :
    ∀ k, LeanDa.merkleRootWithHash H (k + 1) (fun _ ↦ d) =
      LeanDa.merkleRootWithHash H k (fun _ ↦ H (LeanDa.pairBytes d d)) := fun _ ↦ rfl

theorem daPadLevel_toBytes_succ {k : ℕ} (hk : k < 7) :
    Da.keccak256Bytes (LeanDa.pairBytes (daPadLevel k).bytes (daPadLevel k).bytes) =
      (daPadLevel (k + 1)).bytes := by
  rw [Da.keccak256Bytes, ← EthLib.Cryptography.Hash.Keccak.bytes_keccak256ToLanes,
    daPadLevel_succ k hk]

/-- **LeanDA's padding blob root** (`root_of_padding_blob`, `commit.rs`): the zero codeword's blob
root is `daPadBlobDigest`. -/
theorem paddingBlobRoot_eq :
    LeanDa.paddingBlobRootWithHash Da.keccak256Bytes = Lanes4.bytes daPadBlobDigest := by
  have hrep : List.replicate LeanDa.cellsPerRow (LeanDa.paddingCellWithHash Da.keccak256Bytes) =
      (List.range (2 ^ 7)).map fun _ ↦ (daPadLevel 0).bytes := by
    rw [paddingCell_eq, List.map_const', List.length_range]; rfl
  rw [LeanDa.paddingBlobRootWithHash, hrep, LeanDa.treeRoot_map_range]
  rw [merkleRoot_const, daPadLevel_toBytes_succ (by norm_num), merkleRoot_const,
    daPadLevel_toBytes_succ (by norm_num), merkleRoot_const, daPadLevel_toBytes_succ (by norm_num),
    merkleRoot_const, daPadLevel_toBytes_succ (by norm_num), merkleRoot_const,
    daPadLevel_toBytes_succ (by norm_num), merkleRoot_const, daPadLevel_toBytes_succ (by norm_num),
    merkleRoot_const, daPadLevel_toBytes_succ (by norm_num)]
  rfl

/-- **`DA_PAD_BLOB_0`, `DA_PAD_BLOB_1`** (`crates/aggregation/src/placeholders.rs`,
`lean_ethereum.py`) are the padding blob root's two cells. -/
theorem daPadBlob_cells :
    (LeanVM.Guest.word 8002054802297438051 4108169256045952147,
      LeanVM.Guest.word 12830724869163462953 1721925254677230945) =
      digestHalves daPadBlobDigest := by
  simp only [digestHalves, daPadBlobDigest, LeanVM.Guest.word]; rfl

end
end LeanVM.Guest.Value.Keccak
