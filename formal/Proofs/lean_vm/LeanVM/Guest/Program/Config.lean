/-
  LeanVM.Guest.Program.Config

  The guest's constants: the configuration's, from the placeholders the prover computes, and the protocol's own.
-/

module

public import LeanVM.Guest.Data.Placeholders

/-!
# The guest's constants

Every constant the guest names. A configuration constant is the placeholder of the same name (`LeanVM.Guest.Placeholders`, `placeholder_map` in `crates/aggregation/src/placeholders.rs` at the bytecode's log size), so one guest serves every inner shape; the others are the protocol's layout, defined here.
-/

namespace LeanVM.Guest.Program

@[expose] public section

/-! ## Proof stream -/

/-! The proof stream rides ONE padded witness hint (the guest walks only the prefix the shape dictates); binding always comes from the per-word absorbs. -/

def STREAM_CAP : Nat := LeanVM.Guest.Placeholders.STREAM_CAP
def MIN_LOG_MEM : Nat := LeanVM.Guest.Placeholders.MIN_LOG_MEM
def MAX_LOG_MEM : Nat := LeanVM.Guest.Placeholders.MAX_LOG_MEM
def INV_GEN : Nat := LeanVM.Guest.Placeholders.INV_GEN

/-! ## The field, GF(2^192) -/

/-! Tower F192 = F64[Y]/(Y^3+Y+1). Y_TOWER embeds Y and Y_SQ embeds Y^2 for reassembling a word lo + mid*Y + top*Y^2, and Y_INV = Y^2 + 1 splits a word into its limbs once the low one is hinted. A KECCAK cell is a word whose top limb is zero, which the memory bus enforces for every cell a KECCAK reads or writes. COORD_BASIS is the coordinate basis e_i of F192 (which spans the WHOLE field, unlike the g-power basis GEN**i, which spans only F64): a value reconstructs as Σ b_i·COORD_BASIS[i] from its coordinate bits. -/

def FIELD_BITS : Nat := 192

/-! A query position's path bits are dispatched on QW at a time (`walk_path`), and the windows one squeezed word's positions take fill at most QUERY_WINDOWS_CAP cells (`decode_query_windows`). -/

def QW : Nat := LeanVM.Guest.Placeholders.QW
def QUERY_WINDOWS_CAP : Nat := LeanVM.Guest.Placeholders.QUERY_WINDOWS_CAP
def BASE_FIELD_BITS : Nat := 64
def Y_TOWER : Nat := LeanVM.Guest.Placeholders.Y_TOWER
def Y_SQ : Nat := LeanVM.Guest.Placeholders.Y_SQ
def Y_INV : Nat := LeanVM.Guest.Placeholders.Y_INV
/-- Y^2 + Y, whose square is Y: the image of Y by the inverse of the conjugation of E over K that takes Y to Y^2 -/
def Y_CONJ : Nat := Y_SQ + Y_TOWER
/-- Y^3 = Y + 1 -/
def Y_CUBE : Nat := Y_TOWER + 1
/-- Y^5 = Y^2 + Y + 1 -/
def Y_FIFTH : Nat := Y_SQ + Y_TOWER + 1
def COORD_BASIS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_BASIS

/-! Phi, the F2-linear map that batches the 64 ring-switch slice claims, is drawn as two rows of RING_MAP_WIDTH challenges, f_p then g_b. RING_W[p] = x^(-2^(64 - 8p)), the inverse of the target's Horner point z_p. -/

def RING_MAP_WIDTH : Nat := 8
def RING_W : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.RING_W
/-- ring-switch rows (target) or coordinates (weight) per loop iteration -/
def RS_CHUNK : Nat := 8
def RS_CHUNK_BITS : Nat := 3
/-- residual queries per loop iteration -/
def RES_BATCH : Nat := 8
/-- a ring-switch coordinate count is below 2^RS_COUNT_BITS -/
def RS_COUNT_BITS : Nat := 6

/-! Exponent bit-widths, wider than the 2^30 caps need: a count's log is below COUNT_BITS; a structural size (sums of 2^kappa, packing offsets) fits SIZE_BITS bits; and a structural LOG announced as an integer word (log_mem, log_inv_rate), raised to a g-power by g_power_of_word, is below SIZE_BITS, so LOG_WORD_BITS bits make the reconstruction the bound (a larger log cannot reproduce itself from them). -/

def COUNT_BITS : Nat := 33
def SIZE_BITS : Nat := 34
def LOG_WORD_BITS : Nat := 6

/-! ## Fiat-Shamir -/

/-! An absorbed scalar's fourth lane is its domain tag (fs_pack), its first three its limbs, so a role is never smuggled through the data lanes. A sponge travels as one cell, a pointer to its state. -/

def DS_OBSERVE : Nat := 1
def DS_POW_NONCE : Nat := 4

/-! ## Loop-carried chains -/

/-! A loop whose state is several fields keeps ONE heap run of N cells per iteration, so a step is one pointer multiply rather than one per field. -/

/-- a two-field chain -/
def PAIR_SLOTS : Nat := 2

/-! A record's Fiat-Shamir sponge is its pointer (`fs_ptr`), at field *_FS, one cell. A sponge with a full rate waiting: its pointer, then those eight rate cells. -/

def PEND_SLOTS : Nat := 1 + 8

/-! One sumcheck round of the bus GKR or the table batch. -/

def ROUND_FS : Nat := 0
def ROUND_CURSOR : Nat := ROUND_FS + 1
def ROUND_CLAIM : Nat := ROUND_CURSOR + 1
def ROUND_SLOTS : Nat := ROUND_CLAIM + 1

/-! One product layer of the bus GKR. -/

def LAYER_FS : Nat := 0
def LAYER_CURSOR : Nat := LAYER_FS + 1
/-- the trees' claims, N_GKR_TREES of them -/
def LAYER_VALS : Nat := LAYER_CURSOR + 1
def LAYER_POS : Nat := LAYER_VALS + 3
def LAYER_SLOTS : Nat := LAYER_POS + 1

/-! ## The bus: sides and blocks -/

/-! Bus sides, whose blocks the layout gives, and the GKR's trees, one a side: push and pull under the fingerprint (fp_w, beta), then count, whose tuples weigh the count alone, at beta = 0. -/

def PUSH_SIDE : Nat := 0
def PULL_SIDE : Nat := 1
def COUNT_SIDE : Nat := 2
def N_GKR_SIDES : Nat := 3
def N_GKR_TREES : Nat := N_GKR_SIDES
def MU_CAP : Nat := LeanVM.Guest.Placeholders.MU_CAP

/-! Bus blocks, flattened across the 3 sides (side s covers blocks [SIDE_BLOCK_START[s], SIDE_BLOCK_START[s+1])). The block STRUCTURE is protocol-fixed and baked: each block's coord range [BLOCK_COORD_OFF, +BLOCK_COORD_COUNT), per coord its COORD_TYPE kind (leaf.rs::Coord's, read on framework blocks only), COORD_CONST (a const's value, a product's or scaled column's K, else 0), and the kappa SOURCE map (BLOCK_KAPPA_SRC/ADJ: 0 = const adj, 1 = log_mem, 2+t = tau_t). The block SHAPES are all reconstructed at runtime from the certified logs: kappa directly, the selector bits by pinned advice-decompositions. BLOCK_TABLE names the table a block's flush belongs to, or NO_TABLE for the framework blocks (boundary, memory seed/finalize, bytecode seed/finalize); it is also what marks a block as owned, an owned block's fingerprint being settled by the table sumcheck off its table's column evaluations. -/

def COORD_KIND_CONST : Nat := 0
def COORD_KIND_COL : Nat := 1
def COORD_KIND_SCALED : Nat := 2
def COORD_KIND_INDEX : Nat := 3
def COORD_KIND_PUBLIC : Nat := 4
def COORD_KIND_PROD : Nat := 5
def NO_TABLE : Nat := LeanVM.Guest.Placeholders.NO_TABLE
def SIDE_BLOCK_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.SIDE_BLOCK_START
def N_BLOCKS : Nat := LeanVM.Guest.Placeholders.N_BLOCKS
def N_COORDS : Nat := LeanVM.Guest.Placeholders.N_COORDS
def BLOCK_KAPPA_SRC : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_KAPPA_SRC
def BLOCK_KAPPA_ADJ : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_KAPPA_ADJ
def BLOCK_TABLE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_TABLE
def BLOCK_SIDE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_SIDE
def N_BLOCK_GROUPS : Nat := LeanVM.Guest.Placeholders.N_BLOCK_GROUPS
/-- a block group's first block, then N_BLOCKS -/
def BLOCK_GROUP_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_GROUP_START
/-- a side's first block group, then N_BLOCK_GROUPS -/
def SIDE_GROUP_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.SIDE_GROUP_START
def BLOCK_COORD_OFF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_COORD_OFF
def BLOCK_COORD_COUNT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.BLOCK_COORD_COUNT
def COORD_TYPE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_TYPE
def COORD_CONST : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_CONST

/-! A table coord's value on its table's padding row (doc sec:e2e-pad), zero for a framework coord: a block's rows past its table's announced count flush nothing, their leaves being 1, so the decompose adds back what its form sums there. -/

def COORD_PADDING : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_PADDING

/-! Claim dedup: push/pull share their GKR point, so a column read by two blocks with the same kappa (across OR within the sides) is streamed and opened ONCE. COORD_FRESH = 1 on the first occurrence (read the stream, fill pool slot COORD_CLAIM_SLOT), 0 on a duplicate (reuse that slot). -/

def COORD_FRESH : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_FRESH
/-- a fresh coordinate's place among the words the decomposition absorbs -/
def COORD_FRESH_POS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_FRESH_POS
def N_FRESH : Nat := LeanVM.Guest.Placeholders.N_FRESH
def COORD_CLAIM_SLOT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_CLAIM_SLOT

/-! A TABLE block's coordinates, flattened into TERMS: coord c is Σ_{j < COORD_TERM_COUNT[c]} term(COORD_TERM_OFF[c] + j), each term a TERM_TYPE kind over that table's LOCAL column indices TERM_COL_A/TERM_COL_B, scaled by TERM_CONST. Those coords raise no claim (the table sumcheck settles them), which is what lets one carry a value the row DERIVES from its columns: an XOR/MUL result, a DEREF store, a JUMP successor. A framework coord has no terms. -/

def COORD_TERM_OFF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_TERM_OFF
def COORD_TERM_COUNT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_TERM_COUNT
def TERM_TYPE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.TERM_TYPE
def TERM_CONST : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.TERM_CONST
def TERM_COL_A : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.TERM_COL_A
def TERM_COL_B : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.TERM_COL_B
/-- a pull coordinate less its push twin's, as terms -/
def COORD_DIFF_OFF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_DIFF_OFF
def COORD_DIFF_COUNT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COORD_DIFF_COUNT
def N_BUS_CLAIMS : Nat := LeanVM.Guest.Placeholders.N_BUS_CLAIMS
/-- 1 + g^(2^i) -/
def INDEX_MLE_FACTORS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.INDEX_MLE_FACTORS

/-! Committed-coordinate claims (Col/GCol coords across all sides) and the deferred bytecode values (Public coords). -/

def N_CLAIMS : Nat := LeanVM.Guest.Placeholders.N_CLAIMS

/-! A bus tuple's coordinates index the 2^N_TUPLE_BITS fingerprint slots, a weight each (doc sec:gp). The stacked bytecode has BYTECODE_COLS encoding columns, stacked along LOG2_BYTECODE_COLS selector bits into ONE multilinear; push and pull share their GKR point, so the columns are opened ONCE. -/

def N_TUPLE_BITS : Nat := 4
def N_TUPLE_SLOTS : Nat := 16
def BYTECODE_COLS : Nat := LeanVM.Guest.Placeholders.BYTECODE_COLS
def LOG2_BYTECODE_COLS : Nat := LeanVM.Guest.Placeholders.LOG2_BYTECODE_COLS

/-! ## The six tables -/

/-! The table sumcheck's batch carries EVERY column of a table; TABLE_COLS_CAP caps the evaluation frame. The prover sends all TABLE_WIDTHS[t] of them, from TABLE_COL_BASE[t] among every table's. The bus forms take one power of zc_xi per tree, the SAME N_GKR_TREES powers for every table, and that sharing is what makes the batch's target derivable from the trees' leaf claims. FLOORS[t] is the table's least log height (the Keccak reduction is sized for at least one block of 2^9 steps). -/

def TABLE_KECCAK : Nat := 5
def N_TABLES : Nat := LeanVM.Guest.Placeholders.N_TABLES
def FLOORS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.FLOORS
def TABLE_WIDTHS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.TABLE_WIDTHS
/-- a table's first evaluation among all of them -/
def TABLE_COL_BASE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.TABLE_COL_BASE
def N_COL_EVALS : Nat := LeanVM.Guest.Placeholders.N_COL_EVALS
def TABLE_COLS_CAP : Nat := LeanVM.Guest.Placeholders.TABLE_COLS_CAP

/-! ## Keccak, by GKR over its rounds -/

/-! q_keccak holds a step's state every KECCAK_DEPTH rounds but its output, a lane per slot and a word per step; a pack is KECCAK_PACK consecutive steps, embedded in a polynomial of degree under KECCAK_EMBED_BITS whose products have KECCAK_PROD_BITS coefficients. The *_START / *_IDX pairs are index lists: row i is IDX[START[i] .. START[i + 1]]. -/

def KECCAK_DEPTH : Nat := LeanVM.Guest.Placeholders.KECCAK_DEPTH
def KECCAK_SEGMENTS : Nat := LeanVM.Guest.Placeholders.KECCAK_SEGMENTS
def KECCAK_SEG_LOG : Nat := LeanVM.Guest.Placeholders.KECCAK_SEG_LOG
def KECCAK_PACK : Nat := LeanVM.Guest.Placeholders.KECCAK_PACK
def KECCAK_PACK_LOG : Nat := 4
def KECCAK_EMBED_BITS : Nat := LeanVM.Guest.Placeholders.KECCAK_EMBED_BITS
def KECCAK_PROD_BITS : Nat := LeanVM.Guest.Placeholders.KECCAK_PROD_BITS
def KECCAK_POINT_OFFSET : Nat := LeanVM.Guest.Placeholders.KECCAK_POINT_OFFSET
def KECCAK_PROJ_A : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_PROJ_A
def KECCAK_PROJ_B : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_PROJ_B
def KECCAK_PROJ_OUT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_PROJ_OUT
def KECCAK_PROJ_CELLS : Nat := LeanVM.Guest.Placeholders.KECCAK_PROJ_CELLS
def KECCAK_FAC_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_FAC_START
def KECCAK_FAC_IDX : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_FAC_IDX
def KECCAK_FAC_DEG : Nat := LeanVM.Guest.Placeholders.KECCAK_FAC_DEG
def KECCAK_EMB_A : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_EMB_A
def KECCAK_EMB_B : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_EMB_B
def KECCAK_EMB_OUT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_EMB_OUT
def KECCAK_FAC_N : Nat := LeanVM.Guest.Placeholders.KECCAK_FAC_N
def KECCAK_EMB_CELLS : Nat := LeanVM.Guest.Placeholders.KECCAK_EMB_CELLS
def KECCAK_IOTA_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IOTA_START
def KECCAK_IOTA_IDX : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IOTA_IDX
def KECCAK_PI : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_PI
def KECCAK_RHO : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_RHO
def KECCAK_SHIFT_USED : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_SHIFT_USED
def KECCAK_LANES : Nat := 25
/-- a bit position is z + 64 * lane -/
def KECCAK_Z_BITS : Nat := 6
def KECCAK_LANE_BITS : Nat := 5

/-! The output's words (verifier::keccak::output_words): its lanes, then value windows over lanes 0 to 2, each output window KECCAK_OWIN_* a word's run of a lane's bits [FROM, END), weighing x^z times SCALE on bit z. The input words (verifier::keccak::input_words): the KECCAK_N_FLAGS flags, bits of q_keccak's slot KECCAK_FLAG_SLOT, then byte runs of slots, the input windows KECCAK_IWIN_* grouped by their run and SCALE. -/

def KECCAK_OUT_WORDS : Nat := LeanVM.Guest.Placeholders.KECCAK_OUT_WORDS
def KECCAK_IN_WORDS : Nat := LeanVM.Guest.Placeholders.KECCAK_IN_WORDS
def KECCAK_N_FLAGS : Nat := LeanVM.Guest.Placeholders.KECCAK_N_FLAGS
def KECCAK_FLAG_SLOT : Nat := LeanVM.Guest.Placeholders.KECCAK_FLAG_SLOT
def KECCAK_OWIN_WORD : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_OWIN_WORD
def KECCAK_OWIN_LANE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_OWIN_LANE
def KECCAK_OWIN_FROM : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_OWIN_FROM
def KECCAK_OWIN_END : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_OWIN_END
def KECCAK_OWIN_SCALE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_OWIN_SCALE
def KECCAK_IWIN_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IWIN_START
def KECCAK_IWIN_FROM : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IWIN_FROM
def KECCAK_IWIN_END : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IWIN_END
def KECCAK_IWIN_SCALE : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IWIN_SCALE
def KECCAK_IWIN_WORD : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IWIN_WORD
def KECCAK_IWIN_SLOT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.KECCAK_IWIN_SLOT
def KECCAK_LOCAL_BITS : Nat := KECCAK_Z_BITS + KECCAK_LANE_BITS
/-- where a frame eqtree's last level starts -/
def LANE_OFF : Nat := 2 ^ KECCAK_LANE_BITS - 2
/-- iota flips slices 2^i - 1 of lane 0 only -/
def KECCAK_IOTA_BITS : Nat := 7
def QKECCAK_SLOT_LOG : Nat := LeanVM.Guest.Placeholders.QKECCAK_SLOT_LOG
/-- where a frame eqtree's last level starts -/
def SLOT_OFF : Nat := 2 ^ QKECCAK_SLOT_LOG - 2
/-- the slots the opening reads -/
def KECCAK_SLOTS_USED : Nat := LeanVM.Guest.Placeholders.KECCAK_SLOTS_USED

/-! The opening's round over a pack coordinate: a sumcheck round's record (ROUND_*), then eq(P, step) and eq(rho, step) so far, P the last claim's pack point and rho the instance. -/

def OPEN_EQ_PACK : Nat := ROUND_SLOTS
def OPEN_EQ_INST : Nat := OPEN_EQ_PACK + 1
def OPEN_SLOTS : Nat := OPEN_EQ_INST + 1

/-! A claim's record: its value, the sum of its instance weights, pointers to its point, its lane table, the local point whose slice coordinates' eq is its slice table, and its weight on each position iota can flip (slice 2^i - 1 of lane 0), then the instance weights. -/

def KC_VALUE : Nat := 0
def KC_KAPPA : Nat := 1
def KC_POINT : Nat := 2
def KC_LANES : Nat := 3
def KC_LOCAL : Nat := 4
def KC_FLIPS : Nat := 5
def KC_MU : Nat := 6
def KC_SIZE : Nat := KC_MU + KECCAK_PACK

/-! One round of a layer's sumcheck over packs and segments. -/

def KR_FS : Nat := 0
def KR_CURSOR : Nat := KR_FS + 1
def KR_CLAIM : Nat := KR_CURSOR + 1
def KR_SLOTS : Nat := KR_CLAIM + 1

/-! A layer's round records lie field by field, KR_CAP apart, one per KR_STEP rounds and one per round of the remainder: a layer has tau - 3 < 32 rounds, so at most 3 + 7 of them after the first. -/

def KR_STEP_LOG : Nat := 3
def KR_STEP : Nat := 2 ^ KR_STEP_LOG
def KR_CAP : Nat := 11

/-! ## The stacked WHIR opening -/

/-! The opening is dispatched by the certified committed log-size m through `match`, one arm per m, and by the announced rate inside it. The LIG_* tables carry one row per (rate, m), emitted from the same level_shapes the prover uses: scalars index as TBL[m_idx], per-level values as TBL[m_idx * LIG_MAX_LEVELS + lvl], where m_idx is the rate-major candidate index rate * LIG_N_LOG_SIZES + m - LIG_MIN_LOG_SIZE. -/

def LIG_MIN_LOG_SIZE : Nat := LeanVM.Guest.Placeholders.LIG_MIN_LOG_SIZE
def LIG_N_LOG_SIZES : Nat := LeanVM.Guest.Placeholders.LIG_N_LOG_SIZES
def LIG_N_RATES : Nat := LeanVM.Guest.Placeholders.LIG_N_RATES

/-! Committed-column kappa sources (0 = const COL_KAPPA_ADJ, 1 = log_mem, 2+t = tau_t) and the PCS floor for the stacked size. -/

def N_COMMITTED_COLS : Nat := LeanVM.Guest.Placeholders.N_COMMITTED_COLS
def N_COLUMN_LOGS : Nat := LeanVM.Guest.Placeholders.N_COLUMN_LOGS
def COL_KAPPA_SRC : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COL_KAPPA_SRC
def COL_KAPPA_ADJ : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COL_KAPPA_ADJ
def N_COL_GROUPS : Nat := LeanVM.Guest.Placeholders.N_COL_GROUPS
/-- a column group's first column, then N_COMMITTED_COLS -/
def COL_GROUP_START : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.COL_GROUP_START
def PCS_MIN_MU : Nat := LeanVM.Guest.Placeholders.PCS_MIN_MU

/-! Level 0's lanes, its leaves' words: the stack's 2^lane_folds rows. Its leaves lead with fewer zero lanes than ZERO_LANES_CAP, half of them: every execution stacks above the PCS floor, so its placed words fill more than half the stack. -/

def LANES_0 : Nat := LeanVM.Guest.Placeholders.LANES_0
def ZERO_LANES_CAP : Nat := LeanVM.Guest.Placeholders.ZERO_LANES_CAP
/-- the weights a level-0 row folds by (`level0Weights`) -/
def EQW_0 : Nat := 24

/-! Global maxima; StackBuf frame sizes are parse-time, so they must be baked. -/

def LIG_MAX_LEVELS : Nat := LeanVM.Guest.Placeholders.LIG_MAX_LEVELS

/-! A rate's tables follow the previous rate's, every size and level of it. -/

def LIG_RATE_STRIDE : Nat := LIG_N_LOG_SIZES * LIG_MAX_LEVELS
def LIG_LOG_MSG_COLS_CAP : Nat := LeanVM.Guest.Placeholders.LIG_LOG_MSG_COLS_CAP
def YR_LOG_CAP : Nat := LeanVM.Guest.Placeholders.YR_LOG_CAP

/-! The query grind, before every level's queries of both openings (a non-final level's lambda rides that message). A leanPCS opening proof also grinds before its fold challenges (LEAN_PCS_GRIND). -/

def QUERY_GRIND_BITS : Nat := LeanVM.Guest.Placeholders.QUERY_GRIND_BITS
/-- the least push depth of an execution of this bytecode -/
def BUS_MIN_MU : Nat := LeanVM.Guest.Placeholders.BUS_MIN_MU
/-- a batching round's (g1, g_inf) -/
def BC_ROUND_WORDS : Nat := 2
def MAX_STACK_LOG : Nat := LIG_MIN_LOG_SIZE + LIG_N_LOG_SIZES - 1
/-- four selector bits share one table lookup -/
def SEL_NIBBLES : Nat := (MAX_STACK_LOG + 3) / 4
/-- a nibble's eq tables over its top 1..4 coords, strided -/
def SEL_EQ_STRIDE : Nat := 32
/-- Where a nibble's level-w table starts: levels 0..2 interleaved in one 16-cell row, each shifted into the others' gaps (their entries are multiples of 8, 4 and 2), level 3 a row. -/
def SEL_EQ_OFF : List Nat := [4, 2, 1, 16]
/-- eq prefix chain lengths -/
def EQ_CHAIN_ARMS : Nat := SIZE_BITS + QKECCAK_SLOT_LOG + 1
/-- nibbles of a bus selector run -/
def SEL_TAB_NIBBLES : Nat := (SIZE_BITS + 3) / 4
/-- a nibble's eq tables over its low 1..4 coords, padded -/
def SEL_TAB_EQ_STRIDE : Nat := 32
/-- where exponent_tables keeps the rank keys -/
def RANK_KEYS_AT : Nat := SIZE_BITS + 16 * SEL_TAB_NIBBLES
/-- above any block or column index -/
def RANK_STRIDE : Nat := N_BLOCKS + N_COMMITTED_COLS
/-- above any step between two rank keys -/
def RANK_KEY_BOUND : Nat := SIZE_BITS * RANK_STRIDE
def SIDE_TAB_AT : Nat := RANK_KEYS_AT + SIZE_BITS
/-- a bit window's pattern by its g-power: [g^n] = n -/
def WIN_TAB_AT : Nat := SIDE_TAB_AT + N_BLOCK_GROUPS
def WIN_TAB_BITS : Nat := 8
def WIN_TAB_LEN : Nat := 2 ^ WIN_TAB_BITS

/-! A byte hinted in the exponent, its value below BYTE_VALUES, reads its bits off the window table (`byte_value`), and so does the blob count (`da_verify`). -/

def BYTE_VALUES : Nat := 256

/-! Past the patterns, `walk_link`'s and `lean_pcs_parted`'s two tables by a bit b of a path window and the window's g-power g^n: g^(n >> (b + 1)) and g^(2^QW), no window's shift, where bit b of n is 0; 0 and g^(n >> (b + 1)) where it is 1. -/

def SPLIT_TAB : Nat := WIN_TAB_LEN
def SPLIT_TAB_LEN : Nat := QW * 2 ^ QW
def LIG_N_LEVELS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_N_LEVELS
def LIG_YR_LEVEL : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_YR_LEVEL
def LIG_YR_LOG_LEN : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_YR_LOG_LEN
def LIG_YR_LEN : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_YR_LEN
def LIG_TOTAL_FOLDS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_TOTAL_FOLDS
def LIG_CAP_DEPTH : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_CAP_DEPTH
/-- a level's first query position, at its rate -/
def LIG_POS_OFF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_POS_OFF
/-- every level's, a candidate's one entry -/
def LIG_POS_TOTAL : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_POS_TOTAL

/-! A query's cells, LIG_POS_CAP apart, above any LIG_POS_TOTAL: its position, its windows' pointer (`decode_query_windows`), the mark of what opened it and its row's fold (`opening_queries`, `lean_pcs_queries`). -/

def LIG_POS_CAP : Nat := LeanVM.Guest.Placeholders.LIG_POS_CAP
def Q_WINS : Nat := LIG_POS_CAP
def Q_MARK : Nat := 2 * LIG_POS_CAP
def Q_FOLD : Nat := 3 * LIG_POS_CAP
/-- the subspace-vanishing values of n columns at n(n+1)/2 -/
def VANISH_BY_COLS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.VANISH_BY_COLS
/-- and their inverses -/
def VANISH_INVS_BY_COLS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.VANISH_INVS_BY_COLS
def LIG_QUERIES : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_QUERIES
def LIG_FOLDS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_FOLDS
def LIG_LEAF_CELLS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_LEAF_CELLS
def LIG_ROW_CAP : Nat := LeanVM.Guest.Placeholders.LIG_ROW_CAP
def LIG_TREE_DEPTH : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_TREE_DEPTH
def LIG_SQUEEZES : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_SQUEEZES
def LIG_LOG_MSG_COLS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_LOG_MSG_COLS
def LIG_RESIDUAL_FOLD_OFF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_RESIDUAL_FOLD_OFF
def LIG_RESIDUAL_PREFIX_LEN : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_RESIDUAL_PREFIX_LEN
def LIG_FOLDS_OFF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LIG_FOLDS_OFF
def LIG_MIN_SHIFT_INV : Nat := LeanVM.Guest.Placeholders.LIG_MIN_SHIFT_INV

/-! eval_b claim descriptors. CLAIM_POINT_BUF says which point buffer a pooled claim's x-part lives in, CLAIM_COMMITTED_COL maps it to the compact index of the committed column it must open (a virtual KECCAK value claim maps to QKECCAK), CLAIM_QKECCAK_SLOT_BITS holds the bits of the q_keccak slot a virtual claim reads (zero for a non-virtual one), and QKECCAK_COMMITTED_COL is the ring-switch target. A KECCAK virtual column's claim is POINT_BUF_KECCAK_OUT: never opened, they (the output words, then the input words), from KECCAK_OUT_POOL on, go to the Keccak reduction (`keccak_claims`). -/

def POINT_BUF_ZETA : Nat := 0
def POINT_BUF_RHO : Nat := 1
def POINT_BUF_PI : Nat := 2
def POINT_BUF_QKECCAK_RHO : Nat := 3
def POINT_BUF_KECCAK_OUT : Nat := 4
def KECCAK_OUT_POOL : Nat := LeanVM.Guest.Placeholders.KECCAK_OUT_POOL
def CLAIM_POINT_BUF : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.CLAIM_POINT_BUF
def CLAIM_COMMITTED_COL : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.CLAIM_COMMITTED_COL
/-- a claim's low dimension, as a kappa source -/
def CLAIM_KAPPA_SRC : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.CLAIM_KAPPA_SRC
def CLAIM_KAPPA_ADJ : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.CLAIM_KAPPA_ADJ
def CLAIM_QKECCAK_SLOT_BITS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.CLAIM_QKECCAK_SLOT_BITS
def QKECCAK_COMMITTED_COL : Nat := LeanVM.Guest.Placeholders.QKECCAK_COMMITTED_COL
/-- the Keccak opening's point: the step, then the slot -/
def QKECCAK_VARS_CAP : Nat := COUNT_BITS + QKECCAK_SLOT_LOG

/-! ## Statements and deferral -/

/-! A node defers one claim on the stacked bytecode. DEFER_SIZE is the region one sub-proof's verification exports (the claim's point, then its value); DEFER_STMT_* index the batched claim a node's OWN statement carries, laid out the same way. The Fiat-Shamir IV rides the public input rather than being baked, so one compiled guest verifies proofs of any inner program. -/

/-- log rows of the bytecode blocks -/
def BYTECODE_LOG : Nat := LeanVM.Guest.Placeholders.BYTECODE_LOG
def DEFER_SIZE : Nat := LeanVM.Guest.Placeholders.DEFER_SIZE
/-- = BYTECODE_LOG + LOG2_BYTECODE_COLS -/
def BYTECODE_VARS : Nat := LeanVM.Guest.Placeholders.BYTECODE_VARS
def FRESH_BC_VALUE : Nat := BYTECODE_VARS
def DEFER_STMT_CELLS : Nat := BYTECODE_VARS + 1
def DEFER_STMT_BC_VALUE : Nat := BYTECODE_VARS

/-! The aggregation transcript's label, whose fresh permutation seeds its sponge, and the zeros padding a child's words to whole rates (so every child starts with a full rate waiting). -/

def AGG_LABEL_0 : Nat := LeanVM.Guest.Placeholders.AGG_LABEL_0
def AGG_LABEL_1 : Nat := LeanVM.Guest.Placeholders.AGG_LABEL_1
def AGG_CHILD_PAD : Nat := LeanVM.Guest.Placeholders.AGG_CHILD_PAD
def AGG_CHILD_WORDS : Nat := 2 + DEFER_SIZE + DEFER_STMT_CELLS

/-! The statement digest's preimage: the STMT_HEADER header cells (the IV, then the leanXMSS, leanSPHINCS and leanPCS list digests, and the DA one), then the deferred words, 24 bytes each, two words to three cells (`pack_pair`), an odd last one to two. No domain tag: every field has a fixed width, and the IV leads, binding this bytecode and the proof system's version. -/

def STMT_HEADER : Nat := LeanVM.Guest.Placeholders.STMT_HEADER
def STMT_DEFER_OFF : Nat := STMT_HEADER
def STMT_PAIRS : Nat := DEFER_STMT_CELLS / 2
def STMT_CELLS : Nat := STMT_DEFER_OFF + 3 * STMT_PAIRS + 2 * (DEFER_STMT_CELLS % 2)

/-! ## The hash -/

/-! Every hash but leanPCS's (SHAKE256-320, below) is Keccak-256 (primitives::hash::hash): a block is 136 bytes, eight and a half cells, one KECCAK, a block after the first XORed into the KECCAK_STATE-cell state its predecessor wrote, its rate cells then its capacity cells, and the last output's first two cells are the digest. A hash of runtime length carries its state through a heap run between loop frames, KECCAK_STATE cells a step (`claim_list_chain`). -/

def KECCAK_STATE : Nat := LeanVM.Guest.Placeholders.KECCAK_STATE

/-! Claims a declared claim list absorbs a loop frame: 85 cells, five block pairs. The list's bulk goes CLAIM_BIG claims a frame, BIG_GROUPS of those groups, so that the sponge state's trip through the heap is paid once per CLAIM_BIG claims; the rest CLAIM_GROUP a frame, then a `match` on the last group's count. -/

def CLAIM_GROUP : Nat := LeanVM.Guest.Placeholders.CLAIM_GROUP
def BIG_GROUPS : Nat := LeanVM.Guest.Placeholders.BIG_GROUPS

/-! A claim's cells in a list, 80 bytes, either scheme's: its key's root, its public parameter P, then the message, 16 bytes a cell. A raw signature's check writes them (`claim_cells`). A leanPCS statement is an entry of the same width in its own list: its 40 bytes, the five 8-byte lanes as (l0, l1), (l2, l3), (l4, 0), then 40 zero bytes, which `main` pins in every slot. -/

def CLAIM_CELLS : Nat := LeanVM.Guest.Placeholders.CLAIM_CELLS
def CLAIM_BIG : Nat := CLAIM_GROUP * BIG_GROUPS

/-! A slot of a claim table: a claim's cells, whose top limbs are zero (a `KECCAK` reads them), then its coverage mark, whose top limb is not. -/

def SLOT_CELLS : Nat := CLAIM_CELLS + 1

/-! A coverage mark is a power of g times MARK = 1 + Y^2: its low limb is the power, its top limb is not zero. -/

def MARK : Nat := 1 + Y_SQ

/-! A child list's walk record: the sponge state, then a table slot. -/

def MONO_REC : Nat := KECCAK_STATE + 1

/-! ## Hashes over values -/

/-! Every hash of either scheme is Th(P, A, x) = Keccak-256(P | A | x), 20-byte values: P, FIPS 205's 22-byte compressed address A, then the values from byte 42, one KECCAK row each in the even layout (`keccak_row`). Cell 0 is P[0..16]; cell 1 P[16..20], the layer, the tree (big endian), the type and the key pair's first two bytes; cell 2's low limb the key pair's last two bytes, the address words w2 and w3's first two bytes, its high limb w3's last two; cells 3 to 7 zero but for a node's padding, PAD_NODE at cell 5's byte 2; cell 8 the closing byte, CLOSE; the capacity zero. A row of one or two values reads them from slots (`val`), two cells holding a value at their first 20 bytes: the value, then the padding slot [1, 0] (`th_value`) or the second value (`th_node`). A hash's value is placed at byte 0 of a fresh slot. A many-valued input (a one-time key, the FORS key) is a stream of cells, block 0 reading its first two values from slots and the rest from GRID0 on, hinted (`stream_hash`). Its grid holds it from cell GRID_AT, inside the slots' values and so zero, which makes block 0's cells 4 to 7 one run. -/

def PAD_NODE : Nat := 2 ^ 16
def CLOSE : Nat := 2 ^ 63
def GRID0 : Nat := LeanVM.Guest.Placeholders.GRID0
def GRID_AT : Nat := GRID0 - 1

/-! The address words' places: w2's last byte at cell 2's bit 40, w3's last at bit 72. -/

def W2_AT : Nat := 2 ^ 40
def W3_AT : Nat := 2 ^ 72
/-- `GEN ** 32`, the integer whose word is `g^32` -/
def X32 : Nat := 2 ^ 32

/-! ## WOTS+C (host-supplied) -/

/-! leanXMSS's one-time keys: V chains of CHAIN_LENGTH positions, whose digits are dispatched DIGIT_GROUP at a time, a byte of the digest. The digest's first 20 bytes are placed in a slot. -/

def W : Nat := LeanVM.Guest.Placeholders.W
/-- `V`, named apart from the core IR's values (`LeanVM.Core.V`), which the guest's functions name -/
def V_CHAINS : Nat := LeanVM.Guest.Placeholders.V
def CHAIN_LENGTH : Nat := 2 ^ W
def CHAIN_STEPS : Nat := CHAIN_LENGTH - 1
def DIGIT_GROUP : Nat := LeanVM.Guest.Placeholders.DIGIT_GROUP
def DIGIT_GROUPS : Nat := CHAIN_LENGTH ^ DIGIT_GROUP

/-! The digit sum of group k, at k. -/

def DIGIT_SUMS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.DIGIT_SUMS

/-! A raw signature's claim hint, either scheme's: P's five 32-bit words, the root's last four bytes, its first two limbs, the message's five limbs (`claim_cells`). -/

def CLAIM_HINT : Nat := LeanVM.Guest.Placeholders.CLAIM_HINT

/-! FRAME's first four bytes at the digest input's cell 3, bit 96, and its bytes 4 to 20, the input's cell 4. -/

def LX_FRAME0 : Nat := LeanVM.Guest.Placeholders.LX_FRAME0
def LX_FRAME : Nat := LeanVM.Guest.Placeholders.LX_FRAME
def SP_FRAME0 : Nat := LeanVM.Guest.Placeholders.SP_FRAME0
def SP_FRAME : Nat := LeanVM.Guest.Placeholders.SP_FRAME

/-! leanXMSS's one-time public key's input: its last cell LX_LAST, WOTS_BLOCKS blocks. -/

def LX_LAST : Nat := LeanVM.Guest.Placeholders.LX_LAST
def WOTS_BLOCKS : Nat := LeanVM.Guest.Placeholders.WOTS_BLOCKS

/-! ## LeanXMSS (host-supplied) -/

/-! One tree of height LX_HEIGHT over keys of V chains, one per digit of the digest, which is a codeword when they sum to LX_TARGET_SUM. The path is dispatched LX_WINDOW index bits at a time (`lx_window`). -/

def LX_TARGET_SUM : Nat := LeanVM.Guest.Placeholders.LX_TARGET_SUM
def LX_HEIGHT : Nat := LeanVM.Guest.Placeholders.LX_HEIGHT
def LX_WINDOW : Nat := LeanVM.Guest.Placeholders.LX_WINDOW
def LX_WINDOWS : Nat := LX_HEIGHT / LX_WINDOW
def LX_WINDOW_ARMS : Nat := 2 ^ LX_WINDOW
def LX_LEAF_TYPE : Nat := LeanVM.Guest.Placeholders.LX_LEAF_TYPE
def LX_NODE_TYPE : Nat := LeanVM.Guest.Placeholders.LX_NODE_TYPE

/-! ## LeanSPHINCS (host-supplied) -/

/-! The scheme's own letters, prefixed SP_: under each bottom leaf a FORS instance of SP_FORS_TREES trees of height SP_FORS_HEIGHT, and above them three layers of trees over WOTS+C keys of SP_V chains of SP_CHAIN_STEPS steps, of heights 5, 5 and 20 from the bottom. -/

def SP_TARGET_SUM : Nat := LeanVM.Guest.Placeholders.SP_TARGET_SUM
def SP_V : Nat := LeanVM.Guest.Placeholders.SP_V
def SP_CHAIN_STEPS : Nat := LeanVM.Guest.Placeholders.SP_CHAIN_STEPS
def SP_CHAIN_LENGTH : Nat := SP_CHAIN_STEPS + 1
def SP_FORS_TREES : Nat := LeanVM.Guest.Placeholders.SP_FORS_TREES
def SP_FORS_HEIGHT : Nat := LeanVM.Guest.Placeholders.SP_FORS_HEIGHT

/-! A FORS leaf index is dispatched SP_FORS_HALF bits at a time, the low half first. -/

def SP_FORS_HALF : Nat := SP_FORS_HEIGHT / 2
def SP_FORS_ARMS : Nat := 2 ^ SP_FORS_HALF
def SP_CELL_BITS : Nat := 128
def SP_PK_TYPE : Nat := LeanVM.Guest.Placeholders.SP_PK_TYPE
def SP_TREE_TYPE : Nat := LeanVM.Guest.Placeholders.SP_TREE_TYPE
def SP_FORS_TYPE : Nat := LeanVM.Guest.Placeholders.SP_FORS_TYPE
def SP_ROOTS_TYPE : Nat := LeanVM.Guest.Placeholders.SP_ROOTS_TYPE
def SP_ENC_TYPE : Nat := LeanVM.Guest.Placeholders.SP_ENC_TYPE

/-! The one-time public key's input ends in stream cell SP_LAST, SP_WOTS_BLOCKS blocks; the FORS key's in SP_ROOTS_LAST, three blocks. -/

def SP_LAST : Nat := LeanVM.Guest.Placeholders.SP_LAST
def SP_WOTS_BLOCKS : Nat := LeanVM.Guest.Placeholders.SP_WOTS_BLOCKS
def SP_ROOTS_LAST : Nat := LeanVM.Guest.Placeholders.SP_ROOTS_LAST

/-! The top layer's leaf, 20 bits, is dispatched in SP_TOP_WINDOWS windows. -/

def SP_TOP_HEIGHT : Nat := 20

/-! Window w's first bit is 7 w, its width 7 - w // 2: 7, 7 and 6 bits. -/

def SP_TOP_WINDOWS : Nat := 3

/-! The index's hinted parts: the two lower leaves, then four per top window; the top windows' parts of the address words below them, 7 + 14. -/

def SP_INDEX_PARTS : Nat := 14
def SP_TOP_Q : Nat := 21

/-! ## Node capacities -/

/-! The coverage table's slots, the three lists' declared entries and their duplicates, are bounded by the memory itself: each count is a g-power address (`assert_gpow`), so its log is below the announced memory size, at most 2^30, and sums of a few never wrap. MAX_RECURSIONS is the arity of an aggregation tree. -/

def MAX_RECURSIONS : Nat := LeanVM.Guest.Placeholders.MAX_RECURSIONS

/-! ## leanPCS opening proofs -/

/-! A leanPCS opening proof is the stacked opening's protocol on its own levels (lean_pcs::config, at rate 1/2), in trees of SHAKE256-320, with a grind before each fold challenge. One shared level code runs every size: `lean_pcs_shape` writes a size's levels into a record, a level's cells LEAN_PCS_LS apart after LEAN_PCS_HEAD head cells, and the code dispatches on them. The LEAN_PCS_* tables hold one row per size, sizes from LEAN_PCS_MIN_VARIABLES, a level's value at size * LEAN_PCS_MAX_LEVELS + level. -/

def LEAN_PCS_MAX_LEVELS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_MAX_LEVELS
def LEAN_PCS_LEVELS : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_LEVELS
/-- the final polynomial's variables -/
def LEAN_PCS_YR : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_YR
/-- a level's queries -/
def LEAN_PCS_Q : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_Q
/-- the words its positions are squeezed from -/
def LEAN_PCS_SQZ : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_SQZ
/-- the grind before each of its fold challenges, in bits -/
def LEAN_PCS_GRIND : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_GRIND
/-- its tree's depth and cap depth, as an index into the LEAN_PCS_PAIR_* tables -/
def LEAN_PCS_PAIR : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_PAIR
/-- its cap's depth -/
def LEAN_PCS_CAPD : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_CAPD
/-- the windows of QW levels its paths walk below the cap -/
def LEAN_PCS_W : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_W
/-- its message's variables after its folds -/
def LEAN_PCS_MU : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_MU
def LEAN_PCS_PAIRS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_PAIRS
def LEAN_PCS_PAIR_DEPTH : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_PAIR_DEPTH
def LEAN_PCS_PAIR_CAP : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_PAIR_CAP
/-- level 0's fold rounds, the lanes of its rows 2^LEAN_PCS_FOLD_0 words of K -/
def LEAN_PCS_FOLD_0 : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_FOLD_0
/-- a later level's, its rows 2^LEAN_PCS_FOLD words of E -/
def LEAN_PCS_FOLD : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_FOLD
def LEAN_PCS_ROW : Nat := 2 ^ LEAN_PCS_FOLD
def LEAN_PCS_ROW_CELLS : Nat := 3 * LEAN_PCS_ROW / 2
def LEAN_PCS_WINDOW_ARMS : Nat := 2 ^ QW
def LEAN_PCS_GRIND_ARMS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_GRIND_ARMS
/-- the most windows a path walks -/
def LEAN_PCS_WINDOWS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_WINDOWS
/-- the least depth of a cap, of LEAN_PCS_CAPS depths -/
def LEAN_PCS_CAP_MIN : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_CAP_MIN
def LEAN_PCS_CAPS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_CAPS

/-! A non-final level's message variables are LEAN_PCS_LEVEL_MU_MIN at least, LEAN_PCS_MUS values. A level with a zero challenge sums its weights by `level_residual_slow`, which takes the variables in two runs: LEAN_PCS_SLOW_YR is the second's length. -/

def LEAN_PCS_LEVEL_MU_MIN : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_LEVEL_MU_MIN
def LEAN_PCS_MUS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_MUS
def LEAN_PCS_MU_CAP : Nat := LEAN_PCS_LEVEL_MU_MIN + LEAN_PCS_MUS
def LEAN_PCS_SLOW_YR : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.LEAN_PCS_SLOW_YR
def LEAN_PCS_YR_CAP : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_YR_CAP
/-- the scalars of an opening proof, zero padded to it -/
def LEAN_PCS_STREAM_CAP : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_STREAM_CAP
/-- a query count is below 2^LEAN_PCS_Q_BITS -/
def LEAN_PCS_Q_BITS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_Q_BITS

/-! What bounds the counts a level's code reads from its shape, each range checked where it is read: its queries, their batches of RES_BATCH, and the words its positions are squeezed from. -/

def LEAN_PCS_Q_CAP : Nat := 2 ^ LEAN_PCS_Q_BITS
def LEAN_PCS_QB_CAP : Nat := LEAN_PCS_Q_CAP / RES_BATCH
def LEAN_PCS_SQZ_CAP : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_SQZ_CAP

/-! The shape record: its head, then a level's cells. -/

def LEAN_PCS_HEAD : Nat := 3
/-- g^(levels - 2), the levels between the first and the final -/
def SH_MID : Nat := 0
/-- g^(the final polynomial's variables - 1) -/
def SH_YR : Nat := 1
/-- g^(n - LEAN_PCS_FOLD_0) -/
def SH_REST : Nat := 2
def LEAN_PCS_LS : Nat := 10
/-- g^queries -/
def LS_Q : Nat := 0
/-- g^(queries // RES_BATCH) -/
def LS_QB : Nat := 1
/-- g^(queries % RES_BATCH) -/
def LS_QR : Nat := 2
/-- g^(squeezes - 2): a level squeezes two words at least -/
def LS_SQZ : Nat := 3
def LS_GRIND : Nat := 4
def LS_PAIR : Nat := 5
/-- g^(cap depth - LEAN_PCS_CAP_MIN) -/
def LS_CAP : Nat := 6
/-- g^(windows - 1) -/
def LS_W : Nat := 7
/-- g^(mu - LEAN_PCS_LEVEL_MU_MIN) -/
def LS_MUSEL : Nat := 8
/-- g^mu -/
def LS_MU : Nat := 9

/-! A level's record in the opening proof's chain: what it starts from, then what the terminal check reads of it. -/

def LV_FS : Nat := 0
def LV_CURSOR : Nat := 1
def LV_CLAIM : Nat := 2
/-- its tree's root, the two scalars the transcript carries it as -/
def LV_ROOT_LO : Nat := 3
def LV_ROOT_HI : Nat := 4
def LV_QUERIES : Nat := 5
def LV_LAM : Nat := 6
def LV_LAM_INV : Nat := 7
/-- lam^2 lam^queries -/
def LV_SCALE : Nat := 8
/-- its out-of-domain point -/
def LV_OOD : Nat := 9
def LEAN_PCS_LV : Nat := 10

/-! SHAKE256-320: Keccak-f on blocks of 136 bytes, the last padded 0x1F .. 0x80, and a digest the state's lanes 0 to 4. A digest (d0 .. d4) is three cells in the odd layout, (0, d0) (d1, d2) (d3, d4), which a KECCAK writing its state in that layout leaves in the state's first three cells. A path's hinted sibling is in the even layout instead, (d0, d1) (d2, d3) (d4, 0). -/

def LEAN_PCS_PAD : Nat := 31
def LEAN_PCS_PAD_HI : Nat := LEAN_PCS_PAD * Y_TOWER
def LEAN_PCS_CLOSE_HI : Nat := CLOSE * Y_TOWER

/-! A window's run (`shake_levels`): a block of LEAN_PCS_BLK cells a level, block r the node entering level r, then, from LEAN_PCS_SIB, the level's sibling as its cells 0, 2 and 1 and four cells of the level's block. The block after the last level's is the node above. -/

def LEAN_PCS_BLK : Nat := 20
def LEAN_PCS_SIB : Nat := KECCAK_STATE
def LEAN_PCS_TOP : Nat := LEAN_PCS_BLK * QW
def LEAN_PCS_RUN : Nat := LEAN_PCS_TOP + KECCAK_STATE

/-! A path's part of a window, its first L levels, 0 < L < QW, is dispatched on 2^L - 2 + the levels' order bits. -/

def LEAN_PCS_PART_ARMS : Nat := 2 ^ QW - 2

/-! A path's record: the runs of the windows it hashes, then its position's windows, its row's fold, its leaf's node, and its rest, g^(the levels below the cap it does not hash): a path hashes the levels from its leaf's up to one, so it has hashed the level d levels below the cap's leaves exactly when its rest is at most d. -/

def REC_WINS : Nat := LEAN_PCS_WINDOWS
def REC_FOLD : Nat := LEAN_PCS_WINDOWS + 1
def REC_LEAF : Nat := LEAN_PCS_WINDOWS + 2
def REC_REST : Nat := LEAN_PCS_WINDOWS + 3
def LEAN_PCS_REC : Nat := LEAN_PCS_WINDOWS + 4

/-! A path's tie to the one before it in position order (`lean_pcs_path`): none for the first, two cap leaves, one position, or LEAN_PCS_TIE_LEVEL + d where the positions part d levels below the cap's leaves, at the level whose node above is the first the two paths share. -/

def LEAN_PCS_TIE_FIRST : Nat := 0
def LEAN_PCS_TIE_CAP : Nat := 1
def LEAN_PCS_TIE_SAME : Nat := 2
def LEAN_PCS_TIE_LEVEL : Nat := 3

/-! ## LeanDA -/

/-! Blob and cell widths are fixed. The blob count is hinted and bounded by DA_MAX_ROWS; zero rows pad the matrix to DA_MAX_ROWS. -/

def LOG_BLOB_SYMBOLS : Nat := LeanVM.Guest.Placeholders.LOG_BLOB_SYMBOLS
def LOG_CELL_SYMBOLS : Nat := LeanVM.Guest.Placeholders.LOG_CELL_SYMBOLS
def DA_MAX_ROWS : Nat := LeanVM.Guest.Placeholders.DA_MAX_ROWS
def DA_LOG_MAX_ROWS : Nat := LeanVM.Guest.Placeholders.DA_LOG_MAX_ROWS
def DA_PAD_BLOB_0 : Nat := LeanVM.Guest.Placeholders.DA_PAD_BLOB_0
def DA_PAD_BLOB_1 : Nat := LeanVM.Guest.Placeholders.DA_PAD_BLOB_1

/-! Vhat_j at the points the membership vector's product tree needs (da_factors): each parent node of the tree over a cell index, then of the tree inside a cell, at the bit j it splits; and Vhat_j(beta_(LOG_CELL_SYMBOLS + b)) at LOG_CELL_SYMBOLS * b + j, for each factor j inside a cell and bit b of the cell index. -/

def DA_VHAT : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.DA_VHAT
def DA_VHAT_COLUMN : List (Nat × Nat × Nat) := LeanVM.Guest.Placeholders.DA_VHAT_COLUMN
/-- log of the symbols per encoded row -/
def DA_LOG_M : Nat := LOG_BLOB_SYMBOLS + 1
/-- symbols in a cell -/
def DA_CELL : Nat := 2 ^ LOG_CELL_SYMBOLS
/-- log of the cells per row -/
def DA_BLOCK_BITS : Nat := DA_LOG_M - LOG_CELL_SYMBOLS
/-- cells per row -/
def DA_CELLS : Nat := 2 ^ DA_BLOCK_BITS
/-- where a blob's running sum starts, past its tree -/
def DA_SUM : Nat := 4 * DA_CELLS
/-- cells of one blob's tree and running sum -/
def DA_REGION : Nat := DA_SUM + DA_CELLS + 1

/-! ## leanPCS: the claim's constants -/

/-! The claim's version and variable counts, the hash tags as hash cells (lean_pcs), and the most claims of a statement. LEAN_PCS_OOD_HEAD is the OOD tag and the version, the first 12 bytes of an out-of-domain hash's input. -/

def LEAN_PCS_VERSION : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_VERSION
def LEAN_PCS_MIN_VARIABLES : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_MIN_VARIABLES
def LEAN_PCS_MAX_VARIABLES : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_MAX_VARIABLES
def LEAN_PCS_MAX_CLAIMS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_MAX_CLAIMS
def LEAN_PCS_CLAIM_TAG_0 : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_CLAIM_TAG_0
def LEAN_PCS_CLAIM_TAG_1 : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_CLAIM_TAG_1
def LEAN_PCS_STATEMENT_TAG_0 : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_STATEMENT_TAG_0
def LEAN_PCS_STATEMENT_TAG_1 : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_STATEMENT_TAG_1
def LEAN_PCS_OOD_HEAD : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_OOD_HEAD
def LEAN_PCS_OOD_LEN : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_OOD_LEN
def LEAN_PCS_N_SIZES : Nat := LEAN_PCS_MAX_VARIABLES - LEAN_PCS_MIN_VARIABLES + 1

/-! A claim's record (`lean_pcs_claim`): its root's five lanes, its out-of-domain value, its value, the transcript seed's three cells and the claim hash's five lanes. -/

def CR_ROOT : Nat := 0
def CR_OOD : Nat := 5
def CR_VALUE : Nat := 6
def CR_SEED : Nat := 7
def CR_HASH : Nat := 10
def LEAN_PCS_CLAIM_REC : Nat := 15

/-- ood, the point, the value -/
def LEAN_PCS_ELEMS_CAP : Nat := LEAN_PCS_MAX_VARIABLES + 2
/-- element pairs, a loop iteration each -/
def LEAN_PCS_PAIRS_CAP : Nat := LEAN_PCS_ELEMS_CAP / 2
/-- a claim's cells the loop writes, three a pair -/
def LEAN_PCS_CELLS_CAP : Nat := 2 + 3 * LEAN_PCS_PAIRS_CAP
/-- the whole cells of a statement's claim hashes -/
def LEAN_PCS_STMT_CELLS : Nat := 5 * LEAN_PCS_MAX_CLAIMS / 2
/-- the claims of a raw statement, whose opening proofs a node verifies -/
def LEAN_PCS_MAX_RAW_CLAIMS : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_MAX_RAW_CLAIMS

/-! A statement's hash repeats its shape every LEAN_PCS_PERIOD claims, whose hashes fill LEAN_PCS_PERIOD_PAIRS whole block pairs and LEAN_PCS_PERIOD_CELLS cells. -/

def LEAN_PCS_PERIOD : Nat := LeanVM.Guest.Placeholders.LEAN_PCS_PERIOD
def LEAN_PCS_PERIOD_PAIRS : Nat := 40 * LEAN_PCS_PERIOD / 272
def LEAN_PCS_PERIOD_CELLS : Nat := 5 * LEAN_PCS_PERIOD / 2

/-! The cells of a claim's hashed message: the tag's two, those the element pairs write and the claim's last one. -/

def LEAN_PCS_MSG_CELLS : Nat := LEAN_PCS_CELLS_CAP + 3

/-! The most block pairs of a claim's hashes and of a statement's, whose inputs are 122 + 24 n and 33 + 40 k bytes, and the tails. -/

def LEAN_PCS_MAX_BLOCK_PAIRS : Nat := max (122 + 24 * LEAN_PCS_MAX_VARIABLES) (33 + 40 * LEAN_PCS_MAX_CLAIMS) / 272
def LEAN_PCS_TAILS : Nat := 18

end
end LeanVM.Guest.Program
