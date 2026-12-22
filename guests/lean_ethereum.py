# The recursive aggregation guest: zkDSL, not runnable Python (see
# crates/zkdsl_compiler/zkDSL.md). One node of an aggregation tree verifies raw leanXMSS
# and leanSPHINCS signatures and sub-proofs OF THIS SAME BYTECODE, and publishes the
# statement digest binding its signature claims and at most one LeanDA root: that of a
# blob matrix it checks directly, or one of its children's, passed on.
# Reading order: `main` is the
# node, `verify_sub` the in-circuit copy of `verifier::verify_execution`, and
# `open_stacked` the WHIR opening it dispatches into.
#
# Every `*_PLACEHOLDER` below is filled by the host at compile time
# (the `aggregation` crate's `placeholder_map`), so one source serves every inner
# shape. Names follow doc/leanvm/preamble/macros.tex.
from snark_lib import *

# ---------------------------------------------------------------- proof stream
# The proof stream rides ONE padded witness hint (the guest walks only the prefix
# the shape dictates); binding always comes from the per-word absorbs.
STREAM_CAP = STREAM_CAP_PLACEHOLDER
MIN_LOG_MEM = MIN_LOG_MEM_PLACEHOLDER
MAX_LOG_MEM = MAX_LOG_MEM_PLACEHOLDER
INV_GEN = INV_GEN_PLACEHOLDER

# ------------------------------------------------------------- the field, GF(2^192)
# Tower F192 = F64[Y]/(Y^3+Y+1). Y_TOWER embeds Y and Y_SQ embeds Y^2 for reassembling
# a word lo + mid*Y + top*Y^2, and Y_INV = Y^2 + 1 splits a word into its limbs once the
# low one is hinted. A KECCAK cell is a word whose top limb is zero, which the memory
# bus enforces for every cell a KECCAK reads or writes. COORD_BASIS is the coordinate
# basis e_i of F192 (which spans the WHOLE field, unlike the g-power basis GEN**i, which
# spans only F64): a value reconstructs as Σ b_i·COORD_BASIS[i] from its coordinate bits.
FIELD_BITS = 192
# A query position's path bits are dispatched on QW at a time (`walk_path`), and the windows one
# squeezed word's positions take fill at most QUERY_WINDOWS_CAP cells (`decode_query_windows`).
QW = QW_PLACEHOLDER
QUERY_WINDOWS_CAP = QUERY_WINDOWS_CAP_PLACEHOLDER
BASE_FIELD_BITS = 64
Y_TOWER = Y_TOWER_PLACEHOLDER
Y_SQ = Y_SQ_PLACEHOLDER
Y_INV = Y_INV_PLACEHOLDER
COORD_BASIS = COORD_BASIS_PLACEHOLDER
# Phi, the F2-linear map that batches the 64 ring-switch slice claims, is
# drawn as two rows of RING_MAP_WIDTH challenges, f_p then g_b. RING_W[p] = x^(-2^(64 - 8p)),
# the inverse of the target's Horner point z_p.
RING_MAP_WIDTH = 8
RING_W = RING_W_PLACEHOLDER
RS_CHUNK = 8  # ring-switch rows (target) or coordinates (weight) per loop iteration
RS_CHUNK_BITS = 3
RES_BATCH = 8  # residual queries per loop iteration
RS_COUNT_BITS = 6  # a ring-switch coordinate count is below 2^RS_COUNT_BITS
# Exponent bit-widths, wider than the 2^30 caps need: a count's log is below
# COUNT_BITS; a structural size (sums of 2^kappa, packing offsets) fits SIZE_BITS
# bits; and a structural LOG announced as an integer word (log_mem, log_inv_rate),
# raised to a g-power by g_power_of_word, is below SIZE_BITS, so LOG_WORD_BITS bits
# make the reconstruction the bound (a larger log cannot reproduce itself from them).
COUNT_BITS = 33
SIZE_BITS = 34
LOG_WORD_BITS = 6

# ------------------------------------------------------------------- Fiat-Shamir
# An absorbed scalar's fourth lane is its domain tag (fs_pack), its first three its
# limbs, so a role is never smuggled through the data lanes. A sponge travels as one
# cell, a pointer to its state.
DS_OBSERVE = 1
DS_POW_NONCE = 4

# ----------------------------------------------------------- loop-carried chains
# A loop whose state is several fields keeps ONE heap run of N cells per iteration,
# so a step is one pointer multiply rather than one per field.
PAIR_SLOTS = 2  # a two-field chain
# A record's Fiat-Shamir sponge is its pointer (`fs_ptr`), at field *_FS, one cell.
# A sponge with a full rate waiting: its pointer, then those eight rate cells.
PEND_SLOTS = 1 + 8
# One sumcheck round of the bus GKR or the table batch.
ROUND_FS = 0
ROUND_CURSOR = ROUND_FS + 1
ROUND_CLAIM = ROUND_CURSOR + 1
ROUND_SLOTS = ROUND_CLAIM + 1
# One product layer of the bus GKR.
LAYER_FS = 0
LAYER_CURSOR = LAYER_FS + 1
LAYER_VALS = LAYER_CURSOR + 1  # the trees' claims, N_GKR_TREES of them
LAYER_POS = LAYER_VALS + 3
LAYER_SLOTS = LAYER_POS + 1

# ---------------------------------------------------- the bus: sides and blocks
# Bus sides, whose blocks the layout gives, and the GKR's trees, one a side: push and
# pull under the fingerprint (fp_w, beta), then count, whose tuples weigh the count
# alone, at beta = 0.
PUSH_SIDE = 0
PULL_SIDE = 1
COUNT_SIDE = 2
N_GKR_SIDES = 3
N_GKR_TREES = N_GKR_SIDES
MU_CAP = MU_CAP_PLACEHOLDER
# Bus blocks, flattened across the 3 sides (side s covers blocks
# [SIDE_BLOCK_START[s], SIDE_BLOCK_START[s+1])). The block STRUCTURE is
# protocol-fixed and baked: each block's coord range [BLOCK_COORD_OFF,
# +BLOCK_COORD_COUNT), per coord its COORD_TYPE kind (leaf.rs::Coord's, read on framework
# blocks only), COORD_CONST (a const's value, a product's or scaled column's K, else 0), and the kappa
# SOURCE map (BLOCK_KAPPA_SRC/ADJ: 0 = const adj, 1 = log_mem, 2+t = tau_t). The
# block SHAPES are all reconstructed at runtime from the certified logs: kappa
# directly, the selector bits by pinned advice-decompositions. BLOCK_TABLE names
# the table a block's flush belongs to, or NO_TABLE for the framework blocks
# (boundary, memory seed/finalize, bytecode seed/finalize); it is also what marks a
# block as owned, an owned block's fingerprint being settled by the table sumcheck
# off its table's column evaluations.
COORD_KIND_CONST = 0
COORD_KIND_COL = 1
COORD_KIND_SCALED = 2
COORD_KIND_INDEX = 3
COORD_KIND_PUBLIC = 4
COORD_KIND_PROD = 5
NO_TABLE = NO_TABLE_PLACEHOLDER
SIDE_BLOCK_START = SIDE_BLOCK_START_PLACEHOLDER
N_BLOCKS = N_BLOCKS_PLACEHOLDER
N_COORDS = N_COORDS_PLACEHOLDER
BLOCK_KAPPA_SRC = BLOCK_KAPPA_SRC_PLACEHOLDER
BLOCK_KAPPA_ADJ = BLOCK_KAPPA_ADJ_PLACEHOLDER
BLOCK_TABLE = BLOCK_TABLE_PLACEHOLDER
BLOCK_SIDE = BLOCK_SIDE_PLACEHOLDER
N_BLOCK_GROUPS = N_BLOCK_GROUPS_PLACEHOLDER
BLOCK_GROUP_START = BLOCK_GROUP_START_PLACEHOLDER  # a block group's first block, then N_BLOCKS
SIDE_GROUP_START = SIDE_GROUP_START_PLACEHOLDER    # a side's first block group, then N_BLOCK_GROUPS
BLOCK_COORD_OFF = BLOCK_COORD_OFF_PLACEHOLDER
BLOCK_COORD_COUNT = BLOCK_COORD_COUNT_PLACEHOLDER
COORD_TYPE = COORD_TYPE_PLACEHOLDER
COORD_CONST = COORD_CONST_PLACEHOLDER
# A table coord's value on its table's padding row (doc sec:e2e-pad), zero for a
# framework coord: a block's rows past its table's announced count flush nothing,
# their leaves being 1, so the decompose adds back what its form sums there.
COORD_PADDING = COORD_PADDING_PLACEHOLDER
# Claim dedup: push/pull share their GKR point, so a column read by two blocks with
# the same kappa (across OR within the sides) is streamed and opened ONCE.
# COORD_FRESH = 1 on the first occurrence (read the stream, fill pool slot
# COORD_CLAIM_SLOT), 0 on a duplicate (reuse that slot).
COORD_FRESH = COORD_FRESH_PLACEHOLDER
COORD_FRESH_POS = COORD_FRESH_POS_PLACEHOLDER  # a fresh coordinate's place among the words the decomposition absorbs
N_FRESH = N_FRESH_PLACEHOLDER
COORD_CLAIM_SLOT = COORD_CLAIM_SLOT_PLACEHOLDER
# A TABLE block's coordinates, flattened into TERMS: coord c is
# Σ_{j < COORD_TERM_COUNT[c]} term(COORD_TERM_OFF[c] + j), each term a TERM_TYPE
# kind over that table's LOCAL column indices TERM_COL_A/TERM_COL_B, scaled by
# TERM_CONST. Those coords raise no claim (the table sumcheck settles them), which
# is what lets one carry a value the row DERIVES from its columns: an XOR/MUL
# result, a DEREF store, a JUMP successor. A framework coord has no terms.
COORD_TERM_OFF = COORD_TERM_OFF_PLACEHOLDER
COORD_TERM_COUNT = COORD_TERM_COUNT_PLACEHOLDER
TERM_TYPE = TERM_TYPE_PLACEHOLDER
TERM_CONST = TERM_CONST_PLACEHOLDER
TERM_COL_A = TERM_COL_A_PLACEHOLDER
TERM_COL_B = TERM_COL_B_PLACEHOLDER
COORD_DIFF_OFF = COORD_DIFF_OFF_PLACEHOLDER  # a pull coordinate less its push twin's, as terms
COORD_DIFF_COUNT = COORD_DIFF_COUNT_PLACEHOLDER
N_BUS_CLAIMS = N_BUS_CLAIMS_PLACEHOLDER
INDEX_MLE_FACTORS = INDEX_MLE_FACTORS_PLACEHOLDER  # 1 + g^(2^i)
# Committed-coordinate claims (Col/GCol coords across all sides) and the deferred
# bytecode values (Public coords).
N_CLAIMS = N_CLAIMS_PLACEHOLDER
# A bus tuple's coordinates index the 2^N_TUPLE_BITS fingerprint slots, a weight
# each (doc sec:gp). The stacked bytecode has BYTECODE_COLS encoding columns, stacked along
# LOG2_BYTECODE_COLS selector bits into ONE multilinear; push and pull share their
# GKR point, so the columns are opened ONCE.
N_TUPLE_BITS = 4
N_TUPLE_SLOTS = 16
BYTECODE_COLS = BYTECODE_COLS_PLACEHOLDER
LOG2_BYTECODE_COLS = LOG2_BYTECODE_COLS_PLACEHOLDER

# ------------------------------------------------------------- the six tables
# The table sumcheck's batch carries EVERY column of a table, because its bus forms
# read the flushed ones and its constraint the rest; TABLE_COLS_CAP caps the
# evaluation frame. The prover sends all TABLE_WIDTHS[t] of them, from TABLE_COL_BASE[t]
# among every table's. ETA_OFFSET[t] starts table t's disjoint range of zc_xi
# powers; the bus forms take ETA_FORM_BASE + tree, the SAME N_GKR_TREES powers for
# every table, and that sharing is what makes the batch's target derivable from the
# trees' leaf claims. FLOORS[t] is the table's least log height (the Keccak reduction
# is sized for at least one block of 2^9 steps).
TABLE_JUMP = 4
TABLE_KECCAK = 5
N_TABLES = N_TABLES_PLACEHOLDER
FLOORS = FLOORS_PLACEHOLDER
TABLE_WIDTHS = TABLE_WIDTHS_PLACEHOLDER
TABLE_COL_BASE = TABLE_COL_BASE_PLACEHOLDER  # a table's first evaluation among all of them
N_COL_EVALS = N_COL_EVALS_PLACEHOLDER
TABLE_COLS_CAP = TABLE_COLS_CAP_PLACEHOLDER
ETA_OFFSET = ETA_OFFSET_PLACEHOLDER
ETA_FORM_BASE = ETA_FORM_BASE_PLACEHOLDER
N_ETA_POWS = N_ETA_POWS_PLACEHOLDER

# ------------------------------------------------- Keccak, by GKR over its rounds
# q_keccak holds a step's state every KECCAK_DEPTH rounds but its output, a lane per
# slot and a word per step; a pack is KECCAK_PACK consecutive steps, embedded in a polynomial of
# degree under KECCAK_EMBED_BITS whose products have KECCAK_PROD_BITS coefficients.
# The *_START / *_IDX pairs are index lists: row i is IDX[START[i] .. START[i + 1]].
KECCAK_DEPTH = KECCAK_DEPTH_PLACEHOLDER
KECCAK_SEGMENTS = KECCAK_SEGMENTS_PLACEHOLDER
KECCAK_SEG_LOG = KECCAK_SEG_LOG_PLACEHOLDER
KECCAK_PACK = KECCAK_PACK_PLACEHOLDER
KECCAK_PACK_LOG = 4
KECCAK_EMBED_BITS = KECCAK_EMBED_BITS_PLACEHOLDER
KECCAK_PROD_BITS = KECCAK_PROD_BITS_PLACEHOLDER
KECCAK_POINT_OFFSET = KECCAK_POINT_OFFSET_PLACEHOLDER
KECCAK_PROJ_A = KECCAK_PROJ_A_PLACEHOLDER
KECCAK_PROJ_B = KECCAK_PROJ_B_PLACEHOLDER
KECCAK_PROJ_OUT = KECCAK_PROJ_OUT_PLACEHOLDER
KECCAK_PROJ_CELLS = KECCAK_PROJ_CELLS_PLACEHOLDER
KECCAK_FAC_START = KECCAK_FAC_START_PLACEHOLDER
KECCAK_FAC_IDX = KECCAK_FAC_IDX_PLACEHOLDER
KECCAK_FAC_DEG = KECCAK_FAC_DEG_PLACEHOLDER
KECCAK_EMB_A = KECCAK_EMB_A_PLACEHOLDER
KECCAK_EMB_B = KECCAK_EMB_B_PLACEHOLDER
KECCAK_EMB_OUT = KECCAK_EMB_OUT_PLACEHOLDER
KECCAK_FAC_N = KECCAK_FAC_N_PLACEHOLDER
KECCAK_EMB_CELLS = KECCAK_EMB_CELLS_PLACEHOLDER
KECCAK_IOTA_START = KECCAK_IOTA_START_PLACEHOLDER
KECCAK_IOTA_IDX = KECCAK_IOTA_IDX_PLACEHOLDER
KECCAK_PI = KECCAK_PI_PLACEHOLDER
KECCAK_RHO = KECCAK_RHO_PLACEHOLDER
KECCAK_SHIFT_USED = KECCAK_SHIFT_USED_PLACEHOLDER
KECCAK_LANES = 25
KECCAK_Z_BITS = 6      # a bit position is z + 64 * lane
KECCAK_LANE_BITS = 5
# The output's words (verifier::keccak::output_words): its lanes, then value windows over lanes 0 to 2, each output
# window KECCAK_OWIN_* a word's run of a lane's bits [FROM, END), weighing x^z times SCALE on bit z. The input words
# (verifier::keccak::input_words): the KECCAK_N_FLAGS flags, bits of q_keccak's slot KECCAK_FLAG_SLOT, then byte runs
# of slots, the input windows KECCAK_IWIN_* grouped by their run and SCALE.
KECCAK_OUT_WORDS = KECCAK_OUT_WORDS_PLACEHOLDER
KECCAK_IN_WORDS = KECCAK_IN_WORDS_PLACEHOLDER
KECCAK_N_FLAGS = KECCAK_N_FLAGS_PLACEHOLDER
KECCAK_FLAG_SLOT = KECCAK_FLAG_SLOT_PLACEHOLDER
KECCAK_OWIN_WORD = KECCAK_OWIN_WORD_PLACEHOLDER
KECCAK_OWIN_LANE = KECCAK_OWIN_LANE_PLACEHOLDER
KECCAK_OWIN_FROM = KECCAK_OWIN_FROM_PLACEHOLDER
KECCAK_OWIN_END = KECCAK_OWIN_END_PLACEHOLDER
KECCAK_OWIN_SCALE = KECCAK_OWIN_SCALE_PLACEHOLDER
KECCAK_IWIN_START = KECCAK_IWIN_START_PLACEHOLDER
KECCAK_IWIN_FROM = KECCAK_IWIN_FROM_PLACEHOLDER
KECCAK_IWIN_END = KECCAK_IWIN_END_PLACEHOLDER
KECCAK_IWIN_SCALE = KECCAK_IWIN_SCALE_PLACEHOLDER
KECCAK_IWIN_WORD = KECCAK_IWIN_WORD_PLACEHOLDER
KECCAK_IWIN_SLOT = KECCAK_IWIN_SLOT_PLACEHOLDER
# The word challenge batching the table's claims (keccak_claims): its variables, and where the input words' weights
# start, the output words' at 0.
KECCAK_WORD_BITS = KECCAK_WORD_BITS_PLACEHOLDER
KECCAK_INPUT_BASE = KECCAK_INPUT_BASE_PLACEHOLDER
WORD_LOW_BITS = KECCAK_WORD_BITS - 2  # the word index's challenges in its eq table, the top two weighing quarters
WORD_QUARTER = 2 ** WORD_LOW_BITS
WORD_LOW_OFF = 2 ** WORD_LOW_BITS - 2
KECCAK_LOCAL_BITS = KECCAK_Z_BITS + KECCAK_LANE_BITS
LANE_OFF = 2 ** KECCAK_LANE_BITS - 2  # where a frame eqtree's last level starts
KECCAK_IOTA_BITS = 7   # iota flips slices 2^i - 1 of lane 0 only
QKECCAK_SLOT_LOG = QKECCAK_SLOT_LOG_PLACEHOLDER
SLOT_OFF = 2 ** QKECCAK_SLOT_LOG - 2  # where a frame eqtree's last level starts
KECCAK_SLOTS_USED = KECCAK_SLOTS_USED_PLACEHOLDER  # the slots the opening reads
# The opening's round over a pack coordinate: a sumcheck round's record (ROUND_*), then eq(P, step) and eq(rho, step)
# so far, P the last claim's pack point and rho the instance.
OPEN_EQ_PACK = ROUND_SLOTS
OPEN_EQ_INST = OPEN_EQ_PACK + 1
OPEN_SLOTS = OPEN_EQ_INST + 1
# A claim's record: its value, the sum of its instance weights, pointers to its
# point, its lane table, the local point whose slice coordinates' eq is its slice
# table, and its weight on each position iota can flip (slice 2^i - 1 of lane 0),
# then the instance weights.
KC_VALUE = 0
KC_KAPPA = 1
KC_POINT = 2
KC_LANES = 3
KC_LOCAL = 4
KC_FLIPS = 5
KC_MU = 6
KC_SIZE = KC_MU + KECCAK_PACK
# One round of a layer's sumcheck over packs and segments.
KR_FS = 0
KR_CURSOR = KR_FS + 1
KR_CLAIM = KR_CURSOR + 1
KR_SLOTS = KR_CLAIM + 1
# A layer's round records lie field by field, KR_CAP apart, one per KR_STEP rounds
# and one per round of the remainder: a layer has tau - 3 < 32 rounds, so at most
# 3 + 7 of them after the first.
KR_STEP_LOG = 3
KR_STEP = 2 ** KR_STEP_LOG
KR_CAP = 11

# ------------------------------------------------- the stacked WHIR opening
# The opening is dispatched by the certified committed log-size m through `match`,
# one arm per m, and by the announced rate inside it. The LIG_* tables carry one row
# per (rate, m), emitted from the same level_shapes the prover uses: scalars index as
# TBL[m_idx], per-level values as TBL[m_idx * LIG_MAX_LEVELS + lvl], where m_idx is
# the rate-major candidate index rate * LIG_N_LOG_SIZES + m - LIG_MIN_LOG_SIZE.
LIG_MIN_LOG_SIZE = LIG_MIN_LOG_SIZE_PLACEHOLDER
LIG_N_LOG_SIZES = LIG_N_LOG_SIZES_PLACEHOLDER
LIG_N_RATES = LIG_N_RATES_PLACEHOLDER
# Committed-column kappa sources (0 = const COL_KAPPA_ADJ, 1 = log_mem, 2+t = tau_t)
# and the PCS floor for the stacked size.
N_COMMITTED_COLS = N_COMMITTED_COLS_PLACEHOLDER
N_COLUMN_LOGS = N_COLUMN_LOGS_PLACEHOLDER
COL_KAPPA_SRC = COL_KAPPA_SRC_PLACEHOLDER
COL_KAPPA_ADJ = COL_KAPPA_ADJ_PLACEHOLDER
N_COL_GROUPS = N_COL_GROUPS_PLACEHOLDER
COL_GROUP_START = COL_GROUP_START_PLACEHOLDER  # a column group's first column, then N_COMMITTED_COLS
PCS_MIN_MU = PCS_MIN_MU_PLACEHOLDER
# Level 0's lanes, its leaves' words: the stack's 2^lane_folds rows. Its leaves lead with
# fewer zero lanes than ZERO_LANES_CAP, half of them: every execution stacks above the PCS
# floor, so its placed words fill more than half the stack.
LANES_0 = LANES_0_PLACEHOLDER
ZERO_LANES_CAP = ZERO_LANES_CAP_PLACEHOLDER
# Global maxima; StackBuf frame sizes are parse-time, so they must be baked.
LIG_MAX_LEVELS = LIG_MAX_LEVELS_PLACEHOLDER
# A rate's tables follow the previous rate's, every size and level of it.
LIG_RATE_STRIDE = LIG_N_LOG_SIZES * LIG_MAX_LEVELS
LIG_LOG_MSG_COLS_CAP = LIG_LOG_MSG_COLS_CAP_PLACEHOLDER
YR_LOG_CAP = YR_LOG_CAP_PLACEHOLDER
# The opening's one grind, before every level's queries (a non-final level's lambda
# rides that message). No other challenge grinds.
QUERY_GRIND_BITS = QUERY_GRIND_BITS_PLACEHOLDER
BUS_MIN_MU = BUS_MIN_MU_PLACEHOLDER  # the least push depth of an execution of this bytecode
BC_ROUND_WORDS = 2  # a batching round's (g1, g_inf)
MAX_STACK_LOG = LIG_MIN_LOG_SIZE + LIG_N_LOG_SIZES - 1
SEL_NIBBLES = (MAX_STACK_LOG + 3) // 4  # four selector bits share one table lookup
SEL_EQ_STRIDE = 32                      # a nibble's eq tables over its top 1..4 coords, strided
# Where a nibble's level-w table starts: levels 0..2 interleaved in one 16-cell row, each
# shifted into the others' gaps (their entries are multiples of 8, 4 and 2), level 3 a row.
SEL_EQ_OFF = [4, 2, 1, 16]
EQ_CHAIN_ARMS = SIZE_BITS + QKECCAK_SLOT_LOG + 1  # eq prefix chain lengths
SEL_TAB_NIBBLES = (SIZE_BITS + 3) // 4  # nibbles of a bus selector run
SEL_TAB_EQ_STRIDE = 32                  # a nibble's eq tables over its low 1..4 coords, padded
RANK_KEYS_AT = SIZE_BITS + 16 * SEL_TAB_NIBBLES  # where exponent_tables keeps the rank keys
RANK_STRIDE = N_BLOCKS + N_COMMITTED_COLS  # above any block or column index
RANK_KEY_BOUND = SIZE_BITS * RANK_STRIDE   # above any step between two rank keys
SIDE_TAB_AT = RANK_KEYS_AT + SIZE_BITS
WIN_TAB_AT = SIDE_TAB_AT + N_BLOCK_GROUPS  # a bit window's pattern by its g-power: [g^n] = n
WIN_TAB_BITS = 11
WIN_TAB_LEN = 2 ** WIN_TAB_BITS
# A byte hinted in the exponent, its value below BYTE_VALUES, reads its bits off the window table (`byte_value`), and
# so does the blob count (`da_verify`).
BYTE_VALUES = 256
# Past the patterns, `walk_link`'s two tables by a bit b of a path window and the window's g-power g^n:
# g^(n >> (b + 1)) and g^(2^QW), no window's shift, where bit b of n is 0; 0 and g^(n >> (b + 1)) where it is 1.
SPLIT_TAB = WIN_TAB_LEN
SPLIT_TAB_LEN = QW * 2 ** QW
LIG_N_LEVELS = LIG_N_LEVELS_PLACEHOLDER
LIG_YR_LEVEL = LIG_YR_LEVEL_PLACEHOLDER
LIG_YR_LOG_LEN = LIG_YR_LOG_LEN_PLACEHOLDER
LIG_YR_LEN = LIG_YR_LEN_PLACEHOLDER
LIG_TOTAL_FOLDS = LIG_TOTAL_FOLDS_PLACEHOLDER
LIG_CAP_DEPTH = LIG_CAP_DEPTH_PLACEHOLDER
LIG_POS_OFF = LIG_POS_OFF_PLACEHOLDER  # a level's first query position, at its rate
LIG_POS_TOTAL = LIG_POS_TOTAL_PLACEHOLDER  # every level's, a candidate's one entry
# A query's cells, LIG_POS_CAP apart, above any LIG_POS_TOTAL: its position, its windows' pointer
# (`decode_query_windows`), the mark of what opened it and its row's fold (`opening_queries`).
LIG_POS_CAP = LIG_POS_CAP_PLACEHOLDER
Q_WINS = LIG_POS_CAP
Q_MARK = 2 * LIG_POS_CAP
Q_FOLD = 3 * LIG_POS_CAP
VANISH_BY_COLS = VANISH_BY_COLS_PLACEHOLDER  # the subspace-vanishing values of n columns at n(n+1)/2
VANISH_INVS_BY_COLS = VANISH_INVS_BY_COLS_PLACEHOLDER  # and their inverses
LIG_QUERIES = LIG_QUERIES_PLACEHOLDER
LIG_FOLDS = LIG_FOLDS_PLACEHOLDER
LIG_LEAF_CELLS = LIG_LEAF_CELLS_PLACEHOLDER
LIG_ROW_CAP = LIG_ROW_CAP_PLACEHOLDER
LIG_TREE_DEPTH = LIG_TREE_DEPTH_PLACEHOLDER
LIG_SQUEEZES = LIG_SQUEEZES_PLACEHOLDER
LIG_LOG_MSG_COLS = LIG_LOG_MSG_COLS_PLACEHOLDER
LIG_RESIDUAL_FOLD_OFF = LIG_RESIDUAL_FOLD_OFF_PLACEHOLDER
LIG_RESIDUAL_PREFIX_LEN = LIG_RESIDUAL_PREFIX_LEN_PLACEHOLDER
LIG_FOLDS_OFF = LIG_FOLDS_OFF_PLACEHOLDER
LIG_MIN_SHIFT_INV = LIG_MIN_SHIFT_INV_PLACEHOLDER
# eval_b claim descriptors. CLAIM_POINT_BUF says which point buffer a pooled
# claim's x-part lives in, CLAIM_COMMITTED_COL maps it to the compact index of the
# committed column it must open (a virtual KECCAK value claim maps to QKECCAK),
# CLAIM_QKECCAK_SLOT_BITS holds the bits of the q_keccak slot a virtual claim reads
# (zero for a non-virtual one), and QKECCAK_COMMITTED_COL is the ring-switch target.
# A KECCAK virtual column's claim is POINT_BUF_KECCAK_OUT: never opened, they (the output words, then the input
# words), from KECCAK_OUT_POOL on, go to the Keccak reduction (`keccak_claims`).
POINT_BUF_ZETA = 0
POINT_BUF_RHO = 1
POINT_BUF_PI = 2
POINT_BUF_QKECCAK_RHO = 3
POINT_BUF_KECCAK_OUT = 4
KECCAK_OUT_POOL = KECCAK_OUT_POOL_PLACEHOLDER
CLAIM_POINT_BUF = CLAIM_POINT_BUF_PLACEHOLDER
CLAIM_COMMITTED_COL = CLAIM_COMMITTED_COL_PLACEHOLDER
CLAIM_KAPPA_SRC = CLAIM_KAPPA_SRC_PLACEHOLDER  # a claim's low dimension, as a kappa source
CLAIM_KAPPA_ADJ = CLAIM_KAPPA_ADJ_PLACEHOLDER
CLAIM_QKECCAK_SLOT_BITS = CLAIM_QKECCAK_SLOT_BITS_PLACEHOLDER
QKECCAK_COMMITTED_COL = QKECCAK_COMMITTED_COL_PLACEHOLDER
QKECCAK_VARS_CAP = COUNT_BITS + QKECCAK_SLOT_LOG  # the Keccak opening's point: the step, then the slot

# ------------------------------------------------------ statements and deferral
# A node defers one claim on the stacked bytecode. DEFER_SIZE is the region one
# sub-proof's verification exports (the claim's point, then its value);
# DEFER_STMT_* index the batched claim a node's OWN statement carries, laid out the
# same way. The Fiat-Shamir IV rides the public input rather than being baked,
# so one compiled guest verifies proofs of any inner program.
BYTECODE_LOG = BYTECODE_LOG_PLACEHOLDER  # log rows of the bytecode blocks
DEFER_SIZE = DEFER_SIZE_PLACEHOLDER
BYTECODE_VARS = BYTECODE_VARS_PLACEHOLDER  # = BYTECODE_LOG + LOG2_BYTECODE_COLS
FRESH_BC_VALUE = BYTECODE_VARS
DEFER_STMT_CELLS = BYTECODE_VARS + 1
DEFER_STMT_BC_VALUE = BYTECODE_VARS
# The aggregation transcript's label, whose fresh permutation seeds its sponge, and the zeros padding a child's words
# to whole rates (so every child starts with a full rate waiting).
AGG_LABEL_0 = AGG_LABEL_0_PLACEHOLDER
AGG_LABEL_1 = AGG_LABEL_1_PLACEHOLDER
AGG_CHILD_PAD = AGG_CHILD_PAD_PLACEHOLDER
AGG_CHILD_WORDS = 2 + DEFER_SIZE + DEFER_STMT_CELLS
# The statement digest's preimage: the STMT_HEADER header cells (the IV, then the
# leanXMSS, leanSPHINCS and leanPCS list digests, and the DA one), then the deferred
# words, 24 bytes each, two words to three cells (`pack_pair`), an odd last one to two.
# No domain tag: every field has a fixed width, and the IV leads, binding this bytecode
# and the proof system's version.
STMT_HEADER = STMT_HEADER_PLACEHOLDER
STMT_DEFER_OFF = STMT_HEADER
STMT_PAIRS = DEFER_STMT_CELLS // 2
STMT_CELLS = STMT_DEFER_OFF + 3 * STMT_PAIRS + 2 * (DEFER_STMT_CELLS % 2)

# ------------------------------------------------------------------ the hash
# Every hash is Keccak-256 (primitives::hash::hash): a block is 136 bytes, eight and a
# half cells, one KECCAK, a block after the first XORed into the KECCAK_STATE-cell state
# its predecessor wrote, its rate cells then its capacity cells, and the last output's
# first two cells are the digest. A hash of runtime length carries its state through a
# heap run between loop frames, KECCAK_STATE cells a step (`claim_list_chain`).
KECCAK_STATE = KECCAK_STATE_PLACEHOLDER
# Entries a declared list absorbs a loop frame: 85 cells of signature claims, five block pairs,
# or 51 of leanPCS statements, three. The list's bulk goes CLAIM_BIG entries a frame, BIG_GROUPS
# of those groups, so that the sponge state's trip through the heap is paid once per CLAIM_BIG; the rest
# CLAIM_GROUP a frame, then a `match` on the last group's count.
CLAIM_GROUP = CLAIM_GROUP_PLACEHOLDER
BIG_GROUPS = BIG_GROUPS_PLACEHOLDER
# A claim's cells in a list, 80 bytes, either scheme's: its key's root, its public parameter P, then the message, 16
# bytes a cell. A raw signature's check writes them (`claim_cells`).
CLAIM_CELLS = CLAIM_CELLS_PLACEHOLDER
# A leanPCS statement, 40 bytes, in a list: its five 8-byte lanes as (l0, l1), (l2, l3), (l4, 0), so that the
# entry's 48 bytes keep a frame of CLAIM_GROUP entries whole block pairs.
PCS_CELLS = PCS_CELLS_PLACEHOLDER
CLAIM_BIG = CLAIM_GROUP * BIG_GROUPS
# A child list's walk record: the sponge state, then a coverage slot and a table entry.
MONO_REC = KECCAK_STATE + 2

# ---------------------------------------------------------- hashes over values
# Every hash of either scheme is Th(P, A, x) = Keccak-256(P | A | x), 20-byte values: P, FIPS 205's 22-byte compressed
# address A, then the values from byte 42, one KECCAK row each in the even layout (`keccak_row`). Cell 0 is P[0..16];
# cell 1 P[16..20], the layer, the tree (big endian), the type and the key pair's first two bytes; cell 2's low limb
# the key pair's last two bytes, the address words w2 and w3's first two bytes, its high limb w3's last two; cells 3
# to 7 zero but for a node's padding, PAD_NODE at cell 5's byte 2; cell 8 the closing byte, CLOSE; the capacity zero.
# A row of one or two values reads them from slots (`val`), two cells holding a value at their first 20 bytes: the
# value, then the padding slot [1, 0] (`th_value`) or the second value (`th_node`). A hash's value is placed at byte 0
# of a fresh slot. A many-valued input (a one-time key, the FORS key) is a stream of cells, block 0 reading its first
# two values from slots and the rest from GRID0 on, hinted (`stream_hash`). Its grid holds it from cell GRID_AT, inside
# the slots' values and so zero, which makes block 0's cells 4 to 7 one run.
PAD_NODE = 2 ** 16
CLOSE = 2 ** 63
GRID0 = GRID0_PLACEHOLDER
GRID_AT = GRID0 - 1
# The address words' places: w2's last byte at cell 2's bit 40, w3's last at bit 72.
W2_AT = 2 ** 40
W3_AT = 2 ** 72
X32 = GEN ** 32

# --------------------------------------------------------- WOTS+C (host-supplied)
# leanXMSS's one-time keys: V chains of CHAIN_LENGTH positions, whose digits are dispatched DIGIT_GROUP at a time, a
# byte of the digest. The digest's first 20 bytes are placed in a slot.
W = W_PLACEHOLDER
V = V_PLACEHOLDER
CHAIN_LENGTH = 2 ** W
CHAIN_STEPS = CHAIN_LENGTH - 1
DIGIT_GROUP = DIGIT_GROUP_PLACEHOLDER
DIGIT_GROUPS = CHAIN_LENGTH ** DIGIT_GROUP
# The digit sum of group k, at k.
DIGIT_SUMS = DIGIT_SUMS_PLACEHOLDER
# A raw signature's claim hint, either scheme's: P's five 32-bit words, the root's last four bytes, its first two
# limbs, the message's five limbs (`claim_cells`).
CLAIM_HINT = CLAIM_HINT_PLACEHOLDER
# FRAME's first four bytes at the digest input's cell 3, bit 96, and its bytes 4 to 20, the input's cell 4.
LX_FRAME0 = LX_FRAME0_PLACEHOLDER
LX_FRAME = LX_FRAME_PLACEHOLDER
SP_FRAME0 = SP_FRAME0_PLACEHOLDER
SP_FRAME = SP_FRAME_PLACEHOLDER
# leanXMSS's one-time public key's input: its last cell LX_LAST, WOTS_BLOCKS blocks.
LX_LAST = LX_LAST_PLACEHOLDER
WOTS_BLOCKS = WOTS_BLOCKS_PLACEHOLDER

# ----------------------------------------------------- leanXMSS (host-supplied)
# One tree of height LX_HEIGHT over keys of V chains, one per digit of the digest, which is a codeword when they sum to
# LX_TARGET_SUM. The path is dispatched LX_WINDOW index bits at a time (`lx_window`).
LX_TARGET_SUM = LX_TARGET_SUM_PLACEHOLDER
LX_HEIGHT = LX_HEIGHT_PLACEHOLDER
LX_WINDOW = LX_WINDOW_PLACEHOLDER
LX_WINDOWS = LX_HEIGHT // LX_WINDOW
LX_WINDOW_ARMS = 2 ** LX_WINDOW
LX_LEAF_TYPE = LX_LEAF_TYPE_PLACEHOLDER
LX_NODE_TYPE = LX_NODE_TYPE_PLACEHOLDER

# -------------------------------------------------- leanSPHINCS (host-supplied)
# The scheme's own letters, prefixed SP_: under each bottom leaf a FORS instance of SP_FORS_TREES trees of height
# SP_FORS_HEIGHT, and above them three layers of trees over WOTS+C keys of SP_V chains of SP_CHAIN_STEPS steps, of
# heights 5, 5 and 20 from the bottom.
SP_TARGET_SUM = SP_TARGET_SUM_PLACEHOLDER
SP_V = SP_V_PLACEHOLDER
SP_CHAIN_STEPS = SP_CHAIN_STEPS_PLACEHOLDER
SP_CHAIN_LENGTH = SP_CHAIN_STEPS + 1
SP_FORS_TREES = SP_FORS_TREES_PLACEHOLDER
SP_FORS_HEIGHT = SP_FORS_HEIGHT_PLACEHOLDER
# A FORS leaf index is dispatched SP_FORS_HALF bits at a time, the low half first.
SP_FORS_HALF = SP_FORS_HEIGHT // 2
SP_FORS_ARMS = 2 ** SP_FORS_HALF
SP_CELL_BITS = 128
SP_PK_TYPE = SP_PK_TYPE_PLACEHOLDER
SP_TREE_TYPE = SP_TREE_TYPE_PLACEHOLDER
SP_FORS_TYPE = SP_FORS_TYPE_PLACEHOLDER
SP_ROOTS_TYPE = SP_ROOTS_TYPE_PLACEHOLDER
SP_ENC_TYPE = SP_ENC_TYPE_PLACEHOLDER
# The one-time public key's input ends in stream cell SP_LAST, SP_WOTS_BLOCKS blocks; the FORS key's in SP_ROOTS_LAST,
# three blocks.
SP_LAST = SP_LAST_PLACEHOLDER
SP_WOTS_BLOCKS = SP_WOTS_BLOCKS_PLACEHOLDER
SP_ROOTS_LAST = SP_ROOTS_LAST_PLACEHOLDER
# The top layer's leaf, 20 bits, is dispatched in SP_TOP_WINDOWS windows.
SP_TOP_HEIGHT = 20
# Window w's first bit is 7 w, its width 7 - w // 2: 7, 7 and 6 bits.
SP_TOP_WINDOWS = 3
# The index's hinted parts: the two lower leaves, then four per top window; the top windows' parts of the address
# words below them, 7 + 14.
SP_INDEX_PARTS = 14
SP_TOP_Q = 21

# --------------------------------------------------------------- node capacities
# The coverage table's slots, the three lists' declared entries and their duplicates, are
# bounded by the memory itself: each count is a g-power address (`assert_gpow`), so its
# log is below the announced memory size, at most 2^30, and sums of a few never wrap.
# MAX_RECURSIONS is the arity of an aggregation tree.
MAX_RECURSIONS = MAX_RECURSIONS_PLACEHOLDER


# ------------------------------------------------------------------ leanPCS openings
# A leanPCS opening is the stacked opening's protocol on its own levels (lean_pcs_verifier::config at the rate of its
# version), in trees of SHAKE256-320, with a grind before each fold challenge. One shared level code runs every size:
# `pcs_shape` writes a size's levels into a record, a level's cells PCS_LS apart after PCS_HEAD head cells, and the
# code dispatches on them. The PCS_* tables hold one row per size, sizes from PCS_MIN_VARIABLES, a level's value at
# size * PCS_MAX_LEVELS + level.
PCS_MAX_LEVELS = PCS_MAX_LEVELS_PLACEHOLDER
PCS_LEVELS = PCS_LEVELS_PLACEHOLDER
PCS_YR = PCS_YR_PLACEHOLDER              # the final polynomial's variables
PCS_Q = PCS_Q_PLACEHOLDER                # a level's queries
PCS_SQZ = PCS_SQZ_PLACEHOLDER            # the words its positions are squeezed from
PCS_GRIND = PCS_GRIND_PLACEHOLDER        # the grind before each of its fold challenges, in bits
PCS_PAIR = PCS_PAIR_PLACEHOLDER          # its tree's depth and cap depth, as an index into the PCS_PAIR_* tables
PCS_CAPD = PCS_CAPD_PLACEHOLDER          # its cap's depth
PCS_W = PCS_W_PLACEHOLDER                # the windows of QW levels its paths walk below the cap
PCS_MU = PCS_MU_PLACEHOLDER              # its message's variables after its folds
PCS_PAIRS = PCS_PAIRS_PLACEHOLDER
PCS_PAIR_DEPTH = PCS_PAIR_DEPTH_PLACEHOLDER
PCS_PAIR_CAP = PCS_PAIR_CAP_PLACEHOLDER
PCS_FOLD_0 = PCS_FOLD_0_PLACEHOLDER      # level 0's fold rounds, the lanes of its rows 2^PCS_FOLD_0 words of K
PCS_FOLD = PCS_FOLD_PLACEHOLDER          # a later level's, its rows 2^PCS_FOLD words of E
PCS_ROW = 2 ** PCS_FOLD
PCS_ROW_CELLS = 3 * PCS_ROW // 2
PCS_WINDOW_ARMS = 2 ** QW
PCS_GRIND_ARMS = PCS_GRIND_ARMS_PLACEHOLDER
PCS_WINDOWS = PCS_WINDOWS_PLACEHOLDER    # the most windows a path walks
PCS_CAP_MIN = PCS_CAP_MIN_PLACEHOLDER    # the least depth of a cap, of PCS_CAPS depths
PCS_CAPS = PCS_CAPS_PLACEHOLDER
# A non-final level's message variables are PCS_MU_MIN at least, PCS_MUS values. A level with a zero challenge sums
# its weights by `level_residual_slow`, which takes the variables in two runs: PCS_SLOW_YR is the second's length.
PCS_MU_MIN = PCS_MU_MIN_PLACEHOLDER
PCS_MUS = PCS_MUS_PLACEHOLDER
PCS_MU_CAP = PCS_MU_MIN + PCS_MUS
PCS_SLOW_YR = PCS_SLOW_YR_PLACEHOLDER
PCS_YR_CAP = PCS_YR_CAP_PLACEHOLDER
PCS_STREAM_CAP = PCS_STREAM_CAP_PLACEHOLDER  # the scalars of an opening, zero padded to it
PCS_Q_BITS = PCS_Q_BITS_PLACEHOLDER      # a query count is below 2^PCS_Q_BITS
# What bounds the counts a level's code reads from its shape, each range checked where it is read: its queries, their
# batches of RES_BATCH, and the words its positions are squeezed from.
PCS_Q_CAP = 2 ** PCS_Q_BITS
PCS_QB_CAP = PCS_Q_CAP // RES_BATCH
PCS_SQZ_CAP = PCS_SQZ_CAP_PLACEHOLDER
# The shape record: its head, then a level's cells.
PCS_HEAD = 3
SH_MID = 0     # g^(levels - 2), the levels between the first and the final
SH_YR = 1      # g^(the final polynomial's variables - 1)
SH_REST = 2    # g^(n - PCS_FOLD_0)
PCS_LS = 10
LS_Q = 0       # g^queries
LS_QB = 1      # g^(queries // RES_BATCH)
LS_QR = 2      # g^(queries % RES_BATCH)
LS_SQZ = 3     # g^(squeezes - 2): a level squeezes two words at least
LS_GRIND = 4
LS_PAIR = 5
LS_CAP = 6     # g^(cap depth - PCS_CAP_MIN)
LS_W = 7       # g^(windows - 1)
LS_MUSEL = 8   # g^(mu - PCS_MU_MIN)
LS_MU = 9      # g^mu
# A level's record in the opening's chain: what it starts from, then what the terminal check reads of it.
LV_FS = 0
LV_CURSOR = 1
LV_CLAIM = 2
LV_ROOT_LO = 3   # its tree's root, the two scalars the transcript carries it as
LV_ROOT_HI = 4
LV_QUERIES = 5
LV_LAM = 6
LV_LAM_INV = 7
LV_SCALE = 8     # lam^2 lam^queries
LV_OOD = 9       # its out-of-domain point
PCS_LV = 10
# SHAKE256-320: Keccak-f on blocks of 136 bytes, the last padded 0x1F .. 0x80, and a digest the state's lanes 0 to 4.
# A digest (d0 .. d4) is three cells in the odd layout, (0, d0) (d1, d2) (d3, d4), which a KECCAK writing its state
# in that layout leaves in the state's first three cells. A path's hinted sibling is in the even layout instead,
# (d0, d1) (d2, d3) (d4, 0).
PCS_PAD = 31
PCS_PAD_HI = PCS_PAD * Y_TOWER
PCS_CLOSE_HI = CLOSE * Y_TOWER
# A window's run (`shake_levels`): a block of PCS_BLK cells a level, block r the node entering level r, then, from
# PCS_SIB, the level's sibling as its cells 0, 2 and 1 and four cells of the level's block. The block after the last
# level's is the node above.
PCS_BLK = 20
PCS_SIB = KECCAK_STATE
PCS_TOP = PCS_BLK * QW
PCS_RUN = PCS_TOP + KECCAK_STATE
# A path's part of a window, its first L levels, 0 < L < QW, is dispatched on 2^L - 2 + the levels' order bits.
PCS_PART_ARMS = 2 ** QW - 2
# A path's record: the runs of the windows it hashes, then its position's windows, its row's fold, its leaf's node,
# and its rest, g^(the levels below the cap it does not hash): a path hashes the levels from its leaf's up to one, so
# it has hashed the level d levels below the cap's leaves exactly when its rest is at most d.
REC_WINS = PCS_WINDOWS
REC_FOLD = PCS_WINDOWS + 1
REC_LEAF = PCS_WINDOWS + 2
REC_REST = PCS_WINDOWS + 3
PCS_REC = PCS_WINDOWS + 4
# A path's tie to the one before it in position order (`pcs_path`): none for the first, two cap leaves, one position,
# or PCS_TIE_LEVEL + d where the positions part d levels below the cap's leaves, at the level whose node above is the
# first the two paths share.
PCS_TIE_FIRST = 0
PCS_TIE_CAP = 1
PCS_TIE_SAME = 2
PCS_TIE_LEVEL = 3

# ---------------------------------- LeanDA ------------------------------------------
# Blob and cell widths are fixed. The blob count is hinted and bounded by DA_MAX_ROWS;
# zero rows pad the matrix to DA_MAX_ROWS.
LOG_BLOB_SYMBOLS = LOG_BLOB_SYMBOLS_PLACEHOLDER
LOG_CELL_SYMBOLS = LOG_CELL_SYMBOLS_PLACEHOLDER
DA_MAX_ROWS = DA_MAX_ROWS_PLACEHOLDER
DA_LOG_MAX_ROWS = DA_LOG_MAX_ROWS_PLACEHOLDER
DA_PAD_BLOB_0 = DA_PAD_BLOB_0_PLACEHOLDER
DA_PAD_BLOB_1 = DA_PAD_BLOB_1_PLACEHOLDER
# Vhat_j at the points the membership vector's product tree needs (da_factors): each
# parent node of the tree over a cell index, then of the tree inside a cell, at the bit
# j it splits; and Vhat_j(beta_(LOG_CELL_SYMBOLS + b)) at LOG_CELL_SYMBOLS * b + j, for
# each factor j inside a cell and bit b of the cell index.
DA_VHAT = DA_VHAT_PLACEHOLDER
DA_VHAT_COLUMN = DA_VHAT_COLUMN_PLACEHOLDER

DA_LOG_M = LOG_BLOB_SYMBOLS + 1              # log of the symbols per encoded row
DA_CELL = 2 ** LOG_CELL_SYMBOLS              # symbols in a cell
DA_BLOCK_BITS = DA_LOG_M - LOG_CELL_SYMBOLS  # log of the cells per row
DA_CELLS = 2 ** DA_BLOCK_BITS                # cells per row
DA_SUM = 4 * DA_CELLS                        # where a blob's running sum starts, past its tree
DA_REGION = DA_SUM + DA_CELLS + 1            # cells of one blob's tree and running sum

# ============================ leanPCS: the claim's constants ========================
# The claim's version and variable counts, the hash tags as hash cells (lean_pcs_verifier), and the most claims of a
# statement. PCS_OOD_HEAD is the OOD tag and the version, the first 12 bytes of an out-of-domain hash's input.
PCS_VERSION = PCS_VERSION_PLACEHOLDER
PCS_MIN_VARIABLES = PCS_MIN_VARIABLES_PLACEHOLDER
PCS_MAX_VARIABLES = PCS_MAX_VARIABLES_PLACEHOLDER
PCS_MAX_CLAIMS = PCS_MAX_CLAIMS_PLACEHOLDER
PCS_CLAIM_TAG_0 = PCS_CLAIM_TAG_0_PLACEHOLDER
PCS_CLAIM_TAG_1 = PCS_CLAIM_TAG_1_PLACEHOLDER
PCS_STATEMENT_TAG_0 = PCS_STATEMENT_TAG_0_PLACEHOLDER
PCS_STATEMENT_TAG_1 = PCS_STATEMENT_TAG_1_PLACEHOLDER
PCS_OOD_HEAD = PCS_OOD_HEAD_PLACEHOLDER
PCS_OOD_LEN = PCS_OOD_LEN_PLACEHOLDER
PCS_N_SIZES = PCS_MAX_VARIABLES - PCS_MIN_VARIABLES + 1
PCS_MAX_OPENINGS = PCS_MAX_OPENINGS_PLACEHOLDER      # the most claims of a node's raw statements together
PCS_CLAIM_REC = 15                                  # the cells `pcs_claim` writes to `out`
PCS_ELEMS_CAP = PCS_MAX_VARIABLES + 2               # ood, the point, the value
PCS_PAIRS_CAP = PCS_ELEMS_CAP // 2                  # element pairs, a loop iteration each
PCS_CELLS_CAP = 2 + 3 * PCS_PAIRS_CAP               # a claim's cells the loop writes, three a pair
PCS_STMT_CELLS = 5 * PCS_MAX_CLAIMS // 2            # the whole cells of a statement's claim hashes
# The cells of a claim's hashed message: the tag's two, those the element pairs write and the claim's last one.
PCS_MSG_CELLS = PCS_CELLS_CAP + 3
# The most block pairs of a claim's hashes and of a statement's, the state records of their chain, and the tails.
PCS_MAX_BLOCK_PAIRS = (122 + 24 * PCS_MAX_VARIABLES) // 272
PCS_CHAIN_CELLS = KECCAK_STATE * (PCS_MAX_BLOCK_PAIRS + 1)
PCS_TAILS = 18

# =================================== field packing ==================================
# A word is a cell, so a value a transcript absorbs whole needs no check of its own.
# Exposing a word's K limbs is the one thing that does: the tower representation is
# unique, so proving that the exposed limbs are in K and weigh back to the word is the
# whole check, no equality to make, one less hint to distrust. A KECCAK cell's top limb
# is zero by the memory bus, which binds the limb a hash input leaves out.


@inline
def pack64x2(a, b):
    assert_in_k(a, b)
    return a + Y_TOWER * b


@inline
def split_limbs(word):
    # A word whose top limb is zero as its two limbs: hint the low one and derive the
    # quotient by Y. Requiring both in K proves `word = lo + Y*hi`, which binds them and
    # the zero top limb.
    lo = StackBuf(1)
    hint_limbs(lo, word)
    hi = (word + lo[0]) * Y_INV
    assert_in_k(lo[0], hi)
    return lo[0], hi


@inline
def top_limb(word):
    # A word's top limb, hinted in K as the low limb of word * Y = c2 + (c0 + c2) Y + c1 Y^2,
    # so no hinted cell goes unread. The caller binds it by a KECCAK cell it clears the
    # word's top limb of: `word + Y_SQ * top`.
    top = StackBuf(1)
    hint_limbs(top, word * Y_TOWER)
    assert_in_k(top[0], top[0])
    return top[0]


def is_zero(word):
    # 1 if the word is zero, else 0: its three limbs, hinted in K and weighed back to it,
    # tested in turn.
    limbs = StackBuf(2)
    hint_limbs(limbs, word)
    top = ((word + limbs[0]) * Y_INV + limbs[1]) * Y_INV
    assert_in_k(limbs[0], limbs[1])
    assert_in_k(top, top)
    z = StackBuf(1)
    if limbs[0] == 0:
        if limbs[1] == 0:
            if top == 0:
                z[0] = 1
            else:
                z[0] = 0
        else:
            z[0] = 0
    else:
        z[0] = 0
    return z[0]


@inline
def challenge_from_state(state):
    # A permutation's output as the challenge: its first two cells as words,
    # state[0] + y^2 state[1], the sum of lane i times y^i for i < 4.
    return state[0] + Y_SQ * state[1]


@inline
def challenge_lanes(state):
    # The challenge, and the output's fourth lane, where a grind's proof of work is:
    # state[1] holds lanes 2 and 3.
    lane2, lane3 = split_limbs(state[1])
    return challenge_from_state(state), lane3


# ==================================== Fiat-Shamir ===================================
# A duplex sponge over Keccak-f in overwrite mode (fiat_shamir_prover::FiatShamirState). The
# sponge is the state its last permutation wrote, KECCAK_STATE cells in the even layout,
# whose cells 8 to 12 the next permutation keeps, its rate the waiting scalars: between
# functions and loop frames a pointer to those cells is all that travels, `fs0`
# (`fs_ptr`). Scalars absorbed since wait in an eight-cell `rate` run, two cells a
# scalar, at most four. How many wait is a compile-time count at every call site, `k`. A
# fifth scalar, or a challenge, permutes; every challenge is a permutation of its own.


@inline
def fs_pack(rate, k: Const, x, tag: Const):
    # Scalar x as lanes (c0, c1, c2, tag) over rate cells 2k and 2k + 1: x less its top
    # limb, then that limb and the tag (`top_limb`).
    top = top_limb(x)
    rate[2 * k] = x + Y_SQ * top
    rate[2 * k + 1] = top + Y_TOWER * tag
    return


@inline
def fs_pack_cell(rate, k: Const, x, tag: Const):
    # fs_pack of a word whose top limb is zero, a digest half or a K value: the cell x
    # itself, whose top limb KECCAK pins, then the tag.
    rate[2 * k] = x
    rate[2 * k + 1] = Y_TOWER * tag
    return


@inline
def fs_perm(sp, rate, k: Const):
    # The permutation taking the k waiting scalars over the rate, zeros past them. `sp` is a state or a pointer to one.
    nxt = StackBuf(KECCAK_STATE)
    if k == 0:
        keccak([0, 0], [0, 0], nxt, state=sp)
    if k == 1:
        keccak(rate[0:2], [0, 0], nxt, state=sp)
    if k == 2:
        keccak(rate[0:2], rate[2:4], nxt, state=sp)
    if k == 3:
        keccak(rate[0:2], rate[2:4], nxt, tail=[rate[4], rate[5], 0, 0], state=sp)
    if k == 4:
        keccak(rate[0:2], rate[2:4], nxt, tail=rate[4:8], state=sp)
    return nxt


@inline
def fs_absorb_nonce(sp, rate, k: Const, nonce):
    # A grinding nonce as waiting scalar k (k < 4), with its own tag, then the
    # permutation that draws the next challenge and carries the proof of work, its
    # fourth lane (`challenge_lanes`).
    fs_pack(rate, k, nonce, DS_POW_NONCE)
    nxt = fs_perm(sp, rate, k + 1)
    return nxt


@inline
def fs_perm_pending(rec):
    # The permutation of a PEND_SLOTS record: its sponge, then the full rate waiting.
    sp = rec[GEN ** 0]
    nxt = StackBuf(KECCAK_STATE)
    keccak([rec[GEN ** 1], rec[GEN ** 2]], [rec[GEN ** 3], rec[GEN ** 4]], nxt, tail=[rec[GEN ** 5], rec[GEN ** 6], rec[GEN ** 7], rec[GEN ** 8]], state=sp)
    return nxt


@inline
def fs_ptr(sp):
    # The carried sponge of permutation output `sp`: a pointer to its cells, pinned by the frame it lies in.
    p = addr(sp)
    return p


@inline
def fs_store(rec, field: Const, stride: Const, sp):
    # Store permutation output `sp`'s carried sponge, a pointer to its cells, at `field`.
    p = addr(sp)
    rec[GEN ** (field * stride)] = p
    return


@inline
def fs_next(rate, k: Const, cursor):
    # Fetch and absorb in one act: the word under `cursor` becomes waiting scalar k
    # (k < 4), and the cursor steps one word on. Reading and absorbing are inseparable,
    # so no proof-stream word can enter the computation unbound: the soundness
    # invariant the whole guest rests on.
    x = cursor[GEN ** 0]
    fs_pack(rate, k, x, DS_OBSERVE)
    return x, cursor * GEN


@inline
def fs_next_cell(rate, k: Const, cursor):
    # fs_next of a digest half, which the transcript reads as a word whose top limb is zero (`fs_pack_cell`).
    x = cursor[GEN ** 0]
    fs_pack_cell(rate, k, x, DS_OBSERVE)
    return x, cursor * GEN


@inline
def squeeze(sp, rate, k: Const):
    # A challenge: the permutation taking the k waiting scalars, read off its first two
    # cells (challenge_from_state). Returns the new sponge and the challenge.
    nxt = fs_perm(sp, rate, k)
    challenge = challenge_from_state(nxt)
    return nxt, challenge


# ============================ bits, logs, and the exponent ==========================


def exponent_tables():
    # A read-only lookup table over the exponent domain, indexed at runtime g-powers
    # (so it must be heap, not stack): g_squares[g^j] = g^(2^j) turns integer sums of
    # powers of two into field products. It spans SIZE_BITS because
    # `log2_ceil_in_the_exponent` bounds its result there and indexes it at g^L.
    # Past them, the opening selector's nibble shares: g^(u 2^(4j)) at SIZE_BITS + 16j + u.
    g_squares = HeapBuf(WIN_TAB_AT + SPLIT_TAB + 2 * SPLIT_TAB_LEN)
    sq_run = GEN
    for j in unroll(0, SIZE_BITS):
        g_squares[GEN ** j] = sq_run
        sq_run *= sq_run
    # Then the rank keys g^(kappa RANK_STRIDE) of the placement orders.
    for k in unroll(0, SIZE_BITS):
        g_squares[GEN ** (RANK_KEYS_AT + k)] = GEN ** (k * RANK_STRIDE)
    # Then each bus block group's side.
    for s in unroll(0, N_GKR_SIDES):
        for gi in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            g_squares[GEN ** (SIDE_TAB_AT + gi)] = s
    base = GEN
    for j in unroll(0, SEL_TAB_NIBBLES):
        share = GEN ** 0
        for u in unroll(0, 16):
            g_squares[GEN ** (SIZE_BITS + 16 * j + u)] = share
            share *= base
        base = share
    # Then a bit window's pattern by its g-power, for `query_window`.
    for n in unroll(0, WIN_TAB_LEN):
        g_squares[GEN ** (WIN_TAB_AT + n)] = const(n)
    # Last, a path window's shift past a bit, by the bit's value, for `walk_link`.
    for b in unroll(0, QW):
        for n in unroll(0, 2 ** QW):
            at = WIN_TAB_AT + SPLIT_TAB + 2 ** QW * b + n
            if const((n // 2 ** b) % 2 == 0):
                g_squares[GEN ** at] = GEN ** (n // 2 ** (b + 1))
                g_squares[GEN ** (at + SPLIT_TAB_LEN)] = GEN ** (2 ** QW)
            else:
                g_squares[GEN ** at] = 0
                g_squares[GEN ** (at + SPLIT_TAB_LEN)] = GEN ** (n // 2 ** (b + 1))
    return g_squares


def g_power_of_word(value):
    # g^value for a concrete integer `value` < 2^LOG_WORD_BITS: advice-decompose its
    # bits, tie them back to the word, and assemble Π g^(bit_j·2^j).
    bits = StackBuf(LOG_WORD_BITS)
    hint_decompose_bits(bits, value, LOG_WORD_BITS)
    word = 0
    g_value = GEN ** 0
    for j in unroll(0, LOG_WORD_BITS):
        bit = bits[j]
        bits[j] = bit * bit
        word += bit * (2 ** j)
        g_value *= 1 + bit * (1 + GEN ** (2 ** j))
    assert word == value
    return g_value


def assert_small_g_power(x, g_squares):
    # x = g^e with e < 2^(4 SEL_TAB_NIBBLES): hinted g-power digits, each range-checked
    # below 16, whose weighted product is x. A g-power past that, a "negative"
    # difference of two small exponents above all, has no such digits.
    digits = StackBuf(SEL_TAB_NIBBLES)
    hint_decompose_digits_exponent(digits, x, 4 * SEL_TAB_NIBBLES, SEL_TAB_NIBBLES, 4, 0)
    shares = g_squares * GEN ** SIZE_BITS
    for j in unroll(0, SEL_TAB_NIBBLES):
        d = digits[j]
        assert log(d) < 16
        if const(j == 0):
            rebuilt = shares[d]
        else:
            rebuilt *= shares[GEN ** (16 * j) * d]
    assert rebuilt == x
    return


def log2_ceil_in_the_exponent(g_N, g_squares, floor: Const, nbits: Const):
    # g^L, L = max(log2_ceil(N), floor), given g_N = g^N. L is advice, pinned by
    # 2^L - N >= 0 and, above the floor, N - 2^(L-1) - 1 >= 0, each a g-power with a
    # small exponent (a negative one wraps around the order of g). The first bounds
    # N below 2^nbits, as L < SIZE_BITS = nbits. N must be known nonnegative: at the
    # floor only 2^floor - N is checked, which a small negative N passes too. Both
    # callers build g_N as a product of certified powers g^(2^kappa).
    bits = StackBuf(SIZE_BITS)  # nbits = SIZE_BITS at both callers
    hint_decompose_bits_exponent(bits, g_N, nbits)
    g_log = hint_log2_ceil(bits, nbits, floor)
    assert log(g_log) < SIZE_BITS
    assert log(g_log / GEN ** floor) < SIZE_BITS
    assert_small_g_power(g_squares[g_log] / g_N, g_squares)
    if g_log != GEN ** floor:
        assert_small_g_power(g_N * INV_GEN / g_squares[g_log * INV_GEN], g_squares)
    return g_log


@inline
def assert_window(w, width: Const):
    # log(w) < 2^width, the bound spelled out per width (a range check takes a literal bound).
    if const(width == 1):
        assert log(w) < 2
    elif const(width == 2):
        assert log(w) < 4
    elif const(width == 3):
        assert log(w) < 8
    elif const(width == 4):
        assert log(w) < 16
    elif const(width == 5):
        assert log(w) < 32
    elif const(width == 6):
        assert log(w) < 64
    elif const(width == 7):
        assert log(w) < 128
    elif const(width == 8):
        assert log(w) < 256
    elif const(width == 9):
        assert log(w) < 512
    elif const(width == 10):
        assert log(w) < 1024
    elif const(width == 11):
        assert log(w) < 2048
    else:
        assert 0 == 1  # no window is wider than the window table covers
    return


@inline
def query_window(word, wins, tabs, at: Const, start: Const, width: Const):
    # Bits start..start+width of `word` into wins[at] as g^n, n the integer they spell, range checked below
    # 2^width. Returns n's bit pattern, `tabs[g^n]` (`query_tables`).
    hint_windows_exponent(wins, word, start, width, 1, at)
    w = wins[at]
    assert_window(w, width)
    return tabs[w]


@inline
def query_window_split(word, wins, tabs, parts, at: Const, start: Const, width: Const, cut: Const):
    # A window whose bits cross a limb boundary `cut` bits in: its two runs hinted and range checked apart,
    # each read as its bit pattern into parts[0], parts[1], and joined in the exponent into wins[at].
    hint_windows_exponent(parts, word, start, cut, 1, 2)
    hint_windows_exponent(parts, word, start + cut, width - cut, 1, 3)
    lo = parts[2]
    hi = parts[3]
    assert_window(lo, cut)
    assert_window(hi, width - cut)
    hp = hi
    for s in unroll(0, cut):
        hp = hp * hp
    wins[at] = lo * hp
    parts[0] = tabs[lo]
    parts[1] = tabs[hi]
    return


def decode_query_windows(squeezed_word, queries, tabs, depth: Const, cap_depth: Const):
    # The squeezed word's bits are advice HERE, in windows: a window of w bits is hinted as g^n, n the integer
    # they spell, range checked below 2^w and read back as n's bit pattern. Each depth-bit group is a query
    # position (little-endian), whose windows are its path bits QW at a time from the bottom, then the cap
    # leaf's index: `walk_path` dispatches on the path's. Query j's run of windows is at queries[g^(Q_WINS + j)].
    # The bits above the last position are windows too, and the windows' patterns, shifted to their places,
    # must rebuild the word. A position whose bits cross a 64-bit limb splits there, the polynomial basis
    # shifting a run as a whole only inside one limb.
    per_word = FIELD_BITS // depth
    path = depth - cap_depth
    n_win = path // QW + 1
    wins = StackBuf(QUERY_WINDOWS_CAP)
    wins_ptr = addr(wins)
    reconstructed = 0
    for j in unroll(0, per_word):
        base = j * depth
        at0 = j * n_win
        # bits of this position below the next limb; at least `depth` when it does not cross one
        cut = 64 - base % 64
        p_lo = 0
        p_hi = 0
        for i in unroll(0, n_win):
            # window i: QW path bits, then the cap leaf's index
            if const(i + 1 == n_win):
                off = path
                width = cap_depth
            else:
                off = QW * i
                width = QW
            if const((off + width) // (cut + 1) == 0):
                p_lo += query_window(squeezed_word, wins, tabs, at0 + i, base + off, width) * COORD_BASIS[off]
            elif const(off // cut == 0):
                parts = StackBuf(4)
                query_window_split(squeezed_word, wins, tabs, parts, at0 + i, base + off, width, cut - off)
                p_lo += parts[0] * COORD_BASIS[off]
                p_hi += parts[1]
            else:
                p_hi += query_window(squeezed_word, wins, tabs, at0 + i, base + off, width) * COORD_BASIS[off - cut]
        if const(cut // depth == 0):
            queries[GEN ** j] = p_lo + COORD_BASIS[cut] * p_hi
            reconstructed += COORD_BASIS[base] * p_lo + COORD_BASIS[base + cut] * p_hi
        else:
            queries[GEN ** j] = p_lo
            reconstructed += COORD_BASIS[base] * p_lo
        queries[GEN ** (Q_WINS + j)] = wins_ptr * GEN ** at0
    rest = StackBuf(4)
    for i in unroll(0, (FIELD_BITS - per_word * depth + 6) // 7):
        start = per_word * depth + 7 * i
        if const((start + 7) // (FIELD_BITS + 1) == 0):
            width = 7
        else:
            width = FIELD_BITS - start
        reconstructed += query_window(squeezed_word, rest, tabs, i, start, width) * COORD_BASIS[start]
    assert reconstructed == squeezed_word
    return


@inline
def grind_check(lane, tabs, nbits: Const):
    # The permutation that absorbs a grinding nonce must leave its fourth lane, `lane`,
    # which `challenge_lanes` proves in K, with the low nbits zero (transcript::grind_check,
    # 0 < nbits < 64). That lane is rebuilt from windows of its bits at and above nbits
    # only, which IS the claim. The windows are WIN_TAB_BITS wide but the top one, each
    # range checked and read as its bit pattern, then joined by Horner in x, which is GEN:
    # no shift leaves the limb. The honest prover searches the smallest nonces while
    # verification permits the full field: each candidate still costs one permutation and
    # passes with probability 2^-nbits.
    n_win = (BASE_FIELD_BITS - nbits + WIN_TAB_BITS - 1) // WIN_TAB_BITS
    top = BASE_FIELD_BITS - nbits - WIN_TAB_BITS * (n_win - 1)
    wins = StackBuf(BASE_FIELD_BITS // WIN_TAB_BITS + 1)
    hint_windows_exponent(wins, lane, nbits, WIN_TAB_BITS, n_win - 1, 0)
    hint_windows_exponent(wins, lane, nbits + WIN_TAB_BITS * (n_win - 1), top, 1, n_win - 1)
    w = wins[n_win - 1]
    assert_window(w, top)
    rebuilt = tabs[w]
    for i in unroll(1, n_win):
        w = wins[n_win - 1 - i]
        assert_window(w, WIN_TAB_BITS)
        rebuilt = rebuilt * GEN ** WIN_TAB_BITS + tabs[w]
    assert rebuilt * GEN ** nbits == lane
    return


# =============================== multilinear primitives =============================


@inline
def eqtree(point_ptr, out, n_coords: Const):
    # The eq tensor of the n_coords challenges at point_ptr[0..n_coords), built by
    # doubling into out (size 2^(n_coords+1) - 2); the final 2^n_coords values start
    # at offset 2^n_coords - 2.
    r0 = point_ptr[GEN ** 0]
    out[GEN ** 0] = 1 + r0
    out[GEN ** 1] = r0
    for t in unroll(1, n_coords):
        rt = point_ptr[GEN ** t]
        one_plus_rt = 1 + rt
        for i in unroll(0, 2 ** t):
            pw = out[GEN ** (2 ** t - 2 + i)]
            out[GEN ** (2 ** (t + 1) - 2 + i)] = pw * one_plus_rt
            out[GEN ** (2 ** (t + 1) - 2 + 2 ** t + i)] = pw * rt
    return


@inline
def eqtree_frame(point_ptr, out, n_coords: Const, count: Const):
    # eqtree into frame cells, in the same layout, the last level cut at `count`
    # (which must exceed half of it).
    r0 = point_ptr[GEN ** 0]
    out[0] = 1 + r0
    out[1] = r0
    for t in unroll(1, n_coords):
        rt = point_ptr[GEN ** t]
        one_plus_rt = 1 + rt
        for i in unroll(0, 2 ** t):
            pw = out[2 ** t - 2 + i]
            out[2 ** (t + 1) - 2 + i] = pw * one_plus_rt
            if const(t + 1 == n_coords):
                if (2 ** t + i) // count == 0:
                    out[2 ** (t + 1) - 2 + 2 ** t + i] = pw * rt
            else:
                out[2 ** (t + 1) - 2 + 2 ** t + i] = pw * rt
    return


def eq_prefix_chain(chain, seed, a, b1, count_g):
    # Prefix products of eq(a_k, b_k) = a_k + b1_k, b1 = 1 + b, from `seed`, so a
    # reader picks the partial product up at its own certified length. Entry t is
    # written from inputs with index < t only, so a garbage tail past a buffer's
    # written extent cannot corrupt any shorter prefix.
    assert log(count_g) < EQ_CHAIN_ARMS
    done = match(log(count_g), range(0, EQ_CHAIN_ARMS), lambda n: eq_prefix_run(chain, seed, a, b1, n))  # a match needs a target
    return


def eq_prefix_run(chain, seed, a, b1, n: Const):
    chain[GEN ** 0] = seed
    v = seed
    for k in unroll(0, n):
        v = v * (a[GEN ** k] + b1[GEN ** k])
        chain[GEN ** (k + 1)] = v
    return 0


def eq_prefix_chain_rev(chain, out, src, b1, count_g):
    # eq_prefix_chain from 1 over a = src reversed, n = log(count_g) entries, which it also
    # writes out in order: out[k] = src[n - 1 - k].
    assert log(count_g) < COUNT_BITS
    done = match(log(count_g), range(0, COUNT_BITS), lambda n: eq_prefix_run_rev(chain, out, src, b1, n))  # a match needs a target
    return


def eq_prefix_run_rev(chain, out, src, b1, n: Const):
    chain[GEN ** 0] = 1
    v = 1
    for k in unroll(0, n):
        a = src[GEN ** (n - 1 - k)]
        out[GEN ** k] = a
        v = v * (a + b1[GEN ** k])
        chain[GEN ** (k + 1)] = v
    return 0


def plus_one_run(out, src, n: Const):
    for k in unroll(0, n):
        out[GEN ** k] = 1 + src[GEN ** k]
    return 0


def rs_eq_rows(row, zs, ps, n: Const):
    # Coordinates 0..n of zs/ps multiply rows 0..64 of `row` into the next row, row k
    # by prod_i (zs_i^(2^k) + ps_i), the Frobenius powers walked inside.
    nxt = row * GEN ** BASE_FIELD_BITS
    if const(n == 0):
        nxt = row
    else:
        zv = StackBuf(RS_CHUNK * BASE_FIELD_BITS)  # zv[64 i + k] = zs_i^(2^k)
        a = StackBuf(RS_CHUNK)
        for i in unroll(0, n):
            zv[BASE_FIELD_BITS * i] = zs[GEN ** i]
            a[i] = ps[GEN ** i]
        for k in unroll(0, BASE_FIELD_BITS):
            acc = row[GEN ** k]
            for i in unroll(0, n):
                acc *= zv[BASE_FIELD_BITS * i + k] + a[i]
                if const(k != BASE_FIELD_BITS - 1):
                    zv[BASE_FIELD_BITS * i + k + 1] = zv[BASE_FIELD_BITS * i + k] * zv[BASE_FIELD_BITS * i + k]
            nxt[GEN ** k] = acc
    return nxt


def rs_eq_run(z_vals, point1, count_g):
    # One run of the telescoped ring-switch product E = sum_k c_k * prod_j
    # (z_j^(2^k) + 1 + ris_j): coordinate x multiplies row k by (z^(2^k) + 1 +
    # point_x), z evolving by squaring per row. The runtime coordinates walk
    # OUTSIDE and the fixed Frobenius powers inside, so nothing stores a z-power
    # table. Coordinates go RS_CHUNK an iteration, so a row is read and written once
    # per chunk; count = RS_CHUNK q + r is pinned from advice bits, and the r left
    # over run after the loop, on q + 2 rows from the first, all ones. Returns the final row.
    bits = StackBuf(RS_COUNT_BITS)
    hint_decompose_bits_exponent(bits, count_g, RS_COUNT_BITS)
    r_g = GEN ** 0
    q_g = GEN ** 0
    for k in unroll(0, RS_COUNT_BITS):
        b = bits[k]
        bits[k] = b * b
        if const(k // RS_CHUNK_BITS == 0):
            r_g *= 1 + b * (1 + GEN ** (2 ** k))
        else:
            q_g *= 1 + b * (1 + GEN ** (2 ** (k - RS_CHUNK_BITS)))
    assert q_g ** RS_CHUNK * r_g == count_g
    chain = HeapBuf((q_g * GEN ** 2) ** BASE_FIELD_BITS)
    for k in unroll(0, BASE_FIELD_BITS):
        chain[GEN ** k] = 1
    for xq in mul_range(1, q_g):
        base = xq ** RS_CHUNK
        done = rs_eq_rows(chain * xq ** BASE_FIELD_BITS, z_vals * base, point1 * base, RS_CHUNK)
    base = q_g ** RS_CHUNK
    row = chain * q_g ** BASE_FIELD_BITS
    last = match(log(r_g), range(0, RS_CHUNK), lambda n: rs_eq_rows(row, z_vals * base, point1 * base, n))
    return last


def fold_final_msg(msg, point, log_len: Const):
    weights = StackBuf(2 * YR_LOG_CAP)
    for j in unroll(0, log_len):
        weights[2 * j] = 1 + point[GEN ** j]
        weights[2 * j + 1] = point[GEN ** j]
    # Weighted fold of the final_msg multilinear over 2^log_len values (log_len is
    # the candidate's yr_log_n; the frame buffers use the global max size).
    l0 = StackBuf(2 ** YR_LOG_CAP)
    for t in unroll(0, 2 ** log_len // 2):
        l0[t] = weights[0] * msg[GEN ** (2 * t)] + weights[1] * msg[GEN ** (2 * t + 1)]
    cursor = l0
    n = 2 ** log_len // 2
    for j in unroll(1, log_len):
        nxt = StackBuf(2 ** YR_LOG_CAP)
        for t in unroll(0, n // 2):
            nxt[t] = weights[2 * j] * cursor[2 * t] + weights[2 * j + 1] * cursor[2 * t + 1]
        cursor = nxt
        n = n // 2
    return cursor[0]


@inline
def sumcheck_round4(rd, msg_cursor, claim):
    # One PLAIN sumcheck round, from the sponge of round record `rd` into the next
    # record's. The prover sends the round polynomial's coefficients bar the one the
    # split h(0) + h(1) == claim fixes, so the verifier derives that one and reads h
    # at the challenge by Horner. Nothing is reapplied: no eq factor, no separate
    # term for the tables still waiting, and the eq point is not read here at all.
    sp = rd[GEN ** ROUND_FS]
    rate = StackBuf(8)
    c0, msg_cursor = fs_next(rate, 0, msg_cursor)
    c2, msg_cursor = fs_next(rate, 1, msg_cursor)
    c3, msg_cursor = fs_next(rate, 2, msg_cursor)
    # The split identity fixes c1 = claim + c2 + c3, so it is neither sent nor bound,
    # and h(y) = c0 + y (claim + (1 + y) (c2 + (1 + y) c3)).
    sp, y = squeeze(sp, rate, 3)
    fs_store(rd * GEN ** ROUND_SLOTS, ROUND_FS, 1, sp)
    y1 = 1 + y
    return msg_cursor, c0 + y * (claim + y1 * (c2 + y1 * c3)), y


def batch_sumcheck(sp, msgs, running, point, n_rounds: Const):
    # The rounds of a claim-batching sumcheck: two hinted values per round
    # (g(1) and g(inf)), the split fixing the third against the running claim, and the
    # challenges collected into `point`.
    for rd in unroll(0, n_rounds):
        rate = StackBuf(8)
        msg_g1, c = fs_next(rate, 0, msgs * GEN ** (BC_ROUND_WORDS * rd))
        msg_ginf, c = fs_next(rate, 1, c)
        sp, rv = squeeze(sp, rate, 2)
        point[GEN ** rd] = rv
        g_zero = running + msg_g1
        c_one = g_zero + msg_g1 + msg_ginf
        running = (msg_ginf * rv + c_one) * rv + g_zero  # fold the degree-2 round at rv
    return fs_ptr(sp), running


# ==================================== Merkle paths ==================================


def verify_merkle_cap(cap, flags, depth: Const):
    # Unrolled over the cap's nodes, so every address is an immediate. Every node's
    # hinted digest (node k at heap cells 2k, 2k+1) is read once into a frame run,
    # node k at cells 2(k - 1) and 2k - 1, where an internal node's hash writes its
    # digest, landing on (and so asserting) the hinted value. An active (flagged)
    # node is hashed; an inactive one pins its children's flags to zero, so every
    # active node's parent is active too, up to the root, which is always hashed.
    # The queries flag the cap leaves they reach. The flags no path reaches are
    # unconstrained, harmlessly: cells 0 and 1, and the flag of an unreached cap leaf
    # under a hashed parent. Nothing reads them, so an extra flag adds no obligation
    # and lifts none. The run is sized per depth, at the cap depths a configuration reaches.
    if depth != 0:
        n_leaves = 2 ** depth
        if const(depth == 4):
            runs = StackBuf(4 * 16 - 2)
        elif const(depth == 5):
            runs = StackBuf(4 * 32 - 2)
        elif const(depth == 6):
            runs = StackBuf(4 * 64 - 2)
        elif const(depth == 7):
            runs = StackBuf(4 * 128 - 2)
        else:
            runs = StackBuf(4 * 256 - 2)
        for node in unroll(1, 2 * n_leaves):
            at = 2 * (node - 1)
            runs[at] = cap[GEN ** (2 * node)]
            runs[at + 1] = cap[GEN ** (2 * node + 1)]
        for node in unroll(1, n_leaves):
            left = 2 * (2 * node - 1)
            right = left + 2
            at = 2 * (node - 1)
            if const(node == 1):
                keccak(runs[left:left + 2], runs[right:right + 2], runs[at:at + 2])
            else:
                if flags[GEN ** node] != 0:
                    keccak(runs[left:left + 2], runs[right:right + 2], runs[at:at + 2])
                else:
                    flags[GEN ** (2 * node)] = 0
                    flags[GEN ** (2 * node + 1)] = 0
        root_0 = runs[0]
        root_1 = runs[1]
    else:
        root_0 = cap[GEN ** 2]
        root_1 = cap[GEN ** 3]
    return root_0, root_1


# ============================== the stacked WHIR opening ============================
# Each of a level's fold rounds is a plain degree-2 sumcheck round, its challenge alpha
# folding the next lane variable of the oracle and of the weight, so the alphas are the
# weight's point (verifier::whir::verify_whir). A non-final level then commits the folded
# polynomial and glues its OOD claim and its queries, each opened row folded as the lanes
# were: lanes 2m and 2m + 1 to (1 + alpha) v_2m + alpha v_(2m+1). The final level sends
# the folded polynomial, checks its queries against it, and closes with a sumcheck over it.


def opening_message(sp, cursor, out, n: Const, nonce: Const):
    # n stream words into out, then, with `nonce`, a grinding nonce, then the
    # permutation the next challenge comes from. Returns that challenge, the permutation's
    # fourth lane (where the proof of work is), its pointer (`fs_ptr`) and the cursor.
    rate = StackBuf(8)
    for pos in unroll(0, n):
        if pos % 4 == 0:
            if pos != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        value, cursor = fs_next(rate, pos % 4, cursor)
        out[GEN ** pos] = value
    if const(nonce == 1):
        if const(n % 4 == 0):
            if const(n != 0):
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        sp = fs_absorb_nonce(sp, rate, n % 4, cursor[GEN ** 0])
        cursor = cursor * GEN
    elif const(n == 0):
        sp = fs_perm(sp, rate, 0)
    else:
        sp = fs_perm(sp, rate, (n + 3) % 4 + 1)
    challenge, pow_lane = challenge_lanes(sp)
    return challenge, pow_lane, fs_ptr(sp), cursor


def squeeze_point_from(sp, first, point, n: Const):
    # n challenges whose first, `first`, a permutation already drew, the sponge its
    # state: the other n - 1 are fresh squeezes.
    point[GEN ** 0] = first
    if const(n // 2 == 0):
        out = sp
    else:
        no_rate = StackBuf(8)
        for x in unroll(1, n):
            sp, r = squeeze(sp, no_rate, 0)
            point[GEN ** x] = r
        out = fs_ptr(sp)
    return out


def plain_round(sp, cursor, claim):
    # One plain degree-2 sumcheck round: h(0) + h(1) == claim fixes h's linear
    # coefficient, so c0 and c2 are sent and h(r) = c0 + r (claim + (1 + r) c2).
    rate = StackBuf(8)
    c0, cursor = fs_next(rate, 0, cursor)
    c2, cursor = fs_next(rate, 1, cursor)
    sp, r = squeeze(sp, rate, 2)
    return fs_ptr(sp), cursor, c0 + r * (claim + (1 + r) * c2), r


@inline
def walk_run(path_depth: Const):
    # A path's run, of path_depth // QW windows: level l's node at cells 4l, 4l + 1 and its sibling
    # at 4l + 2, 4l + 3, from the leaf up, then the cap leaf's node, then the position's windows
    # (`decode_query_windows`), its path's and the cap leaf's index, then its query's fold.
    if const(path_depth == QW):
        walk = StackBuf(4 * QW + 5)
    elif const(path_depth == 2 * QW):
        walk = StackBuf(8 * QW + 6)
    elif const(path_depth == 3 * QW):
        walk = StackBuf(12 * QW + 7)
    else:
        walk = StackBuf(16 * QW + 8)
    return walk


@inline
def walk_window(walk, i: Const, k: Const):
    # Window i of a Merkle path, QW levels whose order bits are k's: each hashes its node with the
    # node's sibling, on the side the bit names, into the node above. Returns the last one, a
    # `match` taking a result.
    for r in unroll(0, QW):
        at = 4 * (QW * i + r)
        if const((k // 2 ** r) % 2 == 0):
            keccak(walk[at:at + 2], walk[at + 2:at + 4], walk[at + 4:at + 6])
        else:
            keccak(walk[at + 2:at + 4], walk[at:at + 2], walk[at + 4:at + 6])
    return walk[4 * QW * i + 4 * QW]


@inline
def walk_link(walk, run, prev, tabs, cap, flags, path_depth: Const, c: Const):
    # Ties a hashed path to the one before it in position order, whose run is at `prev`, where they
    # part: c = 1 at two cap leaves, 2 + t at level t, each putting this position after that one;
    # or c = path_depth + 2 at the same position. c = 0 is the first position, with 0 for `prev`.
    # Every cell it stores into is written, by the hints or the hashes, so each store is an equality.
    win = 4 * path_depth + 2
    index = win + path_depth // QW
    if const(c // 2 == 0):
        # A cap leaf no earlier position reached, at node 2^cap_depth + its index: its flag at cell
        # node, which the cap check carries to the root, and its digest at cells 2 node, 2 node + 1,
        # which the walk must hash to. `level_queries` folds the constant parts into `cap` and
        # `flags`, so one copy serves every cap depth.
        if const(c == 0):
            assert prev == 0
        else:
            assert log(prev[GEN ** index]) < log(walk[index])
        flag = flags * walk[index]
        flag[GEN ** 0] = 1
        leaf = cap * walk[index] * walk[index]
        walk[4 * path_depth] = leaf[GEN ** 0]
        walk[4 * path_depth + 1] = leaf[GEN ** 1]
    elif const(c == path_depth + 2):
        # The same position: its windows, its fold, its row's digest and its siblings are the
        # other's, so its path is the other's, its fold is that of the other's row, and its run is
        # the other's to a later path.
        for j in unroll(0, path_depth // QW + 2):
            walk[win + j] = prev[GEN ** (win + j)]
        for half in unroll(0, 2):
            walk[half] = prev[GEN ** half]
            for lvl in unroll(0, path_depth):
                walk[4 * lvl + 2 + half] = prev[GEN ** (4 * lvl + 2 + half)]
    else:
        # The same bits above bit t, bit b of window i, which is 0 there and 1 here. So at level t
        # each one's node is the other's sibling, and from there up the two paths are one: this
        # one's siblings are the other's, and so is its cap leaf.
        t = const(c - 2)
        i = const(t // QW)
        b = const(t % QW)
        for j in unroll(i + 1, path_depth // QW + 1):
            walk[win + j] = prev[GEN ** (win + j)]
        there = tabs * prev[GEN ** (win + i)]
        here = tabs * walk[win + i]
        here[GEN ** (SPLIT_TAB + SPLIT_TAB_LEN + 2 ** QW * b)] = there[GEN ** (SPLIT_TAB + 2 ** QW * b)]
        for half in unroll(0, 2):
            walk[4 * t + 2 + half] = prev[GEN ** (4 * t + half)]
            walk[4 * t + half] = prev[GEN ** (4 * t + 2 + half)]
            for lvl in unroll(t + 1, path_depth):
                walk[4 * lvl + 2 + half] = prev[GEN ** (4 * lvl + 2 + half)]
    # Returns the cap leaf's index window read through `run`, the walk's own address: the load makes
    # the pointer the next path takes as `prev` a readable address, so not the first path's `0`.
    return run[GEN ** index]


@inline
def walk_path(walk, run, wins, fold, prev, tie, tabs, cap, flags, path_depth: Const):
    # A Merkle path from its leaf's digest, in walk[0:2], into the cap, with its query's windows
    # and fold: its siblings hinted, a window of QW levels a dispatch, each arm knowing its levels'
    # order bits. Then `walk_link` ties it to the path before it, where the hinted g^tie says they
    # part. The dispatches sit in one `unroll`, which chains them: an arm ends in the next one's.
    # Their ranges are literals: 2^QW windows, path_depth + 3 ties.
    win = 4 * path_depth + 2
    for i in unroll(0, path_depth // QW + 1):
        walk[win + i] = wins[GEN ** i]
    walk[win + path_depth // QW + 1] = fold
    for lvl in unroll(0, path_depth):
        hint_witness(walk[4 * lvl + 2:4 * lvl + 4], "merkle_children")
    if const(path_depth == QW):
        assert log(tie) < 9
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            tied = match(log(tie), range(0, 9), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 2 * QW):
        assert log(tie) < 15
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            tied = match(log(tie), range(0, 15), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 3 * QW):
        assert log(tie) < 21
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            tied = match(log(tie), range(0, 21), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    else:
        assert log(tie) < 27
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            top = match(log(walk[win + 3]), range(0, 64), lambda k: walk_window(walk, 3, k))
            tied = match(log(tie), range(0, 27), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    return


@inline
def novel_eval(coefs, ws, n: Const, nbits: Const):
    # sum_(c < n) coefs[c] prod_(i: c_i = 1) ws[i], the novel basis at a point whose
    # What_i normalizers the coefficients already carry: folded the lowest bit first,
    # out[m] = in[2m] + ws[i] in[2m + 1], level i of `buf` at 2^(nbits+1) - 2^(nbits+1-i).
    if const(nbits // 4 == 0):
        buf = StackBuf(16)
    elif const(nbits == 4):
        buf = StackBuf(32)
    elif const(nbits == 5):
        buf = StackBuf(64)
    else:
        buf = StackBuf(128)
    if const(nbits == 0):
        out = coefs[GEN ** 0]
    else:
        for i in unroll(0, nbits):
            n_in = const((n + 2 ** i - 1) // 2 ** i)
            at = const(2 ** (nbits + 1) - 2 ** (nbits + 1 - i))
            for m in unroll(0, (n_in + 1) // 2):
                if const(i == 0):
                    lo = coefs[GEN ** (2 * m)]
                    if const((2 * m + 1) // n_in == 0):
                        hi = coefs[GEN ** (2 * m + 1)]
                else:
                    src = const(2 ** (nbits + 1) - 2 ** (nbits + 2 - i))
                    lo = buf[src + 2 * m]
                    if const((2 * m + 1) // n_in == 0):
                        hi = buf[src + 2 * m + 1]
                if const((2 * m + 1) // n_in == 0):
                    buf[at + m] = lo + ws[i] * hi
                else:
                    buf[at + m] = lo
        out = buf[2 ** (nbits + 1) - 4]
    return out


@inline
def level0_leaf(row, digest, interleave: Const, z: Const):
    # The leaf digest of a level-0 row whose first z words are the compile-time zeros of
    # the lanes the commitment leaves out, the rest hinted. Packing proves each hinted lane
    # is in K before hashing or folding it.
    hint_witness(row[z:interleave], "merkle_leaf_rows")
    packed = StackBuf(LANES_0 // 2)
    for jb in unroll(0, interleave // 2):
        if const((2 * jb + 2) // (z + 1) == 0):  # both words below z: zero
            packed[jb] = 0
        elif const((2 * jb + 1) // (z + 1) == 0):  # the first below z
            assert_in_k(row[2 * jb + 1], row[2 * jb + 1])
            packed[jb] = Y_TOWER * row[2 * jb + 1]
        else:
            packed[jb] = pack64x2(row[2 * jb], row[2 * jb + 1])
    keccak_cells(packed[0:interleave // 2], digest)
    return


@inline
def level0_fold(row, eqw, interleave: Const, z: Const):
    # A level-0 row folded at the level's challenges: sum_l eqw[l] v_l over the committed lanes
    # l < interleave - z, lane l the leaf word interleave - 1 - l; the others are zero.
    acc = StackBuf(LANES_0)
    acc[0] = eqw[GEN ** 0] * row[interleave - 1]
    for l in unroll(1, const(interleave - z)):
        acc[l] = acc[l - 1] + eqw[GEN ** l] * row[interleave - 1 - l]
    return acc[interleave - z - 1]


def level0_row(eqw, query, folds: Const, z: Const):
    # A level-0 row: 2^folds K lanes, its leaf image listing them from the top down, its
    # first z words the lanes the commitment leaves out (`open_stacked`). Those are the
    # compile-time zeros the native verifier puts there: only the rest is hinted, packed,
    # hashed and folded. Returns the leaf's digest, and leaves in the query's fold cell the
    # row folded at the level's challenges, whose eq table is eqw (`level0_fold`).
    interleave = const(2 ** folds)
    row = StackBuf(LANES_0)
    digest = StackBuf(2)
    level0_leaf(row, digest, interleave, z)
    query[GEN ** Q_FOLD] = level0_fold(row, eqw, interleave, z)
    return digest[0], digest[1]


def level0_rows(eqw, query0, query1, folds: Const, z: Const):
    # `level0_row` for two queries.
    interleave = const(2 ** folds)
    row0 = StackBuf(LANES_0)
    row1 = StackBuf(LANES_0)
    digest0 = StackBuf(2)
    digest1 = StackBuf(2)
    level0_leaf(row0, digest0, interleave, z)
    level0_leaf(row1, digest1, interleave, z)
    query0[GEN ** Q_FOLD] = level0_fold(row0, eqw, interleave, z)
    query1[GEN ** Q_FOLD] = level0_fold(row1, eqw, interleave, z)
    return digest0[0], digest0[1], digest1[0], digest1[1]


@inline
def open_query(queries, n_last, mark):
    # The next query to open: g^its index hinted, below n_last * g. Marks it with `mark`, which no
    # other opening of the level writes, so no query is opened twice; returns its cells and the tie
    # of its path (`walk_link`).
    slot = StackBuf(2)
    hint_witness(slot, "merkle_slots")
    assert log(slot[0]) < log(n_last * GEN)
    query = queries * slot[0]
    query[GEN ** Q_MARK] = mark
    return query, slot[1]


@inline
def opening_query(cap, flags, eqw, queries, link, mark, tabs, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    # One opened query: the hinted row hashed up its Merkle path, tied to the path whose run is at link[0], and
    # folded as the prover folded the lanes, into the query's fold cell, a dot product with the level's eq table eqw.
    # A level-0 row is one hinted K word a lane, its leaf image listing the lanes from the top down. A deeper row is
    # its leaf's hinted cells, three for every two E lanes, (c0, c1) (c2, c0') (c1', c2'): the middle one's limbs
    # exposed (`split_limbs`), they are the lanes again. Stores the path's run at link[1], before the walk reads
    # through it. Marks the query with `mark`.
    query, tie = open_query(queries, n_last, mark)
    walk = walk_run(path_depth)
    if const(base == 1):
        # The row's shape depends on its zero lanes, one arm each.
        walk[0], walk[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_row(eqw, query, folds, z))
    else:
        interleave = const(2 ** folds)
        cells = StackBuf(3 * LIG_ROW_CAP // 2)
        hint_witness(cells[0:leaf_cells], "merkle_leaf_rows")
        keccak_cells(cells[0:leaf_cells], walk[0:2])
        row = StackBuf(LIG_ROW_CAP)
        for p in unroll(0, interleave // 2):
            lo, hi = split_limbs(cells[3 * p + 1])
            row[2 * p] = cells[3 * p] + Y_SQ * lo
            row[2 * p + 1] = hi + Y_TOWER * cells[3 * p + 2]
        acc = StackBuf(LIG_ROW_CAP)
        acc[0] = eqw[GEN ** 0] * row[0]
        for l in unroll(1, interleave):
            acc[l] = acc[l - 1] + eqw[GEN ** l] * row[l]
        query[GEN ** Q_FOLD] = acc[interleave - 1]
    run = addr(walk)
    link[GEN ** 1] = run
    walk_path(walk, run, query[GEN ** Q_WINS], query[GEN ** Q_FOLD], link[GEN ** 0], tie, tabs, cap, flags, path_depth)
    return


def opening_first(cap, flags, eqw, queries, links, tabs, n_last, zeros, folds: Const, leaf_cells: Const, path_depth: Const):
    # A level-0 opening's odd first query, the first of all, marked 0: tied to nothing, its run
    # stored for the path after it (`opening_query`). A function of its own, where its path's
    # dispatches chain.
    opening_query(cap, flags, eqw, queries, links, 0, tabs, n_last, zeros, 1, folds, leaf_cells, path_depth)
    return


def opening_queries(cap, flags, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    # A level's queries, each opened, in the order of their positions, its path tied to the one
    # before it: two an iteration at level 0, in one call for their rows, after one alone when
    # odd_g = g; one an iteration deeper, odd_g = 1. A query at another's position is opened
    # again, tied to it, so two children of one shape pop and allocate alike. Specialized by row and
    # path shape, so opening configurations share the code. links holds each path's run, in
    # position order, after 0 for the first of all: a path stores its own after the run before it,
    # which it reads. Each opening marks its query with a value no other writes: at level 0
    # iteration xi's two xi^2 and xi^2 * g, the first of all 0; deeper iteration xi's xi.
    if const(base == 1):
        links = HeapBuf(n_iters_g * n_iters_g * GEN * GEN)
        links[GEN ** 0] = 0
        if odd_g != 1:
            assert odd_g == GEN
            opening_first(cap, flags, eqw, queries, links, tabs, n_last, zeros, folds, leaf_cells, path_depth)
        loop_links = links * odd_g
    else:
        links = HeapBuf(n_iters_g * GEN * GEN)
        links[GEN ** 0] = 0
        loop_links = links
    for xi in mul_range(1, n_iters_g):
        if const(base == 1):
            link = loop_links * xi * xi
            mark = xi * xi
            query_a, tie_a = open_query(queries, n_last, mark)
            query_b, tie_b = open_query(queries, n_last, mark * GEN)
            walk_a = walk_run(path_depth)
            walk_b = walk_run(path_depth)
            walk_a[0], walk_a[1], walk_b[0], walk_b[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_rows(eqw, query_a, query_b, folds, z))
            run_a = addr(walk_a)
            link[GEN ** 1] = run_a
            walk_path(walk_a, run_a, query_a[GEN ** Q_WINS], query_a[GEN ** Q_FOLD], link[GEN ** 0], tie_a, tabs, cap, flags, path_depth)
            run_b = addr(walk_b)
            link[GEN ** 2] = run_b
            walk_path(walk_b, run_b, query_b[GEN ** Q_WINS], query_b[GEN ** Q_FOLD], run_a, tie_b, tabs, cap, flags, path_depth)
        else:
            link = loop_links * xi
            opening_query(cap, flags, eqw, queries, link, xi, tabs, n_last, 0, base, folds, leaf_cells, path_depth)
    return


def final_folds(queries, hs, n_g, mu: Const):
    # The final level's queries are checks: each one's fold is P_final at its point x, hs its
    # 2^mu coefficients scaled by their basis elements' normalizers (`open_stacked`).
    for xq in mul_range(1, n_g):
        query = queries * xq
        # The unnormalized W_i(x) for i < mu, W_(i+1) = W_i (W_i + W_i(beta_i)).
        ws = StackBuf(YR_LOG_CAP)
        ws[0] = query[GEN ** 0]
        for i in unroll(1, mu):
            ws[i] = ws[i - 1] * (ws[i - 1] + VANISH_BY_COLS[mu * (mu + 1) // 2 + i - 1])
        assert query[GEN ** Q_FOLD] == novel_eval(hs, ws, const(2 ** mu), mu)
    return


@inline
def residual_query(basis_chain, row_d, n_cols: Const):
    # prod_t (d_t + chain_t) over one query's message-column coordinates, chain_t =
    # W_t(x), x the query position.
    prefix_eq = row_d[GEN ** 0] + basis_chain
    for t in unroll(1, n_cols):
        # subspace-vanishing recurrence for the novel-basis point, a function of n_cols alone
        basis_chain *= basis_chain + VANISH_BY_COLS[n_cols * (n_cols + 1) // 2 + t - 1]
        prefix_eq *= row_d[GEN ** t] + basis_chain
    return prefix_eq


def level_residual(queries, row_d, lam_inv, batches_g, rest_g, n_cols: Const):
    # A non-final level's residual chains at the terminal point, over n = RES_BATCH b + r
    # queries, batches_g = g^b and rest_g = g^r: RES_BATCH queries an iteration sharing the
    # row's reads and constants, then the r left one at a time. The counts are runtime, so
    # levels of one column shape share this code. Query q is weighted lam^q: each chain
    # runs h <- (h + term_q) * lam_inv, ending at lam^-n * sum_q lam^q term_q. The second
    # chain's term is the query's value, its row's fold, from its cell.
    chain = HeapBuf((batches_g * rest_g * GEN) ** 2)
    chain[GEN ** 0] = 0
    chain[GEN ** 1] = 0
    for xr in mul_range(1, batches_g):
        batch = queries * xr ** RES_BATCH
        rec = chain * xr * xr
        h = rec[GEN ** 0]
        h_fold = rec[GEN ** 1]
        for k in unroll(0, RES_BATCH):
            h = (h + residual_query(batch[GEN ** k], row_d, n_cols)) * lam_inv
            h_fold = (h_fold + batch[GEN ** (Q_FOLD + k)]) * lam_inv
        rec[GEN ** 2] = h
        rec[GEN ** 3] = h_fold
    rest = chain * batches_g ** 2
    tail = queries * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        rq = rest * xq * xq
        query = tail * xq
        rq[GEN ** 2] = (rq[GEN ** 0] + residual_query(query[GEN ** 0], row_d, n_cols)) * lam_inv
        rq[GEN ** 3] = (rq[GEN ** 1] + query[GEN ** Q_FOLD]) * lam_inv
    end = rest * rest_g ** 2
    return end[GEN ** 0], end[GEN ** 1]


def residual_query_slow(x, fold_cs, tail_cs, prefix_len: Const, yr_log: Const, vanish: Const):
    # prod_t (a_t + b_t chain_t) at the query position x, unfactored, the challenges read at
    # runtime: residual_query's weight for a level with a zero challenge.
    chain = x
    prod = 1
    for t in unroll(0, prefix_len):
        c = fold_cs[GEN ** t]
        prod *= 1 + c + c * VANISH_INVS_BY_COLS[vanish + t] * chain
        chain *= chain + VANISH_BY_COLS[vanish + t]
    for j in unroll(0, yr_log):
        c = tail_cs[GEN ** j]
        prod *= 1 + c + c * VANISH_INVS_BY_COLS[vanish + prefix_len + j] * chain
        chain *= chain + VANISH_BY_COLS[vanish + prefix_len + j]
    return prod


def level_residual_slow(queries, fold_cs, tail_cs, lam, zero, batches_g, rest_g, prefix_len: Const, yr_log: Const, vanish: Const):
    # On a level with a zero challenge (zero = 1), where b_t = 0 leaves the factored chains
    # nothing to divide by: lam^2 sum_q lam^q (the query's unfactored weight); 0 otherwise.
    # The query count, RES_BATCH b + r with batches_g = g^b and rest_g = g^r, is runtime, so
    # levels of one column shape share this code.
    out = StackBuf(1)
    if zero == 0:
        out[0] = zero
    else:
        out[0] = level_residual_sum(queries, fold_cs, tail_cs, lam, batches_g, rest_g, prefix_len, yr_log, vanish)
    return out[0]


def level_residual_sum(queries, fold_cs, tail_cs, lam, batches_g, rest_g, prefix_len: Const, yr_log: Const, vanish: Const):
    # lam^2 sum_q lam^q (the query's unfactored weight) over the n = RES_BATCH b + r queries, in
    # level_residual's order: RES_BATCH an iteration, then the r left one at a time. Each step
    # carries the sum and lam^(2 + q) in two cells.
    st = HeapBuf((batches_g * rest_g * GEN) ** 2)
    st[GEN ** 0] = 0
    st[GEN ** 1] = lam * lam
    for xr in mul_range(1, batches_g):
        batch = queries * xr ** RES_BATCH
        rec = st * xr * xr
        acc = rec[GEN ** 0]
        pw = rec[GEN ** 1]
        for k in unroll(0, RES_BATCH):
            acc = acc + pw * residual_query_slow(batch[GEN ** k], fold_cs, tail_cs, prefix_len, yr_log, vanish)
            pw = pw * lam
        rec[GEN ** 2] = acc
        rec[GEN ** 3] = pw
    rest = st * batches_g ** 2
    tail = queries * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        rq = rest * xq * xq
        w = residual_query_slow(tail[xq], fold_cs, tail_cs, prefix_len, yr_log, vanish)
        rq[GEN ** 2] = rq[GEN ** 0] + rq[GEN ** 1] * w
        rq[GEN ** 3] = rq[GEN ** 1] * lam
    end = rest * rest_g ** 2
    return end[GEN ** 0]


def level_positions(word0, fs0, queries, tabs, squeezes_g, depth: Const, cap_depth: Const):
    # A level's query positions, FIELD_BITS // depth a word: the first word, word0, drawn
    # by the query nonce's permutation, the rest one squeeze each. Row k of sqz is the
    # sponge of the permutation that drew word k - 1; returns the last one. The count of
    # squeezes, squeezes_g = g^count, is runtime, so levels of one path shape share this code.
    sqz = HeapBuf(squeezes_g * GEN)
    sqz[GEN] = fs0
    decode_query_windows(word0, queries, tabs, depth, cap_depth)
    for xs in mul_range(GEN, squeezes_g):
        row = sqz * xs
        row_cap = row[GEN ** 0]
        no_rate = StackBuf(8)
        row_sp, packed_word = squeeze(row_cap, no_rate, 0)
        fs_store(row * GEN, 0, 1, row_sp)
        query_ptr = xs ** (FIELD_BITS // depth)
        decode_query_windows(packed_word, queries * query_ptr, tabs, depth, cap_depth)
    last = sqz * squeezes_g
    return last[GEN ** 0]


def level_queries(lam, alphas, hs, queries, zeros, tabs, n_queries: Const, base: Const, folds: Const, leaf_cells: Const, depth: Const, cap_depth: Const, mu: Const, final: Const):
    # A level's Merkle cap, hinted and checked up to its root, and its queries opened and walked
    # into it (`opening_queries`), which leaves every query's fold in its cell: for
    # `level_residual`, or at the final level for `final_folds`. Returns the root and
    # lam^n_queries. At level 0 a leaf image lists its lanes from the top down: the lanes a
    # padding-free commitment leaves out are its LEADING words, whose whole blocks the committer
    # hashes once for all leaves. The flip is a compile-time index. Every opened row folds by the
    # eq table of the level's challenges.
    eqs = HeapBuf(GEN ** (2 ** (folds + 1) - 2))
    eqtree(alphas, eqs, folds)
    eqw = eqs * GEN ** (2 ** folds - 2)
    cap = HeapBuf(GEN ** (4 * 2 ** cap_depth))
    hint_witness(cap[0:4 * 2 ** cap_depth], "merkle_caps")
    flags = HeapBuf(GEN ** (2 ** (cap_depth + 1)))
    hint_witness(flags[0:2 ** (cap_depth + 1)], "merkle_cap_active")
    root_0, root_1 = verify_merkle_cap(cap, flags, cap_depth)
    # At level 0, two queries an iteration, g when one more leads.
    if const(base == 1):
        n_iters_g = GEN ** (n_queries // 2)
        odd_g = GEN ** (n_queries % 2)
    else:
        n_iters_g = GEN ** n_queries
        odd_g = 1
    # A cap leaf's cells and flag, offset past the levels above it.
    opening_queries(cap * GEN ** (2 ** (cap_depth + 1)), flags * GEN ** (2 ** cap_depth), eqw, queries, tabs, n_iters_g, odd_g, GEN ** (n_queries - 1), zeros, base, folds, leaf_cells, depth - cap_depth)
    if const(final == 1):
        final_folds(queries, hs, GEN ** n_queries, mu)
    return root_0, root_1, lam ** n_queries


@inline
def level_rate(ml: Const, r: Const):
    # A level's values that its rate sets, as g-powers: where its query positions start, its
    # squeezes, its queries in residual batches and the rest. Bound once, they leave the level's
    # rate dispatches the same runtime arguments in every arm, which fuses them.
    q = LIG_QUERIES[ml + r * LIG_RATE_STRIDE]
    return GEN ** LIG_POS_OFF[ml + r * LIG_RATE_STRIDE], GEN ** LIG_SQUEEZES[ml + r * LIG_RATE_STRIDE], GEN ** (q // RES_BATCH), GEN ** (q % RES_BATCH)


@inline
def positions_total(m_idx: Const, r: Const):
    # Every level's query positions at rate r, as the g-power a HeapBuf takes.
    return GEN ** LIG_POS_TOTAL[m_idx + r * LIG_N_LOG_SIZES]


def open_stacked(m_idx: Const, rate_sel, fs0, target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares):
    # The stacked WHIR opening, one specialization per committed log-size m_idx, the
    # rate g^rate_sel dispatched per level by a `match` into `level_rate` (query positions'
    # offsets, squeezes, query counts), `level_positions` and `level_queries` (tree and cap
    # depths, query counts), which read the tables a rate changes at `ml + r *
    # LIG_RATE_STRIDE`, and once into `positions_total` (LIG_POS_TOTAL). Every other LIG_*
    # table is read at the size's first-rate row `ml`, which `opening_placeholders` checks
    # does not vary by rate. Only the executed arm pops the opening's hint streams.
    # The opening's scalars (the rounds' coefficients, level roots, OOD values, nonces, the
    # final polynomial, the closing rounds) ride the SHARED stream, walked on in protocol
    # order. A Merkle root is its two halves, exactly the root's two cells.
    #
    # Returns the closing claim, the point in witness order (and 1 + it), the glued
    # claims' weights at it, and the final polynomial at the closing point.
    n_levels = LIG_N_LEVELS[m_idx]
    last = LIG_YR_LEVEL[m_idx]  # the final level, n_levels - 1
    # Level 0 commits the lanes holding the g_total = g^placed placed words, n =
    # ceil(placed / L) of the 2^lane_folds, each L = 2^lane_log words, and its leaves
    # lead with the others' zeros (verifier::layout::committed_lanes). n is advice, lanes[0]
    # = g^n, pinned by 0 <= placed + L - 1 - n L and 0 <= n L - placed, each a small g-power.
    # Those two pin only spread = lanes[0]^L, to g^(placed + a) for some 0 <= a < L: g has
    # odd order, so each such power has an L-th root. The range check on the zero lanes,
    # 2^lane_folds - n, is what makes that root g^n, so n L = placed + a. 2^(m - 1) < placed
    # <= 2^m puts the honest zero lanes under ZERO_LANES_CAP.
    lane_folds = LIG_FOLDS[m_idx * LIG_MAX_LEVELS]
    lane_log = LIG_MIN_LOG_SIZE + m_idx - lane_folds
    lane_len = 2 ** lane_log
    g_rounded = g_total * GEN ** (lane_len - 1)
    lanes = StackBuf(1)
    hint_decompose_digits_exponent(lanes, g_rounded, SIZE_BITS, 1, lane_folds + 1, lane_log)
    spread = lanes[0]
    for i in unroll(0, lane_log):
        spread = spread * spread
    rest = g_rounded / spread
    zeros = GEN ** LANES_0 / lanes[0]
    assert log(zeros) < ZERO_LANES_CAP
    yr_log = LIG_YR_LOG_LEN[m_idx]
    yr_len = LIG_YR_LEN[m_idx]
    n_folds = LIG_TOTAL_FOLDS[m_idx]

    # The final polynomial, read from the stream.
    final_msg = HeapBuf(GEN ** yr_len)
    # Each cap root is checked against its transcript-bound level root.
    level_roots = HeapBuf(GEN ** (2 * n_levels))
    level_roots[GEN ** 0] = commit_root_0
    level_roots[GEN ** 1] = commit_root_1
    # The alphas in round order: the point's fold coordinates, and what the row folds read.
    fold_challenges = HeapBuf(GEN ** n_folds)
    # Per non-final level: its glued query batch's scalar lam^2 times lam^n (the inverse
    # chains' correction), 1/lam, and its OOD claim's point and scalar lam, at row lvl + 1.
    level_scales = HeapBuf(GEN ** n_levels)
    level_lam_invs = HeapBuf(GEN ** n_levels)
    ood_z = HeapBuf(GEN ** (n_levels * LIG_LOG_MSG_COLS_CAP))
    ood_scalars = HeapBuf(GEN ** n_levels)
    # A level's query positions, as many as its rate squeezes, start at LIG_POS_OFF.
    # Read from a table, not a `match`: no branch before a `HeapBuf`.
    pos_totals = HeapBuf(LIG_N_RATES)
    for r in unroll(0, LIG_N_RATES):
        pos_totals[GEN ** r] = positions_total(m_idx, r)
    pos_total = pos_totals[rate_sel]
    queries = HeapBuf(pos_total * GEN ** Q_FOLD)
    # n's pin, each side a small g-power: a range check's cells would scale with the child.
    assert_small_g_power(rest, g_squares)
    assert_small_g_power(spread / g_total, g_squares)

    claim = target
    rates = StackBuf(4 * LIG_MAX_LEVELS)  # each level's `level_rate`
    for lvl in unroll(0, n_levels):
        ml = m_idx * LIG_MAX_LEVELS + lvl
        folds = LIG_FOLDS[ml]
        mu = LIG_LOG_MSG_COLS[ml]
        folds_off = LIG_FOLDS_OFF[ml]
        vanish = mu * (mu + 1) // 2
        rates[4 * lvl], rates[4 * lvl + 1], rates[4 * lvl + 2], rates[4 * lvl + 3] = match(log(rate_sel), range(0, LIG_N_RATES), lambda r: level_rate(ml, r))
        squeezes_g = rates[4 * lvl + 1]
        lvl_queries = queries * rates[4 * lvl]
        for j in unroll(0, folds):
            fs0, cursor, claim, alpha = plain_round(fs0, cursor, claim)
            fold_challenges[GEN ** (folds_off + j)] = alpha

        if const(lvl == last):
            word0, pow0, fs0, cursor = opening_message(fs0, cursor, final_msg, yr_len, 1)
        else:
            # The next level's root, whose two halves the OOD point's first permutation
            # takes, then the OOD value and the query nonce.
            rate = StackBuf(8)
            root_a, cursor = fs_next_cell(rate, 0, cursor)
            root_b, cursor = fs_next_cell(rate, 1, cursor)
            level_roots[GEN ** (2 * lvl + 2)] = root_a
            level_roots[GEN ** (2 * lvl + 3)] = root_b
            sp, z_first = squeeze(fs0, rate, 2)
            ood_row = ood_z * GEN ** ((lvl + 1) * LIG_LOG_MSG_COLS_CAP)
            sp = squeeze_point_from(fs_ptr(sp), z_first, ood_row, mu)
            rate = StackBuf(8)
            ood_y, cursor = fs_next(rate, 0, cursor)
            sp = fs_absorb_nonce(sp, rate, 1, cursor[GEN ** 0])
            cursor = cursor * GEN
            word0, pow0 = challenge_lanes(sp)
            fs0 = fs_ptr(sp)
        # The nonce, a raw transport word, is bound by its DS_POW_NONCE absorb above;
        # its permutation draws the first query word, word0.
        grind_check(pow0, tabs, QUERY_GRIND_BITS)
        fs0 = match(log(rate_sel), range(0, LIG_N_RATES), lambda r: level_positions(word0, fs0, lvl_queries, tabs, squeezes_g, LIG_TREE_DEPTH[ml + r * LIG_RATE_STRIDE], LIG_CAP_DEPTH[ml + r * LIG_RATE_STRIDE]))
        if const(lvl != last):
            # The level's batching challenge, the query message's last squeeze.
            no_rate = StackBuf(8)
            sp, lam = squeeze(fs0, no_rate, 0)
            lam_inv = 1 / (lam + is_zero(lam))  # any value at lam = 0, which scales every use
            fs0 = fs_ptr(sp)
            hs = 0  # the queries are not checked against a sent polynomial here
        else:
            lam = 0
            lam_inv = 0
            # The final polynomial scaled by the What_i normalizers of its basis elements,
            # so a query evaluates it at the unnormalized W_i(x).
            hs = HeapBuf(GEN ** yr_len)
            for c in unroll(0, yr_len):
                sc = 1
                for i in unroll(0, yr_log):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = final_msg[GEN ** c] * sc

        fin = (lvl + 1) // (last + 1)  # 1 at the final level, whose queries are checks
        root_0, root_1, lam_pow = match(log(rate_sel), range(0, LIG_N_RATES), lambda r: level_queries(lam, fold_challenges * GEN ** folds_off, hs, lvl_queries, zeros, tabs, LIG_QUERIES[ml + r * LIG_RATE_STRIDE], 1 // (lvl + 1), folds, LIG_LEAF_CELLS[ml], LIG_TREE_DEPTH[ml + r * LIG_RATE_STRIDE], LIG_CAP_DEPTH[ml + r * LIG_RATE_STRIDE], mu * fin, fin))
        level_roots[GEN ** (2 * lvl)] = root_0
        level_roots[GEN ** (2 * lvl + 1)] = root_1

        if const(lvl != last):
            # The OOD claim takes lam, the query batch lam^2 times its own powers of lam.
            # A query's value, its row's fold, enters the claim linearly: the residual pass
            # adds it, scaled by every alpha and tail challenge drawn after this level, the
            # claim's factor from here on.
            ood_scalars[GEN ** (lvl + 1)] = lam
            claim = claim + lam * ood_y
            level_scales[GEN ** lvl] = lam * lam * lam_pow
            level_lam_invs[GEN ** lvl] = lam_inv

    # ---- the closing sumcheck over the final polynomial ----
    tail_challenges = HeapBuf(GEN ** YR_LOG_CAP)
    for j in unroll(0, yr_log):
        fs0, cursor, claim, tail_c = plain_round(fs0, cursor, claim)
        tail_challenges[GEN ** j] = tail_c
    for j in unroll(yr_log, YR_LOG_CAP):
        tail_challenges[GEN ** j] = 0

    yr_at_tail = fold_final_msg(final_msg, tail_challenges, yr_log)

    # ---- the same point, indexed by committed-witness coordinate ----
    # The alphas bind coordinates in ROUND order, and level 0's are the lane fold,
    # binding the witness's TOP k coordinates: lane l of the commitment is the stack
    # block q[l * 2^(mu-k) ...], which is what makes the witness's zero padding whole
    # lanes for the committer to leave out of the encode. Every transparent weight
    # downstream is written in witness coordinates, so rotate the point left by those
    # k rounds here, while the level shape is still compile-time. Padding is zero so
    # shared prefix chains may compute unused entries above m without reading
    # uninitialized cells.
    fold_head = n_folds - lane_folds
    # point1 = 1 + point, the form every eq factor reads.
    point = HeapBuf(SIZE_BITS + QKECCAK_SLOT_LOG)
    point1 = HeapBuf(SIZE_BITS + QKECCAK_SLOT_LOG)
    for j in unroll(0, fold_head):
        point[GEN ** j] = fold_challenges[GEN ** (lane_folds + j)]
        point1[GEN ** j] = 1 + fold_challenges[GEN ** (lane_folds + j)]
    for j in unroll(0, yr_log):
        point[GEN ** (fold_head + j)] = tail_challenges[GEN ** j]
        point1[GEN ** (fold_head + j)] = 1 + tail_challenges[GEN ** j]
    for j in unroll(0, lane_folds):
        point[GEN ** (fold_head + yr_log + j)] = fold_challenges[GEN ** j]
        point1[GEN ** (fold_head + yr_log + j)] = 1 + fold_challenges[GEN ** j]
    for j in unroll(n_folds + yr_log, SIZE_BITS + QKECCAK_SLOT_LOG):
        point[GEN ** j] = 0
        point1[GEN ** j] = 1

    # ---- each non-final level's glued query batch, at the terminal point ----
    # Every query of a level runs the SAME product shape over its message-column
    # coordinates, the column weight prod_t (1 + c_t (1 + What_t(x))); only the
    # novel-basis chain (the query position's subspace-vanishing walk) differs. Since
    #     1 + c_t * (1 + chain_t * inv_t) == (1 + c_t) + (c_t * inv_t) * chain_t
    # a coordinate's two coefficients depend on the challenge and the baked
    # vanishing inverse alone, so they hoist out of the query loop (one row a level,
    # alphas then tail coords). Factoring b_t = c_t * inv_t out of every coordinate
    # leaves (a_t / b_t) + chain_t per query, so a query is one add and one multiply
    # a coordinate, and the level's product of the b_t scales its sum once.
    basis_d = HeapBuf(GEN ** (n_levels * LIG_LOG_MSG_COLS_CAP))
    level_scale = HeapBuf(GEN ** n_levels)
    level_after = HeapBuf(GEN ** n_levels)  # the product of the challenges after the level
    for lvl in unroll(0, last):
        ml = m_idx * LIG_MAX_LEVELS + lvl
        prefix_len = LIG_RESIDUAL_PREFIX_LEN[ml]
        vanish = LIG_LOG_MSG_COLS[ml] * (LIG_LOG_MSG_COLS[ml] + 1) // 2
        scale = level_scales[GEN ** lvl]
        after = GEN ** 0
        for t in unroll(0, prefix_len):
            after *= fold_challenges[GEN ** (LIG_RESIDUAL_FOLD_OFF[ml] + t)]
        for j in unroll(0, yr_log):
            after *= tail_challenges[GEN ** j]
        # On a level with a zero challenge every division takes 1, and the scale, from the
        # true coef_b, is zero: level_residual_slow sums that level.
        zero = is_zero(after)
        nonzero = 1 + zero
        for t in unroll(0, prefix_len):
            fold_c = fold_challenges[GEN ** (LIG_RESIDUAL_FOLD_OFF[ml] + t)]
            coef_b = fold_c * VANISH_INVS_BY_COLS[vanish + t]
            basis_d[GEN ** (lvl * LIG_LOG_MSG_COLS_CAP + t)] = (1 + fold_c) * (1 / (coef_b * nonzero + zero))
            scale *= coef_b
        for j in unroll(0, yr_log):
            tail_c = tail_challenges[GEN ** j]
            coef_b = tail_c * VANISH_INVS_BY_COLS[vanish + prefix_len + j]
            basis_d[GEN ** (lvl * LIG_LOG_MSG_COLS_CAP + prefix_len + j)] = (1 + tail_c) * (1 / (coef_b * nonzero + zero))
            scale *= coef_b
        level_scale[GEN ** lvl] = scale
        level_after[GEN ** lvl] = after
    # Per level: the glued weights' sum, then the claim's correction.
    inner_chain = HeapBuf(GEN ** (2 * n_levels))
    inner_chain[GEN ** 0] = 0
    inner_chain[GEN ** 1] = claim
    for lvl in unroll(0, last):
        ml = m_idx * LIG_MAX_LEVELS + lvl
        # level_scales carries the lam^(n + 2) that the chains' 1/lam steps leave out.
        lvl_queries = queries * rates[4 * lvl]
        h, h_fold = level_residual(lvl_queries, basis_d * GEN ** (lvl * LIG_LOG_MSG_COLS_CAP), level_lam_invs[GEN ** lvl], rates[4 * lvl + 2], rates[4 * lvl + 3], LIG_LOG_MSG_COLS[ml])
        # accumulate lam^(n+2) * prod_t b_t * (the level's residual chain), or on a level with
        # a zero challenge its slow sum, into the total, and lam^(n+2) * (the challenges after
        # the level) * (its chain of row folds) into the claim
        zero = is_zero(level_after[GEN ** lvl])
        slow = level_residual_slow(lvl_queries, fold_challenges * GEN ** LIG_RESIDUAL_FOLD_OFF[ml], tail_challenges, ood_scalars[GEN ** (lvl + 1)], zero, rates[4 * lvl + 2], rates[4 * lvl + 3], LIG_RESIDUAL_PREFIX_LEN[ml], yr_log, LIG_LOG_MSG_COLS[ml] * (LIG_LOG_MSG_COLS[ml] + 1) // 2)
        acc = inner_chain * GEN ** (2 * lvl)
        acc[GEN ** 2] = acc[GEN ** 0] + level_scale[GEN ** lvl] * h + slow
        acc[GEN ** 3] = acc[GEN ** 1] + level_scales[GEN ** lvl] * level_after[GEN ** lvl] * h_fold

    # The OOD claims' eq weights at the same terminal point, each glued with its level's
    # lam.
    ood_inner = 0
    for ood_lvl in unroll(1, n_levels):
        ml = m_idx * LIG_MAX_LEVELS + ood_lvl
        z_folded = LIG_LOG_MSG_COLS[ml - 1] - yr_log
        ris_start = LIG_FOLDS_OFF[ml]
        oz = ood_z * GEN ** (ood_lvl * LIG_LOG_MSG_COLS_CAP)
        scalar = ood_scalars[GEN ** ood_lvl]
        for t in unroll(0, z_folded):
            scalar *= (1 + oz[GEN ** t] + fold_challenges[GEN ** (ris_start + t)])
        for t in unroll(0, yr_log):
            scalar *= (1 + oz[GEN ** (z_folded + t)] + tail_challenges[GEN ** t])
        ood_inner += scalar
    total = inner_chain * GEN ** (2 * last)
    return total[GEN ** 1], point, point1, total[GEN ** 0] + ood_inner, yr_at_tail


# ============================ leanPCS: the claim's bytes ============================
# A claim's bytes c are VERSION, n, the root (40 bytes), then n + 2 elements of E (ood, the point, the value), an
# element 24 bytes big-endian: c2, c1, c0. c is L = 90 + 24 n bytes, 16 a cell, its lane i the bytes 8 i to 8 i + 8.
# Element j starts at byte 42 + 24 j, byte 2 of lane 5 + 3 j, so it is four pieces: P, its bytes 0..6, at bytes 2..8 of
# that lane; Q and R, its bytes 6..14 and 14..22, the next two lanes; S, its bytes 22..24, at bytes 0..2 of the fourth.
# The last lane, 11 + 3 n, holds the value's S: what a hash appends goes at its byte 2. Every byte is a hinted window
# in the exponent, range checked and read through the window table (`byte_value`), and each hinted word is asserted
# equal to what its bytes rebuild. GEN ** 8 is x^8: it moves a K value one byte up inside its limb.


@inline
def sponge_blocks(msg, blocks: Const, last: Const):
    # Keccak-f over the first `blocks` whole blocks, one at least, of the message cells msg, cell i its bytes 16 i to
    # 16 i + 16, with no padding added: block k reads the nine cells from 17 k / 2 in the layout of its parity, XORed
    # into the state the block before it wrote. Returns the last state, written in the odd layout if `last` is 1,
    # where its first three cells are lanes 0 to 4, else in the even one.
    for k in unroll(0, blocks):
        at = const(17 * k // 2)
        nxt = StackBuf(KECCAK_STATE)
        if const(k + 1 == blocks):
            out = last
        else:
            out = const((k + 1) % 2)
        if const(k == 0):
            keccak_row([msg[0], msg[1], msg[2], msg[3], msg[4], msg[5], msg[6], msg[7], msg[8]], nxt, out_odd=out, state=1)
        else:
            tail = StackBuf(4)
            for j in unroll(0, 4):
                tail[j] = st[4 + j] + msg[at + 4 + j]
            keccak_row([st[0] + msg[at], st[1] + msg[at + 1], st[2] + msg[at + 2], st[3] + msg[at + 3], tail[0], tail[1], tail[2], tail[3], st[8] + msg[at + 8]], nxt, cap=st[9:13], odd=k % 2, out_odd=out, state=1)
        st = nxt
    return st


# A claim's hash and a statement's hash absorb their whole blocks in a run-time chain, a pair of blocks a loop frame
# (`pcs_absorb`), and then what is left in a tail: one whole block if their count is odd, then the last block. The
# tail is specialized on `sel` = j + 9 odd, `odd` the parity of the count of whole blocks and j the last cell of the
# message within the last block. Cells are read up to cell j only, and the padding is data the guest writes.


def pcs_absorb_pair(blk, st):
    # Two blocks, the 17 cells of blk, absorbed from the state at st into the next record.
    nxt = st * GEN ** KECCAK_STATE
    keccak_cells(blk[0:17], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    return


def pcs_absorb(msg, pairs_g):
    # The state after log(pairs_g) pairs of blocks of the message cells msg, from the zero state, and the cells after
    # them.
    assert log(pairs_g) < PCS_MAX_BLOCK_PAIRS + 1
    chain = HeapBuf(PCS_CHAIN_CELLS)
    zero_state(chain)
    for xq in mul_range(1, pairs_g):
        pcs_absorb_pair(msg * xq ** 17, chain * xq ** KECCAK_STATE)
    return chain * pairs_g ** KECCAK_STATE, msg * pairs_g ** 17


@inline
def pcs_last_block(st, blk, j: Const, odd: Const, pad):
    # The last block, of the state's rate cells st (a stack run when odd) and the message cells 0 to j of blk, with
    # pad added to cell j and the padding's last byte, 0x80 at byte 135 of the block, to cell 8.
    out = StackBuf(9)
    for i in unroll(0, 9):
        if const(odd == 0):
            v = st[GEN ** i]
        else:
            v = st[i]
        if const(i // (j + 1) == 0):
            v = v + blk[GEN ** i]
        if const(i == j):
            v = v + pad
        if const(i == 8):
            v = v + const(2 ** (63 + 64 * odd))
        out[i] = v
    return out


def pcs_keccak_tail(st, blk, pad0, pad1, sel: Const):
    # The digests of the two Keccak-256 hashes whose whole block pairs are absorbed in the state at st, with blk the
    # message cells after them: the first's two cells and the second's first. pad0 and pad1 are what each adds to the
    # message's last cell: the counter byte and 0x01.
    j = const(sel % 9)
    odd = const(sel // 9)
    d0 = StackBuf(2)
    d1 = StackBuf(2)
    if const(odd == 0):
        x0 = pcs_last_block(st, blk, j, 0, pad0)
        x1 = pcs_last_block(st, blk, j, 0, pad1)
        keccak_row([x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8]], d0, cap=st[9:13], two=1)
        keccak_row([x1[0], x1[1], x1[2], x1[3], x1[4], x1[5], x1[6], x1[7], x1[8]], d1, cap=st[9:13], two=1)
    else:
        prev = StackBuf(KECCAK_STATE)
        keccak_row([st[GEN ** 0] + blk[GEN ** 0], st[GEN] + blk[GEN], st[GEN ** 2] + blk[GEN ** 2], st[GEN ** 3] + blk[GEN ** 3], st[GEN ** 4] + blk[GEN ** 4], st[GEN ** 5] + blk[GEN ** 5], st[GEN ** 6] + blk[GEN ** 6], st[GEN ** 7] + blk[GEN ** 7], st[GEN ** 8] + blk[GEN ** 8]], prev, cap=st[9:13], out_odd=1, state=1)
        x0 = pcs_last_block(prev, blk * GEN ** 8, j, 1, pad0)
        x1 = pcs_last_block(prev, blk * GEN ** 8, j, 1, pad1)
        keccak_row([x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8]], d0, cap=prev[9:13], odd=1, two=1)
        keccak_row([x1[0], x1[1], x1[2], x1[3], x1[4], x1[5], x1[6], x1[7], x1[8]], d1, cap=prev[9:13], odd=1, two=1)
    return d0[0], d0[1], d1[0]


def pcs_shake_tail(st, blk, pad, sel: Const):
    # The first three state cells of SHAKE256 of the message whose whole block pairs are absorbed in the state at st,
    # with blk the message cells after them and pad the padding's first byte, added to the message's last cell.
    j = const(sel % 9)
    odd = const(sel // 9)
    out = StackBuf(KECCAK_STATE)
    if const(odd == 0):
        x = pcs_last_block(st, blk, j, 0, pad)
        keccak_row([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]], out, cap=st[9:13], state=1)
    else:
        prev = StackBuf(KECCAK_STATE)
        keccak_row([st[GEN ** 0] + blk[GEN ** 0], st[GEN] + blk[GEN], st[GEN ** 2] + blk[GEN ** 2], st[GEN ** 3] + blk[GEN ** 3], st[GEN ** 4] + blk[GEN ** 4], st[GEN ** 5] + blk[GEN ** 5], st[GEN ** 6] + blk[GEN ** 6], st[GEN ** 7] + blk[GEN ** 7], st[GEN ** 8] + blk[GEN ** 8]], prev, cap=st[9:13], out_odd=1, state=1)
        x = pcs_last_block(prev, blk * GEN ** 8, j, 1, pad)
        keccak_row([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]], out, cap=prev[9:13], odd=1, state=1)
    return out[0], out[1], out[2]


def pcs_keccak(msg, pairs_g, sel, pad0, pad1):
    # The two Keccak-256 hashes (`pcs_keccak_tail`) of the message cells msg, whose whole blocks are 2 log(pairs_g)
    # and the parity in sel.
    st, blk = pcs_absorb(msg, pairs_g)
    assert log(sel) < PCS_TAILS
    d0, d1, d2 = match(log(sel), range(0, PCS_TAILS), lambda s: pcs_keccak_tail(st, blk, pad0, pad1, s))
    return d0, d1, d2


def pcs_shake(msg, pairs_g, sel, pad):
    # SHAKE256 (`pcs_shake_tail`) of the message cells msg, as `pcs_keccak`.
    st, blk = pcs_absorb(msg, pairs_g)
    assert log(sel) < PCS_TAILS
    s0, s1, s2 = match(log(sel), range(0, PCS_TAILS), lambda s: pcs_shake_tail(st, blk, pad, s))
    return s0, s1, s2


def pcs_lane(tabs, x):
    # A lane x, asserted in K, and its pieces by bytes: (x, bytes 0..3, 3..8, 0..6, 6..8).
    w = StackBuf(8)
    hint_windows_exponent(w, x, 0, 8, 8)
    lo3 = byte_value(tabs, w[0]) + byte_value(tabs, w[1]) * GEN ** 8 + byte_value(tabs, w[2]) * GEN ** 16
    mid = byte_value(tabs, w[3]) + byte_value(tabs, w[4]) * GEN ** 8 + byte_value(tabs, w[5]) * GEN ** 16
    top = byte_value(tabs, w[6]) + byte_value(tabs, w[7]) * GEN ** 8
    lo6 = lo3 + mid * GEN ** 24
    lane = lo6 + top * GEN ** 48
    assert lane == x
    return lane, lo3, mid + top * GEN ** 24, lo6, top


def pcs_reverse(tabs, x):
    # The K value x, asserted in K, with its 8 bytes reversed.
    w = StackBuf(8)
    hint_windows_exponent(w, x, 0, 8, 8)
    b = StackBuf(8)
    for i in unroll(0, 8):
        b[i] = byte_value(tabs, w[i])
    forward = b[7]
    back = b[0]
    for i in unroll(1, 8):
        forward = forward * GEN ** 8 + b[7 - i]
        back = back * GEN ** 8 + b[i]
    assert forward == x
    return back


@inline
def pcs_limb(tabs, x, start: Const):
    # The limb of x from bit `start`, by its bytes b0..b7, least significant first: the limb, its top six bytes
    # reversed (b7 first) and its low two reversed (b1 first).
    w = StackBuf(8)
    hint_windows_exponent(w, x, start, 8, 8)
    b = StackBuf(8)
    for i in unroll(0, 8):
        b[i] = byte_value(tabs, w[i])
    limb = b[7]
    for i in unroll(1, 8):
        limb = limb * GEN ** 8 + b[7 - i]
    head = b[2]
    for i in unroll(3, 8):
        head = head * GEN ** 8 + b[i]
    return limb, head, b[0] * GEN ** 8 + b[1]


def pcs_element(tabs, x):
    # The element x of E as the pieces (P, Q, R, S) of its 24 big-endian bytes, x asserted equal to what they rebuild.
    limb0, head0, tail0 = pcs_limb(tabs, x, 0)
    limb1, head1, tail1 = pcs_limb(tabs, x, 64)
    limb2, head2, tail2 = pcs_limb(tabs, x, 128)
    assert limb0 + Y_TOWER * limb1 + Y_SQ * limb2 == x
    return head2 * GEN ** 16, tail2 + head1 * GEN ** 16, tail1 + head0 * GEN ** 16, tail0


def pcs_pair(tabs, el, cells, carry):
    # Elements 2 m and 2 m + 1, hinted into el[0..2], and the claim's cells 2 + 3 m to 4 + 3 m, `cells` being the
    # claim's buffer moved 3 m cells. carry[0] holds the low lane of cell 2 + 3 m and the S before it, and carry[1]
    # receives the same for the next pair.
    x = hint_witness("pcs_elem")
    el[GEN ** 0] = x
    p, q, r, s = pcs_element(tabs, x)
    x_next = hint_witness("pcs_elem")
    el[GEN] = x_next
    p_next, q_next, r_next, s_next = pcs_element(tabs, x_next)
    cells[GEN ** 2] = carry[GEN ** 0] + Y_TOWER * p
    cells[GEN ** 3] = q + Y_TOWER * r
    cells[GEN ** 4] = s + p_next + Y_TOWER * q_next
    carry[GEN] = r_next + Y_TOWER * s_next
    return


@inline
def pcs_claim_shape(n: Const):
    # What the hashes of a claim of n variables need: the elements' pairs, n's parity, g to the last claim cell, the
    # block pairs and tail of the Keccak-256 hashes and of SHAKE256, and what each adds to the last claim cell. The
    # claim is (11 + 3 n) // 2 + 1 cells, and the Keccak-256 input has the tag's two cells before them.
    last = const((11 + 3 * n) // 2)
    whole = const((122 + 24 * n) // 136)        # the whole blocks of the tag and the claim
    shake = const((90 + 24 * n) // 136)         # those of the claim
    # The byte after the claim is byte `off` of its last cell.
    off = const(10 - 8 * (n % 2))
    j = const(2 + last - 17 * whole // 2)
    shake_j = const(last - 17 * shake // 2)
    return GEN ** (n // 2 + 1), const(n % 2), GEN ** last, GEN ** (whole // 2), GEN ** (j + 9 * (whole % 2)), GEN ** (shake // 2), GEN ** (shake_j + 9 * (shake % 2)), const(2 ** (8 * off + 8)), const(2 ** (8 * off) + 2 ** (8 * off + 8)), const(31 * 2 ** (8 * off))


def pcs_odd_value(tabs, el_value, carry, at):
    # For odd n, the value is the element after the pairs: hinted into el_value, it completes the claim's last three
    # cells, at at[0], at[1] and at[2], from the carry the pairs left.
    x = hint_witness("pcs_elem")
    el_value[GEN ** 0] = x
    p, q, r, s = pcs_element(tabs, x)
    at[GEN ** 0] = carry[GEN ** 0] + Y_TOWER * p
    at[GEN] = q + Y_TOWER * r
    at[GEN ** 2] = s
    return


def pcs_ood_coordinate(tabs, c0, c1, c2, root_end, b):
    # Coordinate log(b) of the out-of-domain point: the last 24 bytes, big-endian, of the Keccak-256 of the OOD tag,
    # the version, n, the root and the byte log(b). c0, c1 and c2 are the input's first cells, root_end the root's last
    # five bytes.
    d = StackBuf(2)
    keccak([c0, c1], [c2, root_end + tabs[b] * GEN ** 40], d, len=PCS_OOD_LEN)
    l0, l1 = split_limbs(d[0])
    l2, l3 = split_limbs(d[1])
    return pcs_reverse(tabs, l3) + Y_TOWER * pcs_reverse(tabs, l2) + Y_SQ * pcs_reverse(tabs, l1)


def pcs_claim(nsel, tabs, point, oodp, out):
    # Reads a claim of n variables, nsel = GEN ** (n - PCS_MIN_VARIABLES), which the caller has checked:
    # log(nsel) < PCS_N_SIZES. `tabs` is the window table. Writes to `out`, PCS_CLAIM_REC cells: the root's five
    # lanes, ood, the value, the transcript seed (the five lanes of the claim's SHAKE256-320, two a cell) and the claim
    # hash's five lanes; the point's n coordinates to `point` and the out-of-domain point's to `oodp`.
    el = HeapBuf(PCS_ELEMS_CAP)
    # The claim tag, then the claim's cells, cell i its bytes 16 i to 16 i + 16.
    msg = HeapBuf(PCS_MSG_CELLS)
    msg[GEN ** 0] = PCS_CLAIM_TAG_0
    msg[GEN] = PCS_CLAIM_TAG_1
    cells = msg * GEN ** 2
    carry = HeapBuf(PCS_PAIRS_CAP + 1)
    assert log(nsel) < PCS_N_SIZES
    root = StackBuf(5)
    hint_witness(root, "pcs_root")
    # The root's bytes at its three alignments: lanes, the claim's (from byte 2) and the OOD input's (from byte 13).
    lo3 = StackBuf(5)
    hi5 = StackBuf(5)
    lo6 = StackBuf(5)
    hi2 = StackBuf(5)
    for i in unroll(0, 5):
        lane, a, b, c, d = pcs_lane(tabs, root[i])
        out[GEN ** i] = lane
        lo3[i] = a
        hi5[i] = b
        lo6[i] = c
        hi2[i] = d
    size = StackBuf(1)
    size[0] = nsel * GEN ** PCS_MIN_VARIABLES
    ng = size[0]
    n_value = tabs[ng]
    cells[GEN ** 0] = PCS_VERSION + n_value * GEN ** 8 + lo6[0] * GEN ** 16 + Y_TOWER * (hi2[0] + lo6[1] * GEN ** 16)
    cells[GEN] = hi2[1] + lo6[2] * GEN ** 16 + Y_TOWER * (hi2[2] + lo6[3] * GEN ** 16)
    carry[GEN ** 0] = hi2[3] + lo6[4] * GEN ** 16 + Y_TOWER * hi2[4]
    pairs_g, odd, end_g, kpairs_g, ksel, spairs_g, ssel, pad0, pad1, shake_pad = match(log(nsel), range(0, PCS_N_SIZES), lambda i: pcs_claim_shape(i + PCS_MIN_VARIABLES))
    assert log(pairs_g) < PCS_PAIRS_CAP + 1
    for m in mul_range(1, pairs_g):
        m2 = m * m
        pcs_pair(tabs, el * m2, cells * m2 * m, carry * m)
    # The claim's last three cells, at[2] the last one.
    last_carry = carry * pairs_g
    at = msg * end_g
    if odd == 1:
        pcs_odd_value(tabs, el * ng * GEN, last_carry, at)
    else:
        at[GEN ** 2] = last_carry[GEN ** 0]
    h01, h23, h45 = pcs_keccak(msg, kpairs_g, ksel, pad0, pad1)
    s01, s23, s45 = pcs_shake(cells, spairs_g, ssel, shake_pad)
    out[GEN ** 5] = el[GEN ** 0]
    out[GEN ** 6] = el[ng * GEN]
    s4, s5 = split_limbs(s45)
    out[GEN ** 7] = s01
    out[GEN ** 8] = s23
    out[GEN ** 9] = s4
    h0, h1 = split_limbs(h01)
    h2, h3 = split_limbs(h23)
    h4, h5 = split_limbs(h45)
    out[GEN ** 10] = h0
    out[GEN ** 11] = h1
    out[GEN ** 12] = h2
    out[GEN ** 13] = h3
    out[GEN ** 14] = h4
    c0 = PCS_OOD_HEAD + Y_TOWER * (n_value * GEN ** 32 + lo3[0] * GEN ** 40)
    c1 = hi5[0] + lo3[1] * GEN ** 40 + Y_TOWER * (hi5[1] + lo3[2] * GEN ** 40)
    c2 = hi5[2] + lo3[3] * GEN ** 40 + Y_TOWER * (hi5[3] + lo3[4] * GEN ** 40)
    root_end = hi5[4]
    for b in mul_range(1, ng):
        point[b] = el[b * GEN]
        oodp[b] = pcs_ood_coordinate(tabs, c0, c1, c2, root_end, b)
    return


def pcs_pack(lanes, cells, n_g):
    # cells[i] = the lanes 2 i and 2 i + 1 as one cell, for i < log(n_g).
    for i in mul_range(1, n_g):
        cells[i] = lanes[i * i] + Y_TOWER * lanes[i * i * GEN]
    return


@inline
def pcs_statement_shape(k: Const):
    # What the hashes of a statement of k claims need: g to its whole cells of hashes, k's parity, g to the last lane,
    # the block pairs and tail of its two Keccak-256 hashes, and what each adds to the cell after the whole cells: the
    # counter byte and 0x01, at byte 8 when the last lane is alone in that cell.
    half = const(5 * k // 2)
    whole = const((32 + 40 * k) // 136)
    off = const(8 * (k % 2))
    j = const(2 + half - 17 * whole // 2)
    return GEN ** half, const(k % 2), GEN ** (5 * k - 1), GEN ** (whole // 2), GEN ** (j + 9 * (whole % 2)), const(2 ** (8 * off + 8)), const(2 ** (8 * off) + 2 ** (8 * off + 8))


def pcs_statement(hl, slot, ksel):
    # The statement of k claims, ksel = g^(k - 1), from hl, the five lanes of each claim hash in order (K values): the
    # two Keccak-256 hashes of the statement tag, the 40 k bytes and a counter byte, its five lanes written to
    # slot[0..3] two a cell.
    assert log(ksel) < PCS_MAX_CLAIMS
    half_g, odd, lane_g, pairs_g, sel, pad0, pad1 = match(log(ksel), range(0, PCS_MAX_CLAIMS), lambda i: pcs_statement_shape(i + 1))
    # The tag, the whole cells of the hashes, then the last lane, alone in its cell when k is odd, else a zero cell.
    msg = HeapBuf(PCS_STMT_CELLS + 3)
    msg[GEN ** 0] = PCS_STATEMENT_TAG_0
    msg[GEN] = PCS_STATEMENT_TAG_1
    assert log(half_g) < PCS_STMT_CELLS + 1
    pcs_pack(hl, msg * GEN ** 2, half_g)
    tail = msg * half_g
    if odd == 1:
        tail[GEN ** 2] = hl[lane_g]
    else:
        tail[GEN ** 2] = 0
    d01, d23, d45 = pcs_keccak(msg, pairs_g, sel, pad0, pad1)
    l4, l5 = split_limbs(d45)
    slot[GEN ** 0] = d01
    slot[GEN] = d23
    slot[GEN ** 2] = l4
    return


# ============================== inner-proof verification ============================
# The phases of `verify_sub`, in the order it runs them. Each takes and returns the
# Fiat-Shamir state pair and the stream cursor, so the sequence is what binds them.


@inline
def gkr_combine(vals, lam):
    # The trees' claims batched by powers of the combiner, tree t at lam^t.
    claim = vals[N_GKR_TREES - 1]
    for i in unroll(1, N_GKR_TREES):
        claim = vals[N_GKR_TREES - 1 - i] + lam * claim
    return claim


@inline
def gkr_children(sp, cursor, evals, n: Const):
    # Every tree's n children, tree by tree, nothing waiting before them. Returns the
    # sponge, the rate left waiting (its last one to four scalars) and the cursor.
    rate = StackBuf(8)
    for i in unroll(0, N_GKR_TREES * n):
        if i % 4 == 0:
            if i != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        ev, cursor = fs_next(rate, i % 4, cursor)
        evals[i] = ev
    return sp, rate, cursor


@inline
def gkr_product_check(evals, lam, claim, n: Const):
    # The layer's sumcheck claim is the combined product of each tree's n children.
    combined = 0
    for i in unroll(0, N_GKR_TREES):
        tree = N_GKR_TREES - 1 - i  # Horner in lam, so the top tree lands last
        product = evals[n * tree]
        for j in unroll(1, n):
            product = product * evals[n * tree + j]
        combined = product + lam * combined
    assert claim == combined
    return


@inline
def gkr_round(sp, cur, claim, pt, npt, q: Const):
    # GKR round q from the point row `pt`: the prover sends every coefficient but c0, which
    # the round's pulled-out eq factor leaves fixed: c0 + r (c1 + ... + c4) == claim, r
    # being the previous point's coordinate pt[q]; the challenge goes to npt[q], npt being
    # where pt is in the next row, two cells on.
    rate = StackBuf(8)
    c1, cur = fs_next(rate, 0, cur)
    c2, cur = fs_next(rate, 1, cur)
    c3, cur = fs_next(rate, 2, cur)
    c4, cur = fs_next(rate, 3, cur)
    nsp, rk = squeeze(sp, rate, 4)
    c0 = claim + pt[GEN ** q] * (c1 + c2 + c3 + c4)
    npt[GEN ** q] = rk
    nclaim = c0 + rk * (c1 + rk * (c2 + rk * (c3 + rk * c4)))
    return nsp, cur, nclaim


def gkr_layers(layers, rounds, gkr_pts, n_four, rem_g, start_g, stream, odd: Const):
    # Radix-four layers 4m .. 4m + 3 a loop step, then the r = rem_g's log left.
    for x_m in mul_range(1, n_four):
        x4 = x_m ** 4
        gkr_layer(layers, rounds, gkr_pts, x_m, x4, start_g, stream, 0, odd)
        gkr_layer(layers, rounds, gkr_pts, x_m, x4 * GEN, start_g, stream, 1, odd)
        gkr_layer(layers, rounds, gkr_pts, x_m, x4 * GEN ** 2, start_g, stream, 2, odd)
        gkr_layer(layers, rounds, gkr_pts, x_m, x4 * GEN ** 3, start_g, stream, 3, odd)
    m4 = n_four ** 4
    done = match(log(rem_g), range(0, 4), lambda r: gkr_last_layers(layers, rounds, gkr_pts, n_four, m4, start_g, stream, r, odd))  # a match needs a target
    return 0


def gkr_last_layers(layers, rounds, gkr_pts, n_four, m4, start_g, stream, r: Const, odd: Const):
    for p in unroll(0, r):
        gkr_layer(layers, rounds, gkr_pts, n_four, m4 * GEN ** p, start_g, stream, p, odd)
    return 0


def gkr_layer(layers, rounds, gkr_pts, x_m, x_j, start_g, stream, par: Const, odd: Const):
    # Radix-four layer j = 4m + par (x_m = g^m, x_j = g^j) sits at binary layer 2j + 2 - odd,
    # its record's index, and runs 2j + 2 - odd rounds: 2 par rounds first, then m rounds of
    # eight, then the last one or two. It reads row j + 1 of the point triangle and fills row
    # j + 2, a row holding its point's coordinates from cell 0 and, at an odd length, a zero
    # cell more; so each step's eight rounds read the cells the previous layer's wrote.
    x_layer = x_j * x_j * start_g
    layer = layers * x_layer ** LAYER_SLOTS
    layer_cap = layer[GEN ** LAYER_FS]
    layer_rate = StackBuf(8)
    layer_sp, layer_lam = squeeze(layer_cap, layer_rate, 0)
    layer_cur = layer[GEN ** LAYER_CURSOR]
    layer_vals = StackBuf(N_GKR_TREES)
    for t in unroll(0, N_GKR_TREES):
        layer_vals[t] = layer[GEN ** (LAYER_VALS + t)]
    round_pos = layer[GEN ** LAYER_POS]
    point_row = gkr_pts * (x_j * GEN) ** MU_CAP
    nextrow = point_row * GEN ** MU_CAP
    # The steps' records: step i's keeps field k at rounds * g^(ROUND_SLOTS i + k), one product
    # away from the layer's head.
    head = rounds * round_pos
    hsp = layer_sp
    hcur = layer_cur
    hclaim = gkr_combine(layer_vals, layer_lam)
    for q in unroll(0, 2 * par):
        hsp, hcur, hclaim = gkr_round(hsp, hcur, hclaim, point_row, nextrow * GEN ** 2, q)
    fs_store(head, ROUND_FS, 1, hsp)
    head[GEN ** ROUND_CURSOR] = hcur
    head[GEN ** ROUND_CLAIM] = hclaim
    qrow = point_row * GEN ** (2 * par)
    nqrow = nextrow * GEN ** (2 * par + 2)
    for y in mul_range(1, x_m):
        rd = head * y ** ROUND_SLOTS
        y2 = y * y
        y4 = y2 * y2
        y8 = y4 * y4
        pt = qrow * y8
        npt = nqrow * y8
        sp = rd[GEN ** ROUND_FS]
        cur = rd[GEN ** ROUND_CURSOR]
        claim = rd[GEN ** ROUND_CLAIM]
        for q in unroll(0, 8):
            sp, cur, claim = gkr_round(sp, cur, claim, pt, npt, q)
        rd_next = rd * GEN ** ROUND_SLOTS
        fs_store(rd_next, ROUND_FS, 1, sp)
        rd_next[GEN ** ROUND_CURSOR] = cur
        rd_next[GEN ** ROUND_CLAIM] = claim
    # The last one or two rounds, their state kept in the frame.
    rd_last = head * x_m ** ROUND_SLOTS
    m2 = x_m * x_m
    m4 = m2 * m2
    m8 = m4 * m4
    tpt = qrow * m8
    ntpt = nqrow * m8
    tail_sp = rd_last[GEN ** ROUND_FS]
    tcur = rd_last[GEN ** ROUND_CURSOR]
    tclaim = rd_last[GEN ** ROUND_CLAIM]
    for q in unroll(0, 2 - odd):
        tail_sp, tcur, tclaim = gkr_round(tail_sp, tcur, tclaim, tpt, ntpt, q)
    if const(odd == 1):
        ntpt[GEN] = 0
    evals = StackBuf(4 * N_GKR_TREES)  # the four children of each tree, in tree order
    tail_sp, rate, tcur = gkr_children(tail_sp, tcur, evals, 4)
    gkr_product_check(evals, layer_lam, tclaim, 4)
    tail_sp, c0 = squeeze(tail_sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1)
    no_rate = StackBuf(8)
    tail_sp, c1 = squeeze(tail_sp, no_rate, 0)
    nextrow[GEN ** 0] = c0
    nextrow[GEN ** 1] = c1
    nxt = layer * GEN ** (2 * LAYER_SLOTS)
    fs_store(nxt, LAYER_FS, 1, tail_sp)
    nxt[GEN ** LAYER_CURSOR] = tcur
    for t in unroll(0, N_GKR_TREES):
        lo = evals[4 * t] + c0 * (evals[4 * t] + evals[4 * t + 1])
        hi = evals[4 * t + 2] + c0 * (evals[4 * t + 2] + evals[4 * t + 3])
        nxt[GEN ** (LAYER_VALS + t)] = lo + c1 * (lo + hi)
    nxt[GEN ** LAYER_POS] = round_pos * (x_m * GEN) ** ROUND_SLOTS
    return


def verify_bus_gkr(sp, cursor, g_bus_mu, zeta, stream):
    # ONE GKR grand product over the N_GKR_TREES trees (push, pull, then count), batched by powers of a combiner. Push and pull have
    # equal depth (matched blocks) and the count tree is padded with identity leaves
    # up to it (product unchanged), so a single sumcheck serves them all. Radix four
    # contracts two binary levels per layer, each batched by a fresh combiner. All the
    # trees reduce to the one shared point `zeta`, which this
    # fills, returning their leaf values with the walked Fiat-Shamir state and stream
    # cursor. The root-most layer, which has no rounds and finds the roots waiting in
    # the sponge, runs on its own: a binary layer for an odd depth, else a radix-four
    # one. It is never the last, the depth being at least BUS_MIN_MU (`verify_sub`).
    layers = HeapBuf((g_bus_mu * GEN ** 2) ** LAYER_SLOTS)
    # The round records and point rows a depth reaches, past L <= depth // 2 radix-four layers: layer
    # j's j // 4 + 1 records after one unused, and rows 0 to L + 1 of MU_CAP cells.
    gkr_sizes = HeapBuf(2 * COUNT_BITS)
    for depth in unroll(0, COUNT_BITS):
        gkr_sizes[GEN ** depth] = GEN ** (ROUND_SLOTS * (1 + depth // 2 + 2 * (depth // 8) * (depth // 8) + (depth // 2 % 4) * (depth // 8) - 2 * (depth // 8)))
        gkr_sizes[GEN ** (COUNT_BITS + depth)] = GEN ** ((depth // 2 + 2) * MU_CAP)
    assert log(g_bus_mu) < COUNT_BITS
    rounds = HeapBuf(gkr_sizes[g_bus_mu])
    gkr_pts = HeapBuf(gkr_sizes[g_bus_mu * GEN ** COUNT_BITS])
    rate = StackBuf(8)
    # Push and pull's one root, then the count's.
    vals = StackBuf(N_GKR_TREES)
    root, cursor = fs_next(rate, 0, cursor)
    vals[PUSH_SIDE] = root
    vals[PULL_SIDE] = root
    root_count, cursor = fs_next(rate, 1, cursor)
    vals[COUNT_SIDE] = root_count
    assert root_count != 0  # count-tree root nonzero: no read count self-cancels
    sp, lam = squeeze(sp, rate, 2)
    claim = gkr_combine(vals, lam)
    # Past the root-most layer, L = (depth - 1) // 2 radix-four layers: g^(L // 4) and
    # g^(L % 4); and g exactly when the depth is odd.
    depth_odd = HeapBuf(COUNT_BITS)
    depth_odd[GEN ** 0] = GEN ** 0
    four_bounds = HeapBuf(COUNT_BITS)
    four_rem = HeapBuf(COUNT_BITS)
    four_bounds[GEN ** 0] = GEN ** 0
    four_rem[GEN ** 0] = GEN ** 0
    for depth in unroll(1, COUNT_BITS):
        depth_odd[GEN ** depth] = GEN ** (depth % 2)
        four_bounds[GEN ** depth] = GEN ** ((depth - 1) // 8)
        four_rem[GEN ** depth] = GEN ** (((depth - 1) // 2) % 4)
    odd_g = depth_odd[g_bus_mu]
    nextrow = gkr_pts * GEN ** MU_CAP
    # The root-most layer's record: binary layer 1 for an odd depth, else 2.
    start_g = GEN ** 2 / odd_g
    nxt = layers * start_g ** LAYER_SLOTS
    if odd_g != 1:
        # The binary root layer: two children a tree, y one coordinate.
        evals = StackBuf(2 * N_GKR_TREES)
        sp, rate, cursor = gkr_children(sp, cursor, evals, 2)
        gkr_product_check(evals, lam, claim, 2)
        sp, c0 = squeeze(sp, rate, (2 * N_GKR_TREES + 3) % 4 + 1)
        nextrow[GEN ** 0] = c0
        nextrow[GEN ** 1] = 0
        fs_store(nxt, LAYER_FS, 1, sp)
        nxt[GEN ** LAYER_CURSOR] = cursor
        for t in unroll(0, N_GKR_TREES):
            nxt[GEN ** (LAYER_VALS + t)] = evals[2 * t] + c0 * (evals[2 * t] + evals[2 * t + 1])
        nxt[GEN ** LAYER_POS] = GEN ** ROUND_SLOTS
    else:
        # The radix-four root layer: four children a tree, y two coordinates.
        evals = StackBuf(4 * N_GKR_TREES)
        sp, rate, cursor = gkr_children(sp, cursor, evals, 4)
        gkr_product_check(evals, lam, claim, 4)
        sp, c0 = squeeze(sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1)
        no_rate = StackBuf(8)
        sp, c1 = squeeze(sp, no_rate, 0)
        nextrow[GEN ** 0] = c0
        nextrow[GEN ** 1] = c1
        fs_store(nxt, LAYER_FS, 1, sp)
        nxt[GEN ** LAYER_CURSOR] = cursor
        for t in unroll(0, N_GKR_TREES):
            lo = evals[4 * t] + c0 * (evals[4 * t] + evals[4 * t + 1])
            hi = evals[4 * t + 2] + c0 * (evals[4 * t + 2] + evals[4 * t + 3])
            nxt[GEN ** (LAYER_VALS + t)] = lo + c1 * (lo + hi)
        nxt[GEN ** LAYER_POS] = GEN ** ROUND_SLOTS
    # The radix-four layers past the root-most, four a step (gkr_layers).
    n_four = four_bounds[g_bus_mu]
    rem_g = four_rem[g_bus_mu]
    n_pairs = n_four ** 4 * rem_g
    done = match(log(odd_g), range(0, 2), lambda odd: gkr_layers(layers, rounds, gkr_pts, n_four, rem_g, start_g, stream, odd))  # a match needs a target
    last = layers * (n_pairs * n_pairs * start_g) ** LAYER_SLOTS  # binary layer g_bus_mu
    cursor = last[GEN ** LAYER_CURSOR]
    final_point_row = gkr_pts * (n_pairs * GEN) ** MU_CAP
    for xt in mul_range(1, g_bus_mu):
        zeta[xt] = final_point_row[xt]  # the ONE shared point
    leaves = HeapBuf(N_GKR_TREES)
    for t in unroll(0, N_GKR_TREES):
        leaves[GEN ** t] = last[GEN ** (LAYER_VALS + t)]
    return last[GEN ** LAYER_FS], cursor, leaves


def index_mle(zeta, n: Const):
    # The Index coordinate's MLE over the block's n = κ low coords:
    # prod_t (1 + zeta_t * (1 + g^(2^t))).
    v = GEN ** 0
    for t in unroll(0, n):
        if t == 0:
            v = 1 + zeta[GEN ** t] * INDEX_MLE_FACTORS[t]
        else:
            v *= 1 + zeta[GEN ** t] * INDEX_MLE_FACTORS[t]
    return v


@inline
def sel_eq_nibble(out, z, z1, width: Const):
    # The eq tables over coordinates z[0..t] for t < width, level t at 2^(t+1) - 2,
    # coordinate t being index bit t; z1 = 1 + z.
    levels = StackBuf(SEL_EQ_STRIDE)
    levels[0] = z1[GEN ** 0]
    levels[1] = z[GEN ** 0]
    for t in unroll(1, width):
        r = z[GEN ** t]
        r1 = z1[GEN ** t]
        for i in unroll(0, 2 ** t):
            levels[2 ** (t + 1) - 2 + i] = levels[2 ** t - 2 + i] * r1
            levels[2 ** (t + 1) - 2 + 2 ** t + i] = levels[2 ** t - 2 + i] * r
    for i in unroll(0, 2 ** (width + 1) - 2):
        out[GEN ** i] = levels[i]
    # padded to 8·width cells, so the tables of n coordinates fill [0, 8n)
    for i in unroll(2 ** (width + 1) - 2, 8 * width):
        out[GEN ** i] = 0
    return


@inline
def sel_g_nibble(out, gs, width: Const):
    # out[u] = prod_t gs[t]^(bit t of u) for u < 2^width.
    vals = StackBuf(16)
    vals[0] = 1
    vals[1] = gs[GEN ** 0]
    for t in unroll(1, width):
        g_t = gs[GEN ** t]
        for i in unroll(0, 2 ** t):
            vals[2 ** t + i] = vals[i] * g_t
    for i in unroll(0, 2 ** width):
        out[GEN ** i] = vals[i]
    # padded to 4·width cells, so the tables of n coordinates fill [0, 4n)
    for i in unroll(2 ** width, 4 * width):
        out[GEN ** i] = 0
    return


def sel_partial_nibble(eq_out, g_out, z, z1, gs, width: Const):
    if const(width != 0):
        sel_eq_nibble(eq_out, z, z1, width)
        sel_g_nibble(g_out, gs, width)
    return 0


def shared_selector_tables(eq_tab, g_tab, zeta_hi, zeta1_hi, gsq_hi, len_g):
    # Per nibble j of a selector run of length n = 4q + r (coordinates 4j..4j+3
    # past κ, the last nibble r wide), the eq tables over its low 1..4
    # coordinates and the g-powers of its indices' offset shares. The split of n
    # is advice, each bit pinned and the whole tied back to len_g.
    nb = StackBuf(6)
    hint_decompose_bits_exponent(nb, len_g, 6)
    for k in unroll(0, 6):
        b = nb[k]
        nb[k] = b * b
    r_g = (1 + nb[0] * (1 + GEN)) * (1 + nb[1] * (1 + GEN ** 2))
    q_g = GEN ** 0
    for k in unroll(2, 6):
        q_g *= 1 + nb[k] * (1 + GEN ** (2 ** (k - 2)))
    q4 = q_g ** 4
    assert q4 * r_g == len_g
    for xq in mul_range(1, q_g):
        x4 = xq ** 4
        x16 = x4 ** 4
        sel_eq_nibble(eq_tab * x16 * x16, zeta_hi * x4, zeta1_hi * x4, 4)
        sel_g_nibble(g_tab * x16, gsq_hi * x4, 4)
    q16 = q4 ** 4
    done = match(log(r_g), range(0, 4), lambda w: sel_partial_nibble(eq_tab * q16 * q16, g_tab * q16, zeta_hi * q4, zeta1_hi * q4, gsq_hi * q4, w))  # a match needs a target
    return


@inline
def assert_digit(d, width: Const):
    # d = g^u with u < 2^width: three cycles, no XOR.
    if const(width == 1):
        assert log(d) < 2
    if const(width == 2):
        assert log(d) < 4
    if const(width == 3):
        assert log(d) < 8
    if const(width == 4):
        assert log(d) < 16
    return


def block_selector_tab(digits, eq_tab, g_tab, n: Const):
    # block_selector off the shared tables: per nibble, a hinted g-power digit g^u,
    # range-checked below the nibble's table size, reads its eq factor and its share
    # of g^offset. The caller pins the shares' product to the certified offset, which
    # makes every digit the offset's own (a base-16 representation is unique).
    eq = GEN ** 0
    rebuilt = GEN ** 0
    for j in unroll(0, (n + 3) // 4):
        width = 4
        if const(j == n // 4):
            width = n - 4 * j
        d = digits[GEN ** j]
        assert_digit(d, width)
        if const(j == 0):
            eq = eq_tab[GEN ** (SEL_TAB_EQ_STRIDE * j + 2 ** width - 2) * d]
            rebuilt = g_tab[GEN ** (16 * j) * d]
        else:
            eq *= eq_tab[GEN ** (SEL_TAB_EQ_STRIDE * j + 2 ** width - 2) * d]
            rebuilt *= g_tab[GEN ** (16 * j) * d]
    return eq, rebuilt


def block_selector(sel_bits, zeta1_hi, idxc_hi, n: Const):
    # A bus block's eq over its n = mu - κ selector bits, the offset's bits above κ,
    # each boolean-pinned, and g^offset rebuilt from those bits alone (weights
    # g^(2^(κ+k)) = idxc_hi[k] + 1), which the caller pins to the certified offset.
    eq = GEN ** 0
    rebuilt = GEN ** 0
    for k in unroll(0, n):
        sbit = sel_bits[GEN ** k]
        sel_bits[GEN ** k] = sbit * sbit  # booleanity as a write-once pin
        if k == 0:
            eq = sbit + zeta1_hi[GEN ** k]  # eq over GF(2) is 1 + b + z
            rebuilt = 1 + sbit * idxc_hi[GEN ** k]
        else:
            eq *= sbit + zeta1_hi[GEN ** k]
            rebuilt *= 1 + sbit * idxc_hi[GEN ** k]
    return eq, rebuilt


def padding_weight(rows, zeta, tau: Const):
    # pad_n(zeta[..tau]) for n = rows <= 2^tau (doc lem:suffix). The advice is the bits
    # of n + (2^tau - 1): the complements of n's low bits, as the step reads them, then
    # n's bit tau, set only alone.
    word = rows + const(2 ** tau - 1)
    bits = StackBuf(N_COLUMN_LOGS)
    hint_decompose_bits(bits, word, tau + 1)
    pad = 1
    for k in unroll(0, tau):
        c = bits[k]
        bits[k] = c * c
        z = zeta[GEN ** k]
        pad = c * z + (c + z) * pad
    top = bits[tau]
    bits[tau] = top * top
    # tau is the least height holding n iff lead == 1 and rest != 0: n's highest
    # bit is tau - 1 with more below it, or n = 2^tau.
    if tau == 0:
        low = 0
        lead = 1
        rest = 1
    else:
        # The bits below bit tau - 1, by Horner from their high end: one constant, 2.
        below = 0
        for k in unroll(1, tau):
            below = below * 2 + bits[tau - 1 - k]
        low = below + bits[tau - 1] * (2 ** (tau - 1))
        lead = top + 1 + bits[tau - 1]
        rest = top + below + const(2 ** (tau - 1) - 1)
    assert low + top * (2 ** tau) == word
    assert top * (low + const(2 ** tau - 1)) == 0
    return (1 + top) * pad, lead, rest


def verify_tables(sp, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, claim_pool, chi, idxc_tab, gkr_leaves, bc_point, stream):
    # Settle the bus against the six tables, in four steps: certify each side's
    # leaf-cube tiling, decompose the sides' GKR leaf values over it, run the ONE
    # table sumcheck they all reduce to, and bind the public input. Pooled claims land
    # in claim_pool, the reduced point in `chi` and the bytecode sumcheck's in
    # `bc_point`; the batch's round count g^n, the bytecode value there (the deferred
    # claim) and the PI point come back.
    #
    # Bus-leaf packing offsets, for the selector certification. Each side's blocks
    # tile its leaf cube, block b at offset_b, and offsets accumulate as
    # g^offset = Π_{earlier} g^(2^κ). The hinted order is certified to be the
    # native one, as certify_placement does for the columns: descending κ, then
    # ascending block index, the guest's per-side block order being the native
    # verifier's (framework blocks, then each table's in table order). The
    # decompose below pins each block's selector bits against this offset, forcing
    # κ-alignment. Pull's blocks mirror push's and share zeta, so only push and
    # count need offsets (pull's slots go unread).
    rate = StackBuf(8)
    kb = StackBuf(N_TABLES + 2)  # kappa_base, in the frame
    kb[0] = 1
    for t in unroll(0, N_TABLES + 1):
        kb[1 + t] = dims_g[GEN ** t]
    # A block group, a run of a side's blocks sharing one kappa source, is consecutive
    # in its side's order, so a hinted order of the groups, certified strictly
    # descending in its rank key (descending κ, then ascending first index: a side's
    # blocks share one base, so the native ascending index), places every block.
    group_side_tab = g_squares * GEN ** SIDE_TAB_AT  # group -> its side (exponent_tables)
    rank_keys = g_squares * GEN ** RANK_KEYS_AT
    group_key = HeapBuf(N_BLOCK_GROUPS)
    group_size = HeapBuf(N_BLOCK_GROUPS)
    group_base = HeapBuf(N_BLOCK_GROUPS)
    group_order = HeapBuf(N_BLOCK_GROUPS)
    hint_witness(group_order[0:N_BLOCK_GROUPS], "block_group_order")
    block_off = StackBuf(N_BLOCKS)  # g^offset per push and count block
    for cert in unroll(0, 2):
        s = COUNT_SIDE * cert  # PUSH_SIDE (0), then COUNT_SIDE (2)
        for gi in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            b0 = BLOCK_GROUP_START[gi]
            kappa_g = kb[BLOCK_KAPPA_SRC[b0]] * GEN ** BLOCK_KAPPA_ADJ[b0]
            group_key[GEN ** gi] = rank_keys[kappa_g] * INV_GEN ** b0
            group_size[GEN ** gi] = g_squares[kappa_g] ** (BLOCK_GROUP_START[gi + 1] - b0)
        g_off = GEN ** 0
        for r in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            gi = group_order[GEN ** r]
            assert log(gi) < N_BLOCK_GROUPS  # a valid group...
            group_side_tab[gi] = s           # ...of THIS side
            key = group_key[gi]
            if r != SIDE_GROUP_START[s]:
                assert log(prev_key / key * INV_GEN) < RANK_KEY_BOUND
            # write-once: a repeat collides (g_off has grown since), so the side's
            # ranks name as many distinct groups of the side as it has, omitting none
            group_base[gi] = g_off
            g_off *= group_size[gi]
            prev_key = key
        for gi in unroll(SIDE_GROUP_START[s], SIDE_GROUP_START[s + 1]):
            b0 = BLOCK_GROUP_START[gi]
            step = g_squares[kb[BLOCK_KAPPA_SRC[b0]] * GEN ** BLOCK_KAPPA_ADJ[b0]]
            block_off[b0] = group_base[GEN ** gi]
            for b in unroll(b0 + 1, BLOCK_GROUP_START[gi + 1]):
                block_off[b] = block_off[b - 1] * step

    # ---- the leaf decomposition (claims pooled; bytecode Public DEFERRED) ----
    # Reconstruct Ṽ₀(ζ) per side and assert it equals the GKR leaf value. The
    # committed-coordinate values ride the stream (observed, pooled); Index
    # coordinates use the factored index MLE; and the program's whole share of a
    # bytecode leaf, its slots being aligned with the tuple, is ONE sum over the
    # slots of the stacked polynomial at ζ_lo, which rides the stream after the
    # framework values and a sumcheck reduces to one evaluation, the deferred claim
    # (doc sec:e2e-bc).
    #
    # Pull's blocks mirror push's (same kappas, same offsets, generator-asserted
    # pairing) and share zeta, so each pull block REUSES its push twin's eq_hi and
    # Index-MLE value instead of recomputing them; its column values are mostly
    # deduped pool reads (COORD_FRESH). The identity check against pull's own GKR
    # claim still binds everything.
    # Each table's padding rows: their weight on a claim at zeta[..tau], dispatched on
    # its hinted log height tau, which this certifies: the least holding its rows, or
    # its floor. A table is at most the stack, so tau has an arm.
    # Table t's selector run and its shared tables (below), sized before this function's first call.
    shared_len = StackBuf(N_TABLES)
    shared_eq = StackBuf(N_TABLES)
    shared_g = StackBuf(N_TABLES)
    for t in unroll(0, N_TABLES):
        shared_len[t] = g_bus_mu / kb[2 + t]
        assert log(shared_len[t]) < SIZE_BITS
        len1 = shared_len[t] * GEN
        shared_eq[t] = HeapBuf(len1 ** 8)
        shared_g[t] = HeapBuf(len1 ** 4)
    pad_weight = StackBuf(N_TABLES)
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        assert log(tau_g) < N_COLUMN_LOGS
        rows = table_rows[GEN ** t]
        pad_weight[t], lead, rest = match(log(tau_g), range(0, N_COLUMN_LOGS), lambda tau: padding_weight(rows, zeta, tau))
        if FLOORS[t] == 0:
            assert lead == 1
            assert rest != 0
        else:
            assert log(tau_g / GEN ** FLOORS[t]) < N_COLUMN_LOGS
            if tau_g != GEN ** FLOORS[t]:
                assert lead == 1
                assert rest != 0
    zeta1 = HeapBuf(g_bus_mu)  # 1 + zeta, so an eq factor 1 + b + z is one XOR
    zeta1_done = match(log(g_bus_mu), range(0, SIZE_BITS), lambda n: plus_one_run(zeta1, zeta, n))  # a match needs a target
    # A block sized by table t's tau (kappa source 2 + t, unadjusted) has
    # block_kappa = kappa_base[2 + t] = dims_g[t + 1] (verify_sub), so all of one
    # table's blocks walk the same selector run and read the same tables.
    # A run of n = 4q + r coordinates fills 32q eq cells and 16q g cells, then at
    # most 2^(r+1) - 2 and 2^r: 8(n + 1) and 4(n + 1) bound them.
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        shared_selector_tables(shared_eq[t], shared_g[t], zeta * tau_g, zeta1 * tau_g, g_squares * tau_g, shared_len[t])
    block_eq_hi = StackBuf(N_BLOCKS)         # every block's eq_hi, reused below
    block_index_mle = HeapBuf(N_BLOCKS)      # per push block with an Index coord
    # A framework coordinate's value at zeta, and a table coordinate's at the table
    # sumcheck's point (a pull one's less its push twin's), by coordinate index.
    coord_vals = StackBuf(N_COORDS)
    selector_sums = StackBuf(N_GKR_SIDES)    # per side, its blocks' eq_hi summed
    public_eqs = StackBuf(N_GKR_SIDES)       # per side, the eq_hi of its blocks with public slots
    for s in unroll(0, N_GKR_SIDES):
        selector_sum = 0
        public_eq = 0
        for b in unroll(SIDE_BLOCK_START[s], SIDE_BLOCK_START[s + 1]):
            block_has_public = 0
            kappa_g = kb[BLOCK_KAPPA_SRC[b]] * GEN ** BLOCK_KAPPA_ADJ[b]
            # Every certified log is under SIZE_BITS (log_mem below COUNT_BITS, a tau
            # below N_COLUMN_LOGS), so only an adjusted one needs bounding.
            if const(BLOCK_KAPPA_SRC[b] != 0):
                if const(BLOCK_KAPPA_ADJ[b] != 0):
                    assert log(kappa_g) < SIZE_BITS
            if s == PULL_SIDE:
                eq_hi = block_eq_hi[b - SIDE_BLOCK_START[PULL_SIDE]]
            else:
                # eq_hi over the ζ coords above κ against the selector bits, whose
                # run is mu_s − κ = g^mu_s / g^κ long. Selector bits = offset >> κ:
                # advice-decompose the offset and read it shifted by κ. Rebuilding
                # g^offset from those high bits alone (weights g^(2^(κ+k))) and
                # asserting it equals block_off_g pins the bits AND the κ-alignment
                # in one shot; the low κ bit cells are written but never read.
                shared = 0
                if const(BLOCK_KAPPA_SRC[b] // 2 != 0):
                    if const(BLOCK_KAPPA_ADJ[b] == 0):
                        shared = 1
                if const(shared == 1):
                    t = BLOCK_KAPPA_SRC[b] - 2
                    digits = HeapBuf(SEL_TAB_NIBBLES)
                    hint_decompose_digits_exponent(digits, block_off[b], SIZE_BITS, SEL_TAB_NIBBLES, 4, kb[2 + t])
                    len_g = shared_len[t]
                    tab_eq = shared_eq[t]
                    tab_g = shared_g[t]
                    eq_hi, goff = match(log(len_g), range(0, SIZE_BITS), lambda n: block_selector_tab(digits, tab_eq, tab_g, n))
                else:
                    sel_len_g = g_bus_mu / kappa_g  # g^(mu - κ)
                    assert log(sel_len_g) < SIZE_BITS
                    offset_bits = HeapBuf(GEN ** SIZE_BITS)
                    hint_decompose_bits_exponent(offset_bits, block_off[b], SIZE_BITS)
                    sel_bits = offset_bits * kappa_g
                    zeta1_hi = zeta1 * kappa_g
                    idxc_hi = idxc_tab * kappa_g
                    eq_hi, goff = match(log(sel_len_g), range(0, SIZE_BITS), lambda n: block_selector(sel_bits, zeta1_hi, idxc_hi, n))
                assert goff == block_off[b]  # bits == offset >> κ, κ-aligned
            selector_sum += eq_hi
            block_eq_hi[b] = eq_hi
            # A TABLE's block streams no value here: the table sumcheck settles its
            # fingerprint from that table's column evaluations. Only the framework
            # blocks (boundary, memory, bytecode) still decompose.
            if BLOCK_TABLE[b] == NO_TABLE:
                for i in unroll(0, BLOCK_COORD_COUNT[b]):
                    ci = BLOCK_COORD_OFF[b] + i  # a compile-time index, so `ci` costs nothing
                    if COORD_TYPE[ci] == COORD_KIND_CONST:
                        coord_vals[ci] = COORD_CONST[ci]
                    if COORD_TYPE[ci] == COORD_KIND_COL:
                        if COORD_FRESH[ci] == 1:
                            if COORD_FRESH_POS[ci] % 4 == 0:
                                if COORD_FRESH_POS[ci] != 0:
                                    sp = fs_perm(sp, rate, 4)
                                    rate = StackBuf(8)
                            coord_val, cursor = fs_next(rate, COORD_FRESH_POS[ci] % 4, cursor)
                            claim_pool[GEN ** COORD_CLAIM_SLOT[ci]] = coord_val
                        else:
                            coord_val = claim_pool[GEN ** COORD_CLAIM_SLOT[ci]]
                        coord_vals[ci] = coord_val
                    if COORD_TYPE[ci] == COORD_KIND_SCALED:
                        if COORD_FRESH[ci] == 1:
                            if COORD_FRESH_POS[ci] % 4 == 0:
                                if COORD_FRESH_POS[ci] != 0:
                                    sp = fs_perm(sp, rate, 4)
                                    rate = StackBuf(8)
                            rawv, cursor = fs_next(rate, COORD_FRESH_POS[ci] % 4, cursor)
                            claim_pool[GEN ** COORD_CLAIM_SLOT[ci]] = rawv
                        else:
                            rawv = claim_pool[GEN ** COORD_CLAIM_SLOT[ci]]
                        coord_vals[ci] = COORD_CONST[ci] * rawv
                    if COORD_TYPE[ci] == COORD_KIND_INDEX:
                        if s == PULL_SIDE:
                            coord_vals[ci] = block_index_mle[GEN ** (b - SIDE_BLOCK_START[PULL_SIDE])]
                        else:
                            coord_val = match(log(kappa_g), range(0, SIZE_BITS), lambda n: index_mle(zeta, n))
                            coord_vals[ci] = coord_val
                            if s == PUSH_SIDE:
                                block_index_mle[GEN ** b] = coord_val
                    if COORD_TYPE[ci] == COORD_KIND_PUBLIC:
                        # The public slots carry no value of their own here: their
                        # weighted sum IS bc_share, added once per block below
                        # (push and pull share zeta, so both get the same one).
                        coord_vals[ci] = 0
                        block_has_public = 1
                if const(block_has_public == 1):
                    public_eq += eq_hi
        selector_sums[s] = selector_sum
        public_eqs[s] = public_eq

    # ---- the bytecode's share (verifier::bus) ----
    # S = sum_x fp_w[x] P(ζ_lo, x) over the stacked bytecode P's slots x, after the
    # framework values, then a sumcheck over x, low bit first, of degree two: each
    # round sends c0 and c2, and the first round's two join S in the rate.
    bc_msg = StackBuf(3)  # S, then the first round's c0 and c2
    for j in unroll(0, 3):
        if const((N_FRESH + j) % 4 == 0):
            sp = fs_perm(sp, rate, 4)
            rate = StackBuf(8)
        bc_word, cursor = fs_next(rate, (N_FRESH + j) % 4, cursor)
        bc_msg[j] = bc_word
    bc_share = bc_msg[0]
    sp, bc_r = squeeze(sp, rate, (N_FRESH + 2) % 4 + 1)
    bc_point[GEN ** 0] = bc_r
    bc_claim = bc_msg[1] + bc_r * (bc_share + (1 + bc_r) * bc_msg[2])
    bfs0 = fs_ptr(sp)
    for x in unroll(1, N_TUPLE_BITS):
        bfs0, cursor, bc_claim, bc_r = plain_round(bfs0, cursor, bc_claim)
        bc_point[GEN ** x] = bc_r
    # It ends on fp_w's multilinear at bc_point times P(ζ_lo, bc_point), the value read
    # next, which the deferred claim pins. fp_w folds a round at a time: round j's
    # 2^(3 - j) values from offset N_TUPLE_SLOTS - 2^(4 - j).
    sp = bfs0
    rate = StackBuf(8)
    bc_value, cursor = fs_next(rate, 0, cursor)
    w_fold = StackBuf(N_TUPLE_SLOTS - 1)
    r0 = bc_point[GEN ** 0]
    for i in unroll(0, N_TUPLE_SLOTS // 2):
        w_lo = fp_w[GEN ** (2 * i)]
        w_fold[i] = w_lo + r0 * (w_lo + fp_w[GEN ** (2 * i + 1)])
    for j in unroll(1, N_TUPLE_BITS):
        rj = bc_point[GEN ** j]
        for i in unroll(0, 2 ** (N_TUPLE_BITS - 1 - j)):
            w_lo = w_fold[N_TUPLE_SLOTS - 2 ** (N_TUPLE_BITS + 1 - j) + 2 * i]
            w_hi = w_fold[N_TUPLE_SLOTS - 2 ** (N_TUPLE_BITS + 1 - j) + 2 * i + 1]
            w_fold[N_TUPLE_SLOTS - 2 ** (N_TUPLE_BITS - j) + i] = w_lo + rj * (w_lo + w_hi)
    assert bc_claim == w_fold[N_TUPLE_SLOTS - 2] * bc_value

    # ---- the sides' framework decomposition ----
    # Per side, what its tables' blocks owe: its GKR leaf value less the framework
    # blocks' fingerprints and the padding mass. DERIVED, not read: a transmitted
    # total would be a free value in its own check. The table sumcheck's target pins
    # it below. Pull's padding is push's (same blocks, same padding tuples), and the
    # count side weighs its counts alone, at beta = 0.
    bus_table_total = StackBuf(N_GKR_SIDES)
    beta_1 = beta + 1
    for s in unroll(0, N_GKR_SIDES):
        acc = 0
        for b in unroll(SIDE_BLOCK_START[s], SIDE_BLOCK_START[s + 1]):
            if BLOCK_TABLE[b] == NO_TABLE:
                inner_sum = 0
                for i in unroll(0, BLOCK_COORD_COUNT[b]):
                    ci = BLOCK_COORD_OFF[b] + i
                    if const(COORD_TYPE[ci] != COORD_KIND_PUBLIC):
                        if s == COUNT_SIDE:
                            inner_sum += coord_vals[ci]
                        else:
                            inner_sum += fp_w[GEN ** i] * coord_vals[ci]
                if s == COUNT_SIDE:
                    acc += block_eq_hi[b] * inner_sum
                else:
                    acc += block_eq_hi[b] * (beta + inner_sum)
        if const(s != COUNT_SIDE):
            acc += public_eqs[s] * bc_share
        # The table sumcheck sums a table block's form phi over every row, padding
        # rows included, whose leaves are 1 instead: the difference, (1 - phi(p_j))
        # times the table's pad_weight, is public and joins the padding mass.
        if s == PULL_SIDE:
            acc += push_padding
        else:
            padding_sum = 0
            for t in unroll(0, N_TABLES):
                table_sum = 0
                for b in unroll(SIDE_BLOCK_START[s], SIDE_BLOCK_START[s + 1]):
                    if BLOCK_TABLE[b] == t:
                        if s == COUNT_SIDE:
                            coeff = 1
                        else:
                            coeff = beta_1
                        for i in unroll(0, BLOCK_COORD_COUNT[b]):
                            ci = BLOCK_COORD_OFF[b] + i
                            if const(COORD_PADDING[ci] != 0):
                                if s == COUNT_SIDE:
                                    coeff += COORD_PADDING[ci]
                                else:
                                    coeff += fp_w[GEN ** i] * COORD_PADDING[ci]
                        table_sum += block_eq_hi[b] * coeff
                padding_sum += pad_weight[t] * table_sum
            acc += padding_sum
            if s == PUSH_SIDE:
                push_padding = padding_sum
        acc += 1 + selector_sums[s]
        bus_table_total[s] = acc + gkr_leaves[GEN ** s]
    claim_idx = N_BUS_CLAIMS  # the table and public-input claims follow the deduped bus claims

    # ---- ONE table sumcheck for all six tables ----
    # Mirrors crates/verifier's table_sumcheck. zc_xi ONCE, each table folding its own
    # identities with a DISJOINT range of its powers (ETA_OFFSET[t]); one shared
    # point zeta (the bus GKR's); n = max_t tau_t rounds. Rounds bind the HIGHEST
    # variable first, so a 2^tau table sits out the first n - tau and joins carrying
    # the challenges it sat out, weighing cprod[n - tau] * peq[tau] where peq[tau] =
    # eq(zeta[..tau], chi[..tau]); the zc_xi-powers are inside constraint_eval.
    #
    # g^n is hinted, then pinned exactly: the range-checked division slacks force it
    # to dominate every certified tau and the product identity forces it to BE one.
    g_zc_n = hint_witness("zc_tau_max")
    zc_is_a_tau = 1
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        assert log(g_zc_n / tau_g) < COUNT_BITS
        zc_is_a_tau *= g_zc_n + tau_g
    assert zc_is_a_tau == 0
    # n <= mu, the `Error::Truncated` of constraints.rs. Every table pushes at
    # kappa = tau, so it holds structurally, but zc_peq below reads zeta[..n] and
    # zeta only holds mu coords: unwritten heap there is prover-chosen.
    assert log(g_bus_mu / g_zc_n) < COUNT_BITS
    # xi, the bytecode value waiting.
    sp, zc_xi = squeeze(sp, rate, 1)
    zc_xi_pows = StackBuf(N_ETA_POWS)
    zc_xi_pows[0] = 1
    for k in unroll(1, N_ETA_POWS):
        zc_xi_pows[k] = zc_xi_pows[k - 1] * zc_xi
    # The eq point is the bus GKR's zeta, NOT a fresh one, which is what lets the
    # batch settle the bus forms alongside the constraints. It is also why no target
    # is read: what the three sides' tables owe, each in its own shared power of
    # zc_xi, IS the sum the batch must reach, and zc_xi is squeezed after those
    # totals are fixed, so hitting one number forces all three side equations.
    bus_target = 0
    for sd in unroll(0, N_GKR_SIDES):
        bus_target += zc_xi_pows[ETA_FORM_BASE + sd] * bus_table_total[sd]
    # n vanilla sumcheck rounds: the round polynomial arrives whole, so a round is
    # `h(0) + h(1) == claim` and a fold, with no eq to reapply. The tables still
    # waiting ride inside h, so nothing here is indexed by height; the heights enter
    # only the per-table weights below.
    # Sized at their cap, n <= mu <= SIZE_BITS, so that they are reserved before the first call.
    zc_rounds = HeapBuf((SIZE_BITS + 1) * ROUND_SLOTS)
    zc_cprod = HeapBuf(SIZE_BITS + 1)  # the challenges bound so far, multiplied
    fs_store(zc_rounds, ROUND_FS, 1, sp)
    zc_rounds[GEN ** ROUND_CURSOR] = cursor
    zc_rounds[GEN ** ROUND_CLAIM] = bus_target
    zc_cprod[GEN ** 0] = 1
    zc_rk = HeapBuf(SIZE_BITS)  # round j's challenge, as chi holds at most SIZE_BITS
    for xk in mul_range(1, g_zc_n):
        rd = zc_rounds * xk ** ROUND_SLOTS
        ncur, nclaim, rk = sumcheck_round4(rd, rd[GEN ** ROUND_CURSOR], rd[GEN ** ROUND_CLAIM])
        zc_rk[xk] = rk
        nxt = rd * GEN ** ROUND_SLOTS
        nxt[GEN ** ROUND_CURSOR] = ncur
        nxt[GEN ** ROUND_CLAIM] = nclaim
        # cprod is the weight of a table that joins here; peq below is the rest
        zc_cprod[xk * GEN] = zc_cprod[xk] * rk
    zc_last = zc_rounds * g_zc_n ** ROUND_SLOTS
    sp = zc_last[GEN ** ROUND_FS]
    rate = StackBuf(8)
    cursor = zc_last[GEN ** ROUND_CURSOR]
    claim = zc_last[GEN ** ROUND_CLAIM]
    # peq[g^tau] = eq(zeta[..tau], chi[..tau]), as a prefix chain.
    zc_peq = HeapBuf(SIZE_BITS + 1)
    # chi[i]: the variable round n - 1 - i binds, written in the order chi is read
    eq_prefix_chain_rev(zc_peq, chi, zc_rk, zeta1, g_zc_n)
    # Per table: every committed column's evaluation (pooled), its AIR constraint
    # at its own reduced point chi[..tau_t], weighted into the batch's final claim.
    air_acc = 0
    # The column evaluations stay where the stream holds them, N_COL_EVALS
    # consecutive words that fs_next bound: the pool's slots from N_BUS_CLAIMS on are
    # read there rather than copied.
    col_eval_words = cursor
    for t in unroll(0, N_TABLES):
        tau_g = kb[2 + t]
        col_evals = StackBuf(TABLE_COLS_CAP)
        for pos in unroll(TABLE_COL_BASE[t], TABLE_COL_BASE[t] + TABLE_WIDTHS[t]):
            if pos % 4 == 0:
                if pos != 0:
                    sp = fs_perm(sp, rate, 4)
                    rate = StackBuf(8)
            e, cursor = fs_next(rate, pos % 4, cursor)
            col_evals[pos - TABLE_COL_BASE[t]] = e
            claim_idx += 1
        # The table's AIR constraint at the final point (col_evals is indexed by
        # local column index; the formulas mirror tables.rs Table::constraint). Every
        # value relation rides the bus as a degree-2 coordinate, so only JUMP's
        # is-nonzero indicator has identities of its own.
        constraint_eval = 0
        if t == TABLE_JUMP:
            # `b = c*w` and `c*(b+1) = 0`. The condition is K-valued, its memory read
            # carrying literal zeros above the low limb, so both identities are
            # single-lane (tables.rs JumpTable::constraint). Local columns: v_cond at 5, w at
            # 12, the indicator b at 13.
            c = col_evals[5]
            b = col_evals[13]
            constraint_eval = zc_xi_pows[ETA_OFFSET[t] + 0] * (b + c * col_evals[12])
            constraint_eval += zc_xi_pows[ETA_OFFSET[t] + 1] * (c * (b + 1))
        # The table's bus coordinates, evaluated at the SAME column evaluations, each
        # the sum of its terms over this table's column evaluations (a product term, an
        # address or an arithmetic result, is degree 2, which the batch's round
        # polynomial already allows); a pull coordinate as its difference from its push
        # twin's, where the two differ. This is what replaces opening those columns at ζ.
        for b in unroll(0, N_BLOCKS):
            if BLOCK_TABLE[b] == t:
                for i in unroll(0, BLOCK_COORD_COUNT[b]):
                    ci = BLOCK_COORD_OFF[b] + i  # a compile-time index, so `ci` costs nothing
                    if const(BLOCK_SIDE[b] == PULL_SIDE):
                        n_terms = COORD_DIFF_COUNT[ci]
                        first = COORD_DIFF_OFF[ci]
                    else:
                        n_terms = COORD_TERM_COUNT[ci]
                        first = COORD_TERM_OFF[ci]
                    if const(n_terms != 0):
                        cv = 0
                        for j in unroll(0, n_terms):
                            tj = first + j
                            if TERM_TYPE[tj] == COORD_KIND_CONST:
                                cv += TERM_CONST[tj]
                            if TERM_TYPE[tj] == COORD_KIND_COL:
                                cv += col_evals[TERM_COL_A[tj]]
                            if TERM_TYPE[tj] == COORD_KIND_SCALED:
                                cv += TERM_CONST[tj] * col_evals[TERM_COL_A[tj]]
                            if TERM_TYPE[tj] == COORD_KIND_PROD:
                                cv += TERM_CONST[tj] * (col_evals[TERM_COL_A[tj]] * col_evals[TERM_COL_B[tj]])
                        coord_vals[ci] = cv
        # Its forms, one a side: Σ_b eq_hi(b) · (β + Σ_i w(i) · coord_i). A pull
        # block shares its push twin's eq_hi, so a pull form is push's plus the
        # coordinates where the two differ.
        for sd in unroll(0, N_GKR_SIDES):
            form = 0
            for b in unroll(SIDE_BLOCK_START[sd], SIDE_BLOCK_START[sd + 1]):
                if BLOCK_TABLE[b] == t:
                    inner = 0
                    for i in unroll(0, BLOCK_COORD_COUNT[b]):
                        ci = BLOCK_COORD_OFF[b] + i
                        if const(sd == PULL_SIDE):
                            n_terms = COORD_DIFF_COUNT[ci]
                        else:
                            n_terms = COORD_TERM_COUNT[ci]
                        if const(n_terms != 0):
                            if sd == COUNT_SIDE:
                                inner += coord_vals[ci]
                            else:
                                inner += fp_w[GEN ** i] * coord_vals[ci]
                    if sd == PUSH_SIDE:
                        form += block_eq_hi[b] * (beta + inner)
                    else:
                        form += block_eq_hi[b] * inner
            if const(sd == PUSH_SIDE):
                push_form = form
            if const(sd == PULL_SIDE):
                form = push_form + form
            constraint_eval += zc_xi_pows[ETA_FORM_BASE + sd] * form
        air_acc += zc_cprod[g_zc_n / tau_g] * zc_peq[tau_g] * constraint_eval  # cprod[n - tau] * peq[tau]
    assert air_acc == claim

    # ---- public-input binding claim: one per MEM limb, read off no stream ----
    # The VM's bind_pi_claim claims each committed MEM limb at [rm, 0..] equals
    # that limb's line through the public words, lo_0 + rm*(lo_0 + lo_1) and so
    # on, which the statement alone determines. split_limbs binds each word's
    # two limbs, and the public words' top limbs are zero, as is the top limb's line
    # (doc sec:e2e-pi).
    sp, rm = squeeze(sp, rate, (N_COL_EVALS + 3) % 4 + 1)
    lo_0, hi_0 = split_limbs(pi_0)
    lo_1, hi_1 = split_limbs(pi_1)
    claim_pool[GEN ** claim_idx] = lo_0 + rm * (lo_0 + lo_1)
    claim_idx += 1
    claim_pool[GEN ** claim_idx] = hi_0 + rm * (hi_0 + hi_1)
    claim_idx += 1
    claim_pool[GEN ** claim_idx] = 0
    claim_idx += 1
    return fs_ptr(sp), cursor, g_zc_n, bc_value, rm, col_eval_words


@inline
def carry_step(c0, c1, n0, n1, e_t, u_t, v_t, t: Const):
    # Extend every t-bit prefix p of r by bit t of r, to p and p + 2^t: c0[p], c1[p]
    # weigh the carry 0 and 1 into bit t, and e_t, u_t, v_t are bit t's weights for
    # (x, y) equal, (1, 0) and (0, 1). The zero prefix never carries.
    for p in unroll(0, 2 ** t):
        if p == 0:
            n0[0] = c0[0] * e_t
            n0[2 ** t] = c0[0] * u_t
            n1[2 ** t] = c0[0] * v_t
        else:
            n0[p] = c0[p] * e_t + c1[p] * u_t
            n1[p] = c1[p] * v_t
            n0[p + 2 ** t] = c0[p] * u_t
            n1[p + 2 ** t] = c0[p] * v_t + c1[p] * e_t
    return


@inline
def carry_wrap(c0, c1, out, e_t, s_t, t: Const):
    # carry_step's last bit, the carry out dropped: u_t + v_t = s_t weighs it either way.
    for p in unroll(0, 2 ** t):
        if p == 0:
            out[0] = c0[0] * e_t
            out[2 ** t] = c0[0] * s_t
        else:
            out[p] = c0[p] * e_t + c1[p] * s_t
            out[p + 2 ** t] = c0[p] * s_t + c1[p] * e_t
    return


@inline
def keccak_shifts_eq(a, b, shifts):
    # shifts[r] for every used r: the multilinear extension of "x = y + r mod 64" at
    # (a, b), a ripple of the carry over the six bits. Split r = rl + 8 rh: the low
    # three bits leave a carry c into the high three, which then add rh + c, so
    # shifts[r] = L0[rl] H[rh] + L1[rl] H[rh + 1] over tables of eight.
    w_eq = StackBuf(KECCAK_Z_BITS)
    w_sum = StackBuf(KECCAK_Z_BITS)
    w_up = StackBuf(KECCAK_Z_BITS)
    w_down = StackBuf(KECCAK_Z_BITS)
    # Bits 0 and 3 start the two tables: their weights are the first level itself.
    lo0 = StackBuf(2)
    lo1 = StackBuf(2)
    hi0 = StackBuf(2)
    hi1 = StackBuf(2)
    # As products, (1 + a)(1 + b) + ab, a(1 + b) and (1 + a)b, trading XORs for MULs;
    # b's 1 + b_t is the local sumcheck's, already in the frame.
    for t in unroll(0, KECCAK_Z_BITS):
        a_t = a[GEN ** t]
        b_t = b[GEN ** t]
        a_t1 = 1 + a_t
        b_t1 = 1 + b_t
        if t == 0:
            lo0[0] = a_t1 * b_t1 + a_t * b_t
            lo0[1] = a_t * b_t1
            lo1[1] = a_t1 * b_t
        elif t == 3:
            hi0[0] = a_t1 * b_t1 + a_t * b_t
            hi0[1] = a_t * b_t1
            hi1[1] = a_t1 * b_t
        elif const(t + 1 == KECCAK_Z_BITS):
            w_eq[t] = a_t1 * b_t1 + a_t * b_t
            w_sum[t] = a_t + b_t
        else:
            w_eq[t] = a_t1 * b_t1 + a_t * b_t
            w_up[t] = a_t * b_t1
            w_down[t] = a_t1 * b_t
    mid0 = StackBuf(4)
    mid1 = StackBuf(4)
    carry_step(lo0, lo1, mid0, mid1, w_eq[1], w_up[1], w_down[1], 1)
    low0 = StackBuf(8)
    low1 = StackBuf(8)
    carry_step(mid0, mid1, low0, low1, w_eq[2], w_up[2], w_down[2], 2)
    hmid0 = StackBuf(4)
    hmid1 = StackBuf(4)
    carry_step(hi0, hi1, hmid0, hmid1, w_eq[4], w_up[4], w_down[4], 1)
    high = StackBuf(8)
    carry_wrap(hmid0, hmid1, high, w_eq[5], w_sum[5], 2)
    for r in unroll(0, 64):
        if KECCAK_SHIFT_USED[r] == 1:
            if r % 8 == 0:
                shifts[r] = low0[0] * high[r // 8]
            else:
                shifts[r] = low0[r % 8] * high[r // 8] + low1[r % 8] * high[(r // 8 + 1) % 8]
    return


@inline
def fold_node(src, dst, a_t, a_t1, p: Const, b: Const, t: Const):
    # x0 + a (x0 + x1) as (1 + a) x0 + a x1: a MUL for an XOR, the scarcer row.
    n = 2 ** (KECCAK_Z_BITS - t)
    for k in unroll(0, n // 2):
        x0 = src[p * n + (2 * k + (n - 1) * b) % n]
        x1 = src[p * n + (2 * k + 1 + (n - 1) * b) % n]
        dst[(p + 2 ** t * b) * (n // 2) + k] = a_t1 * x0 + a_t * x1
    return


@inline
def fold_shifts(src, dst, a_t, t: Const):
    # One level of sum_w eq(a, w) V[w - r] for every used r at once, LSB first: node
    # p of depth t is the vector for the residue p of r mod 2^t, 2^(6 - t) cells at
    # p 2^(6 - t). Folding bit t splits it by bit t of r, b: V[w - r] pairs the
    # parent's cells 2k - b and 2k + 1 - b.
    a_t1 = 1 + a_t
    for p in unroll(0, 2 ** t):
        for b in unroll(0, 2):
            if const(t + 1 == KECCAK_Z_BITS):
                if KECCAK_SHIFT_USED[p + 2 ** t * b] == 1:
                    fold_node(src, dst, a_t, a_t1, p, b, t)
            else:
                fold_node(src, dst, a_t, a_t1, p, b, t)
    return


@inline
def keccak_form(lanes, shifts, f_lanes, f_off: Const):
    # <L^T(E), f> for theta, rho, pi's transpose L^T, on weights that factor as lane
    # times slice: E = lanes (x) eZ and f = f_lanes (x) fZ, the slices entering only
    # through shifts[r] = sum_z fZ[z] eZ[(z + r) % 64]. f_lanes are frame cells from
    # f_off.
    total = 0
    column = StackBuf(5)
    column_next = StackBuf(5)
    f_column = StackBuf(5)
    for x in unroll(0, 5):
        acc = 0
        acc_next = 0
        f_acc = 0
        for y in unroll(0, 5):
            lane_weight = lanes[GEN ** KECCAK_PI[x + 5 * y]]
            moved = lane_weight * shifts[KECCAK_RHO[x + 5 * y]]
            f_weight = f_lanes[f_off + x + 5 * y]
            total += f_weight * moved
            acc += moved
            acc_next += lane_weight * shifts[(KECCAK_RHO[x + 5 * y] + 1) % 64]
            f_acc += f_weight
        column[x] = acc
        column_next[x] = acc_next
        f_column[x] = f_acc
    for x in unroll(0, 5):
        total += f_column[x] * (column[(x + 1) % 5] + column_next[(x + 4) % 5])
    return total


@inline
def slice_weight(slices, top, top1, z: Const):
    # eq(local, z) from the five-coordinate tree `slices` and the top coordinate.
    if const(z // 32 == 1):
        w = slices[2 ** (KECCAK_Z_BITS - 1) - 2 + z % 32] * top
    else:
        w = slices[2 ** (KECCAK_Z_BITS - 1) - 2 + z % 32] * top1
    return w


@inline
def owin_total(total, words, lanes, off: Const, runs, unit: Const):
    # total plus the output windows' weight (verifier::keccak::output_weights): each window's word weight in `words`
    # times its SCALE and its run of bits runs[END / unit] + runs[FROM / unit], summed per lane and weighed by the lane's
    # lanes[off + lane].
    for lane in unroll(0, KECCAK_LANES):
        used = 0
        win = 0
        for k in unroll(0, len(KECCAK_OWIN_WORD)):
            if const(KECCAK_OWIN_LANE[k] == lane):
                used = 1
                win += (words[GEN ** KECCAK_OWIN_WORD[k]] * KECCAK_OWIN_SCALE[k]) * (runs[KECCAK_OWIN_END[k] // unit] + runs[KECCAK_OWIN_FROM[k] // unit])
        if const(used == 1):
            total += lanes[off + lane] * win
    return total


def keccak_layer(sp, p0, p1, cursor, y_g, step_g, rem_g, claim, out, iota, stream, first: Const):
    # One layer (verifier::keccak::verify_layer): the claim on the states after
    # a round becomes one on the states before it. A claim's position weights are
    # never written out: they are the transpose of the linear layer applied to a
    # lane table times the eq table of six slice coordinates, which is all the
    # record keeps, and what `keccak_form` evaluates them from.
    # The first layer starts with the committed outputs' value waiting in the sponge, its
    # two rate cells p0 and p1.
    rate = StackBuf(8)
    if first == 1:
        rate[0] = p0
        rate[1] = p1
    # Each product coefficient's reader, a straight line of sums over the instance weights.
    readers = StackBuf(KECCAK_PROJ_CELLS)
    for i in unroll(0, KECCAK_PACK):
        readers[i] = claim[GEN ** (KC_MU + i)]
    for t in unroll(0, len(KECCAK_PROJ_A)):
        readers[KECCAK_PACK + t] = readers[KECCAK_PROJ_A[t]] + readers[KECCAK_PROJ_B[t]]
    # The product polynomial carries the claim.
    product = StackBuf(KECCAK_PROD_BITS)
    projected = 0
    for pos in unroll(first, first + KECCAK_PROD_BITS):
        # fs_next, the word read straight into its cell, k = pos - first.
        product[pos - first] = cursor[GEN ** (pos - first)]
        coefficient = product[pos - first]
        if pos % 4 == 0:
            if pos != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        fs_pack(rate, pos % 4, coefficient, DS_OBSERVE)
        projected += readers[KECCAK_PROJ_OUT[pos - first]] * coefficient
    cursor = cursor * GEN ** KECCAK_PROD_BITS
    assert projected + iota * claim[GEN ** KC_KAPPA] == claim[GEN ** KC_VALUE]
    # At a random point a pack is one field element.
    sp, s_t = squeeze(sp, rate, (first + KECCAK_PROD_BITS + 3) % 4 + 1)
    # The point generates E (verifier::keccak::layer_point).
    s = (s_t * s_t + s_t + KECCAK_POINT_OFFSET) * Y_INV
    # mu[i] = emb_i(s), each embedding a product of small irreducible factors.
    s_powers = StackBuf(KECCAK_FAC_DEG)
    s_powers[0] = 1
    s_powers[1] = s
    for b in unroll(2, KECCAK_FAC_DEG):
        s_powers[b] = s_powers[b - 1] * s
    factors = StackBuf(KECCAK_EMB_CELLS)
    for f in unroll(0, KECCAK_FAC_N):
        acc = 0
        for t in unroll(KECCAK_FAC_START[f], KECCAK_FAC_START[f + 1]):
            acc += s_powers[KECCAK_FAC_IDX[t]]
        factors[f] = acc
    for t in unroll(0, len(KECCAK_EMB_A)):
        factors[KECCAK_FAC_N + t] = factors[KECCAK_EMB_A[t]] * factors[KECCAK_EMB_B[t]]
    kappa = 0  # the sum of the weights
    for i in unroll(0, KECCAK_PACK):
        out[GEN ** (KC_MU + i)] = factors[KECCAK_EMB_OUT[i]]
        kappa += factors[KECCAK_EMB_OUT[i]]
    out[GEN ** KC_KAPPA] = kappa
    value = product[KECCAK_PROD_BITS - 1]
    for k in unroll(1, KECCAK_PROD_BITS):
        value = value * s + product[KECCAK_PROD_BITS - 1 - k]
    # The pack and the segment, a runtime number of rounds: KR_STEP step_g, KR_STEP a
    # loop step, then rem_g, one a loop step (a loop rather than an unrolled arm per remainder,
    # whose shared frame would grow every layer's).
    prev_point = claim[GEN ** KC_POINT]
    point = HeapBuf(y_g)
    rounds = HeapBuf(KR_SLOTS * KR_CAP)
    fs_store(rounds, KR_FS, KR_CAP, sp)
    rounds[GEN ** (KR_CURSOR * KR_CAP)] = cursor
    rounds[GEN ** (KR_CLAIM * KR_CAP)] = value
    for xs in mul_range(1, step_g):
        rd = rounds * xs
        pp = prev_point * xs ** KR_STEP
        pt = point * xs ** KR_STEP
        round_sp = rd[GEN ** (KR_FS * KR_CAP)]
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        run = rd[GEN ** (KR_CLAIM * KR_CAP)]
        for q in unroll(0, KR_STEP):
            # q has degree two with the eq factor pulled out, and the prover sends its
            # coefficients c1 and c2 (g_1, g_2), c0 being fixed by the claim. With r the
            # round's coordinate and c its challenge, q(c) = claim + (r + c) c1 +
            # (r + c^2) c2, which is the next normalized claim.
            r_eq = pp[GEN ** q]
            rate = StackBuf(8)
            g_1, cur_i = fs_next(rate, 0, cur_i)
            g_2, cur_i = fs_next(rate, 1, cur_i)
            round_sp, challenge = squeeze(round_sp, rate, 2)
            pt[GEN ** q] = challenge
            gap = r_eq + challenge
            run = run + gap * g_1 + (r_eq + challenge * challenge) * g_2
        nxt = rd * GEN
        fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = run
    rem_rounds = rounds * step_g
    rem_prev = prev_point * step_g ** KR_STEP
    rem_point = point * step_g ** KR_STEP
    for x1 in mul_range(1, rem_g):
        rd = rem_rounds * x1
        r_eq = rem_prev[x1]
        round_sp = rd[GEN ** (KR_FS * KR_CAP)]
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        rate = StackBuf(8)
        g_1, cur_i = fs_next(rate, 0, cur_i)
        g_2, cur_i = fs_next(rate, 1, cur_i)
        round_sp, challenge = squeeze(round_sp, rate, 2)
        rem_point[x1] = challenge
        gap = r_eq + challenge
        nxt = rd * GEN
        fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = rd[GEN ** (KR_CLAIM * KR_CAP)] + gap * g_1 + (r_eq + challenge * challenge) * g_2
    last = rem_rounds * rem_g
    sp = last[GEN ** (KR_FS * KR_CAP)]
    cursor = last[GEN ** (KR_CURSOR * KR_CAP)]
    value = last[GEN ** (KR_CLAIM * KR_CAP)]
    # The bit position: degree three, the weights being one more multilinear factor.
    local = HeapBuf(KECCAK_LOCAL_BITS)
    for i in unroll(0, KECCAK_LOCAL_BITS):
        rate = StackBuf(8)
        c0, cursor = fs_next(rate, 0, cursor)
        c2, cursor = fs_next(rate, 1, cursor)
        c3, cursor = fs_next(rate, 2, cursor)
        sp, challenge = squeeze(sp, rate, 3)
        local[GEN ** i] = challenge
        # c1 = value + c2 + c3, so h(c) = c0 + c (value + (1 + c) (c2 + (1 + c) c3)).
        challenge1 = 1 + challenge
        value = c0 + challenge * (value + challenge1 * (c2 + challenge1 * c3))
    rate = StackBuf(8)
    t0, cursor = fs_next(rate, 0, cursor)
    t1, cursor = fs_next(rate, 1, cursor)
    t2, cursor = fs_next(rate, 2, cursor)
    # The claim's weights at the local point.
    f_lanes = StackBuf(2 ** (KECCAK_LANE_BITS + 1) - 2)
    eqtree_frame(local * GEN ** KECCAK_Z_BITS, f_lanes, KECCAK_LANE_BITS, KECCAK_LANES)
    prev_lanes = claim[GEN ** KC_LANES]
    weight_at_local = StackBuf(1)
    if first == 1:
        # The first claim weighs the output words (verifier::keccak::output_weights): bit z of lane l by the lane's
        # weight times x^z, and bit z of an output window by its word's weight times SCALE x^z. Bit z = u + 16 h: its
        # eq factors as the low four slice coordinates' against u, `low`, times the top two's against h, B_h, so the
        # bits [16 a, 16 b) weigh low (Q_b + Q_a), Q_k = sum_(h < k) x^(16 h) B_h.
        low = 1
        for t in unroll(0, 4):
            low *= 1 + local[GEN ** t] * (1 + GEN ** (2 ** t))
        z4 = local[GEN ** 4]
        z5 = local[GEN ** 5]
        z41 = 1 + z4
        z51 = 1 + z5
        blocks = StackBuf(5)  # Q_k
        blocks[0] = 0
        blocks[1] = z41 * z51
        blocks[2] = blocks[1] + GEN ** 16 * (z4 * z51)
        blocks[3] = blocks[2] + GEN ** 32 * (z41 * z5)
        blocks[4] = blocks[3] + GEN ** 48 * (z4 * z5)
        lanes_eq = 0
        for lane in unroll(0, KECCAK_LANES):
            lanes_eq += f_lanes[LANE_OFF + lane] * prev_lanes[GEN ** lane]
        weight_at_local[0] = low * owin_total(lanes_eq * blocks[4], prev_lanes, f_lanes, LANE_OFF, blocks, 16)
    else:
        shifts = StackBuf(64)
        keccak_shifts_eq(claim[GEN ** KC_LOCAL], local, shifts)
        weight_at_local[0] = keccak_form(prev_lanes, shifts, f_lanes, LANE_OFF)
    assert weight_at_local[0] * (kappa * t0 + (kappa + t1) * t2) == value
    # t[k] = sum_j eq[j] T[j + k]: one claim on the state before chi.
    sp, beta = squeeze(sp, rate, 3)
    out[GEN ** KC_VALUE] = t0 + beta * (t1 + beta * t2)
    out[GEN ** KC_POINT] = point
    out[GEN ** KC_LOCAL] = local
    lanes = HeapBuf(KECCAK_LANES)
    for y in unroll(0, 5):
        for x in unroll(0, 5):
            lanes[GEN ** (x + 5 * y)] = f_lanes[LANE_OFF + x + 5 * y] + beta * (f_lanes[LANE_OFF + (x + 4) % 5 + 5 * y] + beta * f_lanes[LANE_OFF + (x + 3) % 5 + 5 * y])
    out[GEN ** KC_LANES] = lanes
    # The next layer's iota term: for every i, the new claim's weight on slice 2^i - 1
    # of lane 0, through the linear layer's transpose, from its lane and slice weights.
    # The slice weights are an eq tree on the low five coordinates, times the top
    # one's factor where a weight is read.
    slices = StackBuf(2 ** KECCAK_Z_BITS - 2)
    eqtree_frame(local, slices, KECCAK_Z_BITS - 1, 2 ** (KECCAK_Z_BITS - 1))
    top = local[GEN ** (KECCAK_Z_BITS - 1)]
    top1 = 1 + top
    flips = HeapBuf(KECCAK_IOTA_BITS)
    for i in unroll(0, KECCAK_IOTA_BITS):
        flipped = lanes[GEN ** KECCAK_PI[0]] * slice_weight(slices, top, top1, (2 ** i - 1 + KECCAK_RHO[0]) % 64)
        for y in unroll(0, 5):
            flipped += lanes[GEN ** KECCAK_PI[1 + 5 * y]] * slice_weight(slices, top, top1, (2 ** i - 1 + KECCAK_RHO[1 + 5 * y]) % 64)
            flipped += lanes[GEN ** KECCAK_PI[4 + 5 * y]] * slice_weight(slices, top, top1, (2 ** i + KECCAK_RHO[4 + 5 * y]) % 64)
        flips[GEN ** i] = flipped
    out[GEN ** KC_FLIPS] = flips
    return fs_ptr(sp), cursor


def keccak_plain_rounds(sp, cursor, value, point, n: Const):
    # n rounds of a degree-2 sumcheck with no equality factor.
    for i in unroll(0, n):
        rate = StackBuf(8)
        c0, cursor = fs_next(rate, 0, cursor)
        c2, cursor = fs_next(rate, 1, cursor)
        sp, challenge = squeeze(sp, rate, 2)
        c1 = value + c2
        point[GEN ** i] = challenge
        value = c0 + challenge * (c1 + challenge * c2)
    return fs_ptr(sp), cursor, value


def keccak_claims(sp, words, weights):
    # The KECCAK table's claims at its point on its output words and its input words (verifier keccak_claims), batched
    # by the eq table e of KECCAK_WORD_BITS fresh challenges into a claim on the output words, weighed by e from 0, and
    # one on the input words, weighed by e from KECCAK_INPUT_BASE: what the Keccak reduction takes. `words` are the
    # table's column evaluations from its output words on, the output words then the input words. Writes the output
    # words' weights into `weights`, then the input words' from KECCAK_OUT_WORDS on, and returns the sponge and what the
    # input words and the output words sum to under them.
    no_rate = StackBuf(8)
    r_w = HeapBuf(KECCAK_WORD_BITS)
    for i in unroll(0, KECCAK_WORD_BITS):
        sp, r = squeeze(sp, no_rate, 0)
        r_w[GEN ** i] = r
    # The weight of word index i is e_i = eq(r_w, i): the eq table of the low WORD_LOW_BITS challenges, times the top
    # two's quarter weight, which multiplies a quarter's sum once.
    lows = StackBuf(2 ** (WORD_LOW_BITS + 1) - 2)
    eqtree_frame(r_w, lows, WORD_LOW_BITS, 2 ** WORD_LOW_BITS)
    r_a = r_w[GEN ** WORD_LOW_BITS]
    r_b = r_w[GEN ** (WORD_LOW_BITS + 1)]
    quarters = StackBuf(4)
    quarters[0] = (1 + r_a) * (1 + r_b)
    quarters[1] = r_a * (1 + r_b)
    quarters[2] = (1 + r_a) * r_b
    quarters[3] = r_a * r_b
    out_value = 0
    in_value = 0
    for q in unroll(0, 4):
        part = 0
        used = 0
        for w in unroll(0, KECCAK_OUT_WORDS):
            if const(w // WORD_QUARTER == q):
                used = 1
                low = lows[WORD_LOW_OFF + w % WORD_QUARTER]
                weights[GEN ** w] = quarters[q] * low
                part += low * words[GEN ** w]
        if const(used == 1):
            out_value += quarters[q] * part
        part = 0
        used = 0
        for v in unroll(0, KECCAK_IN_WORDS):
            if const((KECCAK_INPUT_BASE + v) // WORD_QUARTER == q):
                used = 1
                low = lows[WORD_LOW_OFF + (KECCAK_INPUT_BASE + v) % WORD_QUARTER]
                weights[GEN ** (KECCAK_OUT_WORDS + v)] = quarters[q] * low
                part += low * words[GEN ** (KECCAK_OUT_WORDS + v)]
        if const(used == 1):
            in_value += quarters[q] * part
    return fs_ptr(sp), in_value, out_value


def verify_keccak(sp, cursor, tau_g, rho, weights, in_value, out_value, z_vals, slices, stream):
    # KECCAK validity (verifier::keccak::verify_keccak): a claim on every segment's output, KECCAK_DEPTH layers down
    # to the committed states, every segment at once, then one opening of them. The last segment's output is the
    # permutation's: the table's claim on it at its point rho[..tau] (`keccak_claims`) weighs its words by `weights`'
    # first KECCAK_OUT_WORDS, e, and sums to out_value, and the prover sends the committed outputs' part. Its claim on
    # the input words, weighed by e from KECCAK_OUT_WORDS on and summing to in_value at rho, is opened with them. The
    # opening leaves 64 slices of q_keccak, `slices`, at the point written to `z_vals`: the step, tau coordinates,
    # then the slot.
    # tau >= FLOORS[TABLE_KECCAK] is certified, so the pack count is a real count.
    # Returns the sponge and the cursor, and the ring-switching map's first challenge, which the permutation taking the
    # last slices draws.
    no_rate = StackBuf(8)
    pack_g = tau_g * INV_GEN ** KECCAK_PACK_LOG
    y_g = pack_g * GEN ** KECCAK_SEG_LOG
    # A layer runs y = log(y_g) rounds KR_STEP at a time: y_g = step_g^KR_STEP rem_g,
    # from y's bits, pinned boolean and tied back (y = tau - 3 < 2^5 as tau < COUNT_BITS).
    y_bits = StackBuf(5)
    hint_decompose_bits_exponent(y_bits, y_g, 5)
    for j in unroll(0, 5):
        bit = y_bits[j]
        y_bits[j] = bit * bit
    step_g = GEN ** 0
    for j in unroll(KR_STEP_LOG, 5):
        step_g *= 1 + y_bits[j] * (1 + GEN ** (2 ** (j - KR_STEP_LOG)))
    rem_g = GEN ** 0
    for j in unroll(0, KR_STEP_LOG):
        rem_g *= 1 + y_bits[j] * (1 + GEN ** (2 ** j))
    assert step_g ** KR_STEP * rem_g == y_g
    rounds = HeapBuf((pack_g * GEN) ** OPEN_SLOTS)  # the opening's, sized before the first call
    # The claim's point: rho's pack coordinates, then a fresh segment, which `rho` has room for.
    point = rho * GEN ** KECCAK_PACK_LOG
    # The segment: the first claim is multilinear in it.
    segment = point * pack_g
    sp, r = squeeze(sp, no_rate, 0)
    segment[GEN ** 0] = r
    for i in unroll(1, KECCAK_SEG_LOG):
        sp, r = squeeze(sp, no_rate, 0)
        segment[GEN ** i] = r
    # The committed outputs' value waits in the sponge until the first layer's words.
    value_rate = StackBuf(8)
    committed, cursor = fs_next(value_rate, 0, cursor)
    fs0 = fs_ptr(sp)

    # The first claim combines the output words: instance weights eq(rho_low), position weights e on the word times
    # x^z on the bit.
    claims = HeapBuf((KECCAK_DEPTH + 1) * KC_SIZE)
    claims[GEN ** KC_KAPPA] = 1
    claims[GEN ** KC_POINT] = point
    mu_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree(rho, mu_tree, KECCAK_PACK_LOG)
    for i in unroll(0, KECCAK_PACK):
        claims[GEN ** (KC_MU + i)] = mu_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)]
    first_words = weights
    claims[GEN ** KC_LANES] = first_words
    # `committed` is the committed outputs' part; the last segment's is the table's.
    seg_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(segment, seg_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    claims[GEN ** KC_VALUE] = committed + seg_tree[2 ** KECCAK_SEG_LOG - 2 + KECCAK_SEGMENTS - 1] * out_value

    for step in unroll(0, KECCAK_DEPTH):
        claim = claims * GEN ** (step * KC_SIZE)
        # iota flips known positions of lane 0, per segment a different round's. The first claim's segment is `segment`.
        if step == 0:
            segment_tree = seg_tree
        else:
            claim_point = claim[GEN ** KC_POINT]
            segment_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
            eqtree_frame(claim_point * pack_g, segment_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
        # The claim's weights where iota can flip, slice 2^i - 1 of lane 0, for the
        # i this step's round constants set: the first claim's are x^(2^i - 1) times lane 0's word weight and the
        # scaled weights of the output windows holding the bit (FROM <= z < END); a later claim's come from its lane
        # and slice weights through the linear layer's transpose.
        flips = StackBuf(KECCAK_IOTA_BITS)
        for i in unroll(0, KECCAK_IOTA_BITS):
            used = 0
            for t in unroll(KECCAK_IOTA_START[KECCAK_SEGMENTS * step], KECCAK_IOTA_START[KECCAK_SEGMENTS * step + KECCAK_SEGMENTS]):
                if const(KECCAK_IOTA_IDX[t] == i):
                    used = 1
            if const(used == 1):
                if step == 0:
                    bit_weight = first_words[GEN ** 0]
                    for k in unroll(0, len(KECCAK_OWIN_WORD)):
                        if const(KECCAK_OWIN_LANE[k] == 0):
                            if const(KECCAK_OWIN_FROM[k] // 2 ** i == 0):
                                if const((2 ** i - 1) // KECCAK_OWIN_END[k] == 0):
                                    bit_weight += first_words[GEN ** KECCAK_OWIN_WORD[k]] * KECCAK_OWIN_SCALE[k]
                    flips[i] = bit_weight * GEN ** (2 ** i - 1)
                else:
                    claim_flips = claim[GEN ** KC_FLIPS]
                    flips[i] = claim_flips[GEN ** i]
        iota = 0
        for m in unroll(0, KECCAK_SEGMENTS):
            flipped = 0
            for t in unroll(KECCAK_IOTA_START[KECCAK_SEGMENTS * step + m], KECCAK_IOTA_START[KECCAK_SEGMENTS * step + m + 1]):
                flipped += flips[KECCAK_IOTA_IDX[t]]
            iota += segment_tree[2 ** KECCAK_SEG_LOG - 2 + m] * flipped
        if step == 0:
            fs0, cursor = keccak_layer(fs0, value_rate[0], value_rate[1], cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, stream, 1)
        else:
            fs0, cursor = keccak_layer(fs0, 0, 0, cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, stream, 0)

    # ---- the opening: the inputs the layers leave, and at rho the committed outputs and the input words ----
    # Batched by the powers of gamma: one sumcheck over the step, a pack's instances first, then over the slot, then the
    # 64 slices there.
    last = claims * GEN ** (KECCAK_DEPTH * KC_SIZE)
    sp, gamma = squeeze(fs0, no_rate, 0)
    value = last[GEN ** KC_VALUE] + gamma * (committed + gamma * in_value)
    fs0, cursor, value = keccak_plain_rounds(fs_ptr(sp), cursor, value, z_vals, KECCAK_PACK_LOG)
    eq_low = 1 + rho[GEN ** 0] + z_vals[GEN ** 0]
    for i in unroll(1, KECCAK_PACK_LOG):
        eq_low *= 1 + rho[GEN ** i] + z_vals[GEN ** i]
    # The pack coordinates, a runtime number of rounds, each record carrying eq(P, step) and eq(rho, step) so far, P
    # the last claim's pack point.
    last_point = last[GEN ** KC_POINT]
    z_pack = z_vals * GEN ** KECCAK_PACK_LOG
    rounds[GEN ** ROUND_FS] = fs0
    rounds[GEN ** ROUND_CURSOR] = cursor
    rounds[GEN ** ROUND_CLAIM] = value
    rounds[GEN ** OPEN_EQ_PACK] = 1
    rounds[GEN ** OPEN_EQ_INST] = eq_low
    for xt in mul_range(1, pack_g):
        rd = rounds * xt ** OPEN_SLOTS
        round_sp = rd[GEN ** ROUND_FS]
        cur = rd[GEN ** ROUND_CURSOR]
        rate = StackBuf(8)
        c0, cur = fs_next(rate, 0, cur)
        c2, cur = fs_next(rate, 1, cur)
        round_sp, challenge = squeeze(round_sp, rate, 2)
        z_pack[xt] = challenge
        challenge1 = 1 + challenge
        rd_next = rd * GEN ** OPEN_SLOTS
        fs_store(rd_next, ROUND_FS, 1, round_sp)
        rd_next[GEN ** ROUND_CURSOR] = cur
        rd_next[GEN ** ROUND_CLAIM] = c0 + challenge * (rd[GEN ** ROUND_CLAIM] + challenge1 * c2)
        rd_next[GEN ** OPEN_EQ_PACK] = rd[GEN ** OPEN_EQ_PACK] * (challenge1 + last_point[xt])
        rd_next[GEN ** OPEN_EQ_INST] = rd[GEN ** OPEN_EQ_INST] * (challenge1 + point[xt])
    opened = rounds * pack_g ** OPEN_SLOTS
    slot = z_vals * tau_g
    sp, cursor, value = keccak_plain_rounds(opened[GEN ** ROUND_FS], opened[GEN ** ROUND_CURSOR], opened[GEN ** ROUND_CLAIM], slot, QKECCAK_SLOT_LOG)
    rate = StackBuf(8)
    for z in unroll(0, BASE_FIELD_BITS):
        if z % 4 == 0:
            if z != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        w, cursor = fs_next(rate, z % 4, cursor)
        slices[GEN ** z] = w
    sp, map_first = squeeze(sp, rate, 4)
    # The check: the slices weigh mu~(step_lo) eq(P, step_hi) on the inputs' weights and eq(rho, step) gamma on the
    # committed outputs' plus gamma times the input words', each a row of 64 at the slot point.
    slot_tree = StackBuf(2 ** (QKECCAK_SLOT_LOG + 1) - 2)
    eqtree_frame(slot, slot_tree, QKECCAK_SLOT_LOG, KECCAK_SLOTS_USED)
    # The inputs, state m at slots KECCAK_LANES m on: each lane's weight, and the last claim's weights on the slices
    # through shifts[r] = sum_z slices[z] eq(a, z + r), a the last layer's slice point, folded a bit at a time for
    # every r at once.
    last_seg = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(last_point * pack_g, last_seg, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    in_lanes = StackBuf(KECCAK_LANES)
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS):
            lane_acc += last_seg[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * m + lane]
        in_lanes[lane] = lane_acc
    last_local = last[GEN ** KC_LOCAL]
    level = StackBuf(64)
    for z in unroll(0, BASE_FIELD_BITS):
        level[z] = slices[GEN ** z]
    for t in unroll(0, KECCAK_Z_BITS):
        folded = StackBuf(64)
        fold_shifts(level, folded, last_local[GEN ** t], t)
        level = folded
    shifts = level
    low_tree = StackBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree_frame(z_vals, low_tree, KECCAK_PACK_LOG, KECCAK_PACK)
    mu_at_low = 0
    for i in unroll(0, KECCAK_PACK):
        mu_at_low += low_tree[2 ** KECCAK_PACK_LOG - 2 + i] * last[GEN ** (KC_MU + i)]
    on_inputs = mu_at_low * opened[GEN ** OPEN_EQ_PACK] * keccak_form(last[GEN ** KC_LANES], shifts, in_lanes, 0)
    # A run of bits [8 a, 8 b) of the slices weighing x^z on slice z is prefix[b] + prefix[a], prefix[k] = sum_(z <
    # 8 k) x^z s_z, a byte at a time by Horner.
    prefix = StackBuf(9)
    prefix[0] = 0
    for j in unroll(0, 8):
        byte = slices[GEN ** (8 * j + 7)]
        for u in unroll(1, 8):
            byte = byte * GEN + slices[GEN ** (8 * j + 7 - u)]
        if j == 0:
            prefix[1] = byte
        else:
            prefix[j + 1] = prefix[j] + GEN ** (8 * j) * byte
    # The committed outputs, state m + 1 at slots KECCAK_LANES (1 + m) on: each lane's word, then the output windows.
    out_lanes = StackBuf(KECCAK_LANES)
    lane_words = 0
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS - 1):
            lane_acc += seg_tree[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * (1 + m) + lane]
        out_lanes[lane] = lane_acc
        lane_words += lane_acc * first_words[GEN ** lane]
    total = owin_total(lane_words * prefix[8], first_words, out_lanes, 0, prefix, 8)
    # The input words (verifier::keccak::input_slice_weights): the flags, bit v of slot KECCAK_FLAG_SLOT at bit 0,
    # then each group of input windows, its words' weights e times their slots' weights.
    in_weights = weights * GEN ** KECCAK_OUT_WORDS
    flags = 0
    for v in unroll(0, KECCAK_N_FLAGS):
        flags += in_weights[GEN ** v] * slices[GEN ** v]
    inputs = slot_tree[SLOT_OFF + KECCAK_FLAG_SLOT] * flags
    for g in unroll(0, len(KECCAK_IWIN_FROM)):
        coef = 0
        for e in unroll(KECCAK_IWIN_START[g], KECCAK_IWIN_START[g + 1]):
            coef += in_weights[GEN ** KECCAK_IWIN_WORD[e]] * slot_tree[SLOT_OFF + KECCAK_IWIN_SLOT[e]]
        inputs += (coef * KECCAK_IWIN_SCALE[g]) * (prefix[KECCAK_IWIN_END[g] // 8] + prefix[KECCAK_IWIN_FROM[g] // 8])
    assert on_inputs + opened[GEN ** OPEN_EQ_INST] * gamma * (total + gamma * inputs) == value
    return fs_ptr(sp), cursor, map_first


@inline
def ring_psi(out, r: Const, v, g):
    # out[r] = Psi(v) = sum_b g_b v^(2^b), the inner stage: 7 squarings and 8 products.
    psi = g[0] * v
    for b in unroll(1, RING_MAP_WIDTH - 1):
        v = v * v
        psi += g[b] * v
    v = v * v
    out[r] = psi + g[RING_MAP_WIDTH - 1] * v
    return


def ring_switch_target(slices, map_challenges):
    # T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p)), z_p = x^(2^(64 - 8p))
    # in K, so a slice takes Psi alone. The eight sums run Horner over the slices from
    # the bottom, RS_CHUNK an iteration, in w_p = 1/z_p: they come out as
    # sum_i w_p^(63 - i) Psi(s_i), and the final x^63 = (z_p^63)^(2^(8p)) restores them all.
    rs_chain = HeapBuf((BASE_FIELD_BITS // RS_CHUNK + 1) * RING_MAP_WIDTH)
    for p in unroll(0, RING_MAP_WIDTH):
        rs_chain[GEN ** p] = 0
    for x_round in mul_range(1, GEN ** (BASE_FIELD_BITS // RS_CHUNK)):
        g = StackBuf(RING_MAP_WIDTH)  # read once an iteration, not once a row
        for b in unroll(0, RING_MAP_WIDTH):
            g[b] = map_challenges[GEN ** (RING_MAP_WIDTH + b)]
        rows = slices * x_round ** RS_CHUNK
        psi = StackBuf(RS_CHUNK)
        for r in unroll(0, RS_CHUNK):
            ring_psi(psi, r, rows[GEN ** r], g)
        row = rs_chain * x_round ** RING_MAP_WIDTH
        for p in unroll(0, RING_MAP_WIDTH):
            acc = row[GEN ** p]
            for r in unroll(0, RS_CHUNK):
                acc = acc * RING_W[p] + psi[r]
            row[GEN ** (RING_MAP_WIDTH + p)] = acc
    sums = rs_chain * (GEN ** (BASE_FIELD_BITS // RS_CHUNK)) ** RING_MAP_WIDTH
    total = map_challenges[GEN ** 0] * sums[GEN ** 0]
    for p in unroll(1, RING_MAP_WIDTH):
        h = sums[GEN ** p]
        for t in unroll(0, RING_MAP_WIDTH * p):
            h = h * h
        total += map_challenges[GEN ** p] * h
    return total * GEN ** (BASE_FIELD_BITS - 1)


def ring_switch_weight(z_vals, point1, c_table, qkeccakv_g):
    # One ring-switched claim's transparent weight at the opening point.
    prod_final = rs_eq_run(z_vals, point1, qkeccakv_g)
    rs_weight = 0
    for k in unroll(0, BASE_FIELD_BITS):
        rs_weight += c_table[GEN ** k] * prod_final[GEN ** k]
    return rs_weight


def certify_placement(kappa_base, g_squares):
    # Certify the native order (descending kappa, then ascending column index) group
    # by group: a column group, a run of columns sharing one kappa source, is
    # consecutive in it, so a hinted order of the groups, certified strictly
    # descending in its rank key, places every column. Returns g^(sum 2^kappa) and
    # each column's g^offset.
    kb = StackBuf(N_TABLES + 2)
    for i in unroll(0, N_TABLES + 2):
        kb[i] = kappa_base[GEN ** i]
    rank_keys = g_squares * GEN ** RANK_KEYS_AT
    group_key = HeapBuf(N_COL_GROUPS)
    group_size = HeapBuf(N_COL_GROUPS)
    for gi in unroll(0, N_COL_GROUPS):
        c0 = COL_GROUP_START[gi]
        kappa_g = kb[COL_KAPPA_SRC[c0]] * GEN ** COL_KAPPA_ADJ[c0]
        # g_squares spans SIZE_BITS, and every kappa is under it: a certified log
        # <= 30 (log_mem or a tau), the baked bytecode log, or q_keccak's tau_5 + QKECCAK_SLOT_LOG.
        assert log(kappa_g) < SIZE_BITS
        # Descending kappa, then the group's first (compact, native-order) index ascending.
        group_key[GEN ** gi] = rank_keys[kappa_g] * INV_GEN ** c0
        group_size[GEN ** gi] = g_squares[kappa_g] ** (COL_GROUP_START[gi + 1] - c0)
    group_order = HeapBuf(N_COL_GROUPS)
    hint_witness(group_order[0:N_COL_GROUPS], "col_group_order")
    group_base = HeapBuf(N_COL_GROUPS)
    g_total = GEN ** 0
    for rank in unroll(0, N_COL_GROUPS):
        gi = group_order[GEN ** rank]
        assert log(gi) < N_COL_GROUPS
        key = group_key[gi]
        # A negative step wraps around the order of GEN and cannot pass this check.
        if rank != 0:
            assert log(prev_key / key * INV_GEN) < RANK_KEY_BOUND
        group_base[gi] = g_total  # write-once: a repeated group collides
        g_total *= group_size[gi]
        prev_key = key
    col_off_g = HeapBuf(N_COMMITTED_COLS)
    for gi in unroll(0, N_COL_GROUPS):
        c0 = COL_GROUP_START[gi]
        step = g_squares[kb[COL_KAPPA_SRC[c0]] * GEN ** COL_KAPPA_ADJ[c0]]
        off = group_base[GEN ** gi]
        for c in unroll(c0, COL_GROUP_START[gi + 1]):
            col_off_g[GEN ** c] = off
            if const(c + 1 != COL_GROUP_START[gi + 1]):
                off *= step
    return g_total, col_off_g


def column_selector(offset, sel_eq, sel_g, kappa: Const):
    # The column's selector at the complete opening point, from hinted g-power digits
    # of its offset's nibbles at and above kappa // 4, each range-checked below 16.
    # Pinning their weighted product to the certified offset makes them its own
    # nibbles (a base-16 representation is unique), and that offset is 2^kappa-aligned
    # (certify_placement orders kappa descending), so the lowest digit, kappa's own
    # nibble, is a multiple of 2^(4 - width): the strided level-width table holds it.
    # Both offset and point are zero above m, so extending to 4 * SEL_NIBBLES adds
    # only factors eq(0, 0) = 1.
    digits = StackBuf(SEL_NIBBLES)
    hint_decompose_digits_exponent(digits, offset, 4 * SEL_NIBBLES, SEL_NIBBLES - kappa // 4, 4, 4 * (kappa // 4))
    if const(kappa // 4 == SEL_NIBBLES):
        selector = GEN ** 0
        rebuilt = GEN ** 0
    for j in unroll(kappa // 4, SEL_NIBBLES):
        width = 4
        if const(j == kappa // 4):
            width = 4 * j + 4 - kappa
        d = digits[j - kappa // 4]
        assert log(d) < 16
        if const(j == kappa // 4):
            selector = sel_eq[GEN ** (SEL_EQ_STRIDE * j + SEL_EQ_OFF[width - 1]) * d]
            rebuilt = sel_g[GEN ** (16 * j) * d]
        else:
            selector *= sel_eq[GEN ** (SEL_EQ_STRIDE * j + SEL_EQ_OFF[width - 1]) * d]
            rebuilt *= sel_g[GEN ** (16 * j) * d]
    assert rebuilt == offset
    return selector


def selector_tables(point, point1):
    # Per nibble j of the selector bits, the eq tables over its top 1..4 coordinates,
    # the level-w one at SEL_EQ_OFF[w - 1], strided: entry u, a multiple of 2^(4 - w),
    # holds the eq of bit t of u against coordinate 4j + t for t >= 4 - w.
    sel_eq = HeapBuf(SEL_NIBBLES * SEL_EQ_STRIDE)
    for j in unroll(0, SEL_NIBBLES):
        levels = StackBuf(64)
        levels[0] = point1[GEN ** (4 * j + 3)]
        levels[8] = point[GEN ** (4 * j + 3)]
        for w in unroll(1, 4):
            r = point[GEN ** (4 * j + 3 - w)]
            r1 = point1[GEN ** (4 * j + 3 - w)]
            for i in unroll(0, 2 ** w):
                e = i * 2 ** (4 - w)
                levels[16 * w + e] = levels[16 * (w - 1) + e] * r1
                levels[16 * w + e + 2 ** (3 - w)] = levels[16 * (w - 1) + e] * r
        for w in unroll(0, 4):
            for i in unroll(0, 2 ** (w + 1)):
                e = i * 2 ** (3 - w)
                sel_eq[GEN ** (SEL_EQ_STRIDE * j + SEL_EQ_OFF[w] + e)] = levels[16 * w + e]
    return sel_eq


def check_opening_terminal(g_squares, zeta, chi, rm, g_bus_mu, g_zc_n, g_log_mem, tau_keccak_g, kappa_base, lam_cl, col_offsets, z_vals, c_table, point, point1, inner_total, yr_at_tail, sumcheck_target, ood_z, gmv):
    # Evaluate each transparent weight at the complete point in witness order.
    # A claim is its low point followed by the certified column's selector bits;
    # a q_keccak lane puts its slot's bits between the two.
    # point1 = 1 + point holds each coordinate's eq factor against a zero bit.
    zeta_eq_chain = HeapBuf(SIZE_BITS + 1)
    eq_prefix_chain(zeta_eq_chain, 1, zeta, point1, g_bus_mu)
    chi_eq_chain = HeapBuf(SIZE_BITS + 1)
    eq_prefix_chain(chi_eq_chain, 1, chi, point1, g_zc_n)
    slot_point = point * tau_keccak_g
    slot_point1 = point1 * tau_keccak_g
    pi_chain = HeapBuf(SIZE_BITS + 1)
    pi_chain[GEN ** 0] = 1
    pi_chain[GEN ** 1] = rm + point1[GEN ** 0]
    for xk in mul_range(GEN, g_log_mem):
        pi_chain[xk * GEN] = pi_chain[xk] * point1[xk]
    pi_eq = pi_chain[g_log_mem]

    # Every low dimension here is a certified log at a baked kappa source, as
    # certify_placement derives the columns'.
    kb = StackBuf(N_TABLES + 2)
    for i in unroll(0, N_TABLES + 2):
        kb[i] = kappa_base[GEN ** i]
    sel_eq = selector_tables(point, point1)
    sel_g = g_squares * GEN ** SIZE_BITS  # exponent_tables' constant nibble shares
    selectors = StackBuf(N_COMMITTED_COLS)
    for c in unroll(0, N_COMMITTED_COLS):
        offset = col_offsets[GEN ** c]
        kappa_g = kb[COL_KAPPA_SRC[c]] * GEN ** COL_KAPPA_ADJ[c]
        selectors[c] = match(log(kappa_g), range(0, N_COLUMN_LOGS), lambda kappa: column_selector(offset, sel_eq, sel_g, kappa))

    inner_sum = inner_total
    lam_pow = lam_cl  # the pool's powers, as verify_sub batched it
    for j in unroll(0, N_CLAIMS):
        if CLAIM_POINT_BUF[j] != POINT_BUF_KECCAK_OUT:
            col = CLAIM_COMMITTED_COL[j]
            cplen_g = kb[CLAIM_KAPPA_SRC[j]] * GEN ** CLAIM_KAPPA_ADJ[j]
            nlow_adj = CLAIM_KAPPA_ADJ[j]
            if CLAIM_POINT_BUF[j] == POINT_BUF_PI:
                low_eq = pi_eq
            if CLAIM_POINT_BUF[j] == POINT_BUF_ZETA:
                low_eq = zeta_eq_chain[cplen_g]
            if CLAIM_POINT_BUF[j] == POINT_BUF_RHO:
                low_eq = chi_eq_chain[cplen_g]
            if CLAIM_POINT_BUF[j] == POINT_BUF_QKECCAK_RHO:
                # Top bit first, so claims sharing high slot bits share partial products.
                slot_eq = GEN ** 0
                for kk in unroll(0, QKECCAK_SLOT_LOG):
                    k = QKECCAK_SLOT_LOG - 1 - kk
                    if CLAIM_QKECCAK_SLOT_BITS[QKECCAK_SLOT_LOG * j + k] == 1:
                        slot_factor = slot_point[GEN ** k]
                    else:
                        slot_factor = slot_point1[GEN ** k]
                    if kk == 0:
                        slot_eq = slot_factor
                    else:
                        slot_eq *= slot_factor
                low_eq = slot_eq * chi_eq_chain[cplen_g]
                nlow_adj = CLAIM_KAPPA_ADJ[j] + QKECCAK_SLOT_LOG
            # The claim's low dimension is its column's kappa: by construction when
            # the two share a kappa source, else checked.
            if const(CLAIM_KAPPA_SRC[j] != COL_KAPPA_SRC[col]):
                assert kb[CLAIM_KAPPA_SRC[j]] * GEN ** nlow_adj == kb[COL_KAPPA_SRC[col]] * GEN ** COL_KAPPA_ADJ[col]
            else:
                if const(nlow_adj != COL_KAPPA_ADJ[col]):
                    assert kb[CLAIM_KAPPA_SRC[j]] * GEN ** nlow_adj == kb[COL_KAPPA_SRC[col]] * GEN ** COL_KAPPA_ADJ[col]
            inner_sum += lam_pow * low_eq * selectors[col]
            lam_pow *= lam_cl
    lam_out = lam_pow

    # The Keccak reduction's claim on q_keccak, over the whole column and
    # ring-switched: it leads the batch at lam_cl^0.
    # A lane claim's low point is tau_keccak long, the kappa check above holding it
    # to this column.
    qkeccakv_g = tau_keccak_g * GEN ** QKECCAK_SLOT_LOG
    if const(COL_KAPPA_SRC[QKECCAK_COMMITTED_COL] != TABLE_KECCAK + 2):
        assert qkeccakv_g == kb[COL_KAPPA_SRC[QKECCAK_COMMITTED_COL]] * GEN ** COL_KAPPA_ADJ[QKECCAK_COMMITTED_COL]
    else:
        if const(COL_KAPPA_ADJ[QKECCAK_COMMITTED_COL] != QKECCAK_SLOT_LOG):
            assert qkeccakv_g == kb[COL_KAPPA_SRC[QKECCAK_COMMITTED_COL]] * GEN ** COL_KAPPA_ADJ[QKECCAK_COMMITTED_COL]
    inner_sum += ring_switch_weight(z_vals, point1, c_table, qkeccakv_g) * selectors[QKECCAK_COMMITTED_COL]
    # The OOD sample's claim, after the pool's: eq(z, .) over the stack's m variables.
    ood_chain = HeapBuf(MAX_STACK_LOG + 1)
    eq_prefix_chain(ood_chain, lam_out, ood_z, point1, gmv)
    assert (inner_sum + ood_chain[gmv]) * yr_at_tail == sumcheck_target


def verify_sub(pi_0, pi_1, iv_0, iv_1, g_squares, defer_out):
    # In-circuit verification of ONE inner proof for the statement (pi_0, pi_1),
    # mirroring `crates/verifier` step for step; the `# ---- ... ----` headers below run
    # in that order. All proof data is hinted HERE, so each call pops the next
    # sub-proof's entry of every witness stream and the body lowers once. The
    # exponent tables are shared read-only; the deferred claim goes to `defer_out`.
    #
    # The pool holds every committed-coordinate claim's value in decompose order
    # (the points are the GKR zetas, resolvable from the baked block structure) and
    # its certified low dimension, which the terminal pins its lengths against.
    claim_pool = HeapBuf(N_CLAIMS)
    tabs = g_squares * GEN ** WIN_TAB_AT

    # ---- sponge seed (statement pre-bound: the hinted IV and public input) ----
    # The sponge's first permutation takes the IV and the public input as its rate,
    # from the zero state.
    sp = StackBuf(KECCAK_STATE)
    keccak_cells([iv_0, iv_1, pi_0, pi_1], sp, final=0)
    stream = HeapBuf(STREAM_CAP)
    hint_witness(stream[0:STREAM_CAP], "stream")
    cursor = stream  # the proof stream, replayed word by word (advance = * g)
    # verify_keccak and its layers take `stream` too, unread: it names, for formal/, the run their cursor reads stay in.

    # ---- announced layout and PCS rate (observed, then certified) ----
    # The stream announces the memory's log size and each table's row count as
    # integer WORDS; the shape-generic phases need logs as G-POWERS (loop bounds,
    # match scrutinees). log_mem is reassembled from its advice-decomposed bits, with
    # no hint and no g^j -> j lookup. A table's log height is advice, which
    # verify_tables certifies to be the least holding its rows, above its floor.
    table_rows = HeapBuf(N_TABLES)
    rate = StackBuf(8)
    for i in unroll(0, N_TABLES + 1):
        if i % 4 == 0:
            if i != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        x, cursor = fs_next(rate, i % 4, cursor)
        if i == 0:
            log_mem_word = x
        else:
            table_rows[GEN ** (i - 1)] = x
    if const((N_TABLES + 1) % 4 == 0):
        sp = fs_perm(sp, rate, 4)
        rate = StackBuf(8)
    log_inv_rate, cursor = fs_next(rate, (N_TABLES + 1) % 4, cursor)
    rate_sel = g_power_of_word(log_inv_rate) / GEN
    assert log(rate_sel) < LIG_N_RATES
    dims_g = HeapBuf(N_TABLES + 1)  # [g^log_mem, g^tau_0 .. g^tau_{N_TABLES-1}]
    g_log_mem = g_power_of_word(log_mem_word)
    assert log(g_log_mem) < MAX_LOG_MEM + 1  # native log_mem <= MAX_LOG_MEM
    assert log(g_log_mem / GEN ** MIN_LOG_MEM) < COUNT_BITS  # native MIN_LOG_MEM <= log_mem
    dims_g[GEN ** 0] = g_log_mem
    hint_witness(dims_g[1:1 + N_TABLES], "table_logs")  # certified in verify_tables
    # kappa_base maps a kappa source index to its certified log (source 0
    # = const via the baked adj). Each block's kappa then DERIVES from its
    # structural source as a compile-time offset off a certified log: no hint, and
    # nothing left free.
    kappa_base = HeapBuf(N_TABLES + 2)
    kb = StackBuf(N_TABLES + 2)  # the same, in the frame
    kb[0] = 1
    kb[1] = g_log_mem
    for t in unroll(0, N_TABLES):
        kb[2 + t] = dims_g[GEN ** (t + 1)]
    for i in unroll(0, N_TABLES + 2):
        kappa_base[GEN ** i] = kb[i]
    # The ONE bus depth, COMPUTED (not hinted): mu = log2_ceil(Σ_b 2^κ_b) over
    # PUSH's blocks; pull matches by pairing, the count tree is padded to it.
    push_total = GEN ** 0
    for b in unroll(SIDE_BLOCK_START[PUSH_SIDE], SIDE_BLOCK_START[PUSH_SIDE + 1]):
        push_total *= g_squares[kb[BLOCK_KAPPA_SRC[b]] * GEN ** BLOCK_KAPPA_ADJ[b]]  # g^(sum of 2^kappa)
    g_bus_mu = log2_ceil_in_the_exponent(push_total, g_squares, 0, SIZE_BITS)
    zeta = HeapBuf(SIZE_BITS)  # the ONE shared GKR point: its first mu coords, mu <= SIZE_BITS

    # ---- commitment root (2 words), kept for the opening phase ----
    # The announcement's N_TABLES + 2 words, then the root's two halves, wait as one run.
    if const((N_TABLES + 2) % 4 == 0):
        sp = fs_perm(sp, rate, 4)
        rate = StackBuf(8)
    commit_root_0, cursor = fs_next_cell(rate, (N_TABLES + 2) % 4, cursor)
    if const((N_TABLES + 3) % 4 == 0):
        sp = fs_perm(sp, rate, 4)
        rate = StackBuf(8)
    commit_root_1, cursor = fs_next_cell(rate, (N_TABLES + 3) % 4, cursor)

    # ---- the committed size: placement, then g^m, m = max(log2_ceil(sum_cols 2^kappa), PCS_MIN_MU) ----
    # g_total is g^(sum 2^kappa) from the certified placement walk.
    g_total, col_offsets = certify_placement(kappa_base, g_squares)
    gmv = log2_ceil_in_the_exponent(g_total, g_squares, PCS_MIN_MU, SIZE_BITS)  # g^m
    size_sel = gmv * LIG_MIN_SHIFT_INV  # g^(m - MIN)
    assert log(size_sel) < LIG_N_LOG_SIZES

    # ---- the root's OOD sample (verifier read_ood) ----
    # z of the stack's m variables, the first drawn by the permutation that takes the
    # root's halves, then the stack's value at z.
    sp, z_first = squeeze(sp, rate, (N_TABLES + 3) % 4 + 1)
    ood_z = HeapBuf(MAX_STACK_LOG)
    fs_out = fs_ptr(sp)
    fs0 = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda s: squeeze_point_from(fs_out, z_first, ood_z, LIG_MIN_LOG_SIZE + s))
    # The value's permutation draws the first fingerprint weight.
    rate = StackBuf(8)
    ood_value, cursor = fs_next(rate, 0, cursor)
    sp, w0 = squeeze(fs0, rate, 1)

    # ---- bus challenges ----
    # A tuple is fingerprinted linearly: slot x weighs its own challenge fp_w[x] (doc
    # sec:gp). The bus GKR's root-most layer is never its last, the push depth being at
    # least BUS_MIN_MU, its least over executions of this bytecode.
    assert log(g_bus_mu * INV_GEN ** BUS_MIN_MU) < SIZE_BITS
    no_rate = StackBuf(8)
    fp_w = HeapBuf(N_TUPLE_SLOTS)
    fp_w[GEN ** 0] = w0
    for x in unroll(1, N_TUPLE_SLOTS):
        sp, wx = squeeze(sp, no_rate, 0)
        fp_w[GEN ** x] = wx
    sp, beta = squeeze(sp, no_rate, 0)

    # ---- ONE GKR grand product: every tree batched ----
    fs0, cursor, gkr_leaves = verify_bus_gkr(fs_ptr(sp), cursor, g_bus_mu, zeta, stream)

    # ---- the bus leaves, the table sumcheck, and the public-input claim ----
    chi = HeapBuf(SIZE_BITS)  # chi[i] = the challenge that bound variable i
    idx_tab = HeapBuf(SIZE_BITS)  # INDEX_MLE_FACTORS[t] = 1 + g^(2^t)
    for t in unroll(0, SIZE_BITS):
        idx_tab[GEN ** t] = INDEX_MLE_FACTORS[t]
    bc_point = HeapBuf(N_TUPLE_BITS)
    fs0, cursor, g_zc_n, bc_value, rm, col_eval_words = verify_tables(fs0, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, claim_pool, chi, idx_tab, gkr_leaves, bc_point, stream)

    # ---- KECCAK validity, by GKR over the rounds ----
    tau_keccak_g = dims_g[GEN ** (TABLE_KECCAK + 1)]  # the KECCAK table's certified tau
    z_vals = HeapBuf(QKECCAK_VARS_CAP)
    slices = HeapBuf(BASE_FIELD_BITS)
    # The table's point, then the Keccak reduction's segment.
    rho = HeapBuf(SIZE_BITS + KECCAK_SEG_LOG)
    for xk in mul_range(1, tau_keccak_g):
        rho[xk] = chi[xk]
    word_weights = HeapBuf(KECCAK_OUT_WORDS + KECCAK_IN_WORDS)
    fs0, in_value, out_value = keccak_claims(fs0, col_eval_words * GEN ** (KECCAK_OUT_POOL - N_BUS_CLAIMS), word_weights)
    sp, cursor, map_first = verify_keccak(fs0, cursor, tau_keccak_g, rho, word_weights, in_value, out_value, z_vals, slices, stream)

    # ---- stacked mixed opening: ring-switch front + claim combination ----
    # The opening's slices were read and bound above; this block only binds
    # them to the commitment. Phi(v) = sum_p f_p Psi(v)^(2^(8p)), Psi(v) = sum_b g_b v^(2^b):
    # its expansion has all 64 Frobenius terms soundness needs. Then the batching
    # challenge lam_cl.
    rate = StackBuf(8)
    ch = StackBuf(2 * RING_MAP_WIDTH)  # f_0 .. f_7, then g_0 .. g_7
    ch[0] = map_first
    for i in unroll(1, 2 * RING_MAP_WIDTH):
        sp, map_challenge = squeeze(sp, rate, 0)
        ch[i] = map_challenge
    map_challenges = HeapBuf(2 * RING_MAP_WIDTH)
    for i in unroll(0, 2 * RING_MAP_WIDTH):
        map_challenges[GEN ** i] = ch[i]
    # The same map as a Frobenius sum, for the transparent weight: c_(8p+b) = f_p g_b^(2^(8p)).
    c_table = HeapBuf(BASE_FIELD_BITS)
    for b in unroll(0, RING_MAP_WIDTH):
        power = ch[RING_MAP_WIDTH + b]
        for p in unroll(0, RING_MAP_WIDTH):
            c_table[GEN ** (RING_MAP_WIDTH * p + b)] = ch[p] * power
            if const(p + 1 != RING_MAP_WIDTH):
                for t in unroll(0, RING_MAP_WIDTH):
                    power = power * power
    target = ring_switch_target(slices, map_challenges)
    # ONE batching challenge for the whole pool: N_CLAIMS - 1 fewer Fiat-Shamir
    # hashes than a challenge per claim, and none for the values themselves,
    # `fs_next` having bound every one it read and the public-input ones deriving
    # from the seeded statement and rm, so `lam_cl` already depends on all of
    # them. Disjoint power ranges, as for the zc_xi-powers above:
    # the ring-switch claim takes lam_cl^0, the pool lam_cl^1 onward (bar the KECCAK
    # virtual columns' claims, which the Keccak reduction consumed), and the OOD claim
    # the power after the pool's last.
    sp, lam_cl = squeeze(sp, rate, 0)
    lam_pow = lam_cl
    for j in unroll(0, N_CLAIMS):
        if CLAIM_POINT_BUF[j] != POINT_BUF_KECCAK_OUT:
            if const(j // N_BUS_CLAIMS == 0):
                target += lam_pow * claim_pool[GEN ** j]
            else:
                if const((j - N_BUS_CLAIMS) // N_COL_EVALS == 0):
                    target += lam_pow * col_eval_words[GEN ** (j - N_BUS_CLAIMS)]
                else:
                    target += lam_pow * claim_pool[GEN ** j]
            lam_pow *= lam_cl
    # The OOD sample's claim closes the batch.
    target += lam_pow * ood_value
    # One arm per size, the rate passed on. Both are transcript-bound and range-checked
    # above, so a single compiled guest dispatches independently for every inner proof
    # in a mixed-rate batch.
    fs_out = fs_ptr(sp)
    sumcheck_target, point, point1, inner_total, yr_at_tail = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda m_idx: open_stacked(m_idx, rate_sel, fs_out, target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares))
    # `stream` is a fixed-capacity witness transport. The shape fixes the exact
    # consumed prefix, whose every word is transcript-bound; the unused suffix
    # is outside the recursively verified proof and intentionally unconstrained.

    # ---- generalized eval_b terminal (runtime claim shapes) ----
    check_opening_terminal(g_squares, zeta, chi, rm, g_bus_mu, g_zc_n, g_log_mem, tau_keccak_g, kappa_base, lam_cl, col_offsets, z_vals, c_table, point, point1, inner_total, yr_at_tail, sumcheck_target, ood_z, gmv)

    # ---- export this sub-proof's deferred-claim data to the caller (FRESH_*) ----
    for k in unroll(0, BYTECODE_LOG):
        defer_out[GEN ** k] = zeta[GEN ** k]
    for k in unroll(0, LOG2_BYTECODE_COLS):
        defer_out[GEN ** (BYTECODE_LOG + k)] = bc_point[GEN ** k]
    defer_out[GEN ** FRESH_BC_VALUE] = bc_value
    return


# ================================== leanPCS openings ================================
# `pcs_open` verifies one opening as lean_pcs_verifier::verify does: `pcs_level` runs a level before the final one,
# `pcs_final` the final one, `pcs_glued` a level's weights at the closing point. A level's tree is checked by
# `pcs_tree`: a hinted cap (`pcs_cap`), then each query's row hashed up its path into it (`pcs_queries`).


def pcs_leaf0(eqw, query):
    # A level-0 row: its 2^PCS_FOLD_0 lanes of K hinted, packed two a cell, which proves each in K, and hashed, the
    # padding's two bytes in cells of their own. Leaves in the query's fold cell the row folded at the level's
    # challenges, whose eq table is eqw (`level0_fold`). Returns a pointer to the leaf's node.
    row = StackBuf(LANES_0)
    hint_witness(row, "pcs_rows")
    msg = StackBuf(LANES_0 // 2 + 2)
    for jb in unroll(0, LANES_0 // 2):
        msg[jb] = pack64x2(row[2 * jb], row[2 * jb + 1])
    msg[LANES_0 // 2] = PCS_PAD
    msg[LANES_0 // 2 + 1] = PCS_CLOSE_HI
    st = sponge_blocks(msg, 4, 1)
    query[GEN ** Q_FOLD] = level0_fold(row, eqw, LANES_0, 0)
    leaf = addr(st)
    return leaf


def pcs_leaf1(eqw, query):
    # A later level's row: its leaf's cells hinted, three for every two lanes of E, (c0, c1) (c2, c0') (c1', c2'),
    # and hashed; the middle one's limbs exposed (`split_limbs`), they are the lanes again, folded into the query's
    # fold cell. Returns a pointer to the leaf's node.
    cells = StackBuf(PCS_ROW_CELLS + 3)
    hint_witness(cells[0:PCS_ROW_CELLS], "pcs_rows")
    cells[PCS_ROW_CELLS] = PCS_PAD
    cells[PCS_ROW_CELLS + 1] = 0
    cells[PCS_ROW_CELLS + 2] = PCS_CLOSE_HI
    st = sponge_blocks(cells, 6, 1)
    row = StackBuf(PCS_ROW)
    for p in unroll(0, PCS_ROW // 2):
        lo, hi = split_limbs(cells[3 * p + 1])
        row[2 * p] = cells[3 * p] + Y_SQ * lo
        row[2 * p + 1] = hi + Y_TOWER * cells[3 * p + 2]
    acc = StackBuf(PCS_ROW)
    acc[0] = eqw[GEN ** 0] * row[0]
    for l in unroll(1, PCS_ROW):
        acc[l] = acc[l - 1] + eqw[GEN ** l] * row[l]
    query[GEN ** Q_FOLD] = acc[PCS_ROW - 1]
    leaf = addr(st)
    return leaf


@inline
def shake_levels(run, node, k: Const, levels: Const):
    # The first `levels` levels of a window, from the node at `node`, their order bits k's: each hashes its node with
    # its hinted sibling, on the side the bit names, into the node above. A node on the left goes as it lies, in the
    # odd layout, before its sibling's cells and the padding. A node on the right follows its sibling's cells in the
    # even layout, its first lane beside the sibling's last.
    for j in unroll(0, 3):
        run[j] = node[GEN ** j]
    for r in unroll(0, levels):
        at = const(PCS_BLK * r)
        sib = const(at + PCS_SIB)
        hint_witness(run[sib:sib + 3], "pcs_siblings")
        last = run[sib + 1]
        assert_in_k(last, last)
        if const((k // 2 ** r) % 2 == 0):
            run[sib + 3] = last + PCS_PAD_HI
            run[sib + 4] = 0
            run[sib + 5] = 0
            keccak_row([run[at], run[at + 1], run[at + 2], run[sib], run[sib + 2], run[sib + 3], run[sib + 4], run[sib + 5], PCS_CLOSE_HI], run[at + PCS_BLK:at + PCS_BLK + KECCAK_STATE], odd=1, out_odd=1, state=1)
        else:
            run[sib + 3] = run[at + 2]
            run[sib + 4] = PCS_PAD
            run[sib + 5] = 0
            run[sib + 6] = 0
            keccak_row([run[sib], run[sib + 2], last + run[at], run[at + 1], run[sib + 3], run[sib + 4], run[sib + 5], run[sib + 6], CLOSE], run[at + PCS_BLK:at + PCS_BLK + KECCAK_STATE], out_odd=1, state=1)
    return


def shake_window(node, k: Const):
    # A window of a path, QW levels whose order bits are k's. Returns a pointer to its run.
    run = StackBuf(PCS_RUN)
    shake_levels(run, node, k, QW)
    p = addr(run)
    return p


def shake_part(node, a: Const):
    # A path's part of a window: its first L levels, whose order bits are k's, for a = 2^L - 2 + k. Returns a pointer
    # to its run.
    run = StackBuf(PCS_RUN)
    if const(a // 30 != 0):
        shake_levels(run, node, a - 30, 5)
    elif const(a // 14 != 0):
        shake_levels(run, node, a - 14, 4)
    elif const(a // 6 != 0):
        shake_levels(run, node, a - 6, 3)
    elif const(a // 2 != 0):
        shake_levels(run, node, a - 2, 2)
    else:
        shake_levels(run, node, a, 1)
    p = addr(run)
    return p


@inline
def pcs_walk(leaf, wins, rec, w: Const):
    # A path's first w windows from its leaf's node, each window's order bits a dispatch; their runs into rec.
    # Returns a pointer to the node above them, the leaf's for none.
    up = leaf
    for v in unroll(0, w):
        window = wins[GEN ** v]
        assert log(window) < PCS_WINDOW_ARMS
        walked = match(log(window), range(0, PCS_WINDOW_ARMS), lambda k: shake_window(up, k))
        rec[GEN ** v] = walked
        up = walked * GEN ** PCS_TOP
    return up


def pcs_same_digest(n0, n1, n2, s0, s1, s2):
    # The node (0, d0) (d1, d2) (d3, d4) and the sibling (d0, d1) (d2, d3) (d4, 0) are one digest: the sibling's
    # first two cells split into their limbs, which weigh back to the node's cells.
    a0, a1 = split_limbs(s0)
    a2, a3 = split_limbs(s1)
    assert n0 == Y_TOWER * a0
    assert n1 == a1 + Y_TOWER * a2
    assert n2 == a3 + Y_TOWER * s2
    return


@inline
def pcs_parted(owins, wins, tabs, i: Const, above: Const, b: Const):
    # The position of windows `wins` follows that of `owins`, and they part at bit b of window i: the same `above`
    # windows above it, the cap leaf's index the last of them, and the same bits of it above b, which is 0 there
    # and 1 here (`exponent_tables`' split tables). Returns g^(the window's bits above b).
    for j in unroll(i + 1, i + 1 + above):
        assert wins[GEN ** j] == owins[GEN ** j]
    there = tabs * owins[GEN ** i]
    here = tabs * wins[GEN ** i]
    upper = here[GEN ** (SPLIT_TAB + SPLIT_TAB_LEN + 2 ** QW * b)]
    assert upper == there[GEN ** (SPLIT_TAB + 2 ** QW * b)]
    return upper


@inline
def pcs_reach(leaf, rec, prev, xi, cap, flags, c: Const, w: Const):
    # A path of w windows that no earlier one meets below the cap: the first of all, c = PCS_TIE_FIRST, the one the
    # level's walk counter xi = g^0 opens, or one whose cap leaf's index is above that of the path before. It is
    # hashed whole, up to its cap leaf, no earlier position's: the leaf's flag, which the cap check carries to the
    # root, and its digest, which the path's top node must be.
    wins = rec[GEN ** REC_WINS]
    index = wins[GEN ** w]
    if const(c == PCS_TIE_FIRST):
        assert xi == GEN ** 0
    else:
        pwins = prev[GEN ** REC_WINS]
        assert log(pwins[GEN ** w]) < log(index)
    top = pcs_walk(leaf, wins, rec, w)
    flag = flags * index
    flag[GEN ** 0] = 1
    node = cap * index ** 3
    for j in unroll(0, 3):
        node[GEN ** j] = top[GEN ** j]
    rec[GEN ** REC_REST] = GEN ** 0
    return


@inline
def pcs_same(leaf, rec, prev, w: Const):
    # A path of w windows at the position of the one before it, prev: its windows, the cap leaf's index the last,
    # its row's fold and its leaf's node are the other's. It hashes no level. Its hinted row is bound by that
    # digest and that fold only: the rows themselves are not compared.
    wins = rec[GEN ** REC_WINS]
    pwins = prev[GEN ** REC_WINS]
    for j in unroll(0, w + 1):
        assert wins[GEN ** j] == pwins[GEN ** j]
    assert rec[GEN ** REC_FOLD] == prev[GEN ** REC_FOLD]
    pleaf = prev[GEN ** REC_LEAF]
    for j in unroll(0, 3):
        assert leaf[GEN ** j] == pleaf[GEN ** j]
    rec[GEN ** REC_REST] = GEN ** (QW * w)
    return


@inline
def pcs_merge(leaf, rec, prev, links, xi, tabs, d: Const, w: Const):
    # A path of w windows that parts from the one before it, prev, d levels below the cap's leaves, at bit b of
    # window i: there the path before goes left and this one right, and above that level the two paths are one. This
    # path is hashed up to its node at that level only, i windows then the bits below b of the next (`shake_part`),
    # and that node is the right sibling of an earlier path's: the owner's, hinted as g^(its place in the level's
    # walk). The checks on the owner: it is an earlier path (its place is below this one's), it hashed that level (its
    # rest is at most d), and this path's position parts from its position at the same bit, the owner's bit 0 and
    # this one's 1, so the owner's node at that level is the left child of the same parent. The owner hashed that
    # parent from its own node and its hinted sibling there, which must be this path's node (`pcs_same_digest`).
    # So this node is authenticated as the owner's sibling is: the owner's hashes go on from that parent, up to the
    # cap or to the level where the owner itself meets a path before it, whose place is lower. Each step of that
    # chain goes to an earlier path and a higher level, and the first path is hashed up to the cap, so it ends at a
    # cap leaf. The honest owner is the first path in position order under that parent, the one path that hashes
    # it: the last path before this one whose rest is at most d.
    above = const(d // QW)
    i = const(w - 1 - above)
    b = const(QW - 1 - d % QW)
    wins = rec[GEN ** REC_WINS]
    upper = pcs_parted(prev[GEN ** REC_WINS], wins, tabs, i, above + 1, b)
    owner = hint_witness("pcs_owners")
    assert log(owner) < log(xi)
    orec = links * (owner * GEN) ** PCS_REC
    reach = StackBuf(1)
    reach[0] = GEN ** d
    assert log(orec[GEN ** REC_REST]) < log(reach[0] * GEN)
    again = pcs_parted(orec[GEN ** REC_WINS], wins, tabs, i, above + 1, b)
    node = pcs_walk(leaf, wins, rec, i)
    if const(b != 0):
        if const(b + 1 == QW):
            part = wins[GEN ** i] * INV_GEN * INV_GEN
        else:
            power = upper
            for sq in unroll(0, b + 1):
                power = power * power
            part = wins[GEN ** i] / power * INV_GEN * INV_GEN
        assert log(part) < PCS_PART_ARMS
        run = match(log(part), range(0, PCS_PART_ARMS), lambda a: shake_part(node, a))
        rec[GEN ** i] = run
        node = run * GEN ** (PCS_BLK * b)
    orun = orec[GEN ** i]
    sib = const(PCS_BLK * b + PCS_SIB)
    pcs_same_digest(node[GEN ** 0], node[GEN ** 1], node[GEN ** 2], orun[GEN ** sib], orun[GEN ** (sib + 2)], orun[GEN ** (sib + 1)])
    rec[GEN ** REC_REST] = GEN ** (d + 1)
    return


def pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags, c: Const, w: Const):
    # A query's path of w windows from its leaf's node, by its tie c to the path before it in position order, prev.
    if const(c // 2 == 0):
        pcs_reach(leaf, rec, prev, xi, cap, flags, c, w)
    elif const(c == PCS_TIE_SAME):
        pcs_same(leaf, rec, prev, w)
    else:
        pcs_merge(leaf, rec, prev, links, xi, tabs, c - PCS_TIE_LEVEL, w)
    return 0


def pcs_cap_node(node, kid):
    # The cap node at `node` is the hash of its children, the six cells at `kid`: the left one as it lies, the
    # right one's lanes moved to the even layout, before the padding. Each child's first cell holds its first lane
    # in its high limb and nothing below it.
    l0 = kid[GEN ** 0]
    r0 = kid[GEN ** 3] * Y_INV
    assert_in_k(l0 * Y_INV, r0)
    r1, r2 = split_limbs(kid[GEN ** 4])
    r3, r4 = split_limbs(kid[GEN ** 5])
    tail = StackBuf(4)
    tail[0] = r2 + Y_TOWER * r3
    tail[1] = r4 + PCS_PAD_HI
    tail[2] = 0
    tail[3] = 0
    out = StackBuf(KECCAK_STATE)
    for j in unroll(0, 3):
        out[j] = node[GEN ** j]
    keccak_row([l0, kid[GEN ** 1], kid[GEN ** 2], r0 + Y_TOWER * r1, tail[0], tail[1], tail[2], tail[3], PCS_CLOSE_HI], out, odd=1, out_odd=1, state=1)
    return


def pcs_cap_hints(depth: Const):
    # A cap of `depth` levels below the root, in two buffers: node x's digest at cells 3 x to 3 x + 3 of cap, the
    # root x = 1, and its flag at cell x of flags. Every digest and every flag below the root's are hinted, and the
    # root's flag is 1: it is always hashed. Nothing reads the cells below the root's, which are 0. `pcs_cap` checks
    # every flagged node against its children. Returns cap, flags and g^(2^depth), the cap's leaves.
    cap = HeapBuf(GEN ** (3 * 2 ** (depth + 1)))
    flags = HeapBuf(GEN ** (2 ** (depth + 1)))
    cap[GEN ** 0] = 0
    flags[GEN ** 0] = 0
    flags[GEN] = 1
    hint_witness(cap[3:3 * 2 ** (depth + 1)], "pcs_caps")
    hint_witness(flags[2:2 ** (depth + 1)], "pcs_cap_active")
    nodes_g = GEN ** (2 ** depth)
    pcs_cap(cap, flags, nodes_g)
    return cap, flags, nodes_g


def pcs_cap(cap, flags, nodes_g):
    # A tree's top levels, down to its nodes_g = g^(2^depth) cap leaves: node x's digest at cells 3 x to 3 x + 3 of
    # cap, the root x = 1, and its flag at cell x of flags (`pcs_cap_hints`). A flagged node is the hash of its
    # children. An unflagged one pins its children's flags to zero, so a flagged node's parent is flagged too, up to
    # the root, which is always hashed. The queries flag the cap leaves they reach (`pcs_reach`).
    for xn in mul_range(GEN, nodes_g):
        kids = xn * xn
        if flags[xn] != 0:
            pcs_cap_node(cap * xn ** 3, cap * kids ** 3)
        else:
            kflag = flags * kids
            kflag[GEN ** 0] = 0
            kflag[GEN] = 0
    return


def pcs_queries(cap, flags, eqw, queries, tabs, n_g, base: Const, w: Const):
    # A level's n_g = g^n queries, each opened once (`open_query`), in the order of their positions: its row hashed
    # (`pcs_leaf0` at level 0, base = 1), then its path, of w windows below the cap, by its hinted tie g^met to the
    # path before it (`pcs_path`), below PCS_TIE_LEVEL + QW w, a literal for each w. A path's record follows the
    # one before it in links. The first one's follows a record whose windows pointer is 0, through which no tie but
    # PCS_TIE_FIRST can read.
    links = HeapBuf((n_g * GEN) ** PCS_REC)
    links[GEN ** REC_WINS] = 0
    n_last = n_g * INV_GEN
    for xi in mul_range(1, n_g):
        prev = links * xi ** PCS_REC
        rec = prev * GEN ** PCS_REC
        query, met = open_query(queries, n_last, xi)
        if const(base == 1):
            leaf = pcs_leaf0(eqw, query)
        else:
            leaf = pcs_leaf1(eqw, query)
        rec[GEN ** REC_WINS] = query[GEN ** Q_WINS]
        rec[GEN ** REC_FOLD] = query[GEN ** Q_FOLD]
        rec[GEN ** REC_LEAF] = leaf
        if const(w == 1):
            assert log(met) < 9
            tied = match(log(met), range(0, 9), lambda c: pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags, c, 1))
        elif const(w == 2):
            assert log(met) < 15
            tied = match(log(met), range(0, 15), lambda c: pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags, c, 2))
        elif const(w == 3):
            assert log(met) < 21
            tied = match(log(met), range(0, 21), lambda c: pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags, c, 3))
        else:
            assert log(met) < 27
            tied = match(log(met), range(0, 27), lambda c: pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags, c, 4))
    return 0


def pcs_tree(queries, alphas, tabs, n_g, capsel, wsel, base: Const, folds: Const):
    # A level's tree: its cap hinted and checked up to its root, and its queries opened and walked into it, which
    # leaves every query's fold in its cell. Every opened row folds by the eq table of the level's challenges.
    # capsel = g^(depth - PCS_CAP_MIN), for a cap of nodes_g = g^(2^depth) leaves. Returns the root's node.
    eqs = HeapBuf(GEN ** (2 ** (folds + 1) - 2))
    assert log(capsel) < PCS_CAPS
    assert log(wsel) < PCS_WINDOWS
    eqtree(alphas, eqs, folds)
    eqw = eqs * GEN ** (2 ** folds - 2)
    cap, flags, nodes_g = match(log(capsel), range(0, PCS_CAPS), lambda c: pcs_cap_hints(c + PCS_CAP_MIN))
    leaves = cap * nodes_g ** 3
    reached = flags * nodes_g
    opened = match(log(wsel), range(0, PCS_WINDOWS), lambda w: pcs_queries(leaves, reached, eqw, queries, tabs, n_g, base, w + 1))
    return cap[GEN ** 3], cap[GEN ** 4], cap[GEN ** 5]


@inline
def pcs_grind_round(sp, cursor, claim, tabs, nbits: Const):
    # `plain_round` with a grind of nbits bits before its challenge: the nonce is the round's third word, and its
    # permutation draws the challenge.
    rate = StackBuf(8)
    c0, cursor = fs_next(rate, 0, cursor)
    c2, cursor = fs_next(rate, 1, cursor)
    nxt = fs_absorb_nonce(sp, rate, 2, cursor[GEN ** 0])
    r, pow_lane = challenge_lanes(nxt)
    grind_check(pow_lane, tabs, nbits)
    return fs_ptr(nxt), c0 + r * (claim + (1 + r) * c2), r


def pcs_fold_rounds(fs0, cursor, claim, alphas, tabs, rounds_g, nbits: Const):
    # A level's rounds_g = g^rounds fold rounds, each after a grind of nbits bits, none when nbits is 0: the
    # challenges into alphas. Returns the sponge, the cursor and the claim after them.
    chain = HeapBuf((rounds_g * GEN) ** PAIR_SLOTS)
    chain[GEN ** 0] = fs0
    chain[GEN ** 1] = claim
    for xr in mul_range(1, rounds_g):
        rd = chain * xr ** PAIR_SLOTS
        if const(nbits == 0):
            fs, cur, folded, alpha = plain_round(rd[GEN ** 0], cursor * xr ** 2, rd[GEN ** 1])
        else:
            fs, folded, alpha = pcs_grind_round(rd[GEN ** 0], cursor * xr ** 3, rd[GEN ** 1], tabs, nbits)
        rd[GEN ** 2] = fs
        rd[GEN ** 3] = folded
        alphas[xr] = alpha
    end = chain * rounds_g ** PAIR_SLOTS
    if const(nbits == 0):
        after = cursor * rounds_g ** 2
    else:
        after = cursor * rounds_g ** 3
    return end[GEN ** 0], after, end[GEN ** 1]


def pcs_power(x, n_g):
    # x^n for n_g = g^n, n below 2^PCS_Q_BITS: n's bits are advice, pinned by rebuilding g^n from them.
    bits = StackBuf(PCS_Q_BITS)
    hint_decompose_bits_exponent(bits, n_g, PCS_Q_BITS)
    rebuilt = GEN ** 0
    power = GEN ** 0
    square = x
    for k in unroll(0, PCS_Q_BITS):
        b = bits[k]
        bits[k] = b * b
        rebuilt *= 1 + b * (1 + GEN ** (2 ** k))
        power *= 1 + b * (1 + square)
        square = square * square
    assert rebuilt == n_g
    return power


def pcs_level(lv, ls, pt, tabs, base: Const, folds: Const):
    # A level before the final one, from its record lv and its shape ls: its fold rounds, whose challenges go to
    # pt; the next level's root, the out-of-domain point and value, the query nonce; its positions and its batching
    # challenge lam; its tree, whose root is the one the transcript carries. Leaves in lv what `pcs_glued` reads,
    # and in the next record what the next level starts from: the claim takes lam times the out-of-domain value
    # here, and lam^2 times the query batch in `pcs_glued`.
    fs0 = lv[GEN ** LV_FS]
    cursor = lv[GEN ** LV_CURSOR]
    claim = lv[GEN ** LV_CLAIM]
    grind_g = ls[GEN ** LS_GRIND]
    stored = ls[GEN ** LS_SQZ]
    musel = ls[GEN ** LS_MUSEL]
    pair = ls[GEN ** LS_PAIR]
    n_g = ls[GEN ** LS_Q]
    wsel = ls[GEN ** LS_W]
    ood = HeapBuf(PCS_MU_CAP)
    queries = HeapBuf(4 * LIG_POS_CAP)
    assert log(grind_g) < PCS_GRIND_ARMS
    assert log(musel) < PCS_MUS
    assert log(pair) < PCS_PAIRS
    assert log(stored) < PCS_SQZ_CAP - 2
    sqz_g = stored * GEN ** 2
    assert log(n_g) < PCS_Q_CAP
    fs0, cursor, claim = match(log(grind_g), range(0, PCS_GRIND_ARMS), lambda b: pcs_fold_rounds(fs0, cursor, claim, pt, tabs, GEN ** folds, b))
    rate = StackBuf(8)
    root_lo, cursor = fs_next(rate, 0, cursor)
    root_hi, cursor = fs_next_cell(rate, 1, cursor)
    sz, z_first = squeeze(fs0, rate, 2)
    zp = fs_ptr(sz)
    zp = match(log(musel), range(0, PCS_MUS), lambda m: squeeze_point_from(zp, z_first, ood, m + PCS_MU_MIN))
    rate = StackBuf(8)
    ood_y, cursor = fs_next(rate, 0, cursor)
    sq = fs_absorb_nonce(zp, rate, 1, cursor[GEN ** 0])
    cursor = cursor * GEN
    word0, pow0 = challenge_lanes(sq)
    grind_check(pow0, tabs, QUERY_GRIND_BITS)
    fs0 = fs_ptr(sq)
    fs0 = match(log(pair), range(0, PCS_PAIRS), lambda p: level_positions(word0, fs0, queries, tabs, sqz_g, PCS_PAIR_DEPTH[p], PCS_PAIR_CAP[p]))
    no_rate = StackBuf(8)
    sl, lam = squeeze(fs0, no_rate, 0)
    lam_inv = 1 / (lam + is_zero(lam))  # any value at lam = 0, which scales every use
    r0, r1, r2 = pcs_tree(queries, pt, tabs, n_g, ls[GEN ** LS_CAP], wsel, base, folds)
    assert lv[GEN ** LV_ROOT_LO] == r0 * Y_INV + r1 * Y_TOWER
    assert lv[GEN ** LV_ROOT_HI] == r2
    lv[GEN ** LV_QUERIES] = queries
    lv[GEN ** LV_LAM] = lam
    lv[GEN ** LV_LAM_INV] = lam_inv
    lv[GEN ** LV_SCALE] = lam * lam * pcs_power(lam, n_g)
    lv[GEN ** LV_OOD] = ood
    nxt = lv * GEN ** PCS_LV
    nxt[GEN ** LV_FS] = fs_ptr(sl)
    nxt[GEN ** LV_CURSOR] = cursor
    nxt[GEN ** LV_CLAIM] = claim + lam * ood_y
    nxt[GEN ** LV_ROOT_LO] = root_lo
    nxt[GEN ** LV_ROOT_HI] = root_hi
    return


def pcs_final_scaled(msg, hs, yr: Const):
    # The final polynomial scaled by the What_i normalizers of its basis elements, so a query evaluates it at the
    # unnormalized W_i(x).
    vanish = const(yr * (yr + 1) // 2)
    for c in unroll(0, 2 ** yr):
        sc = 1
        for i in unroll(0, yr):
            if const((c // 2 ** i) % 2 == 1):
                sc = sc * VANISH_INVS_BY_COLS[vanish + i]
        hs[GEN ** c] = msg[GEN ** c] * sc
    return 0


def pcs_final_folds(queries, hs, n_g, yr: Const):
    final_folds(queries, hs, n_g, yr)
    return 0


def pcs_closing(fs0, cursor, claim, tail, yr: Const):
    # The closing sumcheck over the final polynomial's yr variables, its challenges into tail.
    for j in unroll(0, yr):
        fs0, cursor, claim, r = plain_round(fs0, cursor, claim)
        tail[GEN ** j] = r
    return fs0, claim


def pcs_final(lv, ls, pt, tabs, yrsel):
    # The final level, from its record lv and its shape ls: its fold rounds, whose challenges go to pt; the final
    # polynomial of yrsel = g^(variables - 1) variables and the query nonce; its positions and its tree, each query
    # a check against the polynomial (`final_folds`); the closing sumcheck, whose challenges follow the level's in
    # pt. Returns the closing claim and the final polynomial at the closing point.
    fs0 = lv[GEN ** LV_FS]
    cursor = lv[GEN ** LV_CURSOR]
    claim = lv[GEN ** LV_CLAIM]
    grind_g = ls[GEN ** LS_GRIND]
    stored = ls[GEN ** LS_SQZ]
    pair = ls[GEN ** LS_PAIR]
    n_g = ls[GEN ** LS_Q]
    wsel = ls[GEN ** LS_W]
    final_msg = HeapBuf(2 ** PCS_YR_CAP)
    hs = HeapBuf(2 ** PCS_YR_CAP)
    queries = HeapBuf(4 * LIG_POS_CAP)
    assert log(grind_g) < PCS_GRIND_ARMS
    assert log(yrsel) < PCS_YR_CAP
    assert log(pair) < PCS_PAIRS
    assert log(stored) < PCS_SQZ_CAP - 2
    sqz_g = stored * GEN ** 2
    assert log(n_g) < PCS_Q_CAP
    fs0, cursor, claim = match(log(grind_g), range(0, PCS_GRIND_ARMS), lambda b: pcs_fold_rounds(fs0, cursor, claim, pt, tabs, GEN ** PCS_FOLD, b))
    word0, pow0, fs0, cursor = match(log(yrsel), range(0, PCS_YR_CAP), lambda y: opening_message(fs0, cursor, final_msg, 2 ** (y + 1), 1))
    grind_check(pow0, tabs, QUERY_GRIND_BITS)
    fs0 = match(log(pair), range(0, PCS_PAIRS), lambda p: level_positions(word0, fs0, queries, tabs, sqz_g, PCS_PAIR_DEPTH[p], PCS_PAIR_CAP[p]))
    scaled = match(log(yrsel), range(0, PCS_YR_CAP), lambda y: pcs_final_scaled(final_msg, hs, y + 1))
    r0, r1, r2 = pcs_tree(queries, pt, tabs, n_g, ls[GEN ** LS_CAP], wsel, 0, PCS_FOLD)
    assert lv[GEN ** LV_ROOT_LO] == r0 * Y_INV + r1 * Y_TOWER
    assert lv[GEN ** LV_ROOT_HI] == r2
    checked = match(log(yrsel), range(0, PCS_YR_CAP), lambda y: pcs_final_folds(queries, hs, n_g, y + 1))
    tail = pt * GEN ** PCS_FOLD
    fs0, claim = match(log(yrsel), range(0, PCS_YR_CAP), lambda y: pcs_closing(fs0, cursor, claim, tail, y + 1))
    yr_at_tail = match(log(yrsel), range(0, PCS_YR_CAP), lambda y: fold_final_msg(final_msg, tail, y + 1))
    return claim, yr_at_tail


def pcs_vanish_invs(invs, mu: Const):
    # The inverses of the subspace-vanishing values of mu columns.
    for t in unroll(0, mu):
        invs[GEN ** t] = VANISH_INVS_BY_COLS[mu * (mu + 1) // 2 + t]
    return 0


def pcs_basis_row(pts, row, invs, scale, mu_g):
    # A level's column weight prod_t (1 + c_t (1 + What_t(x))) over its mu_g = g^mu challenges c_t at pts, factored
    # as in `open_stacked`: b_t = c_t invs_t comes out of every factor, which leaves row[t] = (1 + c_t) / b_t for
    # `level_residual`, and the b_t scale the level's sum once. Returns scale times the b_t, the product of the
    # challenges, and whether that is zero: then every division takes 1, the scale is zero, and
    # `level_residual_slow` sums the level.
    ac = HeapBuf(mu_g * GEN)
    sc = HeapBuf(mu_g * GEN)
    ac[GEN ** 0] = GEN ** 0
    for xt in mul_range(1, mu_g):
        ac[xt * GEN] = ac[xt] * pts[xt]
    after = ac[mu_g]
    zero = is_zero(after)
    nonzero = 1 + zero
    sc[GEN ** 0] = scale
    for xt in mul_range(1, mu_g):
        c = pts[xt]
        b = c * invs[xt]
        row[xt] = (1 + c) * (1 / (b * nonzero + zero))
        sc[xt * GEN] = sc[xt] * b
    return sc[mu_g], after, zero


def pcs_residual_slow(queries, pts, lam, zero, batches_g, rest_g, mu: Const, yr: Const):
    # `level_residual_slow` on a level of mu variables, its challenges the mu cells at pts: the last yr of them are
    # the run that function takes second.
    return level_residual_slow(queries, pts, pts * GEN ** (mu - yr), lam, zero, batches_g, rest_g, mu - yr, yr, mu * (mu + 1) // 2)


def pcs_glued(lv, ls, pts, pts1, acc):
    # A level's glued claims at the closing point, whose coordinates after the level's folds are at pts, 1 + them at
    # pts1: its out-of-domain claim's eq weight times lam, and its query batch's weight (`level_residual`, or
    # `level_residual_slow` on a zero challenge) times lam^2. Adds them to the running weight, acc[0], into acc[2],
    # and the batch's row folds, scaled by the challenges drawn after the level, to the running claim, acc[1],
    # into acc[3].
    queries = lv[GEN ** LV_QUERIES]
    lam = lv[GEN ** LV_LAM]
    lam_inv = lv[GEN ** LV_LAM_INV]
    scale = lv[GEN ** LV_SCALE]
    ood = lv[GEN ** LV_OOD]
    musel = ls[GEN ** LS_MUSEL]
    mu_g = ls[GEN ** LS_MU]
    qb = ls[GEN ** LS_QB]
    qr = ls[GEN ** LS_QR]
    invs = HeapBuf(PCS_MU_CAP)
    row = HeapBuf(PCS_MU_CAP)
    oc = HeapBuf(PCS_MU_CAP + 1)
    assert log(musel) < PCS_MUS
    assert log(mu_g) < PCS_MU_CAP
    assert log(qb) < PCS_QB_CAP
    assert log(qr) < RES_BATCH
    filled = match(log(musel), range(0, PCS_MUS), lambda m: pcs_vanish_invs(invs, m + PCS_MU_MIN))
    scaled, after, zero = pcs_basis_row(pts, row, invs, scale, mu_g)
    h, h_fold = match(log(musel), range(0, PCS_MUS), lambda m: level_residual(queries, row, lam_inv, qb, qr, m + PCS_MU_MIN))
    slow = match(log(musel), range(0, PCS_MUS), lambda m: pcs_residual_slow(queries, pts, lam, zero, qb, qr, m + PCS_MU_MIN, PCS_SLOW_YR[m]))
    eq_prefix_chain(oc, lam, ood, pts1, mu_g)
    acc[GEN ** 2] = acc[GEN ** 0] + scaled * h + slow + oc[mu_g]
    acc[GEN ** 3] = acc[GEN ** 1] + scale * after * h_fold
    return


def pcs_shape(shape, i: Const):
    # The levels of the opening of 2^(PCS_MIN_VARIABLES + i) words, into the shape record.
    levels = PCS_LEVELS[i]
    shape[GEN ** SH_MID] = GEN ** (levels - 2)
    shape[GEN ** SH_YR] = GEN ** (PCS_YR[i] - 1)
    shape[GEN ** SH_REST] = GEN ** (PCS_MIN_VARIABLES + i - PCS_FOLD_0)
    for l in unroll(0, levels):
        il = const(i * PCS_MAX_LEVELS + l)
        at = const(PCS_HEAD + PCS_LS * l)
        shape[GEN ** (at + LS_Q)] = GEN ** PCS_Q[il]
        shape[GEN ** (at + LS_QB)] = GEN ** (PCS_Q[il] // RES_BATCH)
        shape[GEN ** (at + LS_QR)] = GEN ** (PCS_Q[il] % RES_BATCH)
        shape[GEN ** (at + LS_SQZ)] = GEN ** (PCS_SQZ[il] - 2)
        shape[GEN ** (at + LS_GRIND)] = GEN ** PCS_GRIND[il]
        shape[GEN ** (at + LS_PAIR)] = GEN ** PCS_PAIR[il]
        shape[GEN ** (at + LS_W)] = GEN ** (PCS_W[il] - 1)
        shape[GEN ** (at + LS_CAP)] = GEN ** (PCS_CAPD[il] - PCS_CAP_MIN)
        if const(l + 1 != levels):
            shape[GEN ** (at + LS_MUSEL)] = GEN ** (PCS_MU[il] - PCS_MU_MIN)
            shape[GEN ** (at + LS_MU)] = GEN ** PCS_MU[il]
    return 0


def pcs_open(nsel, crec, point, oodp, tabs):
    # One opening, of the claim whose record is crec, of nsel = g^(n - PCS_MIN_VARIABLES) variables: its root's five
    # lanes at crec[0..5), its out-of-domain value at 5, its value at 6 and its transcript seed's three cells at 7,
    # its point at `point` and its out-of-domain point at oodp. The opening's scalars are one hinted run, walked in
    # protocol order. The closing check is lean_pcs_verifier's: the weight eq(point, .) + eps eq(oodp, .) at the
    # closing point rotated left by level 0's folds, plus the glued claims' weights, times the final polynomial at
    # the closing point, is the closing claim.
    shape = HeapBuf(PCS_HEAD + PCS_LS * PCS_MAX_LEVELS)
    stream = HeapBuf(PCS_STREAM_CAP)
    pt = HeapBuf(PCS_MAX_VARIABLES)
    pt1 = HeapBuf(PCS_MAX_VARIABLES)
    chain = HeapBuf(PCS_LV * (PCS_MAX_LEVELS + 1))
    acc = HeapBuf(2 * PCS_MAX_LEVELS)
    eqc = HeapBuf(4 * (PCS_MAX_VARIABLES + 1))
    assert log(nsel) < PCS_N_SIZES
    shaped = match(log(nsel), range(0, PCS_N_SIZES), lambda i: pcs_shape(shape, i))
    hint_witness(stream[0:PCS_STREAM_CAP], "pcs_stream")
    # The sponge's first permutation takes the seed as its first lanes, from the zero state; the first challenge
    # batches the claim with the commitment's out-of-domain claim.
    sp = StackBuf(KECCAK_STATE)
    keccak_cells([crec[GEN ** 7], crec[GEN ** 8], crec[GEN ** 9], 0], sp, final=0)
    no_rate = StackBuf(8)
    se, eps = squeeze(sp, no_rate, 0)
    chain[GEN ** LV_FS] = fs_ptr(se)
    chain[GEN ** LV_CURSOR] = stream
    chain[GEN ** LV_CLAIM] = crec[GEN ** 6] + eps * crec[GEN ** 5]
    chain[GEN ** LV_ROOT_LO] = crec[GEN ** 0] + Y_TOWER * crec[GEN ** 1] + Y_SQ * crec[GEN ** 2]
    chain[GEN ** LV_ROOT_HI] = crec[GEN ** 3] + Y_TOWER * crec[GEN ** 4]
    levels = shape * GEN ** PCS_HEAD
    final = StackBuf(1)
    final[0] = shape[GEN ** SH_MID] * GEN
    last = final[0]
    assert log(last) < PCS_MAX_LEVELS
    pcs_level(chain, levels, pt, tabs, 1, PCS_FOLD_0)
    for xl in mul_range(GEN, last):
        pcs_level(chain * xl ** PCS_LV, levels * xl ** PCS_LS, pt * GEN * xl ** PCS_FOLD, tabs, 0, PCS_FOLD)
    claim, yr_at_tail = pcs_final(chain * last ** PCS_LV, levels * last ** PCS_LS, pt * GEN * last ** PCS_FOLD, tabs, shape[GEN ** SH_YR])
    plussed = match(log(nsel), range(0, PCS_N_SIZES), lambda i: plus_one_run(pt1, pt, i + PCS_MIN_VARIABLES))
    acc[GEN ** 0] = 0
    acc[GEN ** 1] = claim
    for xl in mul_range(1, last):
        after = GEN ** PCS_FOLD_0 * xl ** PCS_FOLD
        pcs_glued(chain * xl ** PCS_LV, levels * xl ** PCS_LS, pt * after, pt1 * after, acc * xl ** 2)
    total = acc * last ** 2
    # The claim's two weights: coordinate j of a point meets the closing point's coordinate PCS_FOLD_0 + j, and the
    # last PCS_FOLD_0 its first.
    rest = shape[GEN ** SH_REST]
    eq1 = eqc * GEN ** (PCS_MAX_VARIABLES + 1)
    eq2 = eq1 * GEN ** (PCS_MAX_VARIABLES + 1)
    eq3 = eq2 * GEN ** (PCS_MAX_VARIABLES + 1)
    eq_prefix_chain(eqc, 1, point, pt1 * GEN ** PCS_FOLD_0, rest)
    eq_prefix_chain(eq1, eqc[rest], point * rest, pt1, GEN ** PCS_FOLD_0)
    eq_prefix_chain(eq2, eps, oodp, pt1 * GEN ** PCS_FOLD_0, rest)
    eq_prefix_chain(eq3, eq2[rest], oodp * rest, pt1, GEN ** PCS_FOLD_0)
    assert (total[GEN ** 0] + eq1[GEN ** PCS_FOLD_0] + eq3[GEN ** PCS_FOLD_0]) * yr_at_tail == total[GEN ** 1]
    return


# ============================ a raw signature's claims ============================
# A raw signature's check builds its claim's cells, its message digest's input cells and its hashes' first cell from one
# hint h (`claim_cells`): P's five 32-bit words P[0..4] to P[16..20], the root's last four bytes, its limbs root[0..8]
# and root[8..16], and the message's five limbs. The digest's input is R | P | root | FRAME | M | tail, 16 bytes a cell:
# P and the root sit 20 bytes past the claim's, so P's words are a limb's halves and the root's limbs whole, and the
# message fills cells 5 to 7 from their start. Every hinted piece is in K, and the 32-bit ones are below 2^32
# (`range_row`), so every cell holds the bytes it names. The top node of the signature's path writes the root into the
# digest input's cells 2 and 3, so the signature is the key's.


@inline
def range_row(a, ka: Const, b, kb: Const, c2):
    # One KECCAK row whose reads bound values, its output unused. A value slot's bytes 20 to 32 are zero, so the second
    # cell of each slot, a[ka + 1] and b[kb + 1], read in place, is (v, 0, 0) for a v below 2^32: in K, with no
    # assert_in_k. Message cell 2 is zero from byte 42, so c2 = Y_TOWER u for u in K is u below 2^16.
    spare = StackBuf(2)
    keccak_row([0, 0, c2, 0, 0, 0, 0, 0, 0], spare, x0=a[ka:ka + 2], x1=b[kb:kb + 2], val=1, place=0)
    return


@inline
def claim_cells(signer, h, r, dg, frame0, tail):
    # Writes the claim's cells into `signer` and the digest input's cells 1, 2, 3, 5, 6 and 7 into dg, from the claim's
    # hint h, R's last four bytes r, FRAME's first four bytes frame0 (at bit 32) and the input's bytes after the
    # message, `tail`. Returns the hashes' first cell, P[0..16].
    q = h[3] + X32 * h[4]
    dg[1] = r + X32 * h[0] + Y_TOWER * (h[1] + X32 * h[2])
    dg[2] = q + Y_TOWER * h[6]
    dg[3] = h[7] + Y_TOWER * (h[5] + frame0)
    dg[5] = h[8] + Y_TOWER * h[9]
    dg[6] = h[10] + Y_TOWER * h[11]
    dg[7] = h[12] + Y_TOWER * tail
    signer[GEN ** 0] = h[6] + Y_TOWER * h[7]
    signer[GEN] = dg[1] + r + h[5]
    signer[GEN ** 2] = q + Y_TOWER * h[8]
    signer[GEN ** 3] = h[9] + Y_TOWER * h[10]
    signer[GEN ** 4] = h[11] + Y_TOWER * h[12]
    return h[0] + X32 * h[1] + Y_TOWER * (h[2] + X32 * h[3])


@inline
def adrs_words(w2: Const, w3: Const):
    # The address words w2 and w3 where cell 2 holds them, one constant: w2's last byte at bit 40, BE32(w3)'s first two
    # bytes at bits 48 to 64 and its last two at 64 to 80.
    return const(w2 * W2_AT + (w3 // 2 ** 24) % 256 * 2 ** 48 + (w3 // 2 ** 16) % 256 * 2 ** 56 + (w3 // 2 ** 8) % 256 * 2 ** 64 + w3 % 256 * W3_AT)


@inline
def byte_value(tabs, e):
    # A byte hinted in the exponent, range checked, as the K value of its bits: the window table's entry.
    assert log(e) < BYTE_VALUES
    return tabs[e]


@inline
def th_value(c0, t, a, src, out, k: Const, at: Const, place: Const):
    # The hash of one value, the slot src[2 k..2 k + 2], under the address cells t and a: its value written at byte
    # `place` of out's cells from `at`, two, three when `place` is 14.
    keccak_row([c0, t, a, 0, 0, 0, 0, 0, CLOSE], out[at:at + 2 + place // 14], x0=src[2 * k:2 * k + 2], x1=[1, 0], val=1, place=place)
    return


@inline
def chain_end(c0, tc, a, src, vals, grid, k: Const, i: Const):
    # A chain's last step, from the slot src[2 k..2 k + 2], its end the key's input value i: the slot vals[2 i..2 i + 2]
    # for the first two, else the bytes 42 + 20 i on of the key's stream, where grid cell 0 is stream cell GRID_AT.
    if const(i // 2 == 0):
        th_value(c0, tc, a, src, vals, k, 2 * i, 0)
    else:
        th_value(c0, tc, a, src, grid, k, (42 + 20 * i) // 16 - GRID_AT, (42 + 20 * i) % 16)
    return


@inline
def step_words(ja, kp, steps: Const):
    # Writes ja[j], a chain step's address cell 2 but for the chain's word w2: the key pair's last bytes kp plus the
    # step's word w3 = j, for each of the `steps` steps.
    ja[0] = kp
    for j in unroll(1, steps):
        ja[j] = kp + adrs_words(0, j)
    return


@inline
def wots_chain(c0, tc, ja, grid, vals, starts, i: Const, d: Const, steps: Const):
    # Chain i, either scheme's, from digit d to its end: step j hashes the slot the step before wrote, the first the
    # hinted start starts[2 i..2 i + 2], under the address cells tc and ja[j] (`step_words`) plus the word w2 = i, the
    # last writing the end (`chain_end`). A chain at the top digit is its own end, the hinted start.
    if const(d == steps):
        if const(i // 2 == 0):
            vals[2 * i] = starts[2 * i]
            vals[2 * i + 1] = starts[2 * i + 1]
    else:
        src = starts
        k = i
        for j in unroll(d, steps):
            a = ja[j]
            if const(i != 0):
                a = ja[j] + adrs_words(i, 0)
            if const(j + 1 == steps):
                chain_end(c0, tc, a, src, vals, grid, k, i)
            else:
                nxt = StackBuf(2)
                th_value(c0, tc, a, src, nxt, k, 0, 0)
                src = nxt
                k = 0
    return


@inline
def stream_hash(c0, t, kp, vals, grid, states, out, last: Const, blocks: Const):
    # Th(P, A, stream) over `blocks` blocks, the address A's cells t and kp, the stream's values 0 and 1 the slots vals
    # and its cells from GRID_AT to `last` the grid's, zero past it. Block 0 reads the values by `val`; block b > 0
    # reads its nine cells from stream cell 17 b // 2 in the layout of its parity, each XORed into the cell of the state
    # the block before wrote in that layout, then that state's capacity. The last block, an even one, adds the closing
    # byte and writes the hash into the slot `out`, the blocks before it their states into `states`.
    keccak_row([c0, t, kp, 0, grid[0], grid[1], grid[2], grid[3], grid[4]], states[0:KECCAK_STATE], x0=vals[0:2], x1=vals[2:4], val=1, state=1, out_odd=1)
    for b in unroll(1, blocks):
        m = const(17 * b // 2)
        at = const(KECCAK_STATE * (b - 1))
        x = StackBuf(9)
        for j in unroll(0, 9):
            if const((m + j) // (last + 1) == 0):
                x[j] = grid[m + j - GRID_AT] + states[at + j]
            else:
                if const(j == 8):
                    if const(b + 1 == blocks):
                        x[j] = states[at + j] + CLOSE
                    else:
                        x[j] = states[at + j]
                else:
                    x[j] = states[at + j]
        # Cells 4 to 7 wholly past the stream's end are the state's own run, read in place.
        tail = x
        k = 4
        if const((m + 4) // (last + 1) != 0):
            tail = states
            k = const(at + 4)
        if const(b + 1 == blocks):
            keccak_row([x[0], x[1], x[2], x[3], tail[k], tail[k + 1], tail[k + 2], tail[k + 3], x[8]], out[0:2], cap=states[at + 9:at + KECCAK_STATE], odd=b % 2, place=0)
        else:
            keccak_row([x[0], x[1], x[2], x[3], tail[k], tail[k + 1], tail[k + 2], tail[k + 3], x[8]], states[at + KECCAK_STATE:at + 2 * KECCAK_STATE], cap=states[at + 9:at + KECCAK_STATE], odd=b % 2, state=1, out_odd=(b + 1) % 2)
    return


@inline
def th_node(c0, t, a, node_tail, cur, sib, out, z: Const, bit: Const, at: Const, place: Const):
    # Node z of a tree, over node z - 1 (the slot cur[2 z - 2..2 z]) and its sibling's slot in sib, the left one by
    # `bit`, under the address cells t and a, its message cells 4 to 7 node_tail: its value written at byte `place` of
    # out's cells from `at`, two, three when `place` is 14.
    if const(bit == 0):
        keccak_row([c0, t, a, 0, node_tail[0], node_tail[1], node_tail[2], node_tail[3], CLOSE], out[at:at + 2 + place // 14], x0=cur[2 * z - 2:2 * z], x1=sib[2 * z - 2:2 * z], val=1, place=place)
    else:
        keccak_row([c0, t, a, 0, node_tail[0], node_tail[1], node_tail[2], node_tail[3], CLOSE], out[at:at + 2 + place // 14], x0=sib[2 * z - 2:2 * z], x1=cur[2 * z - 2:2 * z], val=1, place=place)
    return


@inline
def node_tail_run():
    # A node's message cells 4 to 7, `th_node`'s node_tail: zero but for the padding's first byte after its two values.
    run = StackBuf(4)
    run[0] = 0
    run[1] = PAD_NODE
    run[2] = 0
    run[3] = 0
    return run


# ========================= leanXMSS signature verification ========================
# The claim's hint, R, the leaf index's windows, the digest's bytes in the exponent and the one-time key's stream are
# hinted; the cells of every hash are built as `claim_cells` and the section above say. The leaf index e rides the
# signature's witness, not the claim: his[w] is e >> (LX_WINDOW w), a field's value, each window hinted again in the
# exponent, range checked and dispatched on by the path (`lx_window`), so the index the keys and the digest hash is the
# one the path takes. Its bytes, most significant first, are BE32(e): the key pair's at the hashes' byte 30 (cell 1's
# bits 112 to 128, cell 2's bits 0 to 16) and the digest's tail.


@inline
def lx_group(c0, tc, ja, grid, vals, starts, powers, product, encoded, g: Const, v: Const):
    # The DIGIT_GROUP chains of byte g of the digest at the digits of its value v, most significant first. Folds the
    # digits' sum into `product`, in the exponent, and v into `encoded` where the digest's cell g // 16 holds byte g.
    for r in unroll(0, DIGIT_GROUP):
        wots_chain(c0, tc, ja, grid, vals, starts, const(DIGIT_GROUP * g + r), const(v // CHAIN_LENGTH ** (DIGIT_GROUP - 1 - r) % CHAIN_LENGTH), CHAIN_STEPS)
    return product * powers[DIGIT_SUMS[v]], encoded + const(v * 2 ** (8 * (g % 16)))


@inline
def lx_levels(c0, tt, node_tail, dg, cur, sib, q, w: Const, b: Const):
    # Window w of the path, whose index bits are b's: node z = LX_WINDOW w + s for s = 1 to LX_WINDOW, its children
    # ordered by bit s - 1 of b. Node z's address words are (z, e >> z): the arm's constant for z and b's bits from s,
    # plus q's cells of the windows above, each pinned by its window's arm. The top node writes the root into the digest
    # input's cells 2 and 3. Pins q's cells of window w, its part of the address words of the nodes below it.
    for s in unroll(1, LX_WINDOW + 1):
        z = const(LX_WINDOW * w + s)
        a = adrs_words(z, const(b // 2 ** s))
        for u in unroll(w + 1, LX_WINDOWS):
            a = a + q[const(4 * u * (u - 1) + z - 1)]
        if const(z == LX_HEIGHT):
            th_node(c0, tt, a, node_tail, cur, sib, dg, z, b // 2 ** (s - 1) % 2, 2, 8)
        else:
            th_node(c0, tt, a, node_tail, cur, sib, cur, z, b // 2 ** (s - 1) % 2, 2 * z, 0)
    if const(w != 0):
        for z in unroll(1, LX_WINDOW * w + 1):
            pin = adrs_words(0, const(b * 2 ** (LX_WINDOW * w - z)))
            q[const(4 * w * (w - 1) + z - 1)] = pin
    return


@inline
def lx_window(c0, tt, node_tail, dg, cur, sib, q, his, w: Const, b: Const):
    # `lx_levels`, returning his[w] as his[w + 1] and b spell it, which the dispatch writes where the hinted his[w]
    # already is.
    lx_levels(c0, tt, node_tail, dg, cur, sib, q, w, b)
    return his[w + 1] * GEN ** LX_WINDOW + b


@inline
def lx_top_window(c0, tt, node_tail, dg, cur, sib, q, w: Const, b: Const):
    # The top window, nothing above it: his[w] is b alone.
    lx_levels(c0, tt, node_tail, dg, cur, sib, q, w, b)
    return const(b)


@inline
def verify_lean_xmss(signer):
    # `signer` is one entry of the leanXMSS coverage table, written from the claim's hint (`claim_cells`).
    h = StackBuf(CLAIM_HINT)
    hint_witness(h, "lx_claim")
    # R's first 16 bytes as a cell, its last four in K.
    rnd = StackBuf(2)
    hint_witness(rnd, "lx_rand")
    # The one-time key's stream's last cell: its low limb and the last value's last two bytes, before the padding.
    edge = StackBuf(2)
    hint_witness(edge, "lx_stream_edge")
    # The hint's 32-bit words h[0..6] and rnd[1], each the second cell of a slot (`range_row`); the rest in K.
    for k in unroll(3, CLAIM_HINT // 2):
        assert_in_k(h[2 * k], h[2 * k + 1])
    assert_in_k(h[CLAIM_HINT - 1], edge[0])
    assert_in_k(edge[1], edge[1])
    first = [0, h[0]]
    range_row(h, 0, h, 1, Y_TOWER * edge[1])
    range_row(h, 2, h, 3, 0)
    range_row(h, 4, first, 0, 0)
    range_row(rnd, 0, rnd, 0, 0)

    his = StackBuf(LX_WINDOWS)
    hint_witness(his, "lx_index")
    windows = StackBuf(LX_WINDOWS)
    hint_witness(windows, "lx_windows")
    # The index's bytes, most significant first, each a window (b3 = e >> 24).
    b3 = his[3]
    b2 = his[2] + GEN ** 8 * his[3]
    b1 = his[1] + GEN ** 8 * his[2]
    b0 = his[0] + GEN ** 8 * his[1]
    kp = b1 + GEN ** 8 * b0
    tail = b3 + GEN ** 8 * b2 + GEN ** 16 * b1 + GEN ** 24 * b0 + X32
    dg = StackBuf(KECCAK_STATE)
    dg[4] = LX_FRAME
    dg[8] = CLOSE
    c0 = claim_cells(signer, h, rnd[1], dg, LX_FRAME0, tail)
    node_tail = node_tail_run()
    # The hashes' cells 1: a chain step's (type CHAIN, the key pair's first bytes), the one-time key's, a node's (key
    # pair 0).
    tc = h[4] + Y_TOWER * (GEN ** 48 * b3 + GEN ** 56 * b2)
    tpk = tc + LX_LEAF_TYPE
    tt = h[4] + LX_NODE_TYPE

    # The digest Keccak-256(R | P | root | FRAME | M | BE32(e)), one even row, its first 20 bytes the codeword's digits
    # placed in a slot.
    digest = StackBuf(2)
    keccak_row([rnd[0], dg[1], dg[2], dg[3], dg[4], dg[5], dg[6], dg[7], dg[8]], digest, place=0)

    # The codeword: its digits a byte at a time, each byte hinted in the exponent, range checked and dispatched on, the
    # arm walking its chains' remaining steps; the digits' sum must be the target, and the bytes the digest's.
    groups = StackBuf(V // DIGIT_GROUP)
    hint_witness(groups, "lx_digits")
    # Every chain's start, a slot each, in one entry, so that every signature pops as much. The start of a chain at the
    # top digit is its end.
    starts = StackBuf(2 * V)
    hint_witness(starts, "wots_chain")
    # The one-time key's stream from cell GRID_AT: zero, hinted from GRID0, the last one from its edge and the padding's
    # first byte.
    grid = StackBuf(LX_LAST - GRID_AT + 1)
    grid[0] = 0
    hint_witness(grid[1:LX_LAST - GRID_AT], "lx_stream")
    grid[LX_LAST - GRID_AT] = edge[0] + Y_TOWER * (edge[1] + GEN ** 16)
    vals = StackBuf(4)
    for g in unroll(0, V // DIGIT_GROUP):
        assert log(groups[g]) < DIGIT_GROUPS
    powers = StackBuf(DIGIT_GROUP * CHAIN_STEPS + 1)
    for s in unroll(0, DIGIT_GROUP * CHAIN_STEPS + 1):
        powers[s] = GEN ** s
    ja = StackBuf(CHAIN_STEPS)
    step_words(ja, kp, CHAIN_STEPS)
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    for g in unroll(0, 16):
        digit_product, encoded_lo = match(log(groups[g]), range(0, DIGIT_GROUPS), lambda v: lx_group(c0, tc, ja, grid, vals, starts, powers, digit_product, encoded_lo, g, v))
    for g in unroll(16, V // DIGIT_GROUP):
        digit_product, encoded_hi = match(log(groups[g]), range(0, DIGIT_GROUPS), lambda v: lx_group(c0, tc, ja, grid, vals, starts, powers, digit_product, encoded_hi, g, v))
    digest[0] = encoded_lo
    digest[1] = encoded_hi
    assert digit_product == GEN ** LX_TARGET_SUM

    # The one-time public key, Th(P, (WOTS_PK, e, 0, 0), ends), WOTS_BLOCKS rows (`stream_hash`): node 0.
    cur = StackBuf(2 * LX_HEIGHT)
    states = StackBuf(KECCAK_STATE * (WOTS_BLOCKS - 1))
    stream_hash(c0, tpk, kp, vals, grid, states, cur, LX_LAST, WOTS_BLOCKS)

    # The path, a window at a time, over the hinted siblings. q holds each window's part of the address words of the
    # nodes below it, window u's for nodes 1 to LX_WINDOW u from 4 u (u - 1), hinted and pinned by its arm.
    sib = StackBuf(2 * LX_HEIGHT)
    hint_witness(sib, "lx_sibs")
    q = StackBuf(4 * LX_WINDOWS * (LX_WINDOWS - 1))
    hint_witness(q, "lx_q")
    for w in unroll(0, LX_WINDOWS):
        assert log(windows[w]) < LX_WINDOW_ARMS
        if const(w + 1 == LX_WINDOWS):
            his[w] = match(log(windows[w]), range(0, LX_WINDOW_ARMS), lambda b: lx_top_window(c0, tt, node_tail, dg, cur, sib, q, w, b))
        else:
            his[w] = match(log(windows[w]), range(0, LX_WINDOW_ARMS), lambda b: lx_window(c0, tt, node_tail, dg, cur, sib, q, his, w, b))
    return


# ======================== leanSPHINCS signature verification ======================
# One KECCAK row a hash, as leanXMSS's. The message digest H_msg is one even row over the claim's cells (`claim_cells`),
# its 32 bytes written as two cells. Its bits name each FORS leaf and the hypertree's index: each window of them is
# hinted in the exponent and dispatched on, the arm hashing its levels, and its bits folded into the digest's cells
# where H_msg's output holds them; the bits no window reads are hinted in K, below their width. A FORS tree is its leaf,
# over the hinted secret, then its nodes over the hinted siblings; its top node writes its root into the FORS key's
# stream. Each layer's key signs the slot the hash below writes (the FORS key or the root below): the encoding
# reads it with the hinted counter's four bytes, its digits are dispatched one at a time (`sp_digit`), the key's rows
# follow, the last one its leaf, then its tree's path. The index's parts each address needs are hinted, each pinned by
# the arm of its window: the bottom and middle leaves, and per top window its part of the bottom tree, of the middle
# tree (the top leaf), and of the top key pair, big endian where the addresses hold them.


@inline
def sp_md_bits(acc, ch: Const, w: Const, k: Const, q: Const):
    # acc plus the bits digest cell q holds of FORS leaf ch's half w (0 the low one) at value k. A leaf's bits run most
    # significant first from digest bit SP_FORS_HEIGHT ch (base_2b), so the half's lowest is digest bit p and the
    # others below it: in p's byte from bit 7 - p % 8 up, then in the byte before from bit 0 up.
    p = const(SP_FORS_HEIGHT * ch + SP_FORS_HEIGHT - 1 - SP_FORS_HALF * w)
    n = const(p % 8 + 1)
    v = 0
    if const(n // SP_FORS_HALF != 0):
        if const(p // SP_CELL_BITS == q):
            v = const(k * 2 ** (8 * (p // 8 % 16) + 7 - p % 8))
    else:
        if const(p // SP_CELL_BITS == q):
            v = const(k % 2 ** n * 2 ** (8 * (p // 8 % 16) + 7 - p % 8))
        if const((p // 8 - 1) // 16 == q):
            v = const(v + k // 2 ** n * 2 ** (8 * ((p // 8 - 1) % 16)))
    return acc + v


@inline
def sp_fors_low(c0, tf, kp, node_tail, sec, cur, sib, fq, acc, ch: Const, b: Const, q: Const):
    # FORS tree ch's leaf, over its hinted secret, and its nodes 1 to SP_FORS_HALF, node z's children ordered by bit
    # z - 1 of b, the leaf index's low half. Node z's address words are (z, (ch, index) >> z): the arm's constant for z,
    # ch and b, plus kp and fq[z], the high half's, which its arm pins. Returns acc with b's bits, digest cell q's.
    for z in unroll(0, SP_FORS_HALF + 1):
        a = kp + fq[z] + adrs_words(z, const(ch * 2 ** (SP_FORS_HEIGHT - z) + b // 2 ** z))
        if const(z == 0):
            th_value(c0, tf, a, sec, cur, 0, 0, 0)
        else:
            th_node(c0, tf, a, node_tail, cur, sib, cur, z, b // 2 ** (z - 1) % 2, 2 * z, 0)
    return sp_md_bits(acc, ch, 0, b, q)


@inline
def sp_fors_low2(c0, tf, kp, node_tail, sec, cur, sib, fq, acc, acc_next, ch: Const, b: Const, q: Const):
    # `sp_fors_low` for a half across digest cells q and q + 1.
    return sp_fors_low(c0, tf, kp, node_tail, sec, cur, sib, fq, acc, ch, b, q), sp_md_bits(acc_next, ch, 0, b, q + 1)


@inline
def sp_fors_high(c0, tf, kp, node_tail, cur, sib, fq, rv, rgrid, acc, ch: Const, hb: Const, q: Const):
    # FORS tree ch's nodes from SP_FORS_HALF + 1 up, ordered by the bits of hb, the leaf index's high half, their
    # address words kp and the arm's constants. The top node writes the root, the FORS key's input value ch: the slot
    # rv[2 ch..2 ch + 2] for the first two, else the bytes 42 + 20 ch on of the key's stream. Pins fq, the high half's
    # part of the low nodes' address words, and returns acc with its bits.
    for z in unroll(0, SP_FORS_HALF + 1):
        pin = adrs_words(0, const(hb * 2 ** (SP_FORS_HALF - z)))
        fq[z] = pin
    for z in unroll(SP_FORS_HALF + 1, SP_FORS_HEIGHT + 1):
        a = kp + adrs_words(z, const(ch * 2 ** (SP_FORS_HEIGHT - z) + hb // 2 ** (z - SP_FORS_HALF)))
        bit = const(hb // 2 ** (z - 1 - SP_FORS_HALF) % 2)
        if const(z == SP_FORS_HEIGHT):
            if const(ch // 2 == 0):
                th_node(c0, tf, a, node_tail, cur, sib, rv, z, bit, 2 * ch, 0)
            else:
                th_node(c0, tf, a, node_tail, cur, sib, rgrid, z, bit, (42 + 20 * ch) // 16 - GRID_AT, (42 + 20 * ch) % 16)
        else:
            th_node(c0, tf, a, node_tail, cur, sib, cur, z, bit, 2 * z, 0)
    return sp_md_bits(acc, ch, 1, hb, q)


@inline
def sp_fors_tree(c0, tf, kp, node_tail, fw, rv, rgrid, acc, acc_next, ch: Const):
    # FORS tree ch, its leaf index's two halves dispatched in turn. The leaf's bits are digest cell acc's, the low
    # half's reaching into acc_next's for one tree a cell.
    sec = StackBuf(2)
    hint_witness(sec, "sp_fors")
    sib = StackBuf(2 * SP_FORS_HEIGHT)
    hint_witness(sib, "sp_fors_sibs")
    fq = StackBuf(SP_FORS_HALF + 1)
    hint_witness(fq, "sp_fors_q")
    cur = StackBuf(2 * SP_FORS_HEIGHT)
    if const((SP_FORS_HEIGHT * ch + SP_FORS_HEIGHT - 1) // SP_CELL_BITS == SP_FORS_HEIGHT * ch // SP_CELL_BITS):
        acc = match(log(fw[2 * ch]), range(0, SP_FORS_ARMS), lambda b: sp_fors_low(c0, tf, kp, node_tail, sec, cur, sib, fq, acc, ch, b, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    else:
        acc, acc_next = match(log(fw[2 * ch]), range(0, SP_FORS_ARMS), lambda b: sp_fors_low2(c0, tf, kp, node_tail, sec, cur, sib, fq, acc, acc_next, ch, b, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    acc = match(log(fw[2 * ch + 1]), range(0, SP_FORS_ARMS), lambda hb: sp_fors_high(c0, tf, kp, node_tail, cur, sib, fq, rv, rgrid, acc, ch, hb, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    return acc, acc_next


@inline
def sp_digit(c0, tc, ja, grid, vals, starts, encoded, i: Const, v: Const):
    # Chain i of the encoding at its digit v. Folds v into `encoded` where the encoding's cell i // 32 holds digit i:
    # byte i // 2, its high nibble for an even i.
    wots_chain(c0, tc, ja, grid, vals, starts, i, v, SP_CHAIN_STEPS)
    return encoded + const(v * 2 ** (8 * (i // 2 % 16) + 4 * (1 - i % 2)))


def sp_layer(c0, t, kp, signed: StackBuf(2), tabs, last_lo, last_w):
    # One layer's key, its hashes' cell 1 t (P's last bytes, the layer, the tree and the key pair's first bytes) and kp
    # (the key pair's last bytes), on the slot `signed` the hash below wrote. The encoding reads it, then the
    # slot of the counter's four hinted bytes and the padding; its digits are dispatched one at a time (`sp_digit`),
    # their sum the target and their nibbles its output's; the key hashes its stream of chain ends, each walked chain's
    # last step writing its end, the stream's last cell from last_lo and last_w. Returns the key, the tree's leaf, a
    # slot.
    ctr = StackBuf(4)
    hint_witness(ctr, "sp_ctr")
    counter = byte_value(tabs, ctr[0]) + byte_value(tabs, ctr[1]) * GEN ** 8
    cs = StackBuf(2)
    cs[0] = counter + byte_value(tabs, ctr[2]) * GEN ** 16 + byte_value(tabs, ctr[3]) * GEN ** 24 + X32
    cs[1] = 0
    enc = StackBuf(2)
    keccak_row([c0, t + SP_ENC_TYPE, kp, 0, 0, 0, 0, 0, CLOSE], enc, x0=signed, x1=cs, val=1, place=0)
    grid = StackBuf(SP_LAST - GRID_AT + 1)
    grid[0] = 0
    hint_witness(grid[1:SP_LAST - GRID_AT], "sp_stream")
    grid[SP_LAST - GRID_AT] = last_lo + Y_TOWER * (last_w + GEN ** 16)
    digits = StackBuf(SP_V)
    hint_witness(digits, "sp_digits")
    starts = StackBuf(2 * SP_V)
    hint_witness(starts, "wots_chain")
    vals = StackBuf(4)
    # Each digit is g^v, its arm's v, so their product is g to their sum.
    digit_product = digits[0]
    for i in unroll(0, SP_V):
        assert log(digits[i]) < SP_CHAIN_LENGTH
        if const(i != 0):
            digit_product = digit_product * digits[i]
    assert digit_product == GEN ** SP_TARGET_SUM
    ja = StackBuf(SP_CHAIN_STEPS)
    step_words(ja, kp, SP_CHAIN_STEPS)
    encoded_lo = 0
    encoded_hi = 0
    for i in unroll(0, 32):
        encoded_lo = match(log(digits[i]), range(0, SP_CHAIN_LENGTH), lambda v: sp_digit(c0, t, ja, grid, vals, starts, encoded_lo, i, v))
    for i in unroll(32, SP_V):
        encoded_hi = match(log(digits[i]), range(0, SP_CHAIN_LENGTH), lambda v: sp_digit(c0, t, ja, grid, vals, starts, encoded_hi, i, v))
    enc[0] = encoded_lo
    enc[1] = encoded_hi
    leaf = StackBuf(2)
    states = StackBuf(KECCAK_STATE * (SP_WOTS_BLOCKS - 1))
    stream_hash(c0, t + SP_PK_TYPE, kp, vals, grid, states, leaf, SP_LAST, SP_WOTS_BLOCKS)
    return leaf


@inline
def sp_low_path(c0, t, node_tail, cur, sib, out, acc, at: Const, b: Const):
    # A lower layer's path, its 5 levels one window: node z's children ordered by bit z - 1 of b, its leaf, digest bit
    # `at` of acc's on; node z's address words (z, leaf >> z) the arm's constants. The root writes the slot out,
    # the next layer's signed value. Returns the leaf and acc with b.
    for z in unroll(1, 6):
        a = adrs_words(z, const(b // 2 ** z))
        if const(z == 5):
            th_node(c0, t, a, node_tail, cur, sib, out, z, b // 2 ** (z - 1) % 2, 0, 0)
        else:
            th_node(c0, t, a, node_tail, cur, sib, cur, z, b // 2 ** (z - 1) % 2, 2 * z, 0)
    return const(b), acc + const(b * 2 ** at)


@inline
def be_tree(v: Const):
    # BE32(v) where cell 1's high limb holds a tree's last four bytes: its bits 8 to 40.
    return const((v // 2 ** 24) % 256 * 2 ** 8 + (v // 2 ** 16) % 256 * 2 ** 16 + (v // 2 ** 8) % 256 * 2 ** 24 + v % 256 * 2 ** 32)


@inline
def top_fold(b: Const, lo: Const, n: Const):
    # The digest bits of the top leaf's bits lo to lo + n - 1, b's: top leaf bit k is the bottom tree's bit k + 5, in
    # digest byte 25 - (k + 5) // 8 at its bit (k + 5) % 8, the second digest cell's bit
    # 8 (9 - (k + 5) // 8) + (k + 5) % 8.
    f = 0
    for r in unroll(0, n):
        f = const(f + b // 2 ** r % 2 * 2 ** (8 * (9 - (lo + r + 5) // 8) + (lo + r + 5) % 8))
    return f


@inline
def sp_top_window(c0, t, node_tail, cur, sib, q, hx, dg, acc, w: Const, b: Const):
    # Window w of the top layer's path, its leaf's bits lo to lo + n - 1 b's: node z = lo + r + 1, its children ordered
    # by bit r of b. Its address words are (z, leaf >> z): the arm's constant plus, below the top window, q's cells of
    # the windows above. The top node writes the root into the digest input's cells 2 and 3. Pins the window's parts of
    # the addresses (hx) and its q cells, its part of the address words of the nodes below it. Returns acc with b.
    lo = const(7 * w)
    n = const(7 - w // 2)
    for r in unroll(0, n):
        z = const(lo + r + 1)
        a = adrs_words(z, const(b // 2 ** (r + 1)))
        for u in unroll(w + 1, SP_TOP_WINDOWS):
            a = a + q[const((u - 1) * 7 + z - 1)]
        if const(z == SP_TOP_HEIGHT):
            th_node(c0, t, a, node_tail, cur, sib, dg, z, b // 2 ** r % 2, 2, 8)
        else:
            th_node(c0, t, a, node_tail, cur, sib, cur, z, b // 2 ** r % 2, 2 * z, 0)
    v = const(b * 2 ** lo)
    pin_bottom = be_tree(const(b * 2 ** (lo + 5)))
    hx[2 + 4 * w] = pin_bottom
    pin_middle = be_tree(const(b * 2 ** lo))
    hx[3 + 4 * w] = pin_middle
    pin_hi = const((v // 2 ** 16) % 256 * 2 ** 56)
    hx[4 + 4 * w] = pin_hi
    pin_lo = const((v // 2 ** 8) % 256 + v % 256 * 2 ** 8)
    hx[5 + 4 * w] = pin_lo
    if const(w != 0):
        for z in unroll(1, lo + 1):
            pin = adrs_words(0, const(b * 2 ** (lo - z)))
            q[const((w - 1) * 7 + z - 1)] = pin
    return acc + top_fold(b, lo, n)


@inline
def verify_lean_sphincs(signer, tabs):
    # `signer` is one entry of the leanSPHINCS coverage table, written from the claim's hint (`claim_cells`).
    h = StackBuf(CLAIM_HINT)
    hint_witness(h, "sp_claim")
    rnd = StackBuf(2)
    hint_witness(rnd, "sp_rand")
    # The digest's bits no window reads: bytes 27 to 30 in K, then in the exponent byte 31, byte 21's low 6 bits, byte
    # 22's high 7 and byte 26's high 3.
    junk = StackBuf(5)
    hint_witness(junk, "sp_junk")
    # The FORS key's stream's last cell: its low limb and the last root's last six bytes; then each layer's key's: its
    # low limb and the last value's last two bytes.
    edges = StackBuf(8)
    hint_witness(edges, "sp_edges")
    # The hint's 32-bit words h[0..6], rnd[1] and junk[0], each the second cell of a slot (`range_row`); the rest in K.
    for k in unroll(3, CLAIM_HINT // 2):
        assert_in_k(h[2 * k], h[2 * k + 1])
    assert_in_k(h[CLAIM_HINT - 1], edges[0])
    for k in unroll(0, 3):
        assert_in_k(edges[2 * k + 1], edges[2 * k + 2])
    assert_in_k(edges[7], edges[7])
    first = [0, h[0]]
    lone = [0, junk[0]]
    # `range_row`, its message cell 5 also zero below byte 82: x^16 edges[1] for edges[1] in K is edges[1] below 2^48.
    spare = StackBuf(2)
    keccak_row([0, 0, Y_TOWER * edges[3], 0, 0, GEN ** 16 * edges[1], 0, 0, 0], spare, x0=h[0:2], x1=h[1:3], val=1, place=0)
    range_row(h, 2, h, 3, Y_TOWER * edges[5])
    range_row(h, 4, first, 0, Y_TOWER * edges[7])
    range_row(rnd, 0, lone, 0, 0)
    assert log(junk[1]) < 256
    assert log(junk[2]) < 64
    assert log(junk[3]) < 128
    assert log(junk[4]) < 8

    dg = StackBuf(KECCAK_STATE)
    dg[4] = SP_FRAME
    dg[8] = CLOSE
    c0 = claim_cells(signer, h, rnd[1], dg, SP_FRAME0, 1)
    # H_msg's 32 bytes, the output's first two cells.
    d = StackBuf(2)
    keccak_row([rnd[0], dg[1], dg[2], dg[3], dg[4], dg[5], dg[6], dg[7], dg[8]], d, two=1)
    node_tail = node_tail_run()

    # The index's parts (`sp_top_window`): the bottom and middle leaves, then per top window its part of the bottom
    # tree's and the middle tree's big-endian bytes and of the top key pair's, pinned by its arm. Its windows in the
    # exponent: the bottom leaf, the middle leaf, then the top leaf's.
    hx = StackBuf(SP_INDEX_PARTS)
    hint_witness(hx, "sp_index")
    wins = StackBuf(5)
    hint_witness(wins, "sp_index_windows")
    assert log(wins[0]) < 32
    assert log(wins[1]) < 32
    assert log(wins[2]) < 128
    assert log(wins[3]) < 128
    assert log(wins[4]) < 64
    # Each layer's hashes' cell 1: P's last bytes, the layer, the tree, a type added per hash, and the key pair's first
    # bytes; and its key pair's last bytes. The bottom tree is the index from bit 5, the middle one the top leaf.
    tree0 = hx[2] + hx[6] + hx[10] + X32 * hx[1]
    t0 = h[4] + Y_TOWER * tree0
    kp0 = GEN ** 8 * hx[0]
    t1 = h[4] + 2 ** 32 + Y_TOWER * (hx[3] + hx[7] + hx[11])
    kp1 = GEN ** 8 * hx[1]
    t2 = h[4] + 2 ** 33 + Y_TOWER * (hx[4] + hx[8] + hx[12])
    kp2 = hx[5] + hx[9] + hx[13]

    # FORS: each tree from its leaf to its root, the roots the FORS key's input, then its three rows.
    fw = StackBuf(2 * SP_FORS_TREES)
    hint_witness(fw, "sp_fors_windows")
    for i in unroll(0, 2 * SP_FORS_TREES):
        assert log(fw[i]) < SP_FORS_ARMS
    rv = StackBuf(4)
    rgrid = StackBuf(SP_ROOTS_LAST - GRID_AT + 1)
    rgrid[0] = 0
    hint_witness(rgrid[1:SP_ROOTS_LAST - GRID_AT], "sp_roots")
    rgrid[SP_ROOTS_LAST - GRID_AT] = edges[0] + Y_TOWER * (edges[1] + GEN ** 48)
    tf = t0 + SP_FORS_TYPE
    acc0 = 0
    acc1 = 0
    for ch in unroll(0, SP_FORS_TREES):
        if const(SP_FORS_HEIGHT * ch // SP_CELL_BITS == 0):
            acc0, acc1 = sp_fors_tree(c0, tf, kp0, node_tail, fw, rv, rgrid, acc0, acc1, ch)
        if const(SP_FORS_HEIGHT * ch // SP_CELL_BITS == 1):
            acc1, none = sp_fors_tree(c0, tf, kp0, node_tail, fw, rv, rgrid, acc1, 0, ch)
    signed0 = StackBuf(2)
    rstates = StackBuf(KECCAK_STATE * 2)
    stream_hash(c0, t0 + SP_ROOTS_TYPE, kp0, rv, rgrid, rstates, signed0, SP_ROOTS_LAST, 3)

    # The hypertree, bottom up: each layer's key signs what the layer below wrote (`sp_layer`), then its path over the
    # hinted siblings, from the key's leaf. The bottom leaf is digest byte 26's low 5 bits, the middle one byte 25's.
    sib0 = StackBuf(10)
    hint_witness(sib0, "sp_sibs")
    cur0 = StackBuf(10)
    leaf0 = sp_layer(c0, t0, kp0, signed0, tabs, edges[2], edges[3])
    cur0[0] = leaf0[0]
    cur0[1] = leaf0[1]
    signed1 = StackBuf(2)
    hx[0], acc1 = match(log(wins[0]), range(0, 32), lambda b: sp_low_path(c0, t0 + SP_TREE_TYPE, node_tail, cur0, sib0, signed1, acc1, 80, b))
    sib1 = StackBuf(10)
    hint_witness(sib1, "sp_sibs")
    cur1 = StackBuf(10)
    leaf1 = sp_layer(c0, t1, kp1, signed1, tabs, edges[4], edges[5])
    cur1[0] = leaf1[0]
    cur1[1] = leaf1[1]
    signed2 = StackBuf(2)
    hx[1], acc1 = match(log(wins[1]), range(0, 32), lambda b: sp_low_path(c0, t1 + SP_TREE_TYPE, node_tail, cur1, sib1, signed2, acc1, 72, b))
    sib2 = StackBuf(2 * SP_TOP_HEIGHT)
    hint_witness(sib2, "sp_sibs")
    cur2 = StackBuf(2 * SP_TOP_HEIGHT)
    leaf2 = sp_layer(c0, t2, kp2, signed2, tabs, edges[6], edges[7])
    cur2[0] = leaf2[0]
    cur2[1] = leaf2[1]
    # The top windows' parts of the address words below them: window u's for nodes 1 to 7 u, from 7 (u - 1). The top
    # tree is 0 and its nodes' key pair 0.
    q = StackBuf(SP_TOP_Q)
    hint_witness(q, "sp_top_q")
    tt2 = h[4] + 2 ** 33 + SP_TREE_TYPE
    acc1 = match(log(wins[2]), range(0, 128), lambda b: sp_top_window(c0, tt2, node_tail, cur2, sib2, q, hx, dg, acc1, 0, b))
    acc1 = match(log(wins[3]), range(0, 128), lambda b: sp_top_window(c0, tt2, node_tail, cur2, sib2, q, hx, dg, acc1, 1, b))
    acc1 = match(log(wins[4]), range(0, 64), lambda b: sp_top_window(c0, tt2, node_tail, cur2, sib2, q, hx, dg, acc1, 2, b))

    # The digest: what the windows spell, and the bits no window reads.
    d[0] = acc0
    d[1] = acc1 + tabs[junk[2]] * 2 ** 40 + tabs[junk[3]] * 2 ** 49 + Y_TOWER * (tabs[junk[4]] * 2 ** 21 + junk[0] * 2 ** 24 + tabs[junk[1]] * 2 ** 56)
    return


# ========================== statements and the claim lists ==========================


def statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, pd_0, pd_1, da_0, da_1, defer):
    # A node's statement, hashed to the two words the VM publishes, over the
    # proving environment's Fiat-Shamir IV (the proof system's version and this
    # bytecode), the leanXMSS, leanSPHINCS and leanPCS list digests, its DA digest (zeros
    # without a root), and the DEFER_STMT_CELLS deferred-claim cells. A
    # parent rebuilds a child's statement with this same call, over list digests it
    # re-absorbed itself, which forces the child to be a proof of THIS bytecode over
    # claims read out of the parent's own tables.
    #
    # The preimage is fixed-length, so a plain hash beats the Fiat-Shamir chain.
    # A header value is a digest half, one cell. A deferred word is a full field element,
    # its 24 bytes: two fill three cells (`pack_pair`).
    cells = StackBuf(STMT_CELLS)
    cells[0] = iv_0  # the STMT_HEADER header cells
    cells[1] = iv_1
    cells[2] = xd_0
    cells[3] = xd_1
    cells[4] = sd_0
    cells[5] = sd_1
    cells[6] = pd_0
    cells[7] = pd_1
    cells[8] = da_0
    cells[9] = da_1
    for p in unroll(0, STMT_PAIRS):
        pack_pair(cells, STMT_DEFER_OFF + 3 * p, defer[GEN ** (2 * p)], defer[GEN ** (2 * p + 1)])
    if const(DEFER_STMT_CELLS % 2 == 1):
        pack_last(cells, STMT_DEFER_OFF + 3 * STMT_PAIRS, defer[GEN ** (DEFER_STMT_CELLS - 1)])
    st = StackBuf(2)
    keccak_cells(cells, st)
    return st[0], st[1]


@inline
def pack_pair(out, at: Const, s, t):
    # Two words as the three cells their 48 bytes fill, (s0, s1) (s2, t0) (t1, t2). s's top
    # limb (as `top_limb` hints it) and t's low one are hinted in K; the first cell is s less its top limb, the last
    # t less its low limb over Y, each a KECCAK cell, whose zero top limb binds the hint.
    s_top = StackBuf(1)
    hint_limbs(s_top, s * Y_TOWER)
    t_lo = StackBuf(1)
    hint_limbs(t_lo, t)
    out[at] = s + Y_SQ * s_top[0]
    out[at + 1] = pack64x2(s_top[0], t_lo[0])
    out[at + 2] = (t + t_lo[0]) * Y_INV
    return


@inline
def pack_last(out, at: Const, s):
    # One word as the two cells its 24 bytes fill, then zeros: (s0, s1) (s2, 0).
    s_top = top_limb(s)
    out[at] = s + Y_SQ * s_top
    out[at + 1] = s_top
    return


# A declared claim list is hashed CLAIM_GROUP claims a loop frame: a claim is 80 bytes
# in five cells, so a group is 85 cells, five block pairs. The sponge state is carried between
# frames through a heap chain, KECCAK_STATE cells a record, from the zero state: record j
# holds the state frame j - 1 left. Only the claims after the last whole group depend on
# the length: a `match` on their count.


@inline
def zero_state(chain):
    for k in unroll(0, KECCAK_STATE):
        chain[GEN ** k] = 0
    return


def list_split(n_g):
    # A list of n claims as (g^bigs, g^groups, g^rest), n = CLAIM_BIG * bigs +
    # CLAIM_GROUP * groups + rest with groups < BIG_GROUPS. The range checks and the
    # product identity leave that split the only solution.
    split = StackBuf(3)
    hint_witness(split, "signers_split")
    bigs = split[0]
    groups = split[1]
    rest = split[2]
    assert log(rest) < CLAIM_GROUP
    assert log(groups) < BIG_GROUPS
    assert_gpow(bigs)
    # Every exponent is small and nonnegative, so this is an identity over the
    # integers: CLAIM_BIG * bigs + CLAIM_GROUP * groups + rest == n.
    assert bigs ** CLAIM_BIG * groups ** CLAIM_GROUP * rest == n_g
    return bigs, groups, rest


def claim_list_digest(entries_ptr, n_g, cells: Const):
    # The hash of one list's declared entries, `cells` cells an entry. An empty list
    # hashes the empty string, and the padding binds the length.
    digest = StackBuf(2)
    if n_g == 1:
        keccak([0, 0], [0, 0], digest, len=0)
    else:
        bigs, groups, rest = list_split(n_g)
        d0, d1 = claim_list_chain(entries_ptr, n_g, bigs, groups, rest, cells)
        digest[0] = d0
        digest[1] = d1
    # n_g a g-power below the memory size: the bound of the claims' cells written above. claim_list_chain checks it
    # too, for its own contract; this one bounds this function's, which the core route checks on its body alone.
    assert_gpow(n_g)
    return digest[0], digest[1]


@inline
def claim_frame(blk, n: Const, st, cells: Const):
    # n claims hinted into blk, hashed on from st's record into the next one.
    for j in unroll(0, n):
        hint_witness(blk[cells * j:cells * j + cells], "claims")
    nxt = st * GEN ** KECCAK_STATE
    keccak_cells(blk[0:cells * n], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    return


def claim_list_chain(entries_ptr, n_g, bigs, groups, rest, cells: Const):
    # A non-empty list's hash, in a function of its own so that its buffer precedes its first call.
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    zero_state(chain)
    for xq in mul_range(1, bigs):
        claim_frame(entries_ptr * xq ** (cells * CLAIM_BIG), CLAIM_BIG, chain * xq ** KECCAK_STATE, cells)
    mid = chain * bigs ** KECCAK_STATE
    mid_entries = entries_ptr * bigs ** (cells * CLAIM_BIG)
    for xq in mul_range(1, groups):
        claim_frame(mid_entries * xq ** (cells * CLAIM_GROUP), CLAIM_GROUP, mid * xq ** KECCAK_STATE, cells)
    d0, d1 = claim_list_tail(mid * groups ** KECCAK_STATE, mid_entries * groups ** (cells * CLAIM_GROUP), rest, cells)
    # list_split's split checked again here, where the claims' cells are written: bigs, groups and
    # rest g-powers below the memory size, and its identity, so those cells tile [0, n).
    assert_gpow(bigs)
    assert_gpow(groups)
    assert_gpow(rest)
    assert bigs ** CLAIM_BIG * groups ** CLAIM_GROUP * rest == n_g
    # n_g a g-power below the memory size: the bound of the claims' cells written above.
    assert_gpow(n_g)
    return d0, d1


def claim_list_tail(state, blk, rest, cells: Const):
    # The last block's hash: the dispatch on the rest, at the top of a body.
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: claim_list_last(state, blk, k, cells))
    return d0, d1


def claim_list_last(state, blk, k: Const, cells: Const):
    digest = StackBuf(2)
    if const(k == 0):
        keccak_cells([0], digest, state=state[0:KECCAK_STATE], len=0)
    else:
        for j in unroll(0, k):
            hint_witness(blk[cells * j:cells * j + cells], "claims")
        keccak_cells(blk[0:cells * k], digest, state=state[0:KECCAK_STATE])
    return digest[0], digest[1]


@inline
def child_claims(entries_ptr, region, marks, last_g, blk, n: Const, cells: Const):
    # n of a child's claims, each read at a hinted index into THIS node's table and
    # marked in the coverage table. The index is an offset into the scheme's region
    # (`region`, the coverage table from the scheme's origin) and bounded by that
    # region's size, last_g * GEN, so a child's claim can only ever land on a slot of
    # its own scheme. The bound so written is its own range-check target, last_g.
    for j in unroll(0, n):
        off_hint = hint_witness("child_claim_index")
        assert log(off_hint) < log(last_g * GEN)  # precondition as in the raw loops
        region[off_hint] = marks * (GEN ** j)
        entry = entries_ptr * (off_hint ** cells)
        for c in unroll(0, cells):
            blk[cells * j + c] = entry[GEN ** c]
        if const(cells == PCS_CELLS):
            # A leanPCS statement is 40 bytes: its last cell holds its fifth lane and nothing above it.
            padded = blk[cells * j + cells - 1]
            assert_in_k(padded, padded)
    return


def child_claim_list_digest(entries_ptr, region, base, limit_g, n_g, cells: Const):
    # The hash of one of a child's declared claim lists, over the same cells the child
    # hashed (`claim_list_digest`), so the digest it rebuilds is the one the
    # child's statement carries. The coverage marks lie in [base, base + n): the claims'
    # running count, or `base` alone along a strictly increasing gap walk.
    # A list whose slots strictly increase (no duplicate slot among them) takes the
    # cheaper walk; either walk is sound on its own, so the choice is the prover's.
    digest = StackBuf(2)
    if n_g == 1:
        keccak([0, 0], [0, 0], digest, len=0)
    else:
        bigs, groups, rest = list_split(n_g)
        mono = hint_witness("child_mono")
        if mono == GEN:
            d0, d1 = child_claim_list_mono(entries_ptr, region, base, limit_g, bigs, groups, rest, cells)
            digest[0] = d0
            digest[1] = d1
        else:
            d0, d1 = child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest, cells)
            digest[0] = d0
            digest[1] = d1
    return digest[0], digest[1]


@inline
def any_frame(entries_ptr, region, marks, last_g, blk, n: Const, st, cells: Const):
    # n of a child's claims into blk (`child_claims`), hashed on from st's record into the next one.
    child_claims(entries_ptr, region, marks, last_g, blk, n, cells)
    nxt = st * GEN ** KECCAK_STATE
    keccak_cells(blk[0:cells * n], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    return


def child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest, cells: Const):
    last_g = limit_g / GEN
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    zero_state(chain)
    for xq in mul_range(1, bigs):
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        any_frame(entries_ptr, region, base * xq ** CLAIM_BIG, last_g, blk, CLAIM_BIG, chain * xq ** KECCAK_STATE, cells)
    mid = chain * bigs ** KECCAK_STATE
    mid_base = base * bigs ** CLAIM_BIG
    for xq in mul_range(1, groups):
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        any_frame(entries_ptr, region, mid_base * xq ** CLAIM_GROUP, last_g, blk, CLAIM_GROUP, mid * xq ** KECCAK_STATE, cells)
    last = mid * groups ** KECCAK_STATE
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_last(last, entries_ptr, region, mid_base * groups ** CLAIM_GROUP, last_g, k, cells))
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return d0, d1


@inline
def child_claims_mono(cov, ent, mark, blk, out, n: Const, cells: Const):
    # n of a child's claims at strictly increasing offsets into THIS node's table: each
    # hinted gap g^e, e >= 0 by the DEREF through it, moves the offset on by e + 1.
    # cov and ent are the coverage slot and the table entry the next claim takes at
    # gap zero; out receives them for the claim after the last. Every claim of the list
    # writes the same mark, its first count: the walk cannot revisit a slot, and any
    # other writer's value differs, so a slot written twice still conflicts.
    for j in unroll(0, n):
        gap = hint_witness("child_claim_gap")
        assert_gpow(gap)
        cov = cov * gap
        ent = ent * gap ** cells
        cov[GEN ** j] = mark
        for c in unroll(0, cells):
            blk[cells * j + c] = ent[GEN ** (cells * j + c)]
        if const(cells == PCS_CELLS):
            # As in `child_claims`: a leanPCS statement's last cell holds its fifth lane and nothing above it.
            fifth = blk[cells * j + cells - 1]
            assert_in_k(fifth, fifth)
    out[0] = cov * GEN ** n
    out[1] = ent * GEN ** (cells * n)
    return


@inline
def mono_frame(rec, mark, blk, n: Const, cells: Const):
    # n claims of the walk from rec's slot and entry into blk (`child_claims_mono`), hashed on from rec's state into the
    # next record, which takes the walk's next slot and entry.
    walk = StackBuf(2)
    child_claims_mono(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], mark, blk, walk, n, cells)
    nxt = rec * GEN ** MONO_REC
    nxt[GEN ** KECCAK_STATE] = walk[0]
    nxt[GEN ** (KECCAK_STATE + 1)] = walk[1]
    keccak_cells(blk[0:cells * n], nxt[0:KECCAK_STATE], state=rec[0:KECCAK_STATE], final=0)
    return


def child_claim_list_mono(entries_ptr, region, base, limit_g, bigs, groups, rest, cells: Const):
    # The walk of a list at strictly increasing offsets o_j = e_0 + ... + e_j + j, every
    # e_j in [0, 2^h): its first offset is at least zero, and the count of claims, a
    # memory address (`assert_gpow`, below 2^30), keeps the sum below 2^60, short
    # of wrapping, so bounding its last offset below the region's size
    # (child_claim_list_mono_last) bounds them all. A record carries the sponge state,
    # then the walk's coverage slot and table entry.
    chain = HeapBuf((bigs * groups * GEN) ** MONO_REC)
    zero_state(chain)
    chain[GEN ** KECCAK_STATE] = region
    chain[GEN ** (KECCAK_STATE + 1)] = entries_ptr
    for xq in mul_range(1, bigs):
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        mono_frame(chain * xq ** MONO_REC, base, blk, CLAIM_BIG, cells)
    mid = chain * bigs ** MONO_REC
    for xq in mul_range(1, groups):
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        mono_frame(mid * xq ** MONO_REC, base, blk, CLAIM_GROUP, cells)
    last = mid * groups ** MONO_REC
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_mono_last(last, region, base, limit_g, k, cells))
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return d0, d1


def child_claim_list_mono_last(rec, region, mark, limit_g, k: Const, cells: Const):
    # The claims after the last frame, the walk from rec's slot and entry.
    digest = StackBuf(2)
    if const(k == 0):
        keccak_cells([0], digest, state=rec[0:KECCAK_STATE], len=0)
        cov_end = rec[GEN ** KECCAK_STATE]
    else:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        walk = StackBuf(2)
        child_claims_mono(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], mark, blk, walk, k, cells)
        keccak_cells(blk[0:cells * k], digest, state=rec[0:KECCAK_STATE])
        cov_end = walk[0]
    # The offset after the last claim is at most the region's size.
    assert log(cov_end / region) < log(limit_g * GEN)
    return digest[0], digest[1]


def child_claim_list_last(state, entries_ptr, region, marks, last_g, k: Const, cells: Const):
    digest = StackBuf(2)
    if const(k == 0):
        keccak_cells([0], digest, state=state[0:KECCAK_STATE], len=0)
    else:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        child_claims(entries_ptr, region, marks, last_g, blk, k, cells)
        keccak_cells(blk[0:cells * k], digest, state=state[0:KECCAK_STATE])
    return digest[0], digest[1]


# ================================= leanPCS statements ================================
# A leanPCS list holds statements, PCS_CELLS cells each. A statement is attested by the openings of its claims, which
# this node verifies (`verify_lean_pcs_statement`), or by a child.


def pcs_claim_opening(hl, tabs):
    # One claim of a statement: its bytes read and hashed (`pcs_claim`), its hash's five lanes left at hl, and its
    # opening verified (`pcs_open`). Its size is hinted as g^(n - PCS_MIN_VARIABLES), which the claim's bytes hold.
    nsel = hint_witness("pcs_n")
    assert log(nsel) < PCS_N_SIZES
    point = HeapBuf(PCS_MAX_VARIABLES)
    oodp = HeapBuf(PCS_MAX_VARIABLES)
    crec = HeapBuf(PCS_CLAIM_REC)
    pcs_claim(nsel, tabs, point, oodp, crec)
    for j in unroll(0, 5):
        hl[GEN ** j] = crec[GEN ** (10 + j)]
    pcs_open(nsel, crec, point, oodp, tabs)
    return


def verify_lean_pcs_statement(slot, tabs):
    # A raw statement: its claims, g^(their count - 1) hinted, 1 to PCS_MAX_CLAIMS of them, each with its opening
    # verified, and the statement of their hashes written to the slot (`pcs_statement`). Returns g^(their count).
    last = hint_witness("pcs_claims")
    assert log(last) < PCS_MAX_CLAIMS
    hl = HeapBuf(5 * PCS_MAX_CLAIMS)
    count = StackBuf(1)
    count[0] = last * GEN
    n_claims = count[0]
    for xc in mul_range(1, n_claims):
        pcs_claim_opening(hl * xc ** 5, tabs)
    pcs_statement(hl, slot, last)
    return n_claims

# ================================ LeanDA ===============================
# Hash the encoded rows and build the membership vector from the challenge, then check
# their inner products. The external verifier derives the challenge from the root;
# recursion preserves both.


def da_verify(tabs):
    # Returns the commitment H(tree root, n), two cells, and the membership challenge, one.
    # The matrix always has DA_MAX_ROWS rows: a padding row's root is a constant, which
    # the gap loop writes without hashing anything.
    n_blob_g = hint_witness("da_n_blobs")
    gap_g = da_padding(n_blob_g)

    # The challenge, hashed below as its three lanes and a zero one.
    z = hint_witness("da_challenge")
    zs, top_leaves, cell_factors, offsets = da_vector(z)

    weights = da_weights(top_leaves, cell_factors, zs, offsets)

    roots = HeapBuf(GEN ** (4 * DA_MAX_ROWS))
    for xi in mul_range(1, n_blob_g):
        b0, b1 = da_verify_blob(weights)
        slot = roots * (xi ** 2)
        slot[1] = b0
        slot[GEN] = b1
    da_pad(roots, n_blob_g, gap_g)
    r0, r1 = da_levels(roots, DA_MAX_ROWS, DA_LOG_MAX_ROWS)
    commitment = StackBuf(2)
    # The count n's bits, the window table's entry: n <= DA_MAX_ROWS (`da_padding`).
    keccak([r0, r1], [tabs[n_blob_g], 0], commitment)
    return commitment[0], commitment[1], z


def da_weights(top_leaves, cell_factors, zs, offsets):
    # Column h's weights, once for every blob: the tree inside a cell expanded from the
    # column's leaf of the tree above, its factors shifted by the column's offsets. Unrolled,
    # so each pointer is into a callee's frame placed by this function.
    weights = HeapBuf(DA_CELLS)
    for h in unroll(0, DA_CELLS):
        weights[GEN ** h] = da_expand(top_leaves[GEN ** h], cell_factors, zs, offsets * GEN ** (LOG_CELL_SYMBOLS * h), LOG_CELL_SYMBOLS - 1, LOG_CELL_SYMBOLS)
    return weights


def da_pad(roots, n_blob_g, gap_g):
    # The padding rows' roots, past the n blobs' own.
    for xd in mul_range(1, gap_g):
        pad = roots * (n_blob_g ** 2) * (xd ** 2)
        pad[1] = DA_PAD_BLOB_0
        pad[GEN] = DA_PAD_BLOB_1
    return


def da_padding(n_blob_g):
    # g^(DA_MAX_ROWS - n) padding rows, for n_blob_g = g^n with 1 <= n <= DA_MAX_ROWS.
    assert n_blob_g != 1
    assert log(n_blob_g) < DA_MAX_ROWS + 1
    return GEN ** DA_MAX_ROWS / n_blob_g


def da_verify_blob(weights):
    # One blob, cell by cell: cell log(xb)'s digest is leaf log(xb) of the blob's tree, and
    # its inner product with the column's weights joins the running sum. Returns the blob's
    # root. Its region: its tree, then its running sum, a fresh write-once cell per column.
    base = HeapBuf(DA_REGION)
    base[GEN ** DA_SUM] = 0
    for xb in mul_range(1, GEN ** DA_CELLS):
        d0, d1, s = da_verify_cell(weights[xb])
        chain = base * xb
        chain[GEN ** (DA_SUM + 1)] = chain[GEN ** DA_SUM] + s
        leaf = base * (xb * xb)
        leaf[1] = d0
        leaf[GEN] = d1
    assert base[GEN ** (DA_SUM + DA_CELLS)] == 0
    b0, b1 = da_levels(base, DA_CELLS, DA_BLOCK_BITS)
    return b0, b1


def da_verify_cell(lvals):
    # A symbol is a word of E whose top limb is zero, 16 bytes, so the hash and the inner product read the hinted cell
    # as is: the hash pins its top limb.
    sym = StackBuf(DA_CELL)
    hint_witness(sym, "da_symbols")
    s = 0
    for e in unroll(0, DA_CELL):
        s = s + lvals[GEN ** e] * sym[e]
    st = StackBuf(2)
    keccak_cells(sym, st)
    return st[0], st[1], s


def da_levels(tree, n: Const, log_n: Const):
    # The internal levels of a Merkle tree whose leaves already sit at level 0 of
    # `tree` (2 cells a node, level lvl at 4n - 4n//2**lvl). Returns the root pair.
    for lvl in unroll(0, log_n):
        for xp in mul_range(1, GEN ** (n // 2 ** (lvl + 1))):
            a = tree * (GEN ** (4 * n - 4 * n // 2 ** lvl)) * (xp ** 4)
            b = tree * (GEN ** (4 * n - 4 * n // 2 ** (lvl + 1))) * (xp * xp)
            keccak(a[0:2], a[2:4], b[0:2])
    return tree[GEN ** (4 * n - 4)], tree[GEN ** (4 * n - 3)]


def da_vector(z):
    # L(x) = prod_(j < LOG_BLOB_SYMBOLS) (1 + z_j Vhat_j(x)), z_j = z^(2^j), as a binary tree over
    # x's bits from the top down: factor j depends only on the bits from j up, so a node
    # is its parent times one factor. The tree over the cell index runs once; each column
    # expands the tree inside a cell from its leaf, its factors shifted by the cell
    # index's part of each Vhat_j (da_column_offsets).
    zs = HeapBuf(DA_LOG_M)
    zj = z
    for j in unroll(0, LOG_BLOB_SYMBOLS):
        zs[GEN ** j] = zj
        zj = zj * zj
    zs[GEN ** LOG_BLOB_SYMBOLS] = 0  # the top bit splits without a factor: the degree bound
    above_top = HeapBuf(DA_LOG_M)  # nothing sits above the tree over the cell index
    for j in unroll(LOG_CELL_SYMBOLS, DA_LOG_M):
        above_top[GEN ** j] = 0
    top_factors = da_factors(zs, LOG_BLOB_SYMBOLS, DA_BLOCK_BITS, 0)
    top_leaves = da_expand(1, top_factors, zs, above_top, LOG_BLOB_SYMBOLS, DA_BLOCK_BITS)
    cell_factors = da_factors(zs, LOG_CELL_SYMBOLS - 1, LOG_CELL_SYMBOLS, DA_CELLS)
    offsets = da_column_offsets(zs)
    return zs, top_leaves, cell_factors, offsets


def da_factors(zs, top: Const, depth: Const, at: Const):
    # 1 + z_j Vhat_j(x) for each parent node n of a product tree over bits top, top - 1, ...,
    # in heap order: j the bit n splits and x the point its path's bits make, DA_VHAT[at + n].
    factors = HeapBuf(DA_CELL)  # the deepest tree's parents, the one inside a cell
    for d in unroll(0, depth):
        z = zs[GEN ** (top - d)]
        for y in unroll(0, 2 ** d):
            factors[GEN ** (2 ** d + y)] = z * DA_VHAT[at + 2 ** d + y] + 1
    return factors


def da_expand(root, factors, zs, shifts, top: Const, depth: Const):
    # The product tree below `root` over bits top, top - 1, ..., in heap order: node n's
    # children 2n and 2n + 1 are n times its factor at the two values of the bit j it
    # splits, factors[n] + shifts[j] and that plus z_j. Returns a pointer to its leaves.
    nodes = StackBuf(2 * DA_CELL)  # the deepest tree's, the one inside a cell
    nodes[1] = root
    for d in unroll(0, depth):
        z = zs[GEN ** (top - d)]
        shift = shifts[GEN ** (top - d)]
        for y in unroll(0, 2 ** d):
            nodes[2 ** (d + 1) + 2 * y] = nodes[2 ** d + y] * (factors[GEN ** (2 ** d + y)] + shift)
            nodes[2 ** (d + 1) + 2 * y + 1] = nodes[2 ** (d + 1) + 2 * y] + nodes[2 ** d + y] * z
    leaves = addr(nodes)
    return leaves * GEN ** (2 ** depth)


def da_column_offsets(zs):
    # offsets[LOG_CELL_SYMBOLS * h + j] = z_j Vhat_j at the cell index h's bits, for each factor
    # j inside a cell: zero at h = 0, then one doubling per bit of h.
    offsets = HeapBuf(LOG_CELL_SYMBOLS * DA_CELLS)
    for j in unroll(0, LOG_CELL_SYMBOLS):
        offsets[GEN ** j] = 0
    for b in unroll(0, DA_BLOCK_BITS):
        steps = HeapBuf(LOG_CELL_SYMBOLS)
        for j in unroll(0, LOG_CELL_SYMBOLS):
            steps[GEN ** j] = zs[GEN ** j] * DA_VHAT_COLUMN[LOG_CELL_SYMBOLS * b + j]
        for xh in mul_range(1, GEN ** (2 ** b)):
            src = offsets * xh ** LOG_CELL_SYMBOLS
            dst = src * GEN ** (LOG_CELL_SYMBOLS * 2 ** b)
            for j in unroll(0, LOG_CELL_SYMBOLS):
                dst[GEN ** j] = src[GEN ** j] + steps[GEN ** j]
    return offsets


# ================================ the aggregation node ==============================


def main():
    # One node of an aggregation tree: n_raw_lean_xmss leanXMSS signatures, n_raw_lean_sphincs
    # leanSPHINCS signatures, n_raw_p leanPCS statements and n_children sub-proofs OF THIS SAME
    # BYTECODE. A claim of either scheme is a public key and the message it signed, and each
    # signature is verified against the claim in its own coverage slot; a leanXMSS signature
    # carries its own leaf index. A leanPCS statement is verified by the openings of its claims.
    # The node publishes at most one DA digest: that of the blob matrix it checks, or one of its
    # children's, or none.
    #
    # The declared lists are what the node publishes; the duplicate slots absorb claims a
    # child covers that the set does not declare. The coverage table is one region
    # per list, each its declared entries then its own duplicates:
    #
    #   [leanXMSS: declared | dup][leanSPHINCS: declared | dup][leanPCS: declared | dup]
    #
    # so one range check per write keeps each writer inside its own region: that is
    # what makes the statement's split mean which scheme verified which claim. A slot of
    # either scheme is CLAIM_CELLS cells, the claim's key and message bytes, which a raw
    # signature's check writes from its pinned claim cells; a leanPCS slot is PCS_CELLS cells.
    meta = StackBuf(11)
    hint_witness(meta, "meta")  # every count in the exponent
    n_lx_g = meta[0]
    n_xdup_g = meta[1]
    n_raw_x_g = meta[2]
    n_lean_sphincs_g = meta[3]
    n_sdup_g = meta[4]
    n_raw_s_g = meta[5]
    n_pc_g = meta[6]
    n_pdup_g = meta[7]
    n_raw_p_g = meta[8]
    n_children_g = meta[9]
    n_direct_da_g = meta[10]
    assert_gpow(n_lx_g)
    assert_gpow(n_xdup_g)
    assert_gpow(n_raw_x_g)
    assert_gpow(n_lean_sphincs_g)
    assert_gpow(n_sdup_g)
    assert_gpow(n_raw_s_g)
    assert_gpow(n_pc_g)
    assert_gpow(n_pdup_g)
    assert_gpow(n_raw_p_g)
    assert log(n_children_g) < MAX_RECURSIONS + 1
    assert log(n_direct_da_g) < 2
    lx_slots_g = n_lx_g * n_xdup_g
    lean_sphincs_slots_g = n_lean_sphincs_g * n_sdup_g
    # The sum of the three regions bounds the coverage indices, so it is what has to be a
    # memory address: its log is then below 2^30 and the runtime bounds below mean
    # what they say. An honest node holds its coverage table in memory, so it fits.
    pc_slots_g = n_pc_g * n_pdup_g
    n_total_g = lx_slots_g * lean_sphincs_slots_g * pc_slots_g
    assert_gpow(n_total_g)

    # The proving environment (the proof system's version and this bytecode) as one
    # digest. It rides the statement rather than the bytecode, so nothing here has to
    # know its own hash; the outer verifier pins it, and every child statement rebuilt
    # below copies it, which is what keeps a whole tree on one bytecode.
    fiat_shamir_iv = StackBuf(2)
    hint_witness(fiat_shamir_iv, "fiat_shamir_iv")
    iv_0 = fiat_shamir_iv[0]
    iv_1 = fiat_shamir_iv[1]

    # Every HeapBuf's size is computed before the first call (zkDSL.md, where a buffer is reserved).
    lx_table_size = lx_slots_g ** CLAIM_CELLS
    lean_sphincs_table_size = lean_sphincs_slots_g ** CLAIM_CELLS
    pc_table_size = pc_slots_g ** PCS_CELLS
    da_digests_size = (n_children_g * GEN) ** 2
    child_pi_size = n_children_g * n_children_g
    child_fresh_size = n_children_g ** DEFER_SIZE
    child_carried_size = n_children_g ** DEFER_STMT_CELLS
    written_size = n_children_g * GEN

    # The claims of the raw leanPCS statements so far, in the exponent, one cell a statement.
    pcs_opened = HeapBuf(n_raw_p_g * GEN)

    # ---- the claim lists ----
    g_squares = exponent_tables()

    # One table per list: its declared entries (strictly sorted, checked by the outer
    # verifier, which holds them) followed by its own duplicate slots. The coverage
    # indices below run over one space: leanXMSS, then leanSPHINCS, then leanPCS.
    #
    # Each list's digest is a plain hash of its entries, `cells` cells each, its padding
    # binding its length; the statement carries the three digests side by side.
    lx_table = HeapBuf(lx_table_size)
    lean_sphincs_table = HeapBuf(lean_sphincs_table_size)
    pc_table = HeapBuf(pc_table_size)
    xd_0, xd_1 = claim_list_digest(lx_table, n_lx_g, CLAIM_CELLS)
    sd_0, sd_1 = claim_list_digest(lean_sphincs_table, n_lean_sphincs_g, CLAIM_CELLS)
    pd_0, pd_1 = claim_list_digest(pc_table, n_pc_g, PCS_CELLS)
    # The duplicate slots ride the same tables but outside the hashed prefixes.
    for xd in mul_range(1, n_xdup_g):
        dup = lx_table * ((n_lx_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    for xd in mul_range(1, n_sdup_g):
        dup = lean_sphincs_table * ((n_lean_sphincs_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    for xd in mul_range(1, n_pdup_g):
        dup = pc_table * ((n_pc_g * xd) ** PCS_CELLS)
        hint_witness(dup[0:PCS_CELLS], "dup_claims")

    # ---- coverage ----
    # Every one of the n_total slots is written exactly once: write-once memory
    # rejects a second write (each writer's marks lie in its own range of counts, and a
    # gap-walked child list never revisits a slot, so two writes to one slot disagree),
    # and the count below rejects a missed one. So every
    # declared claim is covered by a direct check of its own kind or by a verified
    # child. Each writer is confined to its own region.
    cover = HeapBuf(n_total_g)
    sp_cover = cover * lx_slots_g  # the leanSPHINCS region
    pc_cover = sp_cover * lean_sphincs_slots_g  # the leanPCS region
    # The window table, tabs[g^v] = v.
    tabs = g_squares * GEN ** WIN_TAB_AT
    for xi in mul_range(1, n_raw_x_g):
        idx = hint_witness("raw_index")
        # The runtime bound is small by `assert_gpow(n_total_g)` above (its log below
        # the memory size). Without it this degenerates to what DEREF alone gives and an
        # index could reach past `cover`, which is the whole bijection. The bound is the
        # leanXMSS region, so a raw leanXMSS signature covers no leanSPHINCS claim.
        assert log(idx) < log(lx_slots_g)
        cover[idx] = xi
        verify_lean_xmss(lx_table * (idx ** CLAIM_CELLS))
    for xj in mul_range(1, n_raw_s_g):
        off_hint = hint_witness("sp_raw_index")
        assert log(off_hint) < log(lean_sphincs_slots_g)
        sp_cover[off_hint] = n_raw_x_g * xj
        verify_lean_sphincs(lean_sphincs_table * (off_hint ** CLAIM_CELLS), tabs)
    # A node's raw statements hold PCS_MAX_OPENINGS claims at most: their counts multiply up in the exponent.
    pcs_opened[GEN ** 0] = GEN ** 0
    for xp in mul_range(1, n_raw_p_g):
        off_hint = hint_witness("pcs_raw_index")
        assert log(off_hint) < log(pc_slots_g)
        pc_cover[off_hint] = n_raw_x_g * n_raw_s_g * xp
        n_claims = verify_lean_pcs_statement(pc_table * (off_hint ** PCS_CELLS), tabs)
        pcs_opened[xp * GEN] = pcs_opened[xp] * n_claims
    assert log(pcs_opened[n_raw_p_g]) < PCS_MAX_OPENINGS + 1

    # ---- data availability ----
    # One DA digest per child, read off its statement below, then the node's own:
    # H(root, challenge) of its blob matrix, or zeros without blobs.
    da_digests = HeapBuf(da_digests_size)
    own_da = da_digests * n_children_g ** 2
    if n_direct_da_g == GEN:
        root_0, root_1, z = da_verify(tabs)
        # The challenge as its three limbs and a zero lane: z less its top limb, then that limb (`top_limb`).
        z_top = top_limb(z)
        z_low = z + Y_SQ * z_top
        keccak([root_0, root_1], [z_low, z_top], own_da[0:2])
    else:
        own_da[1] = 0
        own_da[GEN] = 0

    # ---- children ----
    child_pi = HeapBuf(child_pi_size)
    child_fresh = HeapBuf(child_fresh_size)
    child_carried = HeapBuf(child_carried_size)
    written = HeapBuf(written_size)  # loop-carried write count, one per child
    written[GEN ** 0] = n_raw_x_g * n_raw_s_g * n_raw_p_g
    for xc in mul_range(1, n_children_g):
        base = written[xc]
        # The child's three list lengths, then its three lists, rebuilt from THIS node's
        # tables through hinted indices: everything hinted there is pinned by the
        # list digests, which the child's statement carries, so a lie about any of it
        # changes the public input its proof has to satisfy.
        child_meta = StackBuf(3)
        hint_witness(child_meta, "child_meta")  # n_lean_xmss, n_lean_sphincs, n_lean_pcs
        nsub_x_g = child_meta[0]
        nsub_s_g = child_meta[1]
        nsub_p_g = child_meta[2]
        assert_gpow(nsub_x_g)
        assert_gpow(nsub_s_g)
        assert_gpow(nsub_p_g)
        nsub_g = nsub_x_g * nsub_s_g * nsub_p_g
        cx_0, cx_1 = child_claim_list_digest(lx_table, cover, base, lx_slots_g, nsub_x_g, CLAIM_CELLS)
        cs_0, cs_1 = child_claim_list_digest(lean_sphincs_table, sp_cover, base * nsub_x_g, lean_sphincs_slots_g, nsub_s_g, CLAIM_CELLS)
        cp_0, cp_1 = child_claim_list_digest(pc_table, pc_cover, base * nsub_x_g * nsub_s_g, pc_slots_g, nsub_p_g, PCS_CELLS)
        carried = child_carried * xc ** DEFER_STMT_CELLS
        hint_witness(carried[0:DEFER_STMT_CELLS], "child_defer")
        child_da = da_digests * xc ** 2
        hint_witness(child_da[0:2], "child_da")
        pi_0, pi_1 = statement_digest(iv_0, iv_1, cx_0, cx_1, cs_0, cs_1, cp_0, cp_1, child_da[1], child_da[GEN], carried)
        pi = xc * xc
        child_pi[pi] = pi_0
        child_pi[pi * GEN] = pi_1
        written[xc * GEN] = base * nsub_g
    assert written[n_children_g] == n_total_g
    # Each child's proof, of the statement above. A loop of its own: an iteration reads
    # nothing another writes, and children of one shape pop and allocate alike, so an
    # executor can run them in parallel.
    for xc in mul_range(1, n_children_g):
        pi = xc * xc
        verify_sub(child_pi[pi], child_pi[pi * GEN], iv_0, iv_1, g_squares, child_fresh * xc ** DEFER_SIZE)

    # The published DA digest: a child's or the node's own, its own if it has blobs.
    da_pick = hint_witness("da_pick")
    assert log(da_pick) < log(n_children_g * GEN)
    assert (da_pick + n_children_g) * (n_direct_da_g + 1) == 0
    da = da_digests * da_pick ** 2

    # ---- this node's own deferred claim ----
    defer_stmt = HeapBuf(DEFER_STMT_CELLS)
    if n_children_g == 1:
        # A leaf has nothing to batch, so it defers the bytecode at the all-zeros
        # point. The value rides a hint and is checked nowhere here: the outer
        # verifier compares it with the bytecode's evaluation once the proof
        # verifies, so it rejects a lie.
        leaf_value = hint_witness("leaf_defer")
        for k in unroll(0, BYTECODE_VARS):
            defer_stmt[GEN ** k] = 0
        defer_stmt[GEN ** DEFER_STMT_BC_VALUE] = leaf_value
    else:
        aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt)

    own_0, own_1 = statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, pd_0, pd_1, da[1], da[GEN], defer_stmt)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == own_0
    assert GEN[1] == own_1
    return


def aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt):
    # Every child contributes two claims on the stacked bytecode: the one IT
    # deferred (carried in its statement) and the fresh one raised by verifying its
    # proof. A fresh transcript binds all of them, samples the batching
    # coefficient, and one sumcheck reduces the lot to one claim, which is what the
    # node then defers in its own statement.
    bc_msgs = HeapBuf(BC_ROUND_WORDS * BYTECODE_VARS)  # each round's words
    hint_witness(bc_msgs[0:BC_ROUND_WORDS * BYTECODE_VARS], "bc_sumcheck_msgs")
    bytecode_star = hint_witness("bc_star_hint")

    # ---- one transcript over every child's statement and both its claim sets ----
    # The count, padded to a full rate, then each child's words, padded likewise: a
    # child starts by permuting the full rate the previous one left waiting, which
    # every record carries (PEND_SLOTS) beside its sponge. The count, a statement's digest
    # halves and the padding are words whose top limb is zero (`fs_pack_cell`).
    fresh_row = HeapBuf(n_children_g)
    carried_row = HeapBuf(n_children_g)
    seed = StackBuf(KECCAK_STATE)
    keccak_cells([AGG_LABEL_0, AGG_LABEL_1, 0, 0], seed, final=0)
    rate = StackBuf(8)
    fs_pack_cell(rate, 0, n_children_g, DS_OBSERVE)
    for j in unroll(1, 4):
        fs_pack_cell(rate, j, 0, DS_OBSERVE)
    absorb = HeapBuf((n_children_g * GEN) ** PEND_SLOTS)
    fs_store(absorb, 0, 1, seed)
    for j in unroll(0, 8):
        absorb[GEN ** (1 + j)] = rate[j]
    for xc in mul_range(1, n_children_g):
        row = absorb * xc ** PEND_SLOTS
        st = fs_perm_pending(row)
        rate = StackBuf(8)
        pi = xc * xc
        fresh = child_fresh * xc ** DEFER_SIZE
        fresh_row[xc] = fresh
        carried = child_carried * xc ** DEFER_STMT_CELLS
        carried_row[xc] = carried
        for pos in unroll(0, AGG_CHILD_WORDS + AGG_CHILD_PAD):
            if pos % 4 == 0:
                if pos != 0:
                    st = fs_perm(st, rate, 4)
                    rate = StackBuf(8)
            if const(pos // 2 == 0):
                fs_pack_cell(rate, pos % 4, child_pi[pi * GEN ** pos], DS_OBSERVE)
            if const(pos // 2 != 0):
                if const((pos - 2) // DEFER_SIZE == 0):
                    fs_pack(rate, pos % 4, fresh[GEN ** (pos - 2)], DS_OBSERVE)
                if const((pos - 2) // DEFER_SIZE != 0):
                    if const((pos - 2 - DEFER_SIZE) // DEFER_STMT_CELLS == 0):
                        fs_pack(rate, pos % 4, carried[GEN ** (pos - 2 - DEFER_SIZE)], DS_OBSERVE)
                    if const((pos - 2 - DEFER_SIZE) // DEFER_STMT_CELLS != 0):
                        fs_pack_cell(rate, pos % 4, 0, DS_OBSERVE)
        nxt = row * GEN ** PEND_SLOTS
        fs_store(nxt, 0, 1, st)
        for j in unroll(0, 8):
            nxt[GEN ** (1 + j)] = rate[j]
    absorbed = absorb * n_children_g ** PEND_SLOTS

    # ---- the batching sumcheck (BYTECODE_VARS variables, 2 claims per child) ----
    # One challenge lam, the permutation of the last full rate: child i's fresh claim takes
    # lam^(2i), its carried one lam^(2i+1). Fresh and carried share one layout (point, then
    # value), so the two differ only in which buffer they come from. Each record holds the
    # child's power of lam^2, then the running value.
    st = fs_perm_pending(absorbed)
    lam = challenge_from_state(st)
    lam_sq = lam * lam
    bc_chain = HeapBuf((n_children_g * GEN) ** PAIR_SLOTS)
    bc_chain[GEN ** 0] = 1
    bc_chain[GEN ** 1] = 0
    for xc in mul_range(1, n_children_g):
        row = bc_chain * xc ** PAIR_SLOTS
        lam_pow = row[GEN ** 0]
        fresh = fresh_row[xc]
        carried = carried_row[xc]
        nxt = row * GEN ** PAIR_SLOTS
        nxt[GEN ** 0] = lam_pow * lam_sq
        nxt[GEN ** 1] = row[GEN ** 1] + lam_pow * (fresh[GEN ** FRESH_BC_VALUE] + lam * carried[GEN ** DEFER_STMT_BC_VALUE])
    bc_end = bc_chain * n_children_g ** PAIR_SLOTS
    bc_running = bc_end[GEN ** 1]
    bc_point = HeapBuf(BYTECODE_VARS)
    fs0, bc_running = batch_sumcheck(fs_ptr(st), bc_msgs, bc_running, bc_point, BYTECODE_VARS)
    bc_point1 = HeapBuf(BYTECODE_VARS)  # 1 + bc_point, so an eq factor is one XOR
    for k in unroll(0, BYTECODE_VARS):
        bc_point1[GEN ** k] = 1 + bc_point[GEN ** k]
    bc_wsum = HeapBuf(n_children_g * GEN)
    bc_wsum[GEN ** 0] = 0
    for xc in mul_range(1, n_children_g):
        fresh = fresh_row[xc]
        carried = carried_row[xc]
        for k in unroll(0, BYTECODE_VARS):
            rk1 = bc_point1[GEN ** k]
            if const(k == 0):
                eq_fresh = fresh[GEN ** k] + rk1
                eq_carried = carried[GEN ** k] + rk1
            else:
                eq_fresh *= fresh[GEN ** k] + rk1
                eq_carried *= carried[GEN ** k] + rk1
        row = bc_chain * xc ** PAIR_SLOTS
        bc_wsum[xc * GEN] = bc_wsum[xc] + row[GEN ** 0] * (eq_fresh + lam * eq_carried)
    assert bc_running == bytecode_star * bc_wsum[n_children_g]

    for k in unroll(0, BYTECODE_VARS):
        defer_stmt[GEN ** k] = bc_point[GEN ** k]
    defer_stmt[GEN ** DEFER_STMT_BC_VALUE] = bytecode_star
    return
