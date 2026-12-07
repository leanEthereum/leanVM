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

# ------------------------------------------------------------- the field, GF(2^128)
# Tower F128 = F64[Y]/(Y^2+x*Y+1). Y_TOWER embeds Y for reassembling a word
# lo + hi*Y, and Y_INV = Y + x splits a word into its limbs once the low one is
# hinted. COORD_BASIS is the coordinate basis e_i of F128 (which spans the WHOLE
# field, unlike the g-power basis GEN**i, which spans only F64): hint_decompose_bits
# emits a word's coordinate bits, so a value reconstructs as Σ b_i·COORD_BASIS[i].
FIELD_BITS = 128
# A query position's path bits are dispatched on QW at a time (`walk_path`), and the windows one
# squeezed word's positions take fill at most QUERY_WINDOWS_CAP cells (`decode_query_windows`).
QW = QW_PLACEHOLDER
QUERY_WINDOWS_CAP = QUERY_WINDOWS_CAP_PLACEHOLDER
BASE_FIELD_BITS = 64
Y_TOWER = Y_TOWER_PLACEHOLDER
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
# An absorbed scalar's fourth lane is its domain tag (fs_pack), so a role is never
# smuggled through the data lanes. The capacity a sponge carries is FS_CELLS cells.
DS_OBSERVE = 1
DS_POW_NONCE = 4
FS_CELLS = 5

# ----------------------------------------------------------- loop-carried chains
# A loop whose state is several fields keeps ONE heap run of N cells per iteration,
# so a step is one pointer multiply rather than one per field.
PAIR_SLOTS = 2  # a two-field chain
# A record's Fiat-Shamir sponge is its FS_CELLS capacity cells, from field *_FS on.
# A sponge with a full rate waiting: its capacity, then those eight rate cells.
PEND_SLOTS = 13
# One sumcheck round of the bus GKR or the table batch.
ROUND_FS = 0
ROUND_CURSOR = 5
ROUND_CLAIM = 6
ROUND_SLOTS = 7
# One product layer of the bus GKR.
LAYER_FS = 0
LAYER_CURSOR = 5
LAYER_VALS = 6  # the trees' claims, N_GKR_TREES of them
LAYER_POS = 9
LAYER_SLOTS = 10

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
# +BLOCK_COORD_COUNT), per coord its COORD_TYPE kind (mirroring leaf.rs::Coord),
# COORD_CONST (the const value, a product's or gcol's g^k, else 0), and the kappa
# SOURCE map (BLOCK_KAPPA_SRC/ADJ: 0 = const adj, 1 = log_mem, 2+t = tau_t). The
# block SHAPES are all reconstructed at runtime from the certified logs: kappa
# directly, the selector bits by pinned advice-decompositions. BLOCK_TABLE names
# the table a block's flush belongs to, or NO_TABLE for the framework blocks
# (boundary, memory seed/finalize, bytecode seed/finalize); it is also what marks a
# block as owned, an owned block's fingerprint being settled by the table sumcheck
# off its table's column evaluations.
COORD_KIND_CONST = 0
COORD_KIND_COL = 1
COORD_KIND_GCOL = 2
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

# --------------------------------------------------------------- the six tables
# The table sumcheck's batch carries EVERY committed column of a table, because its
# bus forms read the flushed ones and its constraint the rest; TABLE_COLS_CAP caps
# the evaluation frame. ETA_OFFSET[t] starts table t's disjoint range of zc_xi
# powers; the bus forms take ETA_FORM_BASE + tree, the SAME N_GKR_TREES powers for
# every table, and that sharing is what makes the batch's target derivable from the
# trees' leaf claims. FLOORS[t] is the table's least log height (the Keccak reduction
# is sized for at least one block of 2^9 steps).
TABLE_JUMP = 4
TABLE_KECCAK = 5
N_TABLES = N_TABLES_PLACEHOLDER
FLOORS = FLOORS_PLACEHOLDER
N_TABLE_COLS = N_TABLE_COLS_PLACEHOLDER
TABLE_COL_BASE = TABLE_COL_BASE_PLACEHOLDER  # a table's first column among all the evaluations
N_COL_EVALS = N_COL_EVALS_PLACEHOLDER
TABLE_COLS_CAP = TABLE_COLS_CAP_PLACEHOLDER
ETA_OFFSET = ETA_OFFSET_PLACEHOLDER
ETA_FORM_BASE = ETA_FORM_BASE_PLACEHOLDER
N_ETA_POWS = N_ETA_POWS_PLACEHOLDER
# KECCAK's flags, from local column KECCAK_FLAG_COL on, each pinned to a bit by an identity.
KECCAK_FLAG_COL = KECCAK_FLAG_COL_PLACEHOLDER
KECCAK_FLAGS = KECCAK_FLAGS_PLACEHOLDER

# ------------------------------------------------- Keccak, by GKR over its rounds
# q_keccak holds a step's input, a lane per slot and a word per step; a pack is
# KECCAK_PACK consecutive steps, embedded in a polynomial of degree under
# KECCAK_EMBED_BITS whose products have KECCAK_PROD_BITS coefficients.
# The *_START / *_IDX pairs are index lists: row i is IDX[START[i] .. START[i + 1]].
KECCAK_ROUNDS = 24
KECCAK_PACK = KECCAK_PACK_PLACEHOLDER
KECCAK_PACK_LOG = 4
KECCAK_EMBED_BITS = KECCAK_EMBED_BITS_PLACEHOLDER
KECCAK_PROD_BITS = KECCAK_PROD_BITS_PLACEHOLDER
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
# The output's words: its lanes, then the pieces of its six 18-byte values, piece 9 v + q
# being bits 16 q..16 q + 16 of value v, which starts at lane 4 v + v // 4
# (verifier::keccak::output_words).
KECCAK_VALUE_PIECES = 9
KECCAK_PIECES = 6 * KECCAK_VALUE_PIECES
KECCAK_WORDS = KECCAK_LANES + KECCAK_PIECES
KECCAK_WORD_BITS = 7
KECCAK_LOCAL_BITS = KECCAK_Z_BITS + KECCAK_LANE_BITS
LANE_OFF = 2 ** KECCAK_LANE_BITS - 2  # where a frame eqtree's last level starts
KECCAK_IOTA_BITS = 7   # iota flips slices 2^i - 1 of lane 0 only
QKECCAK_SLOT_LOG = KECCAK_LANE_BITS  # slot l holds lane l, the slots past them other columns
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
# One round of a layer's sumcheck over packs.
KR_FS = 0
KR_CURSOR = 5
KR_CLAIM = 6
KR_SLOTS = 7
# A layer's round records lie field by field, KR_CAP apart, one per KR_STEP rounds
# and one per round of the remainder: a layer has tau - 4 < 32 rounds, so at most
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
# The opening's grinding (pcs::whir_config): before each fold round's (alpha, beta),
# before every commitment's OOD point, before every level's queries (a non-final level's
# lambda rides that message), and before level 0's batching, the ring switch's map.
FOLD_GRIND_BITS = FOLD_GRIND_BITS_PLACEHOLDER
OOD_GRIND_BITS = OOD_GRIND_BITS_PLACEHOLDER
QUERY_GRIND_BITS = QUERY_GRIND_BITS_PLACEHOLDER
BATCH_GRIND_BITS = BATCH_GRIND_BITS_PLACEHOLDER
# Every other challenge grinds for its numerator (fiat_shamir::grinding_bits), zero
# bits being no nonce at all: the bus fingerprint by the push depth mu, BUS_GRIND_BITS[mu],
# never zero at an admitted depth; a sumcheck round for its degree d, eq factor
# included, as ROUNDd (the opening's tail and a Keccak opening's are degree 2, the
# table sumcheck's and a Keccak layer's degree 3, a bus GKR round degree 5); the GKR's
# combiner, its y (a binary layer's, a radix-four one's, the last layer's, read by the
# zerocheck too); the table sumcheck's xi; and the Keccak reduction's first message
# (its output word), its s and its beta.
BUS_GRIND_BITS = BUS_GRIND_BITS_PLACEHOLDER
BUS_MIN_MU = BUS_MIN_MU_PLACEHOLDER  # the least push depth of an execution of this bytecode
BUS_GRIND_ARMS = SIZE_BITS - BUS_MIN_MU  # the bus depths from BUS_MIN_MU, below SIZE_BITS
ROUND2_GRIND_BITS = ROUND2_GRIND_BITS_PLACEHOLDER
ROUND3_GRIND_BITS = ROUND3_GRIND_BITS_PLACEHOLDER
ROUND5_GRIND_BITS = ROUND5_GRIND_BITS_PLACEHOLDER
GKR_COMBINER_GRIND_BITS = GKR_COMBINER_GRIND_BITS_PLACEHOLDER
GKR_Y1_GRIND_BITS = GKR_Y1_GRIND_BITS_PLACEHOLDER
GKR_Y_GRIND_BITS = GKR_Y_GRIND_BITS_PLACEHOLDER
GKR_Y_LAST_GRIND_BITS = GKR_Y_LAST_GRIND_BITS_PLACEHOLDER
XI_GRIND_BITS = XI_GRIND_BITS_PLACEHOLDER
KECCAK_WORD_GRIND_BITS = KECCAK_WORD_GRIND_BITS_PLACEHOLDER
KECCAK_S_GRIND_BITS = KECCAK_S_GRIND_BITS_PLACEHOLDER
KECCAK_BETA_GRIND_BITS = KECCAK_BETA_GRIND_BITS_PLACEHOLDER
BATCH_LAM_GRIND_BITS = BATCH_LAM_GRIND_BITS_PLACEHOLDER
BC_LAM_WORDS = BC_LAM_WORDS_PLACEHOLDER  # the batching challenge's nonce, if it grinds
BC_ROUND_WORDS = BC_ROUND_WORDS_PLACEHOLDER  # a batching round's (g1, g_inf), then its nonce, if it grinds
# A level's high part has at most 2^HIGH_BITS_CAP coefficients, one per fold.
HIGH_BITS_CAP = 3
MAX_STACK_LOG = LIG_MIN_LOG_SIZE + LIG_N_LOG_SIZES - 1
SEL_NIBBLES = (MAX_STACK_LOG + 3) // 4  # four selector bits share one table lookup
SEL_EQ_STRIDE = 32                      # a nibble's eq tables over its top 1..4 coords, strided
# Where a nibble's level-w table starts: levels 0..2 interleaved in one 16-cell row, each
# shifted into the others' gaps (their entries are multiples of 8, 4 and 2), level 3 a row.
SEL_EQ_OFF = [4, 2, 1, 16]
EQ_CHAIN_ARMS = SIZE_BITS + 1  # eq prefix chain lengths
SEL_TAB_NIBBLES = (SIZE_BITS + 3) // 4  # nibbles of a bus selector run
SEL_TAB_EQ_STRIDE = 32                  # a nibble's eq tables over its low 1..4 coords, padded
RANK_KEYS_AT = SIZE_BITS + 16 * SEL_TAB_NIBBLES  # where exponent_tables keeps the rank keys
RANK_STRIDE = N_BLOCKS + N_COMMITTED_COLS  # above any block or column index
RANK_KEY_BOUND = SIZE_BITS * RANK_STRIDE   # above any step between two rank keys
SIDE_TAB_AT = RANK_KEYS_AT + SIZE_BITS
WIN_TAB_AT = SIDE_TAB_AT + N_BLOCK_GROUPS  # a bit window's pattern by its g-power: [g^n] = n
WIN_TAB_BITS = 11
WIN_TAB_LEN = 2 ** WIN_TAB_BITS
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
LIG_HIGH_BITS = LIG_HIGH_BITS_PLACEHOLDER  # the bits of a level's high-part index, j < folds
LIG_FOLDS_OFF = LIG_FOLDS_OFF_PLACEHOLDER
LIG_MIN_SHIFT_INV = LIG_MIN_SHIFT_INV_PLACEHOLDER
# eval_b claim descriptors. CLAIM_POINT_BUF says which point buffer a pooled
# claim's x-part lives in, CLAIM_COMMITTED_COL maps it to the compact index of the
# committed column it must open (a virtual KECCAK value claim maps to QKECCAK),
# CLAIM_QKECCAK_SLOT_BITS holds the bits of the q_keccak slot a virtual claim reads
# (zero for a non-virtual one), and QKECCAK_COMMITTED_COL is the ring-switch target.
# A KECCAK output word's claim is POINT_BUF_KECCAK_OUT: never opened, the 34 of them,
# from KECCAK_OUT_POOL on, are the Keccak reduction's claim on the output.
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
# The aggregation transcript's seeded capacity, and the zeros padding a child's words
# to whole rates (so every child starts with a full rate waiting).
AGG_SEED_0 = AGG_SEED_0_PLACEHOLDER
AGG_SEED_1 = AGG_SEED_1_PLACEHOLDER
AGG_SEED_2 = AGG_SEED_2_PLACEHOLDER
AGG_SEED_3 = AGG_SEED_3_PLACEHOLDER
AGG_SEED_4 = AGG_SEED_4_PLACEHOLDER
AGG_CHILD_PAD = AGG_CHILD_PAD_PLACEHOLDER
AGG_CHILD_WORDS = 2 + DEFER_SIZE + DEFER_STMT_CELLS
# The statement digest's preimage: the STMT_HEADER header cells (the IV, then the
# leanXMSS and leanSPHINCS claim-list digests and the DA one), then the deferred
# cells. No domain tag: every field has a fixed width, and the IV leads, binding
# this bytecode and the proof system's version.
STMT_HEADER = STMT_HEADER_PLACEHOLDER
STMT_DEFER_OFF = STMT_HEADER
STMT_CELLS = STMT_DEFER_OFF + DEFER_STMT_CELLS

# ------------------------------------------------------------------ the hash
# Every hash is Keccak-256 (primitives::hash::hash): a block is 136 bytes, eight and a
# half cells, XORed into the previous KECCAK_STATE-cell sponge state before a KECCAK,
# and the last output's first two cells are the digest. A hash of runtime length
# carries that state through a heap run between loop frames, KECCAK_STATE cells a
# step (`claim_list_digest`).
KECCAK_STATE = KECCAK_STATE_PLACEHOLDER
# A claim is CLAIM_CELLS cells, its digest: Keccak-256 of the message then the pubkey's
# bytes (`claim_cells`). A declared claim list absorbs CLAIM_GROUP claims a loop frame,
# whole block pairs. The list's bulk goes CLAIM_BIG claims a frame, BIG_GROUPS of those
# groups, so that the sponge state's trip through the heap is paid once per CLAIM_BIG
# claims; the rest CLAIM_GROUP a frame, then a `match` on the last group's count.
CLAIM_CELLS = CLAIM_CELLS_PLACEHOLDER
CLAIM_GROUP = CLAIM_GROUP_PLACEHOLDER
BIG_GROUPS = BIG_GROUPS_PLACEHOLDER
CLAIM_BIG = CLAIM_GROUP * BIG_GROUPS
# A child list's walk record: the sponge state, then a coverage slot and a table entry.
MONO_REC = KECCAK_STATE + 2

# ------------------------------------------------------------------ 18-byte values
# Both schemes hash VALUE_BYTES-byte values. An addressed hash input is a prefix (the
# public parameter or PK.seed, then the address) whose last two bytes open the cell the
# payload starts in, so value i of a payload lies at byte 2 + VALUE_BYTES i of the
# payload's cells (`value_cell`).
VALUE_BYTES = VALUE_BYTES_PLACEHOLDER
MESSAGE_BYTES = 32
# A claim digest's preimage: the message, then the pubkey's two values.
CLAIM_LEN = MESSAGE_BYTES + 2 * VALUE_BYTES
# A one-block hash input padded in place (`zero_from`): the padding's first byte, at the
# message's end, and its last, cell 8's byte 7.
PAD_LAST = 2 ** 63

# --------------------------------------------------------- WOTS+C (host-supplied)
# Both schemes' one-time keys: chains of CHAIN_LENGTH positions, whose digits are
# dispatched DIGIT_GROUP at a time.
W = W_PLACEHOLDER
CHAIN_LENGTH = 2 ** W
CHAIN_STEPS = CHAIN_LENGTH - 1
DIGIT_GROUP = DIGIT_GROUP_PLACEHOLDER
DIGIT_GROUPS = CHAIN_LENGTH ** DIGIT_GROUP
# The digit sum of group k, at k.
DIGIT_SUMS = DIGIT_SUMS_PLACEHOLDER
# A codeword's digits in each byte of its encoding digest, which is written from byte
# ENC_AT on, so that whole dispatched groups fill each of its cells: ENC_GROUPS_LO
# groups the first.
DIGITS_PER_BYTE = 8 // W
ENC_AT = ENC_AT_PLACEHOLDER
ENC_GROUPS_LO = (16 - ENC_AT) * DIGITS_PER_BYTE // DIGIT_GROUP

# ----------------------------------------------------- leanXMSS (host-supplied)
# One tree of height LX_HEIGHT over keys of LX_V chains, one per digit of the digest,
# which is a codeword when they sum to LX_TARGET_SUM. A hash input is P, the address,
# then the payload: P's first 16 bytes, then the cell of P's last two bytes and the
# address's first fourteen (its last two are zero), the address's fields at the cell
# bits LX_LO_MUL (lo), LX_HI_MUL (hi) and LX_STEP_MUL (a chain step) give, its type
# as TW_* holds it.
TW_CHAIN = TW_CHAIN_PLACEHOLDER
TW_LEAF = TW_LEAF_PLACEHOLDER
TW_NODE = TW_NODE_PLACEHOLDER
TW_MSG = TW_MSG_PLACEHOLDER
LX_LO_MUL = LX_LO_MUL_PLACEHOLDER
LX_HI_MUL = LX_HI_MUL_PLACEHOLDER
LX_STEP_MUL = LX_STEP_MUL_PLACEHOLDER
LX_PREFIX = LX_PREFIX_PLACEHOLDER
LX_V = LX_V_PLACEHOLDER
LX_TARGET_SUM = LX_TARGET_SUM_PLACEHOLDER
LX_HEIGHT = LX_HEIGHT_PLACEHOLDER
# Hash input lengths: a chain step, a node, the message digest, a one-time key's leaf.
LX_STEP_LEN = LX_PREFIX + VALUE_BYTES
LX_NODE_LEN = LX_PREFIX + 2 * VALUE_BYTES
LX_MSG_LEN = LX_PREFIX + MESSAGE_BYTES + VALUE_BYTES
LX_LEAF_LEN = LX_PREFIX + LX_V * VALUE_BYTES
LX_LEAF_CELLS = (2 + LX_V * VALUE_BYTES + 15) // 16
LX_NODE_PAD = 2 ** (8 * (LX_NODE_LEN % 16))
# The path is dispatched a window at a time (`lx_levels`): LX_WINDOW levels on their
# bits and the next level's, then the top LX_TOP_LEVELS on theirs alone.
LX_WINDOW = LX_WINDOW_PLACEHOLDER
LX_WINDOWS = (LX_HEIGHT - 2) // LX_WINDOW + 1
LX_TOP_LEVELS = LX_HEIGHT - LX_WINDOW * (LX_WINDOWS - 1)
LX_ARMS = 2 ** (LX_WINDOW + 1)
LX_TOP_ARMS = 2 ** LX_TOP_LEVELS
LX_DIGIT_DISPATCHES = LX_V // DIGIT_GROUP
# The values placed up front (`place_row`, the host's `place::lean_xmss`): a run of
# LX_VALUES hinted values, row r of LX_ROWS placing the six from LX_ROW_FIRST[r] at
# window LX_ROW_WINDOW[r]. *_FIRST is a segment's first value in the run, *_AT the cell
# of the rows' output where a use reads its window.
LX_VALUES = LX_VALUES_PLACEHOLDER
LX_ROWS = LX_ROWS_PLACEHOLDER
LX_ROW_FIRST = LX_ROW_FIRST_PLACEHOLDER
LX_ROW_WINDOW = LX_ROW_WINDOW_PLACEHOLDER
LX_P_FIRST = LX_P_FIRST_PLACEHOLDER
LX_M0_FIRST = LX_M0_FIRST_PLACEHOLDER
LX_M1_FIRST = LX_M1_FIRST_PLACEHOLDER
LX_R_FIRST = LX_R_FIRST_PLACEHOLDER
LX_STARTS_FIRST = LX_STARTS_FIRST_PLACEHOLDER
LX_SIBS_FIRST = LX_SIBS_FIRST_PLACEHOLDER
LX_FILL_FIRST = LX_FILL_FIRST_PLACEHOLDER
LX_END_VALUE = LX_END_VALUE_PLACEHOLDER
LX_START_AT = LX_START_AT_PLACEHOLDER
LX_TIP_AT = LX_TIP_AT_PLACEHOLDER
LX_SIB2_AT = LX_SIB2_AT_PLACEHOLDER
LX_SIB4_AT = LX_SIB4_AT_PLACEHOLDER
LX_P0_AT = LX_P0_AT_PLACEHOLDER
LX_P2_AT = LX_P2_AT_PLACEHOLDER
LX_M0_AT = LX_M0_AT_PLACEHOLDER
LX_M1_AT = LX_M1_AT_PLACEHOLDER
LX_R_AT = LX_R_AT_PLACEHOLDER

# -------------------------------------------------- leanSPHINCS (host-supplied)
# The scheme's own letters, prefixed SP_: under each bottom leaf a FORS instance of
# SP_FORS_TREES trees of height SP_FORS_HEIGHT, and above them three layers of trees
# over WOTS+C keys of SP_V chains, of heights SP_HEIGHT_0, SP_HEIGHT_1 and SP_HEIGHT_2
# from the bottom.
SP_V = SP_V_PLACEHOLDER
SP_TARGET_SUM = SP_TARGET_SUM_PLACEHOLDER
SP_HEIGHT_0 = SP_HEIGHT_0_PLACEHOLDER
SP_HEIGHT_1 = SP_HEIGHT_1_PLACEHOLDER
SP_HEIGHT_2 = SP_HEIGHT_2_PLACEHOLDER
SP_H = SP_HEIGHT_0 + SP_HEIGHT_1 + SP_HEIGHT_2
SP_MAX_HEIGHT = SP_MAX_HEIGHT_PLACEHOLDER
SP_FORS_TREES = SP_FORS_TREES_PLACEHOLDER
SP_FORS_HEIGHT = SP_FORS_HEIGHT_PLACEHOLDER
# A path is dispatched a window at a time (`sp_path_window`): SP_WINDOW levels on their
# bits and the next level's, then the top levels, at most SP_WINDOW + 1, on theirs alone.
SP_WINDOW = SP_WINDOW_PLACEHOLDER
SP_ARMS = 2 ** (SP_WINDOW + 1)
# A hash input is PK.seed, FIPS 205's address, then the payload: PK.seed's first 16
# bytes; the cell of PK.seed's last two bytes, the layer and the tree's high byte (c1);
# the cell of the tree's two low bytes, the type, the key pair and the chain index or
# height (c2); then the payload's cells, the first opening with the last two bytes of
# the hash address or tree index, big endian. The cell bit each field's low bytes start
# at, the layer and the tree's high byte in c1, the rest in c2, the hash address or tree
# index's in the payload's first cell:
SP_PREFIX = SP_PREFIX_PLACEHOLDER
SP_LAYER_MUL = SP_LAYER_MUL_PLACEHOLDER
SP_TREE_MUL_2 = SP_TREE_MUL_2_PLACEHOLDER
SP_TREE_MUL_1 = SP_TREE_MUL_1_PLACEHOLDER
SP_TREE_MUL_0 = SP_TREE_MUL_0_PLACEHOLDER
SP_KEY_MUL_1 = SP_KEY_MUL_1_PLACEHOLDER
SP_KEY_MUL_0 = SP_KEY_MUL_0_PLACEHOLDER
SP_WORD2_MUL = SP_WORD2_MUL_PLACEHOLDER
SP_WORD3_MUL_1 = SP_WORD3_MUL_1_PLACEHOLDER
SP_WORD3_MUL_0 = SP_WORD3_MUL_0_PLACEHOLDER
# The address types as c2 holds them; WOTS_HASH is zero.
SP_WOTS_PK = SP_WOTS_PK_PLACEHOLDER
SP_TREE = SP_TREE_PLACEHOLDER
SP_FORS_TREE = SP_FORS_TREE_PLACEHOLDER
SP_FORS_ROOTS = SP_FORS_ROOTS_PLACEHOLDER
SP_WOTS_ENC = SP_WOTS_ENC_PLACEHOLDER
# Hash input lengths: F, H, an encoding, T_k over the FORS roots, T_v over a key's chains.
SP_F_LEN = SP_PREFIX + VALUE_BYTES
SP_NODE_LEN = SP_PREFIX + 2 * VALUE_BYTES
SP_F_PAD = 2 ** (8 * (SP_F_LEN % 16))
SP_NODE_PAD = 2 ** (8 * (SP_NODE_LEN % 16))
SP_ENC_LEN = SP_PREFIX + VALUE_BYTES + 4
SP_ROOTS_LEN = SP_PREFIX + SP_FORS_TREES * VALUE_BYTES
SP_ROOTS_CELLS = (2 + SP_FORS_TREES * VALUE_BYTES + 15) // 16
SP_LEAF_LEN = SP_PREFIX + SP_V * VALUE_BYTES
SP_LEAF_CELLS = (2 + SP_V * VALUE_BYTES + 15) // 16
# H_msg's two calls hash R, PK.seed, PK.root, the message and the counter BE_32(i),
# whose byte 3 is cell bit SP_COUNTER_ONE's; R at byte 0, the others at their windows.
SP_HMSG_LEN = 3 * VALUE_BYTES + MESSAGE_BYTES + 4
SP_COUNTER_ONE = SP_COUNTER_ONE_PLACEHOLDER
# The message digest is the first call's two cells, then the low SP_TAIL_BYTES bytes of
# the second call's first cell: the FORS leaves fill its first SP_MD_BYTES bytes,
# SP_FORS_HEIGHT bits each, most significant first; the tree index's three bytes
# follow, big endian, of which the low SP_H - SP_HEIGHT_0 bits count, its high byte
# holding the top leaf's high bits; then the bottom leaf, one byte.
SP_CELL_BITS = 2 * BASE_FIELD_BITS
SP_MD_BYTES = (SP_FORS_TREES * SP_FORS_HEIGHT + 7) // 8
SP_DIGEST_BYTES = SP_DIGEST_BYTES_PLACEHOLDER
SP_TAIL_BYTES = SP_DIGEST_BYTES - 32
# The layers' leaves one after the other, bottom first: the middle leaf's first bit,
# the top leaf's, and the top leaf's bits in the tree index's high byte, whose other
# bits are unused.
SP_MID = SP_HEIGHT_0
SP_TOP = SP_HEIGHT_0 + SP_HEIGHT_1
SP_TOP_HIGH_BITS = SP_HEIGHT_2 - 8
SP_PAD_BITS = 8 - SP_TOP_HIGH_BITS
# The bit of the second call's cell where the tree index starts.
SP_TREE_BIT = 8 * (SP_MD_BYTES - 32)
# Values bounded a byte at a time: each byte hinted in the exponent, range checked,
# and read as the bits it spells off a table of the SP_BYTE_VALUES bytes.
SP_BYTE_VALUES = 256
# The encoding counter, BE_32, at cell bit SP_COUNTER_MUL of its cell: bounded by
# rebuilding it from exactly that many bytes, so the guest accepts no preimage the
# native verifier cannot parse.
SP_COUNTER_BYTES = 4
SP_COUNTER_MUL = SP_COUNTER_MUL_PLACEHOLDER
# The second call's low lane past the digest: bytes, likewise.
SP_UNUSED_BYTES = 8 - SP_TAIL_BYTES
# The values placed up front, as leanXMSS's: the signature's outside its one-time keys
# (`place::lean_sphincs`), then each one-time key's (`place::lean_sphincs_wots`).
SP_VALUES = SP_VALUES_PLACEHOLDER
SP_ROWS = SP_ROWS_PLACEHOLDER
SP_ROW_FIRST = SP_ROW_FIRST_PLACEHOLDER
SP_ROW_WINDOW = SP_ROW_WINDOW_PLACEHOLDER
SP_R_FIRST = SP_R_FIRST_PLACEHOLDER
SP_SEED_FIRST = SP_SEED_FIRST_PLACEHOLDER
SP_SECRETS_FIRST = SP_SECRETS_FIRST_PLACEHOLDER
SP_ROOT_FIRST = SP_ROOT_FIRST_PLACEHOLDER
SP_SIBS_FIRST = SP_SIBS_FIRST_PLACEHOLDER
SP_M0_FIRST = SP_M0_FIRST_PLACEHOLDER
SP_M1_FIRST = SP_M1_FIRST_PLACEHOLDER
SP_FILL_FIRST = SP_FILL_FIRST_PLACEHOLDER
SP_SECRET_AT = SP_SECRET_AT_PLACEHOLDER
SP_SIB2_AT = SP_SIB2_AT_PLACEHOLDER
SP_SIB4_AT = SP_SIB4_AT_PLACEHOLDER
SP_R0_AT = SP_R0_AT_PLACEHOLDER
SP_SEED0_AT = SP_SEED0_AT_PLACEHOLDER
SP_SEED2_AT = SP_SEED2_AT_PLACEHOLDER
SP_ROOT2_AT = SP_ROOT2_AT_PLACEHOLDER
SP_ROOT4_AT = SP_ROOT4_AT_PLACEHOLDER
SP_M0_AT = SP_M0_AT_PLACEHOLDER
SP_M1_AT = SP_M1_AT_PLACEHOLDER
SPW_VALUES = SPW_VALUES_PLACEHOLDER
SPW_ROWS = SPW_ROWS_PLACEHOLDER
SPW_ROW_FIRST = SPW_ROW_FIRST_PLACEHOLDER
SPW_ROW_WINDOW = SPW_ROW_WINDOW_PLACEHOLDER
SPW_FILL_FIRST = SPW_FILL_FIRST_PLACEHOLDER
SPW_END_VALUE = SPW_END_VALUE_PLACEHOLDER
SPW_START_AT = SPW_START_AT_PLACEHOLDER
SPW_TIP_AT = SPW_TIP_AT_PLACEHOLDER

# --------------------------------------------------------------- node capacities
# The coverage table's slots, both schemes' declared claims and their duplicates, are
# bounded by the memory itself: each count is a g-power address (`assert_gpow`), so its
# log is below the announced memory size, at most 2^30, and sums of a few never wrap.
# MAX_RECURSIONS is the arity of an aggregation tree.
MAX_RECURSIONS = MAX_RECURSIONS_PLACEHOLDER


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

# =================================== field packing ==================================
# A word is a cell, so a value a KECCAK hashes or a transcript absorbs needs no check
# of its own. Exposing a word's two K limbs is the one thing that does: the tower
# representation is unique, so proving that the exposed lanes are in K and weight
# back to the word is the whole check, no equality to make, one less hint to distrust.


@inline
def pack64x2(a, b):
    assert_in_k(a, b)
    return a + Y_TOWER * b


@inline
def split_limbs(word):
    # Hint the low limb and derive the quotient by Y. Requiring both in K proves
    # `word = lo + Y*hi`, which binds them.
    lo = StackBuf(1)
    hint_f128_limbs(lo, word)
    hi = (word + lo[0]) * Y_INV
    assert_in_k(lo[0], hi)
    return lo[0], hi


def is_zero(word):
    # 1 if the word is zero, else 0: its norm lo^2 + x lo hi + hi^2 is in K and zero only at zero
    # (y^2 + x y + 1 is irreducible over K).
    lo, hi = split_limbs(word)
    z = StackBuf(1)
    if lo * lo + GEN * lo * hi + hi * hi == 0:
        z[0] = 1
    else:
        z[0] = 0
    return z[0]


@inline
def challenge_from_state(state):
    # A challenge is the sponge's first two lanes, its first cell.
    return state[0]


# ==================================== Fiat-Shamir ===================================
# A duplex sponge over Keccak-f in overwrite mode (fiat_shamir::FiatShamirState). The
# sponge is the 13-cell output `sp` of its last permutation, whose last FS_CELLS cells, the
# capacity, are all the next permutation keeps: between functions and loop frames those
# cells are all that travels, `fs0 .. fs4`. Scalars absorbed since wait in an eight-cell
# `rate` run, two cells a scalar, at most four. How many wait is a compile-time count at
# every call site, `k`. A fifth scalar, or a challenge, permutes; every challenge is a
# permutation of its own.


@inline
def fs_pack(rate, k: Const, x, tag: Const):
    # Scalar x as lanes (c0, c1, 0, tag) over rate cells 2k and 2k + 1: x itself, then a constant.
    rate[2 * k] = x
    rate[2 * k + 1] = Y_TOWER * tag
    return


@inline
def fs_perm(sp, rate, k: Const):
    # The permutation taking the k waiting scalars: they overwrite the rate, zero past them.
    nxt = StackBuf(KECCAK_STATE)
    if k == 0:
        keccak([0, 0], [0, 0], nxt, cap=sp)
    if k == 1:
        keccak(rate[0:2], [0, 0], nxt, cap=sp)
    if k == 2:
        keccak(rate[0:2], rate[2:4], nxt, cap=sp)
    if k == 3:
        rate[6] = 0
        rate[7] = 0
        keccak(rate[0:2], rate[2:4], nxt, tail=rate[4:8], cap=sp)
    if k == 4:
        keccak(rate[0:2], rate[2:4], nxt, tail=rate[4:8], cap=sp)
    return nxt


@inline
def fs_absorb_nonce(sp, rate, k: Const, nonce):
    # A grinding nonce as waiting scalar k (k < 4), with its own tag, then the
    # permutation that draws the next challenge, its first cell, and carries the
    # proof of work, the first lane of its second cell (`grind_check`).
    fs_pack(rate, k, nonce, DS_POW_NONCE)
    nxt = fs_perm(sp, rate, k + 1)
    return nxt


@inline
def fs_grind_squeeze(sp, rate, k: Const, cursor, tabs, bits: Const):
    # A challenge after a grind of `bits`, k scalars waiting (k <= 4): the nonce under
    # `cursor` joins them, a fifth permuting the four first, and its permutation draws
    # the challenge. A grind of zero bits is no nonce, a plain squeeze. Returns the new
    # sponge, the challenge and the cursor.
    if const(bits == 0):
        nxt = fs_perm(sp, rate, k)
        cur = cursor
    elif const(k == 4):
        full = fs_perm(sp, rate, 4)
        nonce_rate = StackBuf(8)
        nxt = fs_absorb_nonce(full, nonce_rate, 0, cursor[GEN ** 0])
        grind_check(nxt[1], tabs, bits)
        cur = cursor * GEN
    else:
        nxt = fs_absorb_nonce(sp, rate, k, cursor[GEN ** 0])
        grind_check(nxt[1], tabs, bits)
        cur = cursor * GEN
    return nxt, nxt[0], cur


@inline
def fs_perm_pending(cap, rec, at: Const):
    # The permutation taking a full rate held in the record cells at..at+8.
    nxt = StackBuf(KECCAK_STATE)
    keccak([rec[GEN ** at], rec[GEN ** (at + 1)]], [rec[GEN ** (at + 2)], rec[GEN ** (at + 3)]], nxt, tail=[rec[GEN ** (at + 4)], rec[GEN ** (at + 5)], rec[GEN ** (at + 6)], rec[GEN ** (at + 7)]], cap=cap)
    return nxt


@inline
def fs_cap(fs0, fs1, fs2, fs3, fs4):
    # A carried capacity as the run a permutation reads.
    sp = [fs0, fs1, fs2, fs3, fs4]
    return sp


@inline
def fs_load(rec, field: Const, stride: Const):
    # A record's carried capacity, its cells `stride` fields apart from `field` on.
    sp = [rec[GEN ** (field * stride)], rec[GEN ** ((field + 1) * stride)], rec[GEN ** ((field + 2) * stride)], rec[GEN ** ((field + 3) * stride)], rec[GEN ** ((field + 4) * stride)]]
    return sp


@inline
def fs_store(rec, field: Const, stride: Const, sp):
    # Store the capacity of permutation output `sp` as fs_load reads it.
    for j in unroll(0, FS_CELLS):
        rec[GEN ** ((field + j) * stride)] = sp[KECCAK_STATE - FS_CELLS + j]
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
def squeeze(sp, rate, k: Const):
    # A challenge: the permutation taking the k waiting scalars, read off its first two
    # lanes. Returns the new sponge and the challenge.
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
def grind_check(word, tabs, nbits: Const):
    # The permutation that absorbs a grinding nonce must leave its third lane, the first
    # of `word`, its second cell, with the low nbits zero (transcript::grind_check,
    # 0 < nbits < 64). That lane is rebuilt from windows of its bits at and above nbits
    # only, which IS the claim, and the word less it must be Y times a K element, which
    # pins the rebuilt lane as its first. The windows are WIN_TAB_BITS wide but the top
    # one, each range checked and read as its bit pattern, then joined by Horner in x,
    # which is GEN: no shift leaves the limb. The honest prover searches the u64 nonces
    # while verification permits the full field: each candidate still costs one
    # permutation and passes with probability 2^-nbits.
    n_win = (BASE_FIELD_BITS - nbits + WIN_TAB_BITS - 1) // WIN_TAB_BITS
    top = BASE_FIELD_BITS - nbits - WIN_TAB_BITS * (n_win - 1)
    wins = StackBuf(BASE_FIELD_BITS // WIN_TAB_BITS + 1)
    hint_windows_exponent(wins, word, nbits, WIN_TAB_BITS, n_win - 1, 0)
    hint_windows_exponent(wins, word, nbits + WIN_TAB_BITS * (n_win - 1), top, 1, n_win - 1)
    w = wins[n_win - 1]
    assert_window(w, top)
    lane = tabs[w]
    for i in unroll(1, n_win):
        w = wins[n_win - 1 - i]
        assert_window(w, WIN_TAB_BITS)
        lane = lane * GEN ** WIN_TAB_BITS + tabs[w]
    lane = lane * GEN ** nbits
    high = (word + lane) * Y_INV
    assert_in_k(high, lane)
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
def sumcheck_round4(rd, msg_cursor, claim, tabs):
    # One PLAIN sumcheck round, from the sponge of round record `rd` into the next
    # record's. The prover sends the round polynomial's coefficients bar the one the
    # split h(0) + h(1) == claim fixes, so the verifier derives that one and reads h
    # at the challenge by Horner. Nothing is reapplied: no eq factor, no separate
    # term for the tables still waiting, and the eq point is not read here at all.
    sp = fs_load(rd, ROUND_FS, 1)
    rate = StackBuf(8)
    c0, msg_cursor = fs_next(rate, 0, msg_cursor)
    c2, msg_cursor = fs_next(rate, 1, msg_cursor)
    c3, msg_cursor = fs_next(rate, 2, msg_cursor)
    # The split identity fixes c1 = claim + c2 + c3, so it is neither sent nor bound,
    # and h(y) = c0 + y (claim + (1 + y) (c2 + (1 + y) c3)). Then the round's grind.
    sp, y, msg_cursor = fs_grind_squeeze(sp, rate, 3, msg_cursor, tabs, ROUND3_GRIND_BITS)
    fs_store(rd * GEN ** ROUND_SLOTS, ROUND_FS, 1, sp)
    y1 = 1 + y
    return msg_cursor, c0 + y * (claim + y1 * (c2 + y1 * c3)), y


def batch_sumcheck(fs0, fs1, fs2, fs3, fs4, msgs, running, point, tabs, n_rounds: Const):
    # The rounds of a claim-batching sumcheck: two hinted values per round
    # (g(1) and g(inf)) and the degree-two round's nonce, if any, the split fixing the
    # third against the running claim, and the challenges collected into `point`.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    for rd in unroll(0, n_rounds):
        rate = StackBuf(8)
        msg_g1, c = fs_next(rate, 0, msgs * GEN ** (BC_ROUND_WORDS * rd))
        msg_ginf, c = fs_next(rate, 1, c)
        sp, rv, c = fs_grind_squeeze(sp, rate, 2, c, tabs, ROUND2_GRIND_BITS)
        point[GEN ** rd] = rv
        g_zero = running + msg_g1
        c_one = g_zero + msg_g1 + msg_ginf
        running = (msg_ginf * rv + c_one) * rv + g_zero  # fold the degree-2 round at rv
    return sp[8], sp[9], sp[10], sp[11], sp[12], running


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
# A level's rounds fold its lanes by the affine combiner G + (alpha + beta X) F of
# [CWYZ26], the claim carried by four scalars a round and the weight folded
# at alpha, so the alphas are the weight's point (verifier::whir::verify_whir). A
# non-final level then commits the folded lane's low part, sends its high part, and glues
# its OOD claim and its queries, each opened row folded as the lanes were and corrected by
# the high part. The final level sends the whole folded lane, checks its queries against
# the lane, and closes with a sumcheck over the low part.


@inline
def opening_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs, alphas, coefs):
    # One fold round: the four scalars [u0, w, c0, c1], grind, then alpha, beta. The
    # row folds read alpha, beta at coefs[0..2]; alpha is also the point's coordinate.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    msg = StackBuf(8)
    u0, cursor = fs_next(msg, 0, cursor)
    w, cursor = fs_next(msg, 1, cursor)
    c0, cursor = fs_next(msg, 2, cursor)
    c1, cursor = fs_next(msg, 3, cursor)
    sp, alpha, cursor = fs_grind_squeeze(sp, msg, 4, cursor, tabs, FOLD_GRIND_BITS)
    rate = StackBuf(8)
    sp, beta = squeeze(sp, rate, 0)
    alphas[GEN ** 0] = alpha
    coefs[GEN ** 0] = alpha
    coefs[GEN ** 1] = beta
    # u0 + alpha (u0 + claim) + alpha^2 w + beta c0 + alpha beta (c0 + c1)
    out = u0 + beta * c0 + alpha * (u0 + claim + alpha * w + beta * (c0 + c1))
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, out


def opening_message(fs0, fs1, fs2, fs3, fs4, cursor, out, n: Const, nonce: Const):
    # n stream words into out, then, with `nonce`, a grinding nonce, then the
    # permutation the next challenge comes from. Returns that output's first cell (the
    # challenge), its second (where the proof of work is), its capacity and the cursor.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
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
    return sp[0], sp[1], sp[8], sp[9], sp[10], sp[11], sp[12], cursor


def squeeze_point_from(fs0, fs1, fs2, fs3, fs4, first, point, n: Const):
    # n challenges whose first, `first`, a permutation already drew, the sponge its
    # capacity: the other n - 1 are fresh squeezes.
    point[GEN ** 0] = first
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    if const(n // 2 == 0):
        out = sp
    else:
        no_rate = StackBuf(8)
        for x in unroll(1, n):
            sp, r = squeeze(sp, no_rate, 0)
            point[GEN ** x] = r
        out = [sp[8], sp[9], sp[10], sp[11], sp[12]]
    return out[0], out[1], out[2], out[3], out[4]


def opening_tail_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs):
    # One round of the closing sumcheck: h(0) + h(1) == claim fixes h's linear
    # coefficient, so c0 and c2 are sent and h(r) = c0 + r (claim + (1 + r) c2). Then
    # the round's grind.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    c0, cursor = fs_next(rate, 0, cursor)
    c2, cursor = fs_next(rate, 1, cursor)
    sp, r, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, ROUND2_GRIND_BITS)
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, c0 + r * (claim + (1 + r) * c2), r


@inline
def walk_run(path_depth: Const):
    # A path's run, of path_depth // QW windows: level l's node at cells 4l, 4l + 1 and its sibling
    # at 4l + 2, 4l + 3, from the leaf up, then the cap leaf's node, then the position's windows
    # (`decode_query_windows`), its path's and the cap leaf's index.
    if const(path_depth == QW):
        walk = StackBuf(4 * QW + 4)
    elif const(path_depth == 2 * QW):
        walk = StackBuf(8 * QW + 5)
    elif const(path_depth == 3 * QW):
        walk = StackBuf(12 * QW + 6)
    else:
        walk = StackBuf(16 * QW + 7)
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
    # part: c = 1 at two cap leaves, 2 + t at level t. Each puts this position after that one.
    # c = 0 is the first position, with 0 for `prev`. Every cell it stores into is written, by the
    # hints or the hashes, so each store is an equality.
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
def walk_path(walk, run, wins, prev, tie, tabs, cap, flags, path_depth: Const):
    # A Merkle path from its leaf's digest, in walk[0:2], into the cap: its siblings hinted, a
    # window of QW levels a dispatch, each arm knowing its levels' order bits. Then `walk_link`
    # ties it to the path before it, where the hinted g^tie says they part. The dispatches sit in
    # one `unroll`, which chains them: an arm ends in the next one's. Their ranges are literals:
    # 2^QW windows, path_depth + 2 ties.
    win = 4 * path_depth + 2
    for i in unroll(0, path_depth // QW + 1):
        walk[win + i] = wins[GEN ** i]
    for lvl in unroll(0, path_depth):
        hint_witness(walk[4 * lvl + 2:4 * lvl + 4], "merkle_children")
    if const(path_depth == QW):
        assert log(tie) < 8
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            tied = match(log(tie), range(0, 8), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 2 * QW):
        assert log(tie) < 14
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            tied = match(log(tie), range(0, 14), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 3 * QW):
        assert log(tie) < 20
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            tied = match(log(tie), range(0, 20), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    else:
        assert log(tie) < 26
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            top = match(log(walk[win + 3]), range(0, 64), lambda k: walk_window(walk, 3, k))
            tied = match(log(tie), range(0, 26), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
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
def level0_fold_round(row, acc, t, interleave: Const, folds: Const, j: Const, z: Const):
    # Round j of a level-0 row's fold, taking the lane pairs (F, G) to G + t F. Of the
    # round's lanes the first ceil(n / 2^j) are live, n = interleave - z the committed
    # ones; the others are zero, and neither computed nor read.
    n = const(interleave - z)
    n_out = const(2 ** (folds - 1 - j))
    live = const((n + 2 ** j - 1) // 2 ** j)
    for m in unroll(0, const((n + 2 ** (j + 1) - 1) // 2 ** (j + 1))):
        if const(j == 0):
            if const((2 * m + 2) // (live + 1) == 0):  # lane 2m + 1 live
                acc[m] = row[interleave - 2 - 2 * m] + t * row[interleave - 1 - 2 * m]
            else:
                acc[m] = t * row[interleave - 1 - 2 * m]
        else:
            src = const(interleave - 4 * n_out)
            if const((2 * m + 2) // (live + 1) == 0):  # lane 2m + 1 live
                acc[interleave - 2 * n_out + m] = acc[src + 2 * m + 1] + t * acc[src + 2 * m]
            else:
                acc[interleave - 2 * n_out + m] = t * acc[src + 2 * m]
    return


def level0_row(coefs, query, folds: Const, z: Const):
    # A level-0 row: 2^folds K lanes, its leaf image listing them from the top down, its
    # first z words the lanes the commitment leaves out (`open_stacked`). Those are the
    # compile-time zeros the native verifier puts there: only the rest is hinted, packed,
    # hashed and folded. Returns the leaf's digest, and leaves in the query's fold cell the
    # row folded at its point x round by round as the prover folded the lanes, t = alpha + beta x.
    interleave = const(2 ** folds)
    row = StackBuf(LANES_0)
    digest = StackBuf(2)
    level0_leaf(row, digest, interleave, z)
    acc = StackBuf(LANES_0)
    x = query[GEN ** 0]
    for j in unroll(0, folds):
        level0_fold_round(row, acc, coefs[GEN ** (2 * j)] + coefs[GEN ** (2 * j + 1)] * x, interleave, folds, j, z)
    query[GEN ** Q_FOLD] = acc[interleave - 2]
    return digest[0], digest[1]


def level0_rows(coefs, query0, query1, folds: Const, z: Const):
    # `level0_row` for two queries, each round's coefficients read once.
    interleave = const(2 ** folds)
    row0 = StackBuf(LANES_0)
    row1 = StackBuf(LANES_0)
    digest0 = StackBuf(2)
    digest1 = StackBuf(2)
    level0_leaf(row0, digest0, interleave, z)
    level0_leaf(row1, digest1, interleave, z)
    acc0 = StackBuf(LANES_0)
    acc1 = StackBuf(LANES_0)
    x0 = query0[GEN ** 0]
    x1 = query1[GEN ** 0]
    for j in unroll(0, folds):
        alpha = coefs[GEN ** (2 * j)]
        beta = coefs[GEN ** (2 * j + 1)]
        level0_fold_round(row0, acc0, alpha + beta * x0, interleave, folds, j, z)
        level0_fold_round(row1, acc1, alpha + beta * x1, interleave, folds, j, z)
    query0[GEN ** Q_FOLD] = acc0[interleave - 2]
    query1[GEN ** Q_FOLD] = acc1[interleave - 2]
    return digest0[0], digest0[1], digest1[0], digest1[1]


@inline
def open_query(queries, n_last):
    # The next position to open: a sampled query's, g^its index hinted, below n_last * g. Marks the
    # query 1 and returns its cells and the tie of its path (`walk_link`).
    slot = StackBuf(2)
    hint_witness(slot, "merkle_slots")
    assert log(slot[0]) < log(n_last * GEN)
    query = queries * slot[0]
    query[GEN ** Q_MARK] = 1
    return query, slot[1]


@inline
def opening_query(cap, flags, coefs, queries, link, tabs, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    # One opened position: the hinted row hashed up its Merkle path, tied to the path whose run is
    # at link[0], and folded at the position's point x round by round as the prover folded the
    # lanes, into the query's fold cell. A row is one hinted word a lane: a K lane at level 0, whose
    # leaf image lists the lanes from the top down, an E word deeper, which is already the leaf's
    # cell. Stores the path's run at link[1], before the walk reads through it.
    query, tie = open_query(queries, n_last)
    walk = walk_run(path_depth)
    if const(base == 1):
        # The row's shape depends on its zero lanes, one arm each.
        walk[0], walk[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_row(coefs, query, folds, z))
    else:
        interleave = const(2 ** folds)
        row = StackBuf(LIG_ROW_CAP)
        acc = StackBuf(LIG_ROW_CAP)
        hint_witness(row[0:interleave], "merkle_leaf_rows")
        keccak_cells(row[0:leaf_cells], walk[0:2])
        x = query[GEN ** 0]
        # Round j takes the lane pairs (F, G) to G + t F, t = alpha + beta x.
        for j in unroll(0, folds):
            t = coefs[GEN ** (2 * j)] + coefs[GEN ** (2 * j + 1)] * x
            n_out = const(2 ** (folds - 1 - j))
            for m in unroll(0, n_out):
                if const(j == 0):
                    acc[m] = row[2 * m + 1] + t * row[2 * m]
                else:
                    src = const(interleave - 4 * n_out)
                    acc[interleave - 2 * n_out + m] = acc[src + 2 * m + 1] + t * acc[src + 2 * m]
        query[GEN ** Q_FOLD] = acc[interleave - 2]
    run = addr(walk)
    link[GEN ** 1] = run
    walk_path(walk, run, query[GEN ** Q_WINS], link[GEN ** 0], tie, tabs, cap, flags, path_depth)
    return


def opening_first(cap, flags, coefs, queries, links, tabs, n_last, zeros, folds: Const, leaf_cells: Const, path_depth: Const):
    # A level-0 opening's odd first position, the first of all: tied to nothing, its run stored for
    # the path after it (`opening_query`). A function of its own, where its path's dispatches chain.
    opening_query(cap, flags, coefs, queries, links, tabs, n_last, zeros, 1, folds, leaf_cells, path_depth)
    return


def opening_queries(cap, flags, coefs, queries, tabs, n_iters_g, odd_g, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    # A level's opened positions, as the native verifier reads them: the distinct ones, in
    # increasing order, each a sampled query's, its path tied to the one before it. The counts are
    # hinted, and the ties and the marks leave one value for them: two positions an iteration at
    # level 0, in one call for their rows, after one alone when odd_g = g; one an iteration deeper,
    # odd_g = 1. Specialized by row and path shape, so opening configurations share the code.
    # links holds each path's run, in position order, after 0 for the first of all: a path stores
    # its own after the run before it, which it reads.
    if const(base == 1):
        links = HeapBuf(n_iters_g * n_iters_g * GEN * GEN)
        links[GEN ** 0] = 0
        if odd_g != 1:
            assert odd_g == GEN
            opening_first(cap, flags, coefs, queries, links, tabs, n_last, zeros, folds, leaf_cells, path_depth)
        loop_links = links * odd_g
    else:
        links = HeapBuf(n_iters_g * GEN * GEN)
        links[GEN ** 0] = 0
        loop_links = links
    for xi in mul_range(1, n_iters_g):
        if const(base == 1):
            link = loop_links * xi * xi
            query_a, tie_a = open_query(queries, n_last)
            query_b, tie_b = open_query(queries, n_last)
            walk_a = walk_run(path_depth)
            walk_b = walk_run(path_depth)
            walk_a[0], walk_a[1], walk_b[0], walk_b[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_rows(coefs, query_a, query_b, folds, z))
            run_a = addr(walk_a)
            link[GEN ** 1] = run_a
            walk_path(walk_a, run_a, query_a[GEN ** Q_WINS], link[GEN ** 0], tie_a, tabs, cap, flags, path_depth)
            run_b = addr(walk_b)
            link[GEN ** 2] = run_b
            walk_path(walk_b, run_b, query_b[GEN ** Q_WINS], run_a, tie_b, tabs, cap, flags, path_depth)
        else:
            link = loop_links * xi
            opening_query(cap, flags, coefs, queries, link, tabs, n_last, 0, base, folds, leaf_cells, path_depth)
    return


def level_repeats(queries, repeats_g, n_last):
    # The queries that sample an opened position again, repeats_g = g^(how many). Each hints itself
    # and the query that opened its position, both below n_last * g, and takes that one's position
    # and fold. Its mark is no opened query's, 1, and no other repeat's. So the level's marks are as
    # many writes of distinct cells as it has queries: no query is left out.
    for xd in mul_range(1, repeats_g):
        pair = StackBuf(2)
        hint_witness(pair, "merkle_repeats")
        assert log(pair[0]) < log(n_last * GEN)
        assert log(pair[1]) < log(n_last * GEN)
        repeat = queries * pair[0]
        opened = queries * pair[1]
        opened[GEN ** Q_MARK] = 1
        repeat[GEN ** Q_MARK] = xd * GEN
        repeat[GEN ** 0] = opened[GEN ** 0]
        repeat[GEN ** Q_FOLD] = opened[GEN ** Q_FOLD]
    return


def final_folds(queries, hs, n_g, mu: Const, n_hs: Const, hs_bits: Const):
    # The final level's queries are checks: each one's fold is P_final at its point x.
    for xq in mul_range(1, n_g):
        query = queries * xq
        # The unnormalized W_i(x) for i <= mu, W_(i+1) = W_i (W_i + W_i(beta_i)).
        ws = StackBuf(YR_LOG_CAP + 1)
        ws[0] = query[GEN ** 0]
        for i in unroll(1, mu + 1):
            ws[i] = ws[i - 1] * (ws[i - 1] + VANISH_BY_COLS[mu * (mu + 1) // 2 + i - 1])
        assert query[GEN ** Q_FOLD] == novel_eval(hs, ws, n_hs, hs_bits)
    return


@inline
def residual_query(basis_chain, row_d, hs, n_cols: Const, n_hs: Const, hs_bits: Const):
    # prod_t (d_t + chain_t) over one query's message-column coordinates, chain_t =
    # W_t(x), x the query position; then the high part's share of the query's value,
    # What_mu(x) sum_j p_(2^mu + j) X_j(x), its normalizers in hs.
    ws = StackBuf(HIGH_BITS_CAP)
    ws[0] = basis_chain
    prefix_eq = row_d[GEN ** 0] + basis_chain
    for t in unroll(1, n_cols + 1):
        # subspace-vanishing recurrence for the novel-basis point, a function of n_cols alone
        if const(t // HIGH_BITS_CAP == 0):
            ws[t] = basis_chain * (basis_chain + VANISH_BY_COLS[n_cols * (n_cols + 1) // 2 + t - 1])
            basis_chain = ws[t]
        else:
            basis_chain *= basis_chain + VANISH_BY_COLS[n_cols * (n_cols + 1) // 2 + t - 1]
        if const(t != n_cols):
            prefix_eq *= row_d[GEN ** t] + basis_chain
    return prefix_eq, basis_chain * novel_eval(hs, ws, n_hs, hs_bits)


def level_residual(queries, row_d, hs, lam_inv, batches_g, rest_g, n_cols: Const, n_hs: Const, hs_bits: Const):
    # A non-final level's residual chains at the terminal point, over n = RES_BATCH b + r
    # queries, batches_g = g^b and rest_g = g^r: RES_BATCH queries an iteration sharing the
    # row's reads and constants, then the r left one at a time. The counts are runtime, so
    # levels of one column shape share this code. Query q is weighted lam^q: each chain
    # runs h <- (h + term_q) * lam_inv, ending at lam^-n * sum_q lam^q term_q. The second
    # chain's term is the query's value: its row's fold, from its cell, and the high part's share.
    chain = HeapBuf((batches_g * rest_g * GEN) ** 2)
    chain[GEN ** 0] = 0
    chain[GEN ** 1] = 0
    for xr in mul_range(1, batches_g):
        batch = queries * xr ** RES_BATCH
        rec = chain * xr * xr
        h = rec[GEN ** 0]
        h_high = rec[GEN ** 1]
        for k in unroll(0, RES_BATCH):
            eq_q, high_q = residual_query(batch[GEN ** k], row_d, hs, n_cols, n_hs, hs_bits)
            h = (h + eq_q) * lam_inv
            h_high = (h_high + high_q + batch[GEN ** (Q_FOLD + k)]) * lam_inv
        rec[GEN ** 2] = h
        rec[GEN ** 3] = h_high
    rest = chain * batches_g ** 2
    tail = queries * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        rq = rest * xq * xq
        query = tail * xq
        eq_q, high_q = residual_query(query[GEN ** 0], row_d, hs, n_cols, n_hs, hs_bits)
        rq[GEN ** 2] = (rq[GEN ** 0] + eq_q) * lam_inv
        rq[GEN ** 3] = (rq[GEN ** 1] + high_q + query[GEN ** Q_FOLD]) * lam_inv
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


def level_positions(word0, fs0, fs1, fs2, fs3, fs4, queries, tabs, squeezes_g, depth: Const, cap_depth: Const):
    # A level's query positions, FIELD_BITS // depth a word: the first word, word0, drawn
    # by the query nonce's permutation, the rest one squeeze each. Row k of sqz is the
    # capacity of the permutation that drew word k - 1; returns the last one. The count of
    # squeezes, squeezes_g = g^count, is runtime, so levels of one path shape share this code.
    sqz = HeapBuf((squeezes_g * GEN) ** FS_CELLS)
    sqz[GEN ** FS_CELLS] = fs0
    sqz[GEN ** (FS_CELLS + 1)] = fs1
    sqz[GEN ** (FS_CELLS + 2)] = fs2
    sqz[GEN ** (FS_CELLS + 3)] = fs3
    sqz[GEN ** (FS_CELLS + 4)] = fs4
    decode_query_windows(word0, queries, tabs, depth, cap_depth)
    for xs in mul_range(GEN, squeezes_g):
        row = sqz * xs ** FS_CELLS
        row_cap = fs_load(row, 0, 1)
        no_rate = StackBuf(8)
        row_sp, packed_word = squeeze(row_cap, no_rate, 0)
        fs_store(row * GEN ** FS_CELLS, 0, 1, row_sp)
        query_ptr = xs ** (FIELD_BITS // depth)
        decode_query_windows(packed_word, queries * query_ptr, tabs, depth, cap_depth)
    sp = fs_load(sqz * squeezes_g ** FS_CELLS, 0, 1)
    return sp[0], sp[1], sp[2], sp[3], sp[4]


def level_queries(lam, coefs, hs, queries, zeros, tabs, n_queries: Const, base: Const, folds: Const, leaf_cells: Const, depth: Const, cap_depth: Const, mu: Const, n_hs: Const, hs_bits: Const, final: Const):
    # A level's Merkle cap, hinted and checked up to its root, the level's distinct query
    # positions walked into it (`opening_queries`), and the queries that repeat one
    # (`level_repeats`), which leaves every query's fold in its cell: for `level_residual`, or at
    # the final level for `final_folds`. Returns the root and lam^n_queries. At level 0 a leaf
    # image lists its lanes from the top down: the lanes a padding-free commitment leaves out are
    # its LEADING words, whose whole blocks the committer hashes once for all leaves. The flip is a
    # compile-time index.
    cap = HeapBuf(GEN ** (4 * 2 ** cap_depth))
    hint_witness(cap[0:4 * 2 ** cap_depth], "merkle_caps")
    flags = HeapBuf(GEN ** (2 ** (cap_depth + 1)))
    hint_witness(flags[0:2 ** (cap_depth + 1)], "merkle_cap_active")
    # The distinct positions' count, as `opening_queries` loops: its iterations, and at level 0,
    # two positions an iteration, g when one more leads.
    counts = StackBuf(2)
    if const(base == 1):
        hint_witness(counts, "merkle_distinct")
        odd_g = counts[1]
        distinct_g = counts[0] * counts[0] * odd_g
    else:
        hint_witness(counts[0:1], "merkle_distinct")
        odd_g = 1
        distinct_g = counts[0]
    # A power of g, as the size of `opening_queries`' links must be.
    assert log(counts[0]) < LIG_POS_CAP
    root_0, root_1 = verify_merkle_cap(cap, flags, cap_depth)
    # A cap leaf's cells and flag, offset past the levels above it.
    opening_queries(cap * GEN ** (2 ** (cap_depth + 1)), flags * GEN ** (2 ** cap_depth), coefs, queries, tabs, counts[0], odd_g, GEN ** (n_queries - 1), zeros, base, folds, leaf_cells, depth - cap_depth)
    level_repeats(queries, GEN ** n_queries / distinct_g, GEN ** (n_queries - 1))
    if const(final == 1):
        final_folds(queries, hs, GEN ** n_queries, mu, n_hs, hs_bits)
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


def open_stacked(m_idx: Const, rate_sel, fs0, fs1, fs2, fs3, fs4, target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares):
    # The stacked WHIR opening, one specialization per committed log-size m_idx, the
    # rate g^rate_sel dispatched per level by a `match` into `level_rate` (query positions'
    # offsets, squeezes, query counts), `level_positions` and `level_queries` (tree and cap
    # depths, query counts), which read the tables a rate changes at `ml + r *
    # LIG_RATE_STRIDE`, and once into `positions_total` (LIG_POS_TOTAL). Every other LIG_*
    # table is read at the size's first-rate row `ml`, which `opening_placeholders` checks
    # does not vary by rate. Only the executed arm pops the opening's hint streams.
    # The opening's scalars (round tables, level roots, high parts, OOD values,
    # nonces, the final lane, the closing rounds) ride the SHARED stream, walked on in
    # protocol order. A Merkle root is its two F128 scalars, exactly the root's two cells.
    #
    # Returns the closing claim, the point in witness order (and 1 + it), the glued
    # claims' weights at it, and the final lane's low part at the closing point.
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

    # The final lane, its low part then its high part, read from the stream.
    final_msg = HeapBuf(GEN ** (yr_len + LIG_FOLDS[m_idx * LIG_MAX_LEVELS + last]))
    # Each cap root is checked against its transcript-bound level root.
    level_roots = HeapBuf(GEN ** (2 * n_levels))
    level_roots[GEN ** 0] = commit_root_0
    level_roots[GEN ** 1] = commit_root_1
    # The alphas in round order, the point's fold coordinates, and each round's
    # alpha, beta for the row folds.
    fold_challenges = HeapBuf(GEN ** n_folds)
    round_coefs = HeapBuf(GEN ** (2 * n_folds))
    # Per non-final level: its glued query batch's scalar lam^2 times lam^n (the inverse
    # chains' correction), 1/lam, and its OOD claim's point and scalar lam, at row lvl + 1.
    level_scales = HeapBuf(GEN ** n_levels)
    level_lam_invs = HeapBuf(GEN ** n_levels)
    level_hs = HeapBuf(GEN ** (n_levels * 2 ** HIGH_BITS_CAP))  # each high part, normalizers in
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
            fs0, fs1, fs2, fs3, fs4, cursor, claim = opening_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs, fold_challenges * GEN ** (folds_off + j), round_coefs * GEN ** (2 * (folds_off + j)))

        if const(lvl == last):
            word0, pow0, fs0, fs1, fs2, fs3, fs4, cursor = opening_message(fs0, fs1, fs2, fs3, fs4, cursor, final_msg, const(yr_len + folds), 1)
        else:
            # The next level's root and this level's high part, then the OOD nonce,
            # whose permutation draws the OOD point's first coordinate, then its value
            # and the query nonce.
            sent = HeapBuf(GEN ** (2 + folds))
            z_first, pow_ood, fs0, fs1, fs2, fs3, fs4, cursor = opening_message(fs0, fs1, fs2, fs3, fs4, cursor, sent, 2 + folds, 1)
            grind_check(pow_ood, tabs, OOD_GRIND_BITS)
            level_roots[GEN ** (2 * lvl + 2)] = sent[GEN ** 0]
            level_roots[GEN ** (2 * lvl + 3)] = sent[GEN ** 1]
            ood_row = ood_z * GEN ** ((lvl + 1) * LIG_LOG_MSG_COLS_CAP)
            fs0, fs1, fs2, fs3, fs4 = squeeze_point_from(fs0, fs1, fs2, fs3, fs4, z_first, ood_row, mu)
            sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
            rate = StackBuf(8)
            ood_y, cursor = fs_next(rate, 0, cursor)
            sp = fs_absorb_nonce(sp, rate, 1, cursor[GEN ** 0])
            cursor = cursor * GEN
            word0 = sp[0]
            pow0 = sp[1]
            fs0 = sp[8]
            fs1 = sp[9]
            fs2 = sp[10]
            fs3 = sp[11]
            fs4 = sp[12]
        # The nonce, a raw transport word, is bound by its DS_POW_NONCE absorb above;
        # its permutation draws the first query word, word0.
        grind_check(pow0, tabs, QUERY_GRIND_BITS)
        fs0, fs1, fs2, fs3, fs4 = match(log(rate_sel), range(0, LIG_N_RATES), lambda r: level_positions(word0, fs0, fs1, fs2, fs3, fs4, lvl_queries, tabs, squeezes_g, LIG_TREE_DEPTH[ml + r * LIG_RATE_STRIDE], LIG_CAP_DEPTH[ml + r * LIG_RATE_STRIDE]))
        if const(lvl != last):
            # The level's batching challenge, the query message's last squeeze.
            sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
            no_rate = StackBuf(8)
            sp, lam = squeeze(sp, no_rate, 0)
            lam_inv = 1 / (lam + is_zero(lam))  # any value at lam = 0, which scales every use
            fs0 = sp[8]
            fs1 = sp[9]
            fs2 = sp[10]
            fs3 = sp[11]
            fs4 = sp[12]
        else:
            lam = 0
            lam_inv = 0

        # The sent coefficients scaled by the What_i normalizers of their basis
        # elements, so a query evaluates them at the unnormalized W_i(x): at the final
        # level the whole lane, its high part X_(2^mu + j) = What_mu X_j; deeper, the
        # high part alone, What_mu folded in, for the residual pass.
        if const(lvl == last):
            n_hs = const(yr_len + folds)
            hs_bits = const(yr_log + 1)
            hs = HeapBuf(GEN ** n_hs)
            for c in unroll(0, n_hs):
                sc = 1
                for i in unroll(0, hs_bits):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = final_msg[GEN ** c] * sc
        else:
            n_hs = 0  # the queries take no high part here
            hs_bits = 0
            hs = level_hs * GEN ** (lvl * 2 ** HIGH_BITS_CAP)
            for c in unroll(0, folds):
                sc = VANISH_INVS_BY_COLS[vanish + mu]
                for i in unroll(0, LIG_HIGH_BITS[ml]):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = sent[GEN ** (2 + c)] * sc

        fin = (lvl + 1) // (last + 1)  # 1 at the final level, whose queries are checks
        root_0, root_1, lam_pow = match(log(rate_sel), range(0, LIG_N_RATES), lambda r: level_queries(lam, round_coefs * GEN ** (2 * folds_off), hs, lvl_queries, zeros, tabs, LIG_QUERIES[ml + r * LIG_RATE_STRIDE], 1 // (lvl + 1), folds, LIG_LEAF_CELLS[ml], LIG_TREE_DEPTH[ml + r * LIG_RATE_STRIDE], LIG_CAP_DEPTH[ml + r * LIG_RATE_STRIDE], mu * fin, n_hs, hs_bits, fin))
        level_roots[GEN ** (2 * lvl)] = root_0
        level_roots[GEN ** (2 * lvl + 1)] = root_1

        if const(lvl != last):
            # The OOD claim takes lam, the query batch lam^2 times its own powers of
            # lam. A query's value is its row's fold plus the high part's share, and enters
            # the claim linearly: the residual pass adds it, scaled by every alpha and
            # tail challenge drawn after this level, the claim's factor from here on.
            ood_scalars[GEN ** (lvl + 1)] = lam
            claim = claim + lam * ood_y
            level_scales[GEN ** lvl] = lam * lam * lam_pow
            level_lam_invs[GEN ** lvl] = lam_inv

    # ---- the closing sumcheck over the final lane's low part ----
    tail_challenges = HeapBuf(GEN ** YR_LOG_CAP)
    for j in unroll(0, yr_log):
        fs0, fs1, fs2, fs3, fs4, cursor, claim, tail_c = opening_tail_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs)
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
        h, h_high = level_residual(lvl_queries, basis_d * GEN ** (lvl * LIG_LOG_MSG_COLS_CAP), level_hs * GEN ** (lvl * 2 ** HIGH_BITS_CAP), level_lam_invs[GEN ** lvl], rates[4 * lvl + 2], rates[4 * lvl + 3], LIG_LOG_MSG_COLS[ml], LIG_FOLDS[ml], LIG_HIGH_BITS[ml])
        # accumulate lam^(n+2) * prod_t b_t * (the level's residual chain), or on a level with
        # a zero challenge its slow sum, into the total, and lam^(n+2) * (the challenges after
        # the level) * (its chain of values) into the claim
        zero = is_zero(level_after[GEN ** lvl])
        slow = level_residual_slow(lvl_queries, fold_challenges * GEN ** LIG_RESIDUAL_FOLD_OFF[ml], tail_challenges, ood_scalars[GEN ** (lvl + 1)], zero, rates[4 * lvl + 2], rates[4 * lvl + 3], LIG_RESIDUAL_PREFIX_LEN[ml], yr_log, LIG_LOG_MSG_COLS[ml] * (LIG_LOG_MSG_COLS[ml] + 1) // 2)
        acc = inner_chain * GEN ** (2 * lvl)
        acc[GEN ** 2] = acc[GEN ** 0] + level_scale[GEN ** lvl] * h + slow
        acc[GEN ** 3] = acc[GEN ** 1] + level_scales[GEN ** lvl] * level_after[GEN ** lvl] * h_high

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
def gkr_y_grind(out, cur_out, sp, rate, cursor, tabs, last: Const):
    # A radix-four layer's first y challenge, its children waiting, after the grind
    # for y, the last layer's if `last`: the permutation drawing it into `out`, the
    # cursor into `cur_out`.
    if const(last == 1):
        nxt, c, cur = fs_grind_squeeze(sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1, cursor, tabs, GKR_Y_LAST_GRIND_BITS)
    else:
        nxt, c, cur = fs_grind_squeeze(sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1, cursor, tabs, GKR_Y_GRIND_BITS)
    for j in unroll(0, KECCAK_STATE):
        out[j] = nxt[j]
    cur_out[0] = cur
    return 0


@inline
def gkr_round(sp, cur, claim, pt, npt, q: Const, tabs):
    # GKR round q from the point row `pt`: the prover sends every coefficient but c0, which
    # the round's pulled-out eq factor leaves fixed: c0 + r (c1 + ... + c4) == claim, r
    # being the previous point's coordinate pt[q], then the round's grind; the challenge
    # goes to npt[q], npt being where pt is in the next row, two cells on.
    rate = StackBuf(8)
    c1, cur = fs_next(rate, 0, cur)
    c2, cur = fs_next(rate, 1, cur)
    c3, cur = fs_next(rate, 2, cur)
    c4, cur = fs_next(rate, 3, cur)
    nsp, rk, cur = fs_grind_squeeze(sp, rate, 4, cur, tabs, ROUND5_GRIND_BITS)
    c0 = claim + pt[GEN ** q] * (c1 + c2 + c3 + c4)
    npt[GEN ** q] = rk
    nclaim = c0 + rk * (c1 + rk * (c2 + rk * (c3 + rk * c4)))
    return nsp, cur, nclaim


def gkr_layers(layers, rounds, gkr_pts, n_four, rem_g, start_g, g_bus_mu, tabs, stream, odd: Const):
    # Radix-four layers 4m .. 4m + 3 a loop step, then the r = rem_g's log left.
    for x_m in mul_range(1, n_four):
        x4 = x_m ** 4
        gkr_layer(layers, rounds, gkr_pts, x_m, x4, start_g, g_bus_mu, tabs, stream, 0, odd)
        gkr_layer(layers, rounds, gkr_pts, x_m, x4 * GEN, start_g, g_bus_mu, tabs, stream, 1, odd)
        gkr_layer(layers, rounds, gkr_pts, x_m, x4 * GEN ** 2, start_g, g_bus_mu, tabs, stream, 2, odd)
        gkr_layer(layers, rounds, gkr_pts, x_m, x4 * GEN ** 3, start_g, g_bus_mu, tabs, stream, 3, odd)
    m4 = n_four ** 4
    done = match(log(rem_g), range(0, 4), lambda r: gkr_last_layers(layers, rounds, gkr_pts, n_four, m4, start_g, g_bus_mu, tabs, stream, r, odd))  # a match needs a target
    return 0


def gkr_last_layers(layers, rounds, gkr_pts, n_four, m4, start_g, g_bus_mu, tabs, stream, r: Const, odd: Const):
    for p in unroll(0, r):
        gkr_layer(layers, rounds, gkr_pts, n_four, m4 * GEN ** p, start_g, g_bus_mu, tabs, stream, p, odd)
    return 0


def gkr_layer(layers, rounds, gkr_pts, x_m, x_j, start_g, g_bus_mu, tabs, stream, par: Const, odd: Const):
    # Radix-four layer j = 4m + par (x_m = g^m, x_j = g^j) sits at binary layer 2j + 2 - odd,
    # its record's index, and runs 2j + 2 - odd rounds: 2 par rounds first, then m rounds of
    # eight, then the last one or two. It reads row j + 1 of the point triangle and fills row
    # j + 2, a row holding its point's coordinates from cell 0 and, at an odd length, a zero
    # cell more; so each step's eight rounds read the cells the previous layer's wrote.
    x_layer = x_j * x_j * start_g
    layer = layers * x_layer ** LAYER_SLOTS
    layer_cap = fs_load(layer, LAYER_FS, 1)
    layer_rate = StackBuf(8)
    layer_sp, layer_lam, layer_cur = fs_grind_squeeze(layer_cap, layer_rate, 0, layer[GEN ** LAYER_CURSOR], tabs, GKR_COMBINER_GRIND_BITS)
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
        hsp, hcur, hclaim = gkr_round(hsp, hcur, hclaim, point_row, nextrow * GEN ** 2, q, tabs)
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
        sp = fs_load(rd, ROUND_FS, 1)
        cur = rd[GEN ** ROUND_CURSOR]
        claim = rd[GEN ** ROUND_CLAIM]
        for q in unroll(0, 8):
            sp, cur, claim = gkr_round(sp, cur, claim, pt, npt, q, tabs)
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
    tail_sp = fs_load(rd_last, ROUND_FS, 1)
    tcur = rd_last[GEN ** ROUND_CURSOR]
    tclaim = rd_last[GEN ** ROUND_CLAIM]
    for q in unroll(0, 2 - odd):
        tail_sp, tcur, tclaim = gkr_round(tail_sp, tcur, tclaim, tpt, ntpt, q, tabs)
    if const(odd == 1):
        ntpt[GEN] = 0
    evals = StackBuf(4 * N_GKR_TREES)  # the four children of each tree, in tree order
    tail_sp, rate, tcur = gkr_children(tail_sp, tcur, evals, 4)
    gkr_product_check(evals, layer_lam, tclaim, 4)
    # y's grind: the last layer's coordinates are also zeta's, which the table
    # sumcheck's zerocheck reads, so its numerator doubles.
    if const(GKR_Y_GRIND_BITS == GKR_Y_LAST_GRIND_BITS):
        tail_sp, c0, tcur = fs_grind_squeeze(tail_sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1, tcur, tabs, GKR_Y_GRIND_BITS)
    else:
        # g^1 at the last layer, whose start leaves two binary levels, else g^0.
        last_layer = HeapBuf(COUNT_BITS)
        for depth in unroll(0, COUNT_BITS):
            if const(depth == 2):
                last_layer[GEN ** depth] = GEN
            else:
                last_layer[GEN ** depth] = GEN ** 0
        y_sp = StackBuf(KECCAK_STATE)
        y_cur = StackBuf(1)
        done = match(log(last_layer[g_bus_mu / x_layer]), range(0, 2), lambda last: gkr_y_grind(y_sp, y_cur, tail_sp, rate, tcur, tabs, last))  # a match needs a target
        tail_sp = y_sp
        c0 = y_sp[0]
        tcur = y_cur[0]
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


def verify_bus_gkr(fs0, fs1, fs2, fs3, fs4, cursor, g_bus_mu, zeta, tabs, stream):
    # ONE GKR grand product over the N_GKR_TREES trees (push, pull, then count), batched by powers of a combiner. Push and pull have
    # equal depth (matched blocks) and the count tree is padded with identity leaves
    # up to it (product unchanged), so a single sumcheck serves them all. Radix four
    # contracts two binary levels per layer, each batched by a fresh combiner drawn
    # after a grind. All the trees reduce to the one shared point `zeta`, which this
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
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    # Push and pull's one root, then the count's.
    vals = StackBuf(N_GKR_TREES)
    root, cursor = fs_next(rate, 0, cursor)
    vals[PUSH_SIDE] = root
    vals[PULL_SIDE] = root
    root_count, cursor = fs_next(rate, 1, cursor)
    vals[COUNT_SIDE] = root_count
    assert root_count != 0  # count-tree root nonzero: no read count self-cancels
    sp, lam, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, GKR_COMBINER_GRIND_BITS)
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
        sp, c0, cursor = fs_grind_squeeze(sp, rate, (2 * N_GKR_TREES + 3) % 4 + 1, cursor, tabs, GKR_Y1_GRIND_BITS)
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
        sp, c0, cursor = fs_grind_squeeze(sp, rate, (4 * N_GKR_TREES + 3) % 4 + 1, cursor, tabs, GKR_Y_GRIND_BITS)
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
    done = match(log(odd_g), range(0, 2), lambda odd: gkr_layers(layers, rounds, gkr_pts, n_four, rem_g, start_g, g_bus_mu, tabs, stream, odd))  # a match needs a target
    last = layers * (n_pairs * n_pairs * start_g) ** LAYER_SLOTS  # binary layer g_bus_mu
    cursor = last[GEN ** LAYER_CURSOR]
    final_point_row = gkr_pts * (n_pairs * GEN) ** MU_CAP
    for xt in mul_range(1, g_bus_mu):
        zeta[xt] = final_point_row[xt]  # the ONE shared point
    leaves = HeapBuf(N_GKR_TREES)
    for t in unroll(0, N_GKR_TREES):
        leaves[GEN ** t] = last[GEN ** (LAYER_VALS + t)]
    return last[GEN ** LAYER_FS], last[GEN ** (LAYER_FS + 1)], last[GEN ** (LAYER_FS + 2)], last[GEN ** (LAYER_FS + 3)], last[GEN ** (LAYER_FS + 4)], cursor, leaves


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


def verify_tables(fs0, fs1, fs2, fs3, fs4, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, claim_pool, chi, gkr_leaves, tabs, bc_point, stream):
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
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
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
    idxc_tab = HeapBuf(SIZE_BITS)  # INDEX_MLE_FACTORS[t] = 1 + g^(2^t)
    for t in unroll(0, SIZE_BITS):
        idxc_tab[GEN ** t] = INDEX_MLE_FACTORS[t]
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
                    if COORD_TYPE[ci] == COORD_KIND_GCOL:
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
    sp, bc_r, cursor = fs_grind_squeeze(sp, rate, (N_FRESH + 2) % 4 + 1, cursor, tabs, ROUND2_GRIND_BITS)
    bc_point[GEN ** 0] = bc_r
    bc_claim = bc_msg[1] + bc_r * (bc_share + (1 + bc_r) * bc_msg[2])
    bfs0 = sp[8]
    bfs1 = sp[9]
    bfs2 = sp[10]
    bfs3 = sp[11]
    bfs4 = sp[12]
    for x in unroll(1, N_TUPLE_BITS):
        bfs0, bfs1, bfs2, bfs3, bfs4, cursor, bc_claim, bc_r = opening_tail_round(bfs0, bfs1, bfs2, bfs3, bfs4, cursor, bc_claim, tabs)
        bc_point[GEN ** x] = bc_r
    # It ends on fp_w's multilinear at bc_point times P(ζ_lo, bc_point), the value read
    # next, which the deferred claim pins. fp_w folds a round at a time: round j's
    # 2^(3 - j) values from offset N_TUPLE_SLOTS - 2^(4 - j).
    sp = fs_cap(bfs0, bfs1, bfs2, bfs3, bfs4)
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
    # xi, after its grind, the bytecode value waiting: the batch is of degree
    # N_ETA_POWS - 1 in it.
    sp, zc_xi, cursor = fs_grind_squeeze(sp, rate, 1, cursor, tabs, XI_GRIND_BITS)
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
        ncur, nclaim, rk = sumcheck_round4(rd, rd[GEN ** ROUND_CURSOR], rd[GEN ** ROUND_CLAIM], tabs)
        zc_rk[xk] = rk
        nxt = rd * GEN ** ROUND_SLOTS
        nxt[GEN ** ROUND_CURSOR] = ncur
        nxt[GEN ** ROUND_CLAIM] = nclaim
        # cprod is the weight of a table that joins here; peq below is the rest
        zc_cprod[xk * GEN] = zc_cprod[xk] * rk
    zc_last = zc_rounds * g_zc_n ** ROUND_SLOTS
    sp = fs_load(zc_last, ROUND_FS, 1)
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
        for pos in unroll(TABLE_COL_BASE[t], TABLE_COL_BASE[t] + N_TABLE_COLS[t]):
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
        # is-nonzero indicator and KECCAK's flags have identities of their own.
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
        if t == TABLE_KECCAK:
            # Each flag is a bit, `f (f + 1)` (tables.rs KeccakTable::constraint): the bytecode
            # binds their one combination sum_k g^k flag_k.
            for k in unroll(0, KECCAK_FLAGS):
                f = col_evals[KECCAK_FLAG_COL + k]
                constraint_eval += zc_xi_pows[ETA_OFFSET[t] + k] * (f * (f + 1))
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
                            if TERM_TYPE[tj] == COORD_KIND_GCOL:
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
    # limbs (doc sec:e2e-pi).
    sp, rm = squeeze(sp, rate, (N_COL_EVALS + 3) % 4 + 1)
    lo_0, hi_0 = split_limbs(pi_0)
    lo_1, hi_1 = split_limbs(pi_1)
    claim_pool[GEN ** claim_idx] = lo_0 + rm * (lo_0 + lo_1)
    claim_idx += 1
    claim_pool[GEN ** claim_idx] = hi_0 + rm * (hi_0 + hi_1)
    claim_idx += 1
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, g_zc_n, bc_value, rm, col_eval_words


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


def keccak_layer(fs0, fs1, fs2, fs3, fs4, cursor, y_g, step_g, rem_g, claim, out, iota, tabs, stream, first: Const):
    # One layer (verifier::keccak::verify_layer): the claim on the states after
    # a round becomes one on the states before it. A claim's position weights are
    # never written out: they are the transpose of the linear layer applied to a
    # lane table times the eq table of six slice coordinates, which is all the
    # record keeps, and what `keccak_form` evaluates them from. The first layer's
    # claim weighs the bits of a word instead.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    # Each product coefficient's reader, a straight line of sums over the instance weights.
    readers = StackBuf(KECCAK_PROJ_CELLS)
    for i in unroll(0, KECCAK_PACK):
        readers[i] = claim[GEN ** (KC_MU + i)]
    for t in unroll(0, len(KECCAK_PROJ_A)):
        readers[KECCAK_PACK + t] = readers[KECCAK_PROJ_A[t]] + readers[KECCAK_PROJ_B[t]]
    # The product polynomial carries the claim.
    product = StackBuf(KECCAK_PROD_BITS)
    projected = 0
    for pos in unroll(0, KECCAK_PROD_BITS):
        # fs_next, the word read straight into its cell.
        product[pos] = cursor[GEN ** pos]
        coefficient = product[pos]
        if pos % 4 == 0:
            if pos != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        fs_pack(rate, pos % 4, coefficient, DS_OBSERVE)
        projected += readers[KECCAK_PROJ_OUT[pos]] * coefficient
    cursor = cursor * GEN ** KECCAK_PROD_BITS
    assert projected + iota * claim[GEN ** KC_KAPPA] == claim[GEN ** KC_VALUE]
    # At a random point a pack is one field element, after a grind: the polynomial has
    # degree KECCAK_PROD_BITS - 1.
    sp, s, cursor = fs_grind_squeeze(sp, rate, (KECCAK_PROD_BITS + 3) % 4 + 1, cursor, tabs, KECCAK_S_GRIND_BITS)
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
    # The pack, a runtime number of rounds: KR_STEP step_g, KR_STEP a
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
        round_sp = fs_load(rd, KR_FS, KR_CAP)
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        run = rd[GEN ** (KR_CLAIM * KR_CAP)]
        for q in unroll(0, KR_STEP):
            # q has degree two with the eq factor pulled out, and the prover sends its
            # coefficients c1 and c2 (g_1, g_2), c0 being fixed by the claim. With r the
            # round's coordinate and c its challenge, q(c) = claim + (r + c) c1 +
            # (r + c^2) c2, which is the next normalized claim. The round grinds for
            # degree three, the eq factor included.
            r_eq = pp[GEN ** q]
            rate = StackBuf(8)
            g_1, cur_i = fs_next(rate, 0, cur_i)
            g_2, cur_i = fs_next(rate, 1, cur_i)
            round_sp, challenge, cur_i = fs_grind_squeeze(round_sp, rate, 2, cur_i, tabs, ROUND3_GRIND_BITS)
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
        round_sp = fs_load(rd, KR_FS, KR_CAP)
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        rate = StackBuf(8)
        g_1, cur_i = fs_next(rate, 0, cur_i)
        g_2, cur_i = fs_next(rate, 1, cur_i)
        round_sp, challenge, cur_i = fs_grind_squeeze(round_sp, rate, 2, cur_i, tabs, ROUND3_GRIND_BITS)
        rem_point[x1] = challenge
        gap = r_eq + challenge
        nxt = rd * GEN
        fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = rd[GEN ** (KR_CLAIM * KR_CAP)] + gap * g_1 + (r_eq + challenge * challenge) * g_2
    last = rem_rounds * rem_g
    sp = fs_load(last, KR_FS, KR_CAP)
    cursor = last[GEN ** (KR_CURSOR * KR_CAP)]
    value = last[GEN ** (KR_CLAIM * KR_CAP)]
    # The bit position: degree three, the weights being one more multilinear factor.
    local = HeapBuf(KECCAK_LOCAL_BITS)
    for i in unroll(0, KECCAK_LOCAL_BITS):
        rate = StackBuf(8)
        c0, cursor = fs_next(rate, 0, cursor)
        c2, cursor = fs_next(rate, 1, cursor)
        c3, cursor = fs_next(rate, 2, cursor)
        sp, challenge, cursor = fs_grind_squeeze(sp, rate, 3, cursor, tabs, ROUND3_GRIND_BITS)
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
        # The first claim weighs the output words: bit z of lane l by its weight times
        # x^z, and bit 16 m + z' of a lane a value covers again by its piece's, times x^z'.
        # The low four slice coordinates' factor is common, the top two are a lane's or
        # pick m.
        lanes_eq = 0
        for lane in unroll(0, KECCAK_LANES):
            lanes_eq += f_lanes[LANE_OFF + lane] * prev_lanes[GEN ** lane]
        low = 1
        for t in unroll(0, 4):
            low *= 1 + local[GEN ** t] * (1 + GEN ** (2 ** t))
        z4 = local[GEN ** 4]
        z5 = local[GEN ** 5]
        z4_1 = 1 + z4
        z5_1 = 1 + z5
        top = StackBuf(4)
        top[0] = z4_1 * z5_1
        top[1] = z4 * z5_1
        top[2] = z4_1 * z5
        top[3] = z4 * z5
        pieces_eq = 0
        for i in unroll(0, KECCAK_PIECES):
            lane = 4 * (i // KECCAK_VALUE_PIECES) + i // (4 * KECCAK_VALUE_PIECES) + i % KECCAK_VALUE_PIECES // 4
            pieces_eq += f_lanes[LANE_OFF + lane] * top[i % KECCAK_VALUE_PIECES % 4] * prev_lanes[GEN ** (KECCAK_LANES + i)]
        lanes_eq *= (1 + z4 * (1 + GEN ** 16)) * (1 + z5 * (1 + GEN ** 32))
        weight_at_local[0] = low * (lanes_eq + pieces_eq)
    else:
        shifts = StackBuf(64)
        keccak_shifts_eq(claim[GEN ** KC_LOCAL], local, shifts)
        weight_at_local[0] = keccak_form(prev_lanes, shifts, f_lanes, LANE_OFF)
    assert weight_at_local[0] * (kappa * t0 + (kappa + t1) * t2) == value
    # t[k] = sum_j eq[j] T[j + k]: one claim on the state before chi, quadratic in beta.
    sp, beta, cursor = fs_grind_squeeze(sp, rate, 3, cursor, tabs, KECCAK_BETA_GRIND_BITS)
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
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor


def keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, cursor, value, point, tabs, n: Const):
    # n rounds of a degree-2 sumcheck with no equality factor, each grinding for its
    # degree.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    for i in unroll(0, n):
        rate = StackBuf(8)
        c0, cursor = fs_next(rate, 0, cursor)
        c2, cursor = fs_next(rate, 1, cursor)
        sp, challenge, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, ROUND2_GRIND_BITS)
        c1 = value + c2
        point[GEN ** i] = challenge
        value = c0 + challenge * (c1 + challenge * c2)
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, value


def verify_keccak(fs0, fs1, fs2, fs3, fs4, cursor, tau_g, chi, output_words, in_point, slices, tabs, stream):
    # KECCAK validity (verifier::keccak::verify_keccak): a random claim on the
    # permutation's output, KECCAK_ROUNDS layers down to the committed inputs. The
    # table's claims on its output words, `output_words`, at the table's point
    # chi[..tau], are the claim. It leaves one opening of q_keccak: the 64 `slices`
    # at the point written to `in_point` (tau + QKECCAK_SLOT_LOG coordinates).
    # tau >= FLOORS[TABLE_KECCAK] is certified, so the pack count is a real count.
    # The ring-switching map's challenges are drawn after it, by the caller, under
    # the batch grind.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    no_rate = StackBuf(8)
    pack_g = tau_g * INV_GEN ** KECCAK_PACK_LOG
    y_g = pack_g
    # A layer runs y = log(y_g) rounds KR_STEP at a time: y_g = step_g^KR_STEP rem_g,
    # from y's bits, pinned boolean and tied back (y = tau - 4 < 2^5 as tau < COUNT_BITS).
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
    # One message, the output word, after its grind: the first claim is multilinear in it.
    r_word = HeapBuf(KECCAK_WORD_BITS)
    sp, r, cursor = fs_grind_squeeze(sp, no_rate, 0, cursor, tabs, KECCAK_WORD_GRIND_BITS)
    r_word[GEN ** 0] = r
    for i in unroll(1, KECCAK_WORD_BITS):
        sp, r = squeeze(sp, no_rate, 0)
        r_word[GEN ** i] = r
    fs0 = sp[8]
    fs1 = sp[9]
    fs2 = sp[10]
    fs3 = sp[11]
    fs4 = sp[12]

    # The first claim combines the output words at chi's pack coordinates: instance
    # weights eq(chi_low), position weights eq(r_word) on the word times x^z on its bit z.
    claims = HeapBuf((KECCAK_ROUNDS + 1) * KC_SIZE)
    claims[GEN ** KC_KAPPA] = 1
    claims[GEN ** KC_POINT] = chi * GEN ** KECCAK_PACK_LOG
    mu_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree(chi, mu_tree, KECCAK_PACK_LOG)
    for i in unroll(0, KECCAK_PACK):
        claims[GEN ** (KC_MU + i)] = mu_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)]
    word_tree = HeapBuf(2 ** (KECCAK_WORD_BITS + 1) - 2)
    eqtree(r_word, word_tree, KECCAK_WORD_BITS)
    first_words = word_tree * GEN ** (2 ** KECCAK_WORD_BITS - 2)
    claims[GEN ** KC_LANES] = first_words
    output = 0
    for word in unroll(0, KECCAK_WORDS):
        output += first_words[GEN ** word] * output_words[GEN ** word]
    claims[GEN ** KC_VALUE] = output

    for step in unroll(0, KECCAK_ROUNDS):
        claim = claims * GEN ** (step * KC_SIZE)
        # iota flips known positions of lane 0: slice 2^i - 1 for the i this layer's
        # round constant sets. The claim's weights there: the first claim's are lane 0's,
        # x^(2^i - 1), and its piece's, x^((2^i - 1) % 16); a later claim's come from its
        # lane and slice weights through the linear layer's transpose.
        iota = 0
        for t in unroll(KECCAK_IOTA_START[step], KECCAK_IOTA_START[step + 1]):
            if step == 0:
                iota += first_words[GEN ** 0] * GEN ** (2 ** KECCAK_IOTA_IDX[t] - 1)
                iota += first_words[GEN ** (KECCAK_LANES + (2 ** KECCAK_IOTA_IDX[t] - 1) // 16)] * GEN ** ((2 ** KECCAK_IOTA_IDX[t] - 1) % 16)
            else:
                claim_flips = claim[GEN ** KC_FLIPS]
                iota += claim_flips[GEN ** KECCAK_IOTA_IDX[t]]
        if step == 0:
            fs0, fs1, fs2, fs3, fs4, cursor = keccak_layer(fs0, fs1, fs2, fs3, fs4, cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, tabs, stream, 1)
        else:
            fs0, fs1, fs2, fs3, fs4, cursor = keccak_layer(fs0, fs1, fs2, fs3, fs4, cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, tabs, stream, 0)

    # ---- the inputs: the instances of a pack first, then the slot ----
    last = claims * GEN ** (KECCAK_ROUNDS * KC_SIZE)
    fs0, fs1, fs2, fs3, fs4, cursor, low_value = keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, cursor, last[GEN ** KC_VALUE], in_point, tabs, KECCAK_PACK_LOG)
    low_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree(in_point, low_tree, KECCAK_PACK_LOG)
    mu_at_low = 0
    for i in unroll(0, KECCAK_PACK):
        mu_at_low += low_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)] * last[GEN ** (KC_MU + i)]
    in_slot = in_point * tau_g
    fs0, fs1, fs2, fs3, fs4, cursor, in_value = keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, cursor, low_value, in_slot, tabs, QKECCAK_SLOT_LOG)
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    for z in unroll(0, BASE_FIELD_BITS):
        if z % 4 == 0:
            if z != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        w, cursor = fs_next(rate, z % 4, cursor)
        slices[GEN ** z] = w
    sp = fs_perm(sp, rate, 4)
    # The slot point's weight on each lane: slot l holds lane l.
    in_lanes = StackBuf(2 ** (QKECCAK_SLOT_LOG + 1) - 2)
    eqtree_frame(in_slot, in_lanes, QKECCAK_SLOT_LOG, KECCAK_LANES)
    # shifts[r] = sum_z slices[z] eq(a, z + r), a the last layer's slice point:
    # folded a bit at a time for every r at once.
    last_local = last[GEN ** KC_LOCAL]
    level = StackBuf(64)
    for z in unroll(0, BASE_FIELD_BITS):
        level[z] = slices[GEN ** z]
    for t in unroll(0, KECCAK_Z_BITS):
        folded = StackBuf(64)
        fold_shifts(level, folded, last_local[GEN ** t], t)
        level = folded
    shifts = level
    last_lanes = last[GEN ** KC_LANES]
    assert mu_at_low * keccak_form(last_lanes, shifts, in_lanes, LANE_OFF) == in_value
    last_point = last[GEN ** KC_POINT]
    in_pack = in_point * GEN ** KECCAK_PACK_LOG
    for xt in mul_range(1, pack_g):
        in_pack[xt] = last_point[xt]
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor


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

    # The Keccak reduction's ring-switched claim on q_keccak, over the whole column,
    # leads the batch at lam_cl^0. A lane claim's low point is tau_keccak long, the
    # kappa check above holding it to this column.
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


def bus_grind_check(word, tabs, d: Const):
    # The bus's grind at a push depth of BUS_MIN_MU + d.
    grind_check(word, tabs, BUS_GRIND_BITS[BUS_MIN_MU + d])
    return 0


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
    # The announcement's N_TABLES + 2 words, then the root's two, wait as one run.
    if const((N_TABLES + 2) % 4 == 0):
        sp = fs_perm(sp, rate, 4)
        rate = StackBuf(8)
    commit_root_0, cursor = fs_next(rate, (N_TABLES + 2) % 4, cursor)
    if const((N_TABLES + 3) % 4 == 0):
        sp = fs_perm(sp, rate, 4)
        rate = StackBuf(8)
    commit_root_1, cursor = fs_next(rate, (N_TABLES + 3) % 4, cursor)

    # ---- the committed size: placement, then g^m, m = max(log2_ceil(sum_cols 2^kappa), PCS_MIN_MU) ----
    # g_total is g^(sum 2^kappa) from the certified placement walk.
    g_total, col_offsets = certify_placement(kappa_base, g_squares)
    gmv = log2_ceil_in_the_exponent(g_total, g_squares, PCS_MIN_MU, SIZE_BITS)  # g^m
    size_sel = gmv * LIG_MIN_SHIFT_INV  # g^(m - MIN)
    assert log(size_sel) < LIG_N_LOG_SIZES

    # ---- the level-0 OOD sample (verifier read_ood) ----
    # A grind, then z of the stack's m variables, the first drawn by the grind's
    # permutation, then the stack's value at z.
    sp, z_first, cursor = fs_grind_squeeze(sp, rate, (N_TABLES + 3) % 4 + 1, cursor, tabs, OOD_GRIND_BITS)
    ood_z = HeapBuf(MAX_STACK_LOG)
    fs0, fs1, fs2, fs3, fs4 = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda s: squeeze_point_from(sp[8], sp[9], sp[10], sp[11], sp[12], z_first, ood_z, LIG_MIN_LOG_SIZE + s))
    ood_value = HeapBuf(1)
    # The bus's grind nonce joins the value: its permutation draws the first weight.
    word0, pow_word, fs0, fs1, fs2, fs3, fs4, cursor = opening_message(fs0, fs1, fs2, fs3, fs4, cursor, ood_value, 1, 1)

    # ---- bus challenges ----
    # They fail with probability at most 2^mu / |E| (verifier::bus), so a grind of
    # BUS_GRIND_BITS[mu] comes first, mu the push side's depth: at least BUS_MIN_MU,
    # its least over executions of this bytecode. A tuple is fingerprinted linearly: slot x weighs its own
    # challenge fp_w[x] (doc sec:gp).
    bus_grind = g_bus_mu * INV_GEN ** BUS_MIN_MU
    assert log(bus_grind) < BUS_GRIND_ARMS
    done = match(log(bus_grind), range(0, BUS_GRIND_ARMS), lambda d: bus_grind_check(pow_word, tabs, d))  # a match needs a target
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    no_rate = StackBuf(8)
    fp_w = HeapBuf(N_TUPLE_SLOTS)
    fp_w[GEN ** 0] = word0
    for x in unroll(1, N_TUPLE_SLOTS):
        sp, wx = squeeze(sp, no_rate, 0)
        fp_w[GEN ** x] = wx
    sp, beta = squeeze(sp, no_rate, 0)

    # ---- ONE GKR grand product: every tree batched ----
    fs0, fs1, fs2, fs3, fs4, cursor, gkr_leaves = verify_bus_gkr(sp[8], sp[9], sp[10], sp[11], sp[12], cursor, g_bus_mu, zeta, tabs, stream)

    # ---- the bus leaves, the table sumcheck, and the public-input claim ----
    chi = HeapBuf(SIZE_BITS)  # chi[i] = the challenge that bound variable i
    bc_point = HeapBuf(N_TUPLE_BITS)
    fs0, fs1, fs2, fs3, fs4, cursor, g_zc_n, bc_value, rm, col_eval_words = verify_tables(fs0, fs1, fs2, fs3, fs4, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, claim_pool, chi, gkr_leaves, tabs, bc_point, stream)

    # ---- KECCAK validity, by GKR over the rounds ----
    tau_keccak_g = dims_g[GEN ** (TABLE_KECCAK + 1)]  # the KECCAK table's certified tau
    z_vals = HeapBuf(COUNT_BITS + QKECCAK_SLOT_LOG)
    slices = HeapBuf(BASE_FIELD_BITS)
    fs0, fs1, fs2, fs3, fs4, cursor = verify_keccak(fs0, fs1, fs2, fs3, fs4, cursor, tau_keccak_g, chi, col_eval_words * GEN ** (KECCAK_OUT_POOL - N_BUS_CLAIMS), z_vals, slices, tabs, stream)
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)

    # ---- stacked mixed opening: ring-switch front + claim combination ----
    # The input opening's slices were read and bound above; this block only binds
    # them to the commitment. Phi(v) = sum_p f_p Psi(v)^(2^(8p)), Psi(v) = sum_b g_b v^(2^b):
    # its expansion has all 64 Frobenius terms soundness needs.
    # One grind covers the map's challenges and the batching challenge lam_cl, drawn
    # next: one verifier message.
    rate = StackBuf(8)
    ch = StackBuf(2 * RING_MAP_WIDTH)  # f_0 .. f_7, then g_0 .. g_7
    sp, map_first, cursor = fs_grind_squeeze(sp, rate, 0, cursor, tabs, BATCH_GRIND_BITS)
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
    target_in = ring_switch_target(slices, map_challenges)
    # ONE batching challenge for the whole pool: N_CLAIMS - 1 fewer Fiat-Shamir
    # hashes than a challenge per claim, and none for the values themselves,
    # `fs_next` having bound every one it read and the public-input ones deriving
    # from the seeded statement and rm, so `lam_cl` already depends on all of
    # them. Disjoint power ranges, as for the zc_xi-powers above:
    # the ring-switch claim takes lam_cl^0, the pool lam_cl^1 onward (bar the output
    # lanes' claims, which the Keccak reduction consumed).
    sp, lam_cl = squeeze(sp, rate, 0)
    target = target_in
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
    target += lam_pow * ood_value[1]
    # One arm per size, the rate passed on. Both are transcript-bound and range-checked
    # above, so a single compiled guest dispatches independently for every inner proof
    # in a mixed-rate batch.
    sumcheck_target, point, point1, inner_total, yr_at_tail = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda m_idx: open_stacked(m_idx, rate_sel, sp[8], sp[9], sp[10], sp[11], sp[12], target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares))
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


# ============================ 18-byte values, both schemes ============================
# Every hash value is held as a window: two cells holding it from byte s on and zeros
# around it, KECCAK's Window(s). A hash writes its output straight into the window the
# next hash reads it at, and a hinted value, two cells (its first 16 bytes, then a cell
# opening with its last two), goes into its window through KECCAK's place mode, which
# pins every other byte to zero. A hash input's cells add windows of disjoint supports
# to the guest's own fields, so no byte of it is the prover's.
#
# A Merkle path is walked a window of levels at a time, dispatched on the index's bits
# there and the next level's: a node's side against its hinted sibling is its level's
# bit, which says where the node is read (byte 2 of the payload as the left child, byte
# 2 + VALUE_BYTES as the right), and so where the level below writes it. The node at
# height z lies at path[2 z] and path[2 z + 1].


@inline
def window_cell(vals, tips: Const, h: Const):
    # Cell h of values' windows, two cells a value: vals[h], or, tips = 1 (leanXMSS) or 2
    # (leanSPHINCS), a one-time key's chain ends where its up-front places put them.
    if const(tips == 0):
        w = vals[h]
    elif const(tips == 1):
        w = vals[LX_TIP_AT[h // 2] + h % 2]
    else:
        w = vals[SPW_TIP_AT[h // 2] + h % 2]
    return w


@inline
def value_cell(vals, tips: Const, n: Const, r: Const):
    # Payload cell r of n values laid end to end from byte 2, value i's window at
    # `window_cell` 2 i and 2 i + 1: the end of the value before the first one starting
    # in the cell, then that one, if any.
    a = (16 * r + 15) // VALUE_BYTES
    if const(a == 0):
        w = window_cell(vals, tips, 0)
    elif const(a // n != 0):
        w = window_cell(vals, tips, 2 * a - 1)
    elif const((2 + VALUE_BYTES * a) // 16 != r):
        w = window_cell(vals, tips, 2 * a - 1)
    elif const(2 + VALUE_BYTES * a == 16 * r):
        w = window_cell(vals, tips, 2 * a)
    else:
        w = window_cell(vals, tips, 2 * a - 1) + window_cell(vals, tips, 2 * a)
    return w


@inline
def prefixed_cell(p0, p1, p2, n_prefix: Const, vals, tips: Const, n: Const, j: Const):
    # Cell j of a hash input: the n_prefix cells p0, p1 (and p2), then the payload of n values.
    if const(j == 0):
        w = p0
    elif const(j == 1):
        w = p1
    elif const(j // n_prefix == 0):
        w = p2
    else:
        w = value_cell(vals, tips, n, j - n_prefix)
    return w


@inline
def zero_from(t, k: Const):
    # Cells k on of a one-block hash input's 4-cell tail, past its message: zeros. With
    # the padding's first byte added to the message's last cell, and `pad_last` the
    # capacity (KECCAK's cap=), the cells are the hash's padded block, read in place.
    for j in unroll(k, 4):
        t[j] = 0
    return


@inline
def pad_last(cap):
    # The five cells after a block's eight: the padding's last byte, then the capacity.
    cap[0] = PAD_LAST
    for j in unroll(1, 5):
        cap[j] = 0
    return


@inline
def wots_digits(k: Const, rel: Const, at: Const, msb: Const):
    # The DIGIT_GROUP digits of group k, little endian in base CHAIN_LENGTH, where the
    # encoding digest's cell holds them, its digit `rel` on from byte `at` on: leanXMSS's
    # low first, leanSPHINCS's most significant first in each byte (base_2b).
    digits = 0
    for r in unroll(0, DIGIT_GROUP):
        d = (k // CHAIN_LENGTH ** r) % CHAIN_LENGTH
        if const(msb == 0):
            digits = digits + const(d * 2 ** (8 * at + W * (rel + r)))
        else:
            digits = digits + const(d * 2 ** (8 * (at + (rel + r) // DIGITS_PER_BYTE) + W * (DIGITS_PER_BYTE - 1 - (rel + r) % DIGITS_PER_BYTE)))
    return digits


# ========================= leanXMSS signature verification ========================
# The values a signature check reads (the message, P, R, the chain starts and ends, the
# siblings) are hinted in one run and placed up front, six a permutation (`place_row`);
# the dispatch arms read their windows where the host's schedule put them (`LX_*_AT`).
# A chain walked from its digit writes its last step over its hinted end, which pins it.


@inline
def place_row(hv, pw, f: Const, r: Const, window: Const):
    # One wide place: the six values from value f of the run hv, each its two cells, at
    # pw[13 r:13 r + 13] at byte window % 16, padded (`pad=1`) from 16 on.
    c = 2 * f
    keccak_place([hv[c], hv[c + 1], hv[c + 2], hv[c + 3], hv[c + 4], hv[c + 5], hv[c + 6], hv[c + 7], 0, hv[c + 8], hv[c + 9], hv[c + 10], hv[c + 11]], pw[13 * r:13 * r + 13], window=window % 16, pad=window // 16)
    return


@inline
def lx_walk(steps, p_lo, pw, i: Const, d: Const):
    # Chain i from position d to its end: steps[s] is the address cell of a step leaving
    # position s but for the chain index, added here. The first step reads the placed
    # start, the last writes over the placed end; a step's value ends its message, its
    # window padded.
    if const(d != CHAIN_STEPS):
        b = LX_START_AT[i]
        e = LX_TIP_AT[i]
        run = StackBuf(2 * CHAIN_STEPS)
        for s in unroll(d, CHAIN_STEPS):
            at = steps[s] + const(i * LX_HI_MUL)
            if const(s == d):
                v0 = pw[b]
                v1 = pw[b + 1]
            else:
                v0 = run[2 * s]
                v1 = run[2 * s + 1]
            if const(s + 1 == CHAIN_STEPS):
                keccak([p_lo, at], [v0, v1], pw[e:e + 2], len=LX_STEP_LEN, padded=1, window=(2 + 2 * i) % 16)
            else:
                keccak([p_lo, at], [v0, v1], run[2 * s + 2:2 * s + 4], len=LX_STEP_LEN, padded=1, window=2, pad=1)
    return


@inline
def lx_group(steps, p_lo, pw, powers, first: Const, rel: Const, at: Const, k: Const, product, encoded):
    # The DIGIT_GROUP chains from `first` on, at the digits of k, one dispatch for all of
    # them. Folds the digits' sum into `product`, in the exponent (`powers[s]` is
    # GEN ** s), and the digits into `encoded`, the digest's cell that holds them, its
    # digit `rel` on from byte `at`.
    for r in unroll(0, DIGIT_GROUP):
        lx_walk(steps, p_lo, pw, first + r, (k // CHAIN_LENGTH ** r) % CHAIN_LENGTH)
    return product * powers[DIGIT_SUMS[k]], encoded + wots_digits(k, rel, at, 0)


@inline
def lx_leaf(p_lo, at, pw, path, b: Const):
    # The one-time key's leaf, Th(P, A, chain ends), where the path's first level reads
    # it, its side b.
    keccak_cells([prefixed_cell(p_lo, at, 0, 2, pw, 1, LX_V, j) for j in unroll(0, 2 + LX_LEAF_CELLS)], path[0:2], len=LX_LEAF_LEN, window=2 + 2 * b)
    return const(b)


@inline
def lx_node(p_lo, at, pw, path, cap, z: Const, b: Const, s: Const):
    # Th(P, A, L | R) of the node at height z, of side b, and its sibling, placed at
    # byte 4 as the right child or 2 as the left, into path at height z + 1 at byte s:
    # one block, padded here (`zero_from`).
    t = StackBuf(4)
    zero_from(t, 1)
    if const(b == 0):
        c = LX_SIB4_AT[z]
        t[0] = pw[c + 1] + LX_NODE_PAD
        keccak([p_lo, at], [path[2 * z], path[2 * z + 1] + pw[c]], path[2 * z + 2:2 * z + 4], tail=t, cap=cap, window=s)
    else:
        c = LX_SIB2_AT[z]
        t[0] = path[2 * z + 1] + LX_NODE_PAD
        keccak([p_lo, at], [pw[c], pw[c + 1] + path[2 * z]], path[2 * z + 2:2 * z + 4], tail=t, cap=cap, window=s)
    return


@inline
def lx_levels(p_lo, p_tail, pw, his, high, powers, sides, path, cap, w: Const, k: Const):
    # Window w of the path, levels z0 to z0 + n - 1, k holding the leaf index's bits from
    # z0 on. A parent's address holds `leaf_index >> (level + 1)`: his[w + 1] shifted up
    # by what is left of the window (high[w + 1] is it at the address's lo field), k's
    # higher bits added; nothing is above the top window. The last parent is written where
    # the next window's first level reads it, k's top bit, which that window's dispatch
    # writes into sides[w + 1] too; the root at byte 0. Returns his[w] as his[w + 1] and k
    # spell it, which the dispatch writes where the hinted his[w] already is: so the index
    # the addresses use is the one the path takes.
    z0 = LX_WINDOW * w
    top = (w + 1) // LX_WINDOWS
    n = LX_WINDOW * (1 - top) + LX_TOP_LEVELS * top
    sides[w] = const(k % 2)
    for r in unroll(0, n):
        tag = const((k % 2 ** n) // 2 ** (r + 1) * LX_LO_MUL + TW_NODE + (LX_WINDOW * w + r + 1) * LX_HI_MUL)
        if const(top == 1):
            at = p_tail + tag
        else:
            at = high[w + 1] * powers[n - 1 - r] + p_tail + tag
        if const(r + 1 != n):
            s = 2 + 2 * ((k // 2 ** (r + 1)) % 2)
        elif const(top == 1):
            s = 0
        else:
            s = 2 + 2 * (k // 2 ** n)
        lx_node(p_lo, at, pw, path, cap, z0 + r, (k // 2 ** r) % 2, s)
    if const(top == 1):
        spelled = const(k)
    else:
        sides[w + 1] = const(k // 2 ** n)
        spelled = his[w + 1] * powers[n] + const(k % 2 ** n)
    return spelled


@inline
def verify_lean_xmss(signer):
    # `signer` is one CLAIM_CELLS-cell entry of the leanXMSS coverage table: the digest of
    # a message and the pubkey that signed it, its root then P. The root is the one the
    # path reaches.
    hv = StackBuf(2 * LX_VALUES)
    hint_witness(hv[2 * LX_P_FIRST:2 * LX_P_FIRST + 2], "lx_param")
    hint_witness(hv[2 * LX_M0_FIRST:2 * LX_M0_FIRST + 1], "lx_message")
    hint_witness(hv[2 * LX_M1_FIRST:2 * LX_M1_FIRST + 1], "lx_message")
    hint_witness(hv[2 * LX_R_FIRST:2 * LX_R_FIRST + 2], "randomizer")
    # Each message half is a value of its 16 bytes, then two zero bytes.
    hv[2 * LX_M0_FIRST + 1] = 0
    hv[2 * LX_M1_FIRST + 1] = 0
    for i in unroll(0, LX_V):
        hint_witness(hv[2 * LX_STARTS_FIRST + 2 * i:2 * LX_STARTS_FIRST + 2 * i + 2], "chain_starts")
    for z in unroll(0, LX_HEIGHT):
        hint_witness(hv[2 * LX_SIBS_FIRST + 2 * z:2 * LX_SIBS_FIRST + 2 * z + 2], "lx_path")
    for i in unroll(0, LX_V):
        hint_witness(hv[2 * LX_END_VALUE[i]:2 * LX_END_VALUE[i] + 2], "chain_ends")
    hint_witness(hv[2 * LX_FILL_FIRST:2 * LX_VALUES], "lx_fill")
    pw = StackBuf(13 * LX_ROWS)
    for r in unroll(0, LX_ROWS):
        place_row(hv, pw, LX_ROW_FIRST[r], r, LX_ROW_WINDOW[r])
    p_lo = pw[LX_P0_AT]
    p_tail = pw[LX_P0_AT + 1]

    # The leaf index rides the signature, so every address is derived here from it. It is
    # advice: his[w] is `leaf_index >> z0`, z0 window w's first level, a field's value,
    # and each window's bits are hinted again in the exponent, range checked and
    # dispatched on by the path (`lx_levels`). Each arm pins his[w] to his[w + 1] and its
    # own bits, and the top one has nothing above it, so his[0] is the index the windows
    # spell. Any index is one some signature may carry; the digest and the root this
    # signature must reach bind it.
    his = StackBuf(LX_WINDOWS)
    hint_witness(his, "lx_index")
    windows = StackBuf(LX_WINDOWS + 1)
    hint_windows_exponent(windows, his[LX_WINDOWS - 1], 0, LX_TOP_LEVELS, 1, LX_WINDOWS - 1)
    for w in unroll(0, LX_WINDOWS - 1):
        hint_windows_exponent(windows, his[w], 0, LX_WINDOW + 1, 1, w)
    # The leaf's side, the index's low bit, for its own dispatch.
    hint_windows_exponent(windows, his[0], 0, 1, 1, LX_WINDOWS)
    powers = StackBuf(DIGIT_GROUP * CHAIN_STEPS + 1)
    for s in unroll(0, DIGIT_GROUP * CHAIN_STEPS + 1):
        powers[s] = GEN ** s
    # P's last two bytes and the index: an address cell but for its type and its other
    # fields.
    keyed = his[0] * LX_LO_MUL + p_tail

    # D = Th(P, A, M | R): the message's halves from byte 2, then R, padded; D from byte
    # ENC_AT on.
    m0 = LX_M0_AT
    m1 = LX_M1_AT
    r0 = LX_R_AT
    digest = StackBuf(2)
    keccak([p_lo, keyed + TW_MSG], [pw[m0], pw[m0 + 1] + pw[m1]], digest, tail=[pw[m1 + 1] + pw[r0], pw[r0 + 1], 0, 0], len=LX_MSG_LEN, padded=1, window=ENC_AT)

    # The codeword: DIGIT_GROUP digits at a time, hinted in the exponent, range
    # checked and dispatched once, the arm walking every chain's remaining steps and
    # folding its digits in: their sums into a product that must be the target sum, and
    # the digits, each where the digest holds it, into its two cells.
    steps = StackBuf(CHAIN_STEPS)
    for s in unroll(0, CHAIN_STEPS):
        steps[s] = keyed + const(TW_CHAIN + s * LX_STEP_MUL)
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    groups = StackBuf(LX_DIGIT_DISPATCHES)
    hint_witness(groups, "lx_digits")
    for p in unroll(0, LX_DIGIT_DISPATCHES):
        assert log(groups[p]) < DIGIT_GROUPS
    # Back to back, each arm entering the next dispatch.
    for p in unroll(0, LX_DIGIT_DISPATCHES):
        if const(p // ENC_GROUPS_LO == 0):
            digit_product, encoded_lo = match(log(groups[p]), range(0, DIGIT_GROUPS), lambda k: lx_group(steps, p_lo, pw, powers, DIGIT_GROUP * p, DIGIT_GROUP * p, ENC_AT, k, digit_product, encoded_lo))
        else:
            digit_product, encoded_hi = match(log(groups[p]), range(0, DIGIT_GROUPS), lambda k: lx_group(steps, p_lo, pw, powers, DIGIT_GROUP * p, DIGIT_GROUP * (p - ENC_GROUPS_LO), 0, k, digit_product, encoded_hi))
    digest[0] = encoded_lo  # the digits, stored where D already is
    digest[1] = encoded_hi
    assert digit_product == GEN ** LX_TARGET_SUM

    # The one-time leaf, then the path to the root, a window at a time. sides[w] is the
    # side of window w's first node, which both the dispatch writing that node and
    # window w's own write.
    high = StackBuf(LX_WINDOWS)
    for w in unroll(1, LX_WINDOWS):
        high[w] = his[w] * LX_LO_MUL
    path = StackBuf(2 * LX_HEIGHT + 2)
    cap = StackBuf(5)
    pad_last(cap)
    sides = StackBuf(LX_WINDOWS)
    assert log(windows[LX_WINDOWS]) < 2
    sides[0] = match(log(windows[LX_WINDOWS]), range(0, 2), lambda b: lx_leaf(p_lo, keyed + TW_LEAF, pw, path, b))
    for w in unroll(0, LX_WINDOWS):
        if const(w + 1 == LX_WINDOWS):
            assert log(windows[w]) < LX_TOP_ARMS
            his[w] = match(log(windows[w]), range(0, LX_TOP_ARMS), lambda k: lx_levels(p_lo, p_tail, pw, his, high, powers, sides, path, cap, w, k))
        else:
            assert log(windows[w]) < LX_ARMS
            his[w] = match(log(windows[w]), range(0, LX_ARMS), lambda k: lx_levels(p_lo, p_tail, pw, his, high, powers, sides, path, cap, w, k))
    # The claim's digest, H(M | root | P), the root at byte 0 and P at byte 2 of the cell
    # after it, stored where the slot's already is.
    claim = StackBuf(2)
    p2 = LX_P2_AT
    keccak([hv[2 * LX_M0_FIRST], hv[2 * LX_M1_FIRST]], [path[2 * LX_HEIGHT], path[2 * LX_HEIGHT + 1] + pw[p2]], claim, tail=[pw[p2 + 1], 0, 0, 0], len=CLAIM_LEN, padded=1)
    signer[1] = claim[0]
    signer[GEN] = claim[1]
    return


# ======================== leanSPHINCS signature verification ======================


@inline
def sp_from_bytes(byte_bits, marks, n: Const):
    # The integer whose n bytes, low first, are hinted in the exponent at marks[k]: each
    # range checked and read off `byte_bits` as the bits it spells.
    for t in unroll(0, n):
        k = n - 1 - t
        assert log(marks[k]) < SP_BYTE_VALUES
        if const(t == 0):
            value = byte_bits[marks[k]]
        else:
            value = byte_bits[marks[k]] + value * GEN ** 8
    return value


@inline
def sp_md_bit(bits0, bits1, bits2, p: Const):
    # Bit p of the digest read most significant first, as base_2b reads it: bit
    # 7 - p % 8 of byte p // 8, from the bit runs of the first call's two cells and the
    # second call's first.
    q = 8 * (p // 8) + 7 - p % 8
    if const(q // SP_CELL_BITS == 0):
        b = bits0[q]
    elif const(q // SP_CELL_BITS == 1):
        b = bits1[q - SP_CELL_BITS]
    else:
        b = bits2[q - 2 * SP_CELL_BITS]
    return b


@inline
def sp_fors_field(bits0, bits1, bits2, vals, c: Const):
    # FORS tree c's leaf, the digest's SP_FORS_HEIGHT bits from bit SP_FORS_HEIGHT c,
    # and its right shifts, each with tree c's place across the trees: vals[SP_FORS_HEIGHT
    # c + z] is the FIPS 205 tree index of the leaf's ancestor at height z, c 2^(height - z)
    # plus its index in tree c.
    vals[SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - 1] = sp_md_bit(bits0, bits1, bits2, SP_FORS_HEIGHT * c) + const(2 * c)
    for r in unroll(1, SP_FORS_HEIGHT):
        vals[SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - 1 - r] = sp_md_bit(bits0, bits1, bits2, SP_FORS_HEIGHT * c + r) + GEN * vals[SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - r]
    return


@inline
def sp_md_byte(vals, i: Const):
    # Digest byte i < SP_MD_BYTES where its cell holds it, from the shifts of field f,
    # the one its first bit is in, and of f + 1 if it reaches it, less the trees' places
    # vals carries. A byte inside f is f shifted past the bits after the byte, masked to
    # eight bits; a byte across both is f's low bits raised past f + 1's high ones.
    f = 8 * i // SP_FORS_HEIGHT
    if const(f == (8 * i + 7) // SP_FORS_HEIGHT):
        v = vals[SP_FORS_HEIGHT * (2 * f + 1) - 8 * i - 8]
        if const(8 * i != SP_FORS_HEIGHT * f):
            v = v + vals[SP_FORS_HEIGHT * (2 * f + 1) - 8 * i] * GEN ** 8
            place = 0
        else:
            place = const(f * 256) * const(2 ** (8 * (i % 16)))
        v = v * const(2 ** (8 * (i % 16)))
    else:
        v = (vals[SP_FORS_HEIGHT * f] + vals[SP_FORS_HEIGHT * (2 * f + 1) - 8 * i] * GEN ** (SP_FORS_HEIGHT * (f + 1) - 8 * i)) * const(2 ** (8 * (i % 16) + 8 * i + 8 - SP_FORS_HEIGHT * (8 * i // SP_FORS_HEIGHT + 1)))
        v = v + vals[SP_FORS_HEIGHT * (2 * f + 3) - 8 * i - 8] * const(2 ** (8 * (i % 16)))
        place = const((f + 1) * 2 ** (8 * i + 8 - SP_FORS_HEIGHT * (f + 1))) * const(2 ** (8 * (i % 16)))
    return v, place


@inline
def sp_md_cell(vals, first: Const, last: Const):
    # Digest bytes `first` to `last` - 1, of one cell, and what vals' tree places add to
    # them, a constant.
    md = 0
    places = 0
    for i in unroll(first, last):
        v, place = sp_md_byte(vals, i)
        md = md + v
        places = places + place
    return md, places


@inline
def sp_leaf_bit(bits2, b: Const):
    # Bit b of the three layers' leaves one after the other, bottom first, which the
    # second call's bytes after the FORS leaves hold: the bottom leaf its last byte, the
    # middle one the byte before, the top one the byte before that, then the low bits of
    # the tree index's high byte.
    x = bits2[8 * (SP_TAIL_BYTES - 1 - b // 8) + b % 8]
    return x


@inline
def sp_leaf_shifts(bits2, lvals, off: Const, n: Const):
    # The leaf of n bits from leaf bit `off` and its right shifts: lvals[off + z] is the
    # index of its ancestor at height z.
    lvals[off + n - 1] = sp_leaf_bit(bits2, off + n - 1)
    for r in unroll(1, n):
        lvals[off + n - 1 - r] = sp_leaf_bit(bits2, off + n - 1 - r) + GEN * lvals[off + n - r]
    return


@inline
def sp_be16(vals, at: Const, n: Const):
    # The n-bit value vals[at], n at most 16, as a hash address or tree index's last two
    # bytes, big endian: its low byte masked and placed last, its high bits before it,
    # vals[at + 8] being it shifted right by 8.
    if const((n + 7) // 8 == 2):
        v = vals[at] * const(SP_WORD3_MUL_0) + vals[at + 8] * (GEN ** 8 * const(SP_WORD3_MUL_0) + const(SP_WORD3_MUL_1))
    else:
        v = vals[at] * const(SP_WORD3_MUL_0)
    return v


@inline
def sp_fors_index(vals, c: Const, z: Const):
    # The tree index of tree c's node at height z on the opened leaf's path, as the
    # payload's first cell holds it (`sp_be16`). vals holds the index below the root,
    # whose high byte is c's part alone from height SP_FORS_HEIGHT - 8 on, a constant
    # added first so that trees sharing it share the sum; at the root the index is c.
    if const(z == SP_FORS_HEIGHT):
        at = const(c * SP_WORD3_MUL_0)
    elif const(z // (SP_FORS_HEIGHT - 8) == 0):
        at = sp_be16(vals, SP_FORS_HEIGHT * c + z, 16)
    else:
        at = const(c // 2 ** (z - (SP_FORS_HEIGHT - 8))) * (GEN ** 8 * const(SP_WORD3_MUL_0) + const(SP_WORD3_MUL_1)) + sp_be16(vals, SP_FORS_HEIGHT * c + z, 8)
    return at


@inline
def sp_node(seed_lo, c1, c2, idx, path, cap, pw, g: Const, z: Const, out, o: Const, b: Const, s: Const):
    # H(PK.seed, ADRS, L | R) of the node at height z, of side b, and sibling g, placed
    # at byte 4 as the right child or 2 as the left, into out[o] and out[o + 1] at byte s:
    # c1, c2 and idx the parent's address. One block, padded here (`zero_from`).
    t = StackBuf(4)
    zero_from(t, 2)
    if const(b == 0):
        c = SP_SIB4_AT[g]
        t[0] = path[2 * z + 1] + pw[c]
        t[1] = pw[c + 1] + SP_NODE_PAD
        keccak([seed_lo, c1], [c2, idx + path[2 * z]], out[o:o + 2], tail=t, cap=cap, window=s)
    else:
        c = SP_SIB2_AT[g]
        t[0] = pw[c + 1] + path[2 * z]
        t[1] = path[2 * z + 1] + SP_NODE_PAD
        keccak([seed_lo, c1], [c2, idx + pw[c]], out[o:o + 2], tail=t, cap=cap, window=s)
    return


@inline
def sp_levels(seed_lo, c1, c2s, idxs, path, cap, pw, g0: Const, out, o: Const, z0: Const, n: Const, height: Const, root_s: Const, k: Const):
    # Levels z0 to z0 + n - 1 of a path of `height` levels, k's bit r its bit z0 + r:
    # c2s[z] and idxs[z] are the address of the node at height z, g0 + z its sibling.
    # The root goes into out[o] and out[o + 1] at byte root_s. Returns k, which the
    # dispatch writes where the bits the digest gives for the window already are.
    for r in unroll(0, n):
        z = z0 + r
        if const(z + 1 == height):
            sp_node(seed_lo, c1, c2s[z + 1], idxs[z + 1], path, cap, pw, g0 + z, z, out, o, (k // 2 ** r) % 2, root_s)
        else:
            sp_node(seed_lo, c1, c2s[z + 1], idxs[z + 1], path, cap, pw, g0 + z, z, path, 2 * z + 2, (k // 2 ** r) % 2, 2 + 2 * ((k // 2 ** (r + 1)) % 2))
    return const(k)


@inline
def sp_window(seed_lo, c1, c2s, idxs, path, cap, pw, g0: Const, out, o: Const, z0: Const, n: Const, height: Const, root_s: Const, fors: Const, k: Const):
    # Levels z0 to z0 + n - 1 of the path (`sp_levels`), a FORS tree's first window led by
    # the leaf, F of its placed secret, where the first level reads it.
    if const(fors == 1):
        if const(z0 == 0):
            c = SP_SECRET_AT[g0 // SP_FORS_HEIGHT]
            t = StackBuf(4)
            zero_from(t, 1)
            t[0] = pw[c + 1] + SP_F_PAD
            keccak([seed_lo, c1], [c2s[0], idxs[0] + pw[c]], path[0:2], tail=t, cap=cap, window=2 + 2 * (k % 2))
    spelled = sp_levels(seed_lo, c1, c2s, idxs, path, cap, pw, g0, out, o, z0, n, height, root_s, k)
    return spelled


@inline
def sp_path(seed_lo, c1, c2s, idxs, path, cap, pw, g0: Const, out, o: Const, shifts, at: Const, top: Const, height: Const, root_s: Const, fors: Const):
    # A path of `height` levels from its leaf, at path[0] or, for a FORS tree, hashed by the
    # first window, to its root, into out[o] and out[o + 1] at byte root_s, a window at a
    # time: shifts[at + z] is the leaf's index shifted right by z, `top` the index at the
    # root, g0 + z the sibling at height z. Each window's dispatch value is hinted from
    # it, and the window's bits from the digest checked against the arm's.
    nw = (height - 2) // SP_WINDOW + 1
    for w in unroll(0, nw):
        z0 = SP_WINDOW * w
        final = (w + 1) // nw
        n = SP_WINDOW * (1 - final) + (height - SP_WINDOW * (nw - 1)) * final
        bits = n + 1 - final
        spelled = StackBuf(1)
        if const(final == 0):
            spelled[0] = shifts[at + z0] + shifts[at + z0 + bits] * const(2 ** bits)
        elif const(top == 0):
            spelled[0] = shifts[at + z0]
        else:
            spelled[0] = shifts[at + z0] + const(top * 2 ** bits)
        win = StackBuf(1)
        hint_windows_exponent(win, shifts[at + z0], 0, bits, 1)
        if const(bits == SP_WINDOW + 1):
            assert log(win[0]) < SP_ARMS
            spelled[0] = match(log(win[0]), range(0, SP_ARMS), lambda k: sp_window(seed_lo, c1, c2s, idxs, path, cap, pw, g0, out, o, z0, n, height, root_s, fors, k))
        elif const(bits == 3):
            assert log(win[0]) < 8
            spelled[0] = match(log(win[0]), range(0, 8), lambda k: sp_window(seed_lo, c1, c2s, idxs, path, cap, pw, g0, out, o, z0, n, height, root_s, fors, k))
        elif const(bits == 2):
            assert log(win[0]) < 4
            spelled[0] = match(log(win[0]), range(0, 4), lambda k: sp_window(seed_lo, c1, c2s, idxs, path, cap, pw, g0, out, o, z0, n, height, root_s, fors, k))
        else:
            assert log(win[0]) < 2
            spelled[0] = match(log(win[0]), range(0, 2), lambda k: sp_window(seed_lo, c1, c2s, idxs, path, cap, pw, g0, out, o, z0, n, height, root_s, fors, k))
    return


@inline
def sp_fors_tree(seed_lo, c1, c2s, vals, roots, cap, pw, c: Const):
    # FORS tree c, its leaf climbed to its root, which goes to its window of T_k's payload.
    idxs = StackBuf(SP_FORS_HEIGHT + 1)
    for z in unroll(0, SP_FORS_HEIGHT + 1):
        idxs[z] = sp_fors_index(vals, c, z)
    path = StackBuf(2 * SP_FORS_HEIGHT)
    sp_path(seed_lo, c1, c2s, idxs, path, cap, pw, SP_FORS_HEIGHT * c, roots, 2 * c, vals, SP_FORS_HEIGHT * c, c, SP_FORS_HEIGHT, (2 + 2 * c) % 16, 1)
    return


@inline
def sp_walk(seed_lo, c1, c2, pw, cap, i: Const, d: Const):
    # Chain i from position d to its end, c2 the key's address cell but for the chain
    # index, added here; the hash address, the position a step leaves, opens the payload.
    # The first step reads the placed start, the last writes over the placed end.
    if const(d != CHAIN_STEPS):
        b = SPW_START_AT[i]
        e = SPW_TIP_AT[i]
        run = StackBuf(2 * CHAIN_STEPS)
        chain = c2 + const(i * SP_WORD2_MUL)
        for s in unroll(d, CHAIN_STEPS):
            t = StackBuf(4)
            zero_from(t, 1)
            if const(s == d):
                lo = pw[b]
                t[0] = pw[b + 1] + SP_F_PAD
            else:
                lo = run[2 * s]
                t[0] = run[2 * s + 1] + SP_F_PAD
            if const(s == 0):
                first = lo
            else:
                first = lo + const(s * SP_WORD3_MUL_0)
            if const(s + 1 == CHAIN_STEPS):
                keccak([seed_lo, c1], [chain, first], pw[e:e + 2], tail=t, cap=cap, window=(2 + 2 * i) % 16)
            else:
                keccak([seed_lo, c1], [chain, first], run[2 * s + 2:2 * s + 4], tail=t, cap=cap, window=2)
    return


@inline
def sp_group(seed_lo, c1, c2, pw, cap, powers, first: Const, rel: Const, at: Const, k: Const, product, encoded):
    # The DIGIT_GROUP chains from `first` on, at the digits of k, one dispatch for all of
    # them, as `lx_group`: the digits go where the encoding's cell holds them, its digit
    # `rel` on from byte `at`.
    for r in unroll(0, DIGIT_GROUP):
        sp_walk(seed_lo, c1, c2, pw, cap, first + r, (k // CHAIN_LENGTH ** r) % CHAIN_LENGTH)
    return product * powers[DIGIT_SUMS[k]], encoded + wots_digits(k, rel, at, 1)


@inline
def sp_leaf(seed_lo, c1, c2, pw, leaf, b: Const):
    # The one-time key's leaf, T_v over its chain ends, where the path's first level
    # reads it, its side b.
    keccak_cells([prefixed_cell(seed_lo, c1, c2, 3, pw, 2, SP_V, j) for j in unroll(0, 3 + SP_LEAF_CELLS)], leaf, len=SP_LEAF_LEN, window=2 + 2 * b)
    return const(b)


def sp_wots(seed_lo, c1, c2, enc_lo, enc_hi, side):
    # The leaf of the one-time key whose address is (c1, c2), c2 of type WOTS_HASH and
    # so its tree and key pair alone, whose encoding digest's window is (enc_lo, enc_hi),
    # written where the path reads it: `side` is g to its side's bit, which it returns.
    # Its chains' starts and ends are hinted and placed up front (`place_row`), as
    # leanXMSS's, then the codeword: DIGIT_GROUP digits at a time, hinted in the exponent,
    # range checked and dispatched once, the arm walking every chain's remaining steps and
    # folding its digits in: their sums into a product that must be the target sum, and
    # the digits, each group where the encoding holds it, into its two cells. One function
    # for the three layers.
    hv = StackBuf(2 * SPW_VALUES)
    for i in unroll(0, SP_V):
        hint_witness(hv[2 * i:2 * i + 2], "chain_starts")
    for i in unroll(0, SP_V):
        hint_witness(hv[2 * SPW_END_VALUE[i]:2 * SPW_END_VALUE[i] + 2], "chain_ends")
    hint_witness(hv[2 * SPW_FILL_FIRST:2 * SPW_VALUES], "spw_fill")
    pw = StackBuf(13 * SPW_ROWS)
    for r in unroll(0, SPW_ROWS):
        place_row(hv, pw, SPW_ROW_FIRST[r], r, SPW_ROW_WINDOW[r])
    cap = StackBuf(5)
    pad_last(cap)
    powers = StackBuf(DIGIT_GROUP * CHAIN_STEPS + 1)
    for s in unroll(0, DIGIT_GROUP * CHAIN_STEPS + 1):
        powers[s] = GEN ** s
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    for p in unroll(0, SP_V // DIGIT_GROUP):
        group = hint_witness("digits")
        assert log(group) < DIGIT_GROUPS
        if const(p // ENC_GROUPS_LO == 0):
            digit_product, encoded_lo = match(log(group), range(0, DIGIT_GROUPS), lambda k: sp_group(seed_lo, c1, c2, pw, cap, powers, DIGIT_GROUP * p, DIGIT_GROUP * p, ENC_AT, k, digit_product, encoded_lo))
        else:
            digit_product, encoded_hi = match(log(group), range(0, DIGIT_GROUPS), lambda k: sp_group(seed_lo, c1, c2, pw, cap, powers, DIGIT_GROUP * p, DIGIT_GROUP * (p - ENC_GROUPS_LO), 0, k, digit_product, encoded_hi))
    assert encoded_lo == enc_lo
    assert encoded_hi == enc_hi
    assert digit_product == GEN ** SP_TARGET_SUM
    leaf = StackBuf(2)
    assert log(side) < 2
    bit = match(log(side), range(0, 2), lambda b: sp_leaf(seed_lo, c1, c2 + SP_WOTS_PK, pw, leaf, b))
    return leaf[0], leaf[1], bit


@inline
def sp_layer(seed_lo, c1, c2_tree, key, signed, byte_bits, lvals, cap, pw, g0: Const, out, o: Const, off: Const, height: Const, root_s: Const):
    # One layer: the key whose address is c1, its tree's cell c2_tree and its key pair
    # `key` signs the value `signed` holds from byte 2, its counter rebuilt from four
    # bytes; then the path from its leaf, leaf bits `off` on, siblings g0 on, to its
    # tree's root, into out[o] and out[o + 1] at byte root_s, a window at a time as
    # `sp_fors_tree` walks.
    ctr = StackBuf(SP_COUNTER_BYTES)
    hint_witness(ctr, "sp_counter")
    counter = sp_from_bytes(byte_bits, ctr, SP_COUNTER_BYTES)
    c2 = c2_tree + key
    enc = StackBuf(2)
    keccak([seed_lo, c1], [c2 + SP_WOTS_ENC, signed[0]], enc, tail=[signed[1] + counter * SP_COUNTER_MUL, 0, 0, 0], len=SP_ENC_LEN, window=ENC_AT)
    # The leaf's side, its low bit, then g to it, for the leaf's dispatch.
    side = StackBuf(2)
    side[0] = lvals[off] + lvals[off + 1] * GEN
    hint_windows_exponent(side, lvals[off], 0, 1, 1, 1)
    path = StackBuf(2 * SP_MAX_HEIGHT)
    leaf_0, leaf_1, bit = sp_wots(seed_lo, c1, c2, enc[0], enc[1], side[1])
    path[0] = leaf_0
    path[1] = leaf_1
    side[0] = bit
    # A node's address: its height, then its index, zero at the root.
    c2s = StackBuf(SP_MAX_HEIGHT + 1)
    idxs = StackBuf(SP_MAX_HEIGHT + 1)
    for z in unroll(1, height + 1):
        c2s[z] = c2_tree + const(SP_TREE + z * SP_WORD2_MUL)
        if const(z == height):
            idxs[z] = 0
        else:
            idxs[z] = sp_be16(lvals, off + z, height - z)
    sp_path(seed_lo, c1, c2s, idxs, path, cap, pw, g0, out, o, lvals, off, 0, height, root_s, 0)
    return


def verify_sig_lean_sphincs(signer, byte_bits):
    # `signer` is one CLAIM_CELLS-cell entry of the leanSPHINCS coverage table: the digest
    # of a message and the pubkey that signed it, PK.seed then PK.root. The values outside
    # the one-time keys are placed up front, as leanXMSS's; PK.root at byte 2 is where the
    # hypertree's root lands.
    hv = StackBuf(2 * SP_VALUES)
    hint_witness(hv[2 * SP_R_FIRST:2 * SP_R_FIRST + 2], "sp_rand")
    hint_witness(hv[2 * SP_SEED_FIRST:2 * SP_SEED_FIRST + 2], "sp_seed")
    hint_witness(hv[2 * SP_ROOT_FIRST:2 * SP_ROOT_FIRST + 2], "sp_root")
    hint_witness(hv[2 * SP_M0_FIRST:2 * SP_M0_FIRST + 1], "sp_message")
    hint_witness(hv[2 * SP_M1_FIRST:2 * SP_M1_FIRST + 1], "sp_message")
    # Each message half is a value of its 16 bytes, then two zero bytes.
    hv[2 * SP_M0_FIRST + 1] = 0
    hv[2 * SP_M1_FIRST + 1] = 0
    for c in unroll(0, SP_FORS_TREES):
        hint_witness(hv[2 * SP_SECRETS_FIRST + 2 * c:2 * SP_SECRETS_FIRST + 2 * c + 2], "sp_fors_secrets")
    for g in unroll(0, SP_FORS_TREES * SP_FORS_HEIGHT + SP_H):
        hint_witness(hv[2 * SP_SIBS_FIRST + 2 * g:2 * SP_SIBS_FIRST + 2 * g + 2], "sp_path")
    hint_witness(hv[2 * SP_FILL_FIRST:2 * SP_VALUES], "sp_fill")
    pw = StackBuf(13 * SP_ROWS)
    for r in unroll(0, SP_ROWS):
        place_row(hv, pw, SP_ROW_FIRST[r], r, SP_ROW_WINDOW[r])
    seed_lo = pw[SP_SEED0_AT]
    seed_tail = pw[SP_SEED0_AT + 1]

    # ---- H_msg, which picks the index and every FORS leaf ----
    # H(R | PK.seed | PK.root | M | BE_32(i)) for i = 0, 1: each value at its window.
    z0 = SP_R0_AT
    z2 = SP_SEED2_AT
    z4 = SP_ROOT4_AT
    z6 = SP_M0_AT
    z8 = SP_M1_AT
    d0 = StackBuf(2)
    d1 = StackBuf(1)
    keccak([pw[z0], pw[z0 + 1] + pw[z2]], [pw[z2 + 1] + pw[z4], pw[z4 + 1] + pw[z6]], d0, tail=[pw[z6 + 1] + pw[z8], pw[z8 + 1], 0, 0], len=SP_HMSG_LEN)
    keccak([pw[z0], pw[z0 + 1] + pw[z2]], [pw[z2 + 1] + pw[z4], pw[z4 + 1] + pw[z6]], d1, tail=[pw[z6 + 1] + pw[z8], pw[z8 + 1] + SP_COUNTER_ONE, 0, 0], len=SP_HMSG_LEN)

    # The digest's bits are advice pinned Boolean, and the digest is rebuilt from them:
    # byte by byte from the FORS leaves' values, which their shifts give, then the tree
    # index and the bottom leaf from the layers' leaves, the bits the tree index leaves
    # unused from their own bits, and the second call's unused byte as a hinted byte
    # (sp_from_bytes). Its high lane is what the rest leaves, checked to be a lane.
    bits0 = StackBuf(SP_CELL_BITS)
    bits1 = StackBuf(SP_CELL_BITS)
    bits2 = StackBuf(8 * SP_TAIL_BYTES)
    hint_decompose_bits(bits0, d0[0], SP_CELL_BITS)
    hint_decompose_bits(bits1, d0[1], SP_CELL_BITS)
    hint_decompose_bits(bits2, d1[0], 8 * SP_TAIL_BYTES)
    for b in unroll(0, SP_CELL_BITS):
        bits0[b] = bits0[b] * bits0[b]
        bits1[b] = bits1[b] * bits1[b]
    for b in unroll(0, 8 * SP_TAIL_BYTES):
        bits2[b] = bits2[b] * bits2[b]
    vals = StackBuf(SP_FORS_TREES * SP_FORS_HEIGHT)
    for c in unroll(0, SP_FORS_TREES):
        sp_fors_field(bits0, bits1, bits2, vals, c)
    lvals = StackBuf(SP_H)
    sp_leaf_shifts(bits2, lvals, 0, SP_HEIGHT_0)
    sp_leaf_shifts(bits2, lvals, SP_MID, SP_HEIGHT_1)
    sp_leaf_shifts(bits2, lvals, SP_TOP, SP_HEIGHT_2)
    md0, places0 = sp_md_cell(vals, 0, 16)
    md1, places1 = sp_md_cell(vals, 16, 32)
    md2, places2 = sp_md_cell(vals, 32, SP_MD_BYTES)
    d0[0] = md0 + places0
    d0[1] = md1 + places1
    # The tree index's middle byte, the top leaf's low byte; its high byte holds the top
    # leaf's high bits, then unused ones.
    tree_mid = lvals[SP_TOP] + lvals[SP_TOP + 8] * GEN ** 8
    pad = bits2[SP_TREE_BIT + 7]
    for b in unroll(1, SP_PAD_BITS):
        pad = bits2[SP_TREE_BIT + 7 - b] + GEN * pad
    unused_bytes = StackBuf(SP_UNUSED_BYTES)
    hint_witness(unused_bytes, "sp_unused")
    unused = sp_from_bytes(byte_bits, unused_bytes, SP_UNUSED_BYTES)
    tree = (lvals[SP_TOP + 8] + pad * GEN ** SP_TOP_HIGH_BITS) * const(2 ** SP_TREE_BIT) + tree_mid * const(2 ** (SP_TREE_BIT + 8)) + lvals[SP_MID] * const(2 ** (SP_TREE_BIT + 16))
    low = md2 + places2 + tree + lvals[0] * const(2 ** (SP_TREE_BIT + 24)) + unused * GEN ** (8 * SP_TAIL_BYTES)
    high = (d1[0] + low) * Y_INV
    assert_in_k(high, unused)

    # ---- FORS: each tree's opening climbed to its root, then T_k over the roots ----
    # The FORS addresses are the bottom key's: its layer and tree, its leaf the key pair.
    c1_b = seed_tail + lvals[SP_TOP + 8] * SP_TREE_MUL_2
    t2_b = lvals[SP_MID] * SP_TREE_MUL_0 + tree_mid * SP_TREE_MUL_1
    key_b = lvals[0] * SP_KEY_MUL_0
    fors_c2 = StackBuf(SP_FORS_HEIGHT + 1)
    fors_c2[0] = t2_b + key_b + SP_FORS_TREE
    for h in unroll(1, SP_FORS_HEIGHT + 1):
        fors_c2[h] = fors_c2[0] + const(h * SP_WORD2_MUL)
    roots = StackBuf(2 * SP_FORS_TREES)
    cap = StackBuf(5)
    pad_last(cap)
    for c in unroll(0, SP_FORS_TREES):
        sp_fors_tree(seed_lo, c1_b, fors_c2, vals, roots, cap, pw, c)
    fors_pk = StackBuf(2)
    keccak_cells([prefixed_cell(seed_lo, c1_b, t2_b + key_b + SP_FORS_ROOTS, 3, roots, 0, SP_FORS_TREES, j) for j in unroll(0, 3 + SP_ROOTS_CELLS)], fors_pk, len=SP_ROOTS_LEN, window=2)

    # ---- the hypertree: each layer's one-time key signs what the layer below gives ----
    # The bottom key is in the digest's tree at its leaf; the middle key in that tree's
    # top bits at its low byte; the top key in tree zero at the tree's top bits.
    g0 = SP_FORS_TREES * SP_FORS_HEIGHT
    root_b = StackBuf(2)
    sp_layer(seed_lo, c1_b, t2_b, key_b, fors_pk, byte_bits, lvals, cap, pw, g0, root_b, 0, 0, SP_HEIGHT_0, 2)
    c1_m = seed_tail + SP_LAYER_MUL
    t2_m = tree_mid * SP_TREE_MUL_0 + lvals[SP_TOP + 8] * SP_TREE_MUL_1
    key_m = lvals[SP_MID] * SP_KEY_MUL_0
    root_m = StackBuf(2)
    sp_layer(seed_lo, c1_m, t2_m, key_m, root_b, byte_bits, lvals, cap, pw, g0 + SP_MID, root_m, 0, SP_MID, SP_HEIGHT_1, 2)
    c1_t = seed_tail + const(2 * SP_LAYER_MUL)
    key_t = tree_mid * SP_KEY_MUL_0 + lvals[SP_TOP + 8] * SP_KEY_MUL_1
    # The top layer's root, at byte 2 over the placed PK.root, which pins one to the other.
    r2 = SP_ROOT2_AT
    sp_layer(seed_lo, c1_t, 0, key_t, root_m, byte_bits, lvals, cap, pw, g0 + SP_TOP, pw, r2, SP_TOP, SP_HEIGHT_2, 2)
    # The claim's digest, H(M | PK.seed | PK.root), stored where the slot's already is.
    claim = StackBuf(2)
    keccak([hv[2 * SP_M0_FIRST], hv[2 * SP_M1_FIRST]], [seed_lo, seed_tail + pw[r2]], claim, tail=[pw[r2 + 1], 0, 0, 0], len=CLAIM_LEN)
    signer[1] = claim[0]
    signer[GEN] = claim[1]
    return


# ========================== statements and the claim lists ==========================


def statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, da_0, da_1, defer):
    # A node's statement, hashed to the two words the VM publishes, over the
    # proving environment's Fiat-Shamir IV (the proof system's version and this
    # bytecode), the leanXMSS and leanSPHINCS claim-list digests, its DA digest (zeros
    # without a root), and the DEFER_STMT_CELLS deferred-claim cells. A
    # parent rebuilds a child's statement with this same call, over list digests it
    # re-absorbed itself, which forces the child to be a proof of THIS bytecode over
    # claims read out of the parent's own tables.
    #
    # The preimage is fixed-length, so a plain hash beats the Fiat-Shamir chain.
    # Every value is one cell, hashed as its two lanes.
    cells = StackBuf(STMT_CELLS)
    cells[0] = iv_0  # the STMT_HEADER header cells
    cells[1] = iv_1
    cells[2] = xd_0
    cells[3] = xd_1
    cells[4] = sd_0
    cells[5] = sd_1
    cells[6] = da_0
    cells[7] = da_1
    for i in unroll(0, DEFER_STMT_CELLS):
        cells[STMT_DEFER_OFF + i] = defer[GEN ** i]
    st = StackBuf(2)
    keccak_cells(cells, st)
    return st[0], st[1]


# A declared claim list is hashed CLAIM_GROUP claims a loop frame: a claim is CLAIM_CELLS
# cells, so a group is whole block pairs, and the sponge state is carried
# between frames through a heap chain of KECCAK_STATE cells a step, from the zero state.
# Only the claims after the last whole group depend on the length: a `match` on their
# count.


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


def claim_list_digest(entries_ptr, n_g):
    # The hash of one scheme's declared claims, CLAIM_CELLS cells a claim. An empty list
    # hashes the empty string, and the padding binds the length.
    digest = StackBuf(2)
    if n_g == 1:
        keccak([0, 0], [0, 0], digest, len=0)
    else:
        bigs, groups, rest = list_split(n_g)
        d0, d1 = claim_list_chain(entries_ptr, n_g, bigs, groups, rest)
        digest[0] = d0
        digest[1] = d1
    # n_g a g-power below the memory size: the bound of the claims' cells written above. claim_list_chain checks it
    # too, for its own contract; this one bounds this function's, which the core route checks on its body alone.
    assert_gpow(n_g)
    return digest[0], digest[1]


def claim_list_chain(entries_ptr, n_g, bigs, groups, rest):
    # A non-empty list's hash, in a function of its own so that its buffer precedes its first call.
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    zero_state(chain)
    for xq in mul_range(1, bigs):
        st = chain * xq ** KECCAK_STATE
        nxt = st * GEN ** KECCAK_STATE
        blk = entries_ptr * xq ** (CLAIM_CELLS * CLAIM_BIG)
        for j in unroll(0, CLAIM_BIG):
            hint_witness(blk[CLAIM_CELLS * j:CLAIM_CELLS * j + CLAIM_CELLS], "claims")
        keccak_cells(blk[0:CLAIM_CELLS * CLAIM_BIG], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    mid = chain * bigs ** KECCAK_STATE
    mid_entries = entries_ptr * bigs ** (CLAIM_CELLS * CLAIM_BIG)
    for xq in mul_range(1, groups):
        st = mid * xq ** KECCAK_STATE
        nxt = st * GEN ** KECCAK_STATE
        blk = mid_entries * xq ** (CLAIM_CELLS * CLAIM_GROUP)
        for j in unroll(0, CLAIM_GROUP):
            hint_witness(blk[CLAIM_CELLS * j:CLAIM_CELLS * j + CLAIM_CELLS], "claims")
        keccak_cells(blk[0:CLAIM_CELLS * CLAIM_GROUP], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    last = mid * groups ** KECCAK_STATE
    d0, d1 = claim_list_tail(last, mid_entries * groups ** (CLAIM_CELLS * CLAIM_GROUP), rest)
    # list_split's split checked again here, where the claims' cells are written: bigs, groups and
    # rest g-powers below the memory size, and its identity, so those cells tile [0, n).
    assert_gpow(bigs)
    assert_gpow(groups)
    assert_gpow(rest)
    assert bigs ** CLAIM_BIG * groups ** CLAIM_GROUP * rest == n_g
    # n_g a g-power below the memory size: the bound of the claims' cells written above.
    assert_gpow(n_g)
    return d0, d1


def claim_list_tail(state, blk, rest):
    # The last block's hash: the dispatch on the rest, at the top of a body.
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: claim_list_last(state, blk, k))
    return d0, d1


def claim_list_last(state, blk, k: Const):
    digest = StackBuf(2)
    if const(k == 0):
        keccak_cells([0], digest, state=state[0:KECCAK_STATE], len=0)
    else:
        for j in unroll(0, k):
            hint_witness(blk[CLAIM_CELLS * j:CLAIM_CELLS * j + CLAIM_CELLS], "claims")
        keccak_cells(blk[0:CLAIM_CELLS * k], digest, state=state[0:KECCAK_STATE])
    return digest[0], digest[1]


@inline
def child_claims(entries_ptr, region, marks, last_g, blk, n: Const):
    # n of a child's claims, each read at a hinted index into THIS node's table and
    # marked in the coverage table. The index is an offset into the scheme's region
    # (`region`, the coverage table from the scheme's origin) and bounded by that
    # region's size, last_g * GEN, so a child's claim can only ever land on a slot of
    # its own scheme. The bound so written is its own range-check target, last_g.
    for j in unroll(0, n):
        off_hint = hint_witness("child_claim_index")
        assert log(off_hint) < log(last_g * GEN)  # precondition as in the raw loops
        region[off_hint] = marks * (GEN ** j)
        entry = entries_ptr * (off_hint ** CLAIM_CELLS)
        for c in unroll(0, CLAIM_CELLS):
            blk[CLAIM_CELLS * j + c] = entry[GEN ** c]
    return


def child_claim_list_digest(entries_ptr, region, base, limit_g, n_g):
    # The hash of one of a child's declared claim lists, over the same claim cells the
    # child hashed (`claim_list_digest`), so the digest it rebuilds is the one the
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
            d0, d1 = child_claim_list_mono(entries_ptr, region, base, limit_g, bigs, groups, rest)
            digest[0] = d0
            digest[1] = d1
        else:
            d0, d1 = child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest)
            digest[0] = d0
            digest[1] = d1
    return digest[0], digest[1]


def child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest):
    last_g = limit_g / GEN
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    zero_state(chain)
    for xq in mul_range(1, bigs):
        st = chain * xq ** KECCAK_STATE
        nxt = st * GEN ** KECCAK_STATE
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        child_claims(entries_ptr, region, base * xq ** CLAIM_BIG, last_g, blk, CLAIM_BIG)
        keccak_cells(blk, nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    mid = chain * bigs ** KECCAK_STATE
    mid_base = base * bigs ** CLAIM_BIG
    for xq in mul_range(1, groups):
        st = mid * xq ** KECCAK_STATE
        nxt = st * GEN ** KECCAK_STATE
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        child_claims(entries_ptr, region, mid_base * xq ** CLAIM_GROUP, last_g, blk, CLAIM_GROUP)
        keccak_cells(blk, nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    last = mid * groups ** KECCAK_STATE
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_last(last, entries_ptr, region, mid_base * groups ** CLAIM_GROUP, last_g, k))
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return d0, d1


@inline
def child_claims_mono(cov, ent, mark, blk, out, n: Const):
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
        ent = ent * gap ** CLAIM_CELLS
        cov[GEN ** j] = mark
        for c in unroll(0, CLAIM_CELLS):
            blk[CLAIM_CELLS * j + c] = ent[GEN ** (CLAIM_CELLS * j + c)]
    out[0] = cov * GEN ** n
    out[1] = ent * GEN ** (CLAIM_CELLS * n)
    return


def child_claim_list_mono(entries_ptr, region, base, limit_g, bigs, groups, rest):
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
        rec = chain * xq ** MONO_REC
        nxt = rec * GEN ** MONO_REC
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        walk = StackBuf(2)
        child_claims_mono(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], base, blk, walk, CLAIM_BIG)
        nxt[GEN ** KECCAK_STATE] = walk[0]
        nxt[GEN ** (KECCAK_STATE + 1)] = walk[1]
        keccak_cells(blk, nxt[0:KECCAK_STATE], state=rec[0:KECCAK_STATE], final=0)
    mid = chain * bigs ** MONO_REC
    for xq in mul_range(1, groups):
        rec = mid * xq ** MONO_REC
        nxt = rec * GEN ** MONO_REC
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        walk = StackBuf(2)
        child_claims_mono(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], base, blk, walk, CLAIM_GROUP)
        nxt[GEN ** KECCAK_STATE] = walk[0]
        nxt[GEN ** (KECCAK_STATE + 1)] = walk[1]
        keccak_cells(blk, nxt[0:KECCAK_STATE], state=rec[0:KECCAK_STATE], final=0)
    last = mid * groups ** MONO_REC
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_mono_last(last, region, base, limit_g, k))
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return d0, d1


def child_claim_list_mono_last(rec, region, mark, limit_g, k: Const):
    digest = StackBuf(2)
    if const(k == 0):
        keccak_cells([0], digest, state=rec[0:KECCAK_STATE], len=0)
        cov_end = rec[GEN ** KECCAK_STATE]
    else:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        walk = StackBuf(2)
        child_claims_mono(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], mark, blk, walk, k)
        keccak_cells(blk[0:CLAIM_CELLS * k], digest, state=rec[0:KECCAK_STATE])
        cov_end = walk[0]
    # The offset after the last claim is at most the region's size.
    assert log(cov_end / region) < log(limit_g * GEN)
    return digest[0], digest[1]


def child_claim_list_last(state, entries_ptr, region, marks, last_g, k: Const):
    digest = StackBuf(2)
    if const(k == 0):
        keccak_cells([0], digest, state=state[0:KECCAK_STATE], len=0)
    else:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        child_claims(entries_ptr, region, marks, last_g, blk, k)
        keccak_cells(blk[0:CLAIM_CELLS * k], digest, state=state[0:KECCAK_STATE])
    return digest[0], digest[1]



# ================================ LeanDA ===============================
# Hash the encoded rows and build the membership vector from the challenge, then check
# their inner products. The external verifier derives the challenge from the root;
# recursion preserves both.


def da_verify(byte_bits):
    # Returns the commitment H(tree root, n), two cells, and the membership challenge, one.
    # The matrix always has DA_MAX_ROWS rows: a padding row's root is a constant, which
    # the gap loop writes without hashing anything.
    n_blob_g = hint_witness("da_n_blobs")
    gap_g = da_padding(n_blob_g)

    # The challenge, hashed below as its two lanes and two zero ones.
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
    keccak([r0, r1], [byte_bits[n_blob_g], 0], commitment)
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
    # A symbol is a word of E, so the hash and the inner product read the hinted cell as is.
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
    # leanSPHINCS signatures and n_children sub-proofs OF THIS SAME BYTECODE. A claim of
    # either scheme is a pubkey and the message it signed, and each signature is
    # verified against the claim in its own coverage slot; a leanXMSS signature carries
    # its own leaf index. It publishes at most one DA digest: that of the blob matrix it
    # checks, or one of its children's, or none.
    #
    # The declared lists are what the node publishes; the duplicate slots absorb claims a
    # child covers that the set does not declare. The coverage table is one region
    # per scheme, each its declared claims then its own duplicates:
    #
    #   [leanXMSS: declared | dup][leanSPHINCS: declared | dup]
    #
    # so one range check per write keeps each writer inside its own region: that is
    # what makes the statement's split mean which scheme verified which claim. A
    # slot is CLAIM_CELLS cells, the digest of a message and the pubkey that signed it.
    meta = StackBuf(8)
    hint_witness(meta, "meta")  # every count in the exponent
    n_lx_g = meta[0]
    n_xdup_g = meta[1]
    n_raw_x_g = meta[2]
    n_lean_sphincs_g = meta[3]
    n_sdup_g = meta[4]
    n_raw_s_g = meta[5]
    n_children_g = meta[6]
    n_direct_da_g = meta[7]
    assert_gpow(n_lx_g)
    assert_gpow(n_xdup_g)
    assert_gpow(n_raw_x_g)
    assert_gpow(n_lean_sphincs_g)
    assert_gpow(n_sdup_g)
    assert_gpow(n_raw_s_g)
    assert log(n_children_g) < MAX_RECURSIONS + 1
    assert log(n_direct_da_g) < 2
    lx_slots_g = n_lx_g * n_xdup_g
    lean_sphincs_slots_g = n_lean_sphincs_g * n_sdup_g
    # The sum of both regions bounds the coverage indices, so it is what has to be a
    # memory address: its log is then below 2^30 and the runtime bounds below mean
    # what they say. An honest node holds its coverage table in memory, so it fits.
    n_total_g = lx_slots_g * lean_sphincs_slots_g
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
    da_digests_size = (n_children_g * GEN) ** 2
    child_pi_size = n_children_g * n_children_g
    child_fresh_size = n_children_g ** DEFER_SIZE
    child_carried_size = n_children_g ** DEFER_STMT_CELLS
    written_size = n_children_g * GEN

    # ---- the claim lists ----
    g_squares = exponent_tables()

    # One table per scheme: its declared list (strictly sorted, checked by the outer
    # verifier, which holds it) followed by its own duplicate slots. The coverage
    # indices below run over one space: leanXMSS, then leanSPHINCS.
    #
    # Each list's digest is a plain hash of its claims, CLAIM_CELLS cells a claim, its padding
    # binding its length; the statement carries the two digests side by side.
    lx_table = HeapBuf(lx_table_size)
    lean_sphincs_table = HeapBuf(lean_sphincs_table_size)
    # byte_bits[g^v] = v, read at a hinted byte's exponent (sp_from_bytes, da_verify).
    byte_bits = HeapBuf(SP_BYTE_VALUES)
    for v in unroll(0, SP_BYTE_VALUES):
        byte_bits[GEN ** v] = v
    xd_0, xd_1 = claim_list_digest(lx_table, n_lx_g)
    sd_0, sd_1 = claim_list_digest(lean_sphincs_table, n_lean_sphincs_g)
    # The duplicate slots ride the same tables but outside the hashed prefixes.
    for xd in mul_range(1, n_xdup_g):
        dup = lx_table * ((n_lx_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    for xd in mul_range(1, n_sdup_g):
        dup = lean_sphincs_table * ((n_lean_sphincs_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")

    # ---- coverage ----
    # Every one of the n_total slots is written exactly once: write-once memory
    # rejects a second write (each writer's marks lie in its own range of counts, and a
    # gap-walked child list never revisits a slot, so two writes to one slot disagree),
    # and the count below rejects a missed one. So every
    # declared claim is covered by a direct check of its own kind or by a verified
    # child. Each writer is confined to its own region.
    cover = HeapBuf(n_total_g)
    sp_cover = cover * lx_slots_g  # the leanSPHINCS region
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
        verify_sig_lean_sphincs(lean_sphincs_table * (off_hint ** CLAIM_CELLS), byte_bits)

    # ---- data availability ----
    # One DA digest per child, read off its statement below, then the node's own:
    # H(root, challenge) of its blob matrix, or zeros without blobs.
    da_digests = HeapBuf(da_digests_size)
    own_da = da_digests * n_children_g ** 2
    if n_direct_da_g == GEN:
        root_0, root_1, z = da_verify(byte_bits)
        keccak([root_0, root_1], [z, 0], own_da[0:2])
    else:
        own_da[1] = 0
        own_da[GEN] = 0

    # ---- children ----
    child_pi = HeapBuf(child_pi_size)
    child_fresh = HeapBuf(child_fresh_size)
    child_carried = HeapBuf(child_carried_size)
    written = HeapBuf(written_size)  # loop-carried write count, one per child
    written[GEN ** 0] = n_raw_x_g * n_raw_s_g
    for xc in mul_range(1, n_children_g):
        base = written[xc]
        # The child's two list lengths, then its two lists, rebuilt from THIS node's
        # tables through hinted indices: everything hinted there is pinned by the
        # list digests, which the child's statement carries, so a lie about any of it
        # changes the public input its proof has to satisfy.
        child_meta = StackBuf(2)
        hint_witness(child_meta, "child_meta")  # n_lean_xmss, n_lean_sphincs
        nsub_x_g = child_meta[0]
        nsub_s_g = child_meta[1]
        assert_gpow(nsub_x_g)
        assert_gpow(nsub_s_g)
        nsub_g = nsub_x_g * nsub_s_g
        cx_0, cx_1 = child_claim_list_digest(lx_table, cover, base, lx_slots_g, nsub_x_g)
        cs_0, cs_1 = child_claim_list_digest(lean_sphincs_table, sp_cover, base * nsub_x_g, lean_sphincs_slots_g, nsub_s_g)
        carried = child_carried * xc ** DEFER_STMT_CELLS
        hint_witness(carried[0:DEFER_STMT_CELLS], "child_defer")
        child_da = da_digests * xc ** 2
        hint_witness(child_da[0:2], "child_da")
        pi_0, pi_1 = statement_digest(iv_0, iv_1, cx_0, cx_1, cs_0, cs_1, child_da[1], child_da[GEN], carried)
        pi = xc * xc
        child_pi[pi] = pi_0
        child_pi[pi * GEN] = pi_1
        verify_sub(pi_0, pi_1, iv_0, iv_1, g_squares, child_fresh * xc ** DEFER_SIZE)
        written[xc * GEN] = base * nsub_g
    assert written[n_children_g] == n_total_g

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
        aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt, g_squares * GEN ** WIN_TAB_AT)

    own_0, own_1 = statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, da[1], da[GEN], defer_stmt)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == own_0
    assert GEN[1] == own_1
    return


def aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt, tabs):
    # Every child contributes two claims on the stacked bytecode: the one IT
    # deferred (carried in its statement) and the fresh one raised by verifying its
    # proof. A fresh transcript binds all of them, samples the batching
    # coefficient, and one sumcheck reduces the lot to one claim, which is what the
    # node then defers in its own statement.
    bc_msgs = HeapBuf(BC_LAM_WORDS + BC_ROUND_WORDS * BYTECODE_VARS)  # the batching challenge's nonce, then a round's words
    hint_witness(bc_msgs[0:BC_LAM_WORDS + BC_ROUND_WORDS * BYTECODE_VARS], "bc_sumcheck_msgs")
    bytecode_star = hint_witness("bc_star_hint")

    # ---- one transcript over every child's statement and both its claim sets ----
    # The count, padded to a full rate, then each child's words, padded likewise: a
    # child starts by permuting the full rate the previous one left waiting, which
    # every record carries (PEND_SLOTS) beside its capacity.
    fresh_row = HeapBuf(n_children_g)
    carried_row = HeapBuf(n_children_g)
    seed = [AGG_SEED_0, AGG_SEED_1, AGG_SEED_2, AGG_SEED_3, AGG_SEED_4]
    rate = StackBuf(8)
    fs_pack(rate, 0, n_children_g, DS_OBSERVE)
    for j in unroll(1, 4):
        fs_pack(rate, j, 0, DS_OBSERVE)
    absorb = HeapBuf((n_children_g * GEN) ** PEND_SLOTS)
    for j in unroll(0, FS_CELLS):
        absorb[GEN ** j] = seed[j]
    for j in unroll(0, 8):
        absorb[GEN ** (FS_CELLS + j)] = rate[j]
    for xc in mul_range(1, n_children_g):
        row = absorb * xc ** PEND_SLOTS
        row_cap = fs_load(row, 0, 1)
        st = fs_perm_pending(row_cap, row, FS_CELLS)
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
                fs_pack(rate, pos % 4, child_pi[pi * GEN ** pos], DS_OBSERVE)
            if const(pos // 2 != 0):
                if const((pos - 2) // DEFER_SIZE == 0):
                    fs_pack(rate, pos % 4, fresh[GEN ** (pos - 2)], DS_OBSERVE)
                if const((pos - 2) // DEFER_SIZE != 0):
                    if const((pos - 2 - DEFER_SIZE) // DEFER_STMT_CELLS == 0):
                        fs_pack(rate, pos % 4, carried[GEN ** (pos - 2 - DEFER_SIZE)], DS_OBSERVE)
                    if const((pos - 2 - DEFER_SIZE) // DEFER_STMT_CELLS != 0):
                        fs_pack(rate, pos % 4, 0, DS_OBSERVE)
        nxt = row * GEN ** PEND_SLOTS
        fs_store(nxt, 0, 1, st)
        for j in unroll(0, 8):
            nxt[GEN ** (FS_CELLS + j)] = rate[j]
    absorbed = absorb * n_children_g ** PEND_SLOTS

    # ---- the batching sumcheck (BYTECODE_VARS variables, 2 claims per child) ----
    # One challenge lam, after a grind whose nonce follows the last full rate: child i's fresh
    # claim takes lam^(2i), its carried one lam^(2i+1). Fresh and carried share one
    # layout (point, then value), so the two differ only in which buffer they come
    # from. Each record holds the child's power of lam^2, then the running value.
    absorbed_cap = fs_load(absorbed, 0, 1)
    full = fs_perm_pending(absorbed_cap, absorbed, FS_CELLS)
    if const(BATCH_LAM_GRIND_BITS == 0):
        st = full
    else:
        nonce_rate = StackBuf(8)
        st = fs_absorb_nonce(full, nonce_rate, 0, bc_msgs[GEN ** 0])
        grind_check(st[1], tabs, BATCH_LAM_GRIND_BITS)
    lam = st[0]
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
    fs0, fs1, fs2, fs3, fs4, bc_running = batch_sumcheck(st[8], st[9], st[10], st[11], st[12], bc_msgs * GEN ** BC_LAM_WORDS, bc_running, bc_point, tabs, BYTECODE_VARS)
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
