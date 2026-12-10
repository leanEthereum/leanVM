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
# smuggled through the data lanes. A sponge travels as one cell, its state's token.
DS_OBSERVE = 1
DS_POW_NONCE = 4

# ----------------------------------------------------------- loop-carried chains
# A loop whose state is several fields keeps ONE heap run of N cells per iteration,
# so a step is one pointer multiply rather than one per field.
PAIR_SLOTS = 2  # a two-field chain
# A record's Fiat-Shamir sponge is its token, at field *_FS, one cell.
# A sponge with a full rate waiting: its token, then those eight rate cells.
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

# ------------------------------------------------------------- the six tables
# The table sumcheck's batch carries EVERY column of a table, because its bus forms
# read the flushed ones and its constraint the rest; TABLE_COLS_CAP caps the
# evaluation frame. The prover sends N_TABLE_EVALS[t] of them, of local columns
# EVAL_COL[TABLE_COL_BASE[t]..]: all but KECCAK's index, which the guest evaluates.
# ETA_OFFSET[t] starts table t's disjoint range of zc_xi
# powers; the bus forms take ETA_FORM_BASE + tree, the SAME N_GKR_TREES powers for
# every table, and that sharing is what makes the batch's target derivable from the
# trees' leaf claims. FLOORS[t] is the table's least log height (the Keccak reduction
# is sized for at least one block of 2^9 steps).
TABLE_JUMP = 4
TABLE_KECCAK = 5
N_TABLES = N_TABLES_PLACEHOLDER
FLOORS = FLOORS_PLACEHOLDER
N_TABLE_EVALS = N_TABLE_EVALS_PLACEHOLDER
TABLE_COL_BASE = TABLE_COL_BASE_PLACEHOLDER  # a table's first evaluation among all of them
EVAL_COL = EVAL_COL_PLACEHOLDER
N_COL_EVALS = N_COL_EVALS_PLACEHOLDER
TABLE_COLS_CAP = TABLE_COLS_CAP_PLACEHOLDER
ETA_OFFSET = ETA_OFFSET_PLACEHOLDER
ETA_FORM_BASE = ETA_FORM_BASE_PLACEHOLDER
N_ETA_POWS = N_ETA_POWS_PLACEHOLDER
# KECCAK's input words from local column KECCAK_INW_COL on, its flags first (flag k is bit k of the flag word); its
# input lanes from KECCAK_IN_COL and the previous row's words from KECCAK_PREV_COL (its lanes, then the piece), whose
# capacity lanes an identity ties; its row index g^row at KECCAK_IDX_COL.
KECCAK_INW_COL = KECCAK_INW_COL_PLACEHOLDER
KECCAK_FLAG_CONT_EVEN = KECCAK_FLAG_CONT_EVEN_PLACEHOLDER
KECCAK_FLAG_CONT_ODD = KECCAK_FLAG_CONT_ODD_PLACEHOLDER
KECCAK_FLAG_NODE_L = KECCAK_FLAG_NODE_L_PLACEHOLDER
KECCAK_IW_LO16_7 = KECCAK_IW_LO16_7_PLACEHOLDER
KECCAK_IN_COL = KECCAK_IN_COL_PLACEHOLDER
KECCAK_PREV_COL = KECCAK_PREV_COL_PLACEHOLDER
KECCAK_IDX_COL = KECCAK_IDX_COL_PLACEHOLDER
KECCAK_RATE_LANES = KECCAK_RATE_LANES_PLACEHOLDER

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
# The shift sumcheck (verify_shift): its word challenge's variables, where the input words' and the previous words'
# weights start, and each previous word's output word. A round's record is a sumcheck round's (ROUND_*), then the eq,
# below and successor multilinears at chi so far.
SHIFT_WORD_BITS = SHIFT_WORD_BITS_PLACEHOLDER
SHIFT_INPUT_BASE = SHIFT_INPUT_BASE_PLACEHOLDER
SHIFT_PREV_BASE = SHIFT_PREV_BASE_PLACEHOLDER
KECCAK_PREV_WORDS = KECCAK_PREV_WORDS_PLACEHOLDER
KECCAK_N_PREV = KECCAK_N_PREV_PLACEHOLDER
SHIFT_LOW_BITS = SHIFT_WORD_BITS - 2  # the word index's challenges in its eq table, the top two weighing quarters
SHIFT_QUARTER = 2 ** SHIFT_LOW_BITS
SHIFT_LOW_OFF = 2 ** SHIFT_LOW_BITS - 2
SHIFT_EQ = ROUND_SLOTS
SHIFT_BELOW = SHIFT_EQ + 1
SHIFT_NEXT = SHIFT_BELOW + 1
SHIFT_SLOTS = SHIFT_NEXT + 1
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
# (its segment and lane), its s and its beta.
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
KECCAK_SEG_GRIND_BITS = KECCAK_SEG_GRIND_BITS_PLACEHOLDER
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
# A KECCAK virtual column's claim is POINT_BUF_KECCAK_OUT: never opened, they (the output words, the previous row's
# words, the input words), from KECCAK_OUT_POOL on, go to the shift sumcheck (`verify_shift`).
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
# leanXMSS and leanSPHINCS claim-list digests and the DA one), then the deferred
# cells. No domain tag: every field has a fixed width, and the IV leads, binding
# this bytecode and the proof system's version.
STMT_HEADER = STMT_HEADER_PLACEHOLDER
STMT_DEFER_OFF = STMT_HEADER
STMT_CELLS = STMT_DEFER_OFF + DEFER_STMT_CELLS

# ------------------------------------------------------------------ the hash
# Every hash is Keccak-256 (primitives::hash::hash): a block is 136 bytes, eight and a
# half cells, one KECCAK, a block after the first continuing the state its predecessor
# left through the token that row wrote, and the last output's first two cells are the
# digest. A hash of runtime length carries its token through a heap run between loop
# frames, KECCAK_STATE cells a step, a continued output's run, of which a frame writes the
# token alone (`claim_list_chain`).
KECCAK_STATE = KECCAK_STATE_PLACEHOLDER
# A continued output's token, its last cell: a carried sponge.
FS_TOKEN = KECCAK_STATE - 1
# Claims a declared claim list absorbs a loop frame: 34 cells, two block pairs. The
# list's bulk goes CLAIM_BIG claims a frame, BIG_GROUPS of those groups, so that the
# sponge state's trip through the heap is paid once per CLAIM_BIG claims; the rest
# CLAIM_GROUP a frame, then a `match` on the last group's count.
CLAIM_GROUP = CLAIM_GROUP_PLACEHOLDER
BIG_GROUPS = BIG_GROUPS_PLACEHOLDER
# A claim's cells in a list: the Keccak-256 of its CLAIM_INPUT cells (`verify_lean_xmss`, `verify_lean_sphincs`).
CLAIM_CELLS = CLAIM_CELLS_PLACEHOLDER
CLAIM_BIG = CLAIM_GROUP * BIG_GROUPS
# A child list's walk record: the sponge state, then a coverage slot and a table entry.
MONO_REC = KECCAK_STATE + 2

# --------------------------------------------------------- WOTS+C (host-supplied)
# leanXMSS's one-time keys: V chains of CHAIN_LENGTH positions, whose digits are dispatched DIGIT_GROUP at a time, a
# byte of the digest. A digest's first cell holds CELL_GROUPS of them.
W = W_PLACEHOLDER
V = V_PLACEHOLDER
CHAIN_LENGTH = 2 ** W
CHAIN_STEPS = CHAIN_LENGTH - 1
DIGIT_GROUP = DIGIT_GROUP_PLACEHOLDER
DIGIT_GROUPS = CHAIN_LENGTH ** DIGIT_GROUP
CELL_GROUPS = 128 // (W * DIGIT_GROUP)
# The digit sum of group k, at k.
DIGIT_SUMS = DIGIT_SUMS_PLACEHOLDER
# A claim of either scheme is the Keccak-256 of its CLAIM_INPUT hash-ready cells: QP0, QP1, then six cells of the
# message digest's padded block, R's two bytes in the first zero: leanXMSS's lanes 2 to 7 and 10 to 15, its leaf
# index zero, leanSPHINCS's lanes 2 to 7 and 12 to 16.
CLAIM_INPUT = CLAIM_INPUT_PLACEHOLDER
# leanXMSS's one-time public key's packed stream, WOTS_BLOCKS blocks: grid cells 3 to WOTS_STREAM + 2 (cell m lanes
# 2m - 1 and 2m), cell m at m - 3.
WOTS_STREAM = WOTS_STREAM_PLACEHOLDER
WOTS_BLOCKS = WOTS_BLOCKS_PLACEHOLDER
# The padding past a chain step's value (lane 7) and a node's children (lane 9), and lane 16's closing byte.
PAD_CHAIN = 2 ** 16
PAD_NODE = 2 ** 32
PAD_LAST = 2 ** 127

# ----------------------------------------------------- leanXMSS (host-supplied)
# One tree of height LX_HEIGHT over keys of V chains, one per digit of the digest, which is a codeword when they sum to
# LX_TARGET_SUM. A value is 18 bytes, packed: every hash input is P | ADRSc | values, a KECCAK row's lanes in the odd
# layout (`keccak_row`), P in the claim's cells QP0 = (0, P[0..8]) and QP1 = (P[8..16], P[16..18]).
LX_TARGET_SUM = LX_TARGET_SUM_PLACEHOLDER
LX_HEIGHT = LX_HEIGHT_PLACEHOLDER
# The path is dispatched LX_WINDOW index bits at a time (`lx_window`).
LX_WINDOW = LX_WINDOW_PLACEHOLDER
LX_WINDOWS = LX_HEIGHT // LX_WINDOW
LX_WINDOW_ARMS = 2 ** LX_WINDOW
# FRAME's lanes 8 and 9 of the digest input, one cell.
LX_FRAME = LX_FRAME_PLACEHOLDER
# A node's lane 3, type TREE at its byte 3, and the leaf's type WOTS_PK as the big-endian word reads it.
LX_NODE_TYPE = LX_NODE_TYPE_PLACEHOLDER
LX_LEAF_TYPE = LX_LEAF_TYPE_PLACEHOLDER

# -------------------------------------------------- leanSPHINCS (host-supplied)
# The scheme's own letters, prefixed SP_: under each bottom leaf a FORS instance of SP_FORS_TREES trees of height
# SP_FORS_HEIGHT, and above them three layers of trees over WOTS+C keys of SP_V chains of SP_CHAIN_STEPS steps, of
# heights 5, 5 and 18 from the bottom. Every hash input is P | ADRSc | values, packed as leanXMSS's: P in the claim's
# cells QP0 and QP1, the layer at QP1's bit 80, the address's lane 3 read big endian (`kp`), x^32 (x^8 tree + type) +
# keypair, from a cell holding the key's tree at bit 40 and its leaf, plus the type's SP_*_TYPE, and lane 4 the
# immediate or a node's window cell under a shift. A claim's CLAIM_INPUT cells hold its digest's block but for FRAME's
# lanes 8 to 11.
SP_TARGET_SUM = SP_TARGET_SUM_PLACEHOLDER
SP_V = SP_V_PLACEHOLDER
SP_CHAIN_STEPS = SP_CHAIN_STEPS_PLACEHOLDER
# A codeword's digits are dispatched a byte, two digits, at a time: SP_GROUPS bytes, the encoding's first cell holding
# SP_CELL_GROUPS of them.
SP_GROUPS = SP_V // 2
SP_CELL_GROUPS = 16
SP_FORS_TREES = SP_FORS_TREES_PLACEHOLDER
SP_FORS_HEIGHT = SP_FORS_HEIGHT_PLACEHOLDER
# A FORS leaf index is dispatched SP_FORS_HALF bits at a time, the low half first.
SP_FORS_HALF = SP_FORS_HEIGHT // 2
SP_FORS_ARMS = 2 ** SP_FORS_HALF
SP_FRAME_0 = SP_FRAME_0_PLACEHOLDER
SP_FRAME_1 = SP_FRAME_1_PLACEHOLDER
SP_PK_TYPE = SP_PK_TYPE_PLACEHOLDER
SP_TREE_TYPE = SP_TREE_TYPE_PLACEHOLDER
SP_FORS_TYPE = SP_FORS_TYPE_PLACEHOLDER
SP_ROOTS_TYPE = SP_ROOTS_TYPE_PLACEHOLDER
SP_ENC_TYPE = SP_ENC_TYPE_PLACEHOLDER
# The encoding's padding past its counter, lane 7's byte 6.
SP_ENC_PAD = 2 ** 48
# The one-time public key's input, SP_WOTS_BLOCKS blocks: grid cells 3 to SP_WOTS_STREAM + 2 hold the chain ends, the
# last one's high limb the padding's first byte; the last block's other cells are padding alone.
SP_WOTS_STREAM = SP_WOTS_STREAM_PLACEHOLDER
SP_WOTS_BLOCKS = SP_WOTS_BLOCKS_PLACEHOLDER
# The FORS key's input: grid cells 3 to SP_ROOTS + 2 of its three blocks hold the roots, the rest of the last block is
# padding alone.
SP_ROOTS = SP_ROOTS_PLACEHOLDER
SP_CELL_BITS = 128
# The index's hinted pieces, field values: the bottom layer's leaf, the middle layer's, the top layer's (its tree is
# the middle layer's), and the top leaf above its first window and above its second.
SP_L0 = 0
SP_L1 = 1
SP_L2 = 2
SP_H3 = 3
SP_H11 = 4

# --------------------------------------------------------------- node capacities
# The coverage table's slots, both schemes' declared claims and their duplicates, are
# bounded by the memory itself: each count is a g-power address (`assert_gpow`), so its
# log is below the announced memory size, at most 2^30, and sums of a few never wrap.
# MAX_RECURSIONS is the arity of an aggregation tree.
MAX_RECURSIONS = MAX_RECURSIONS_PLACEHOLDER


# ---------------------------------- LeanDA ------------------------------------------
# The blob count, as the commitment hashes it: read off a table of the SP_BYTE_VALUES bytes at its exponent (`da_verify`).
SP_BYTE_VALUES = 256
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
# A duplex sponge over Keccak-f (fiat_shamir::FiatShamirState). The
# sponge is the token of its last permutation, the last of the KECCAK_STATE cells it
# writes, which the next permutation continues: between functions and loop frames that
# cell is all that travels, `fs0`. Scalars absorbed since wait in an eight-cell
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
    # The permutation taking the k waiting scalars, added to the rate.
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
    keccak([rec[GEN ** at], rec[GEN ** (at + 1)]], [rec[GEN ** (at + 2)], rec[GEN ** (at + 3)]], nxt, tail=[rec[GEN ** (at + 4)], rec[GEN ** (at + 5)], rec[GEN ** (at + 6)], rec[GEN ** (at + 7)]], state=cap)
    return nxt


@inline
def fs_load(rec, field: Const, stride: Const):
    # A record's carried sponge: its token, at `field`.
    sp = rec[GEN ** (field * stride)]
    return sp


@inline
def fs_store(rec, field: Const, stride: Const, sp):
    # Store the token of permutation output `sp` as fs_load reads it.
    rec[GEN ** (field * stride)] = sp[FS_TOKEN]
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


def batch_sumcheck(fs0, msgs, running, point, tabs, n_rounds: Const):
    # The rounds of a claim-batching sumcheck: two hinted values per round
    # (g(1) and g(inf)) and the degree-two round's nonce, if any, the split fixing the
    # third against the running claim, and the challenges collected into `point`.
    sp = fs0
    for rd in unroll(0, n_rounds):
        rate = StackBuf(8)
        msg_g1, c = fs_next(rate, 0, msgs * GEN ** (BC_ROUND_WORDS * rd))
        msg_ginf, c = fs_next(rate, 1, c)
        sp, rv, c = fs_grind_squeeze(sp, rate, 2, c, tabs, ROUND2_GRIND_BITS)
        point[GEN ** rd] = rv
        g_zero = running + msg_g1
        c_one = g_zero + msg_g1 + msg_ginf
        running = (msg_ginf * rv + c_one) * rv + g_zero  # fold the degree-2 round at rv
    return sp[FS_TOKEN], running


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
def opening_round(fs0, cursor, claim, tabs, alphas, coefs):
    # One fold round: the four scalars [u0, w, c0, c1], grind, then alpha, beta. The
    # row folds read alpha, beta at coefs[0..2]; alpha is also the point's coordinate.
    sp = fs0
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
    return sp[FS_TOKEN], cursor, out


def opening_message(fs0, cursor, out, n: Const, nonce: Const):
    # n stream words into out, then, with `nonce`, a grinding nonce, then the
    # permutation the next challenge comes from. Returns that output's first cell (the
    # challenge), its second (where the proof of work is), its token and the cursor.
    sp = fs0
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
    return sp[0], sp[1], sp[FS_TOKEN], cursor


def squeeze_point_from(fs0, first, point, n: Const):
    # n challenges whose first, `first`, a permutation already drew, the sponge its
    # token: the other n - 1 are fresh squeezes.
    point[GEN ** 0] = first
    sp = fs0
    if const(n // 2 == 0):
        out = fs0
    else:
        no_rate = StackBuf(8)
        for x in unroll(1, n):
            sp, r = squeeze(sp, no_rate, 0)
            point[GEN ** x] = r
        out = sp[FS_TOKEN]
    return out


def opening_tail_round(fs0, cursor, claim, tabs):
    # One round of the closing sumcheck: h(0) + h(1) == claim fixes h's linear
    # coefficient, so c0 and c2 are sent and h(r) = c0 + r (claim + (1 + r) c2). Then
    # the round's grind.
    sp = fs0
    rate = StackBuf(8)
    c0, cursor = fs_next(rate, 0, cursor)
    c2, cursor = fs_next(rate, 1, cursor)
    sp, r, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, ROUND2_GRIND_BITS)
    return sp[FS_TOKEN], cursor, c0 + r * (claim + (1 + r) * c2), r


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


def level_positions(word0, fs0, queries, tabs, squeezes_g, depth: Const, cap_depth: Const):
    # A level's query positions, FIELD_BITS // depth a word: the first word, word0, drawn
    # by the query nonce's permutation, the rest one squeeze each. Row k of sqz is the
    # token of the permutation that drew word k - 1; returns the last one. The count of
    # squeezes, squeezes_g = g^count, is runtime, so levels of one path shape share this code.
    sqz = HeapBuf(squeezes_g * GEN)
    sqz[GEN] = fs0
    decode_query_windows(word0, queries, tabs, depth, cap_depth)
    for xs in mul_range(GEN, squeezes_g):
        row = sqz * xs
        row_cap = fs_load(row, 0, 1)
        no_rate = StackBuf(8)
        row_sp, packed_word = squeeze(row_cap, no_rate, 0)
        fs_store(row * GEN, 0, 1, row_sp)
        query_ptr = xs ** (FIELD_BITS // depth)
        decode_query_windows(packed_word, queries * query_ptr, tabs, depth, cap_depth)
    sp = fs_load(sqz * squeezes_g, 0, 1)
    return sp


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


def open_stacked(m_idx: Const, rate_sel, fs0, target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares):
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
            fs0, cursor, claim = opening_round(fs0, cursor, claim, tabs, fold_challenges * GEN ** (folds_off + j), round_coefs * GEN ** (2 * (folds_off + j)))

        if const(lvl == last):
            word0, pow0, fs0, cursor = opening_message(fs0, cursor, final_msg, const(yr_len + folds), 1)
        else:
            # The next level's root and this level's high part, then the OOD nonce,
            # whose permutation draws the OOD point's first coordinate, then its value
            # and the query nonce.
            sent = HeapBuf(GEN ** (2 + folds))
            z_first, pow_ood, fs0, cursor = opening_message(fs0, cursor, sent, 2 + folds, 1)
            grind_check(pow_ood, tabs, OOD_GRIND_BITS)
            level_roots[GEN ** (2 * lvl + 2)] = sent[GEN ** 0]
            level_roots[GEN ** (2 * lvl + 3)] = sent[GEN ** 1]
            ood_row = ood_z * GEN ** ((lvl + 1) * LIG_LOG_MSG_COLS_CAP)
            fs0 = squeeze_point_from(fs0, z_first, ood_row, mu)
            sp = fs0
            rate = StackBuf(8)
            ood_y, cursor = fs_next(rate, 0, cursor)
            sp = fs_absorb_nonce(sp, rate, 1, cursor[GEN ** 0])
            cursor = cursor * GEN
            word0 = sp[0]
            pow0 = sp[1]
            fs0 = sp[FS_TOKEN]
        # The nonce, a raw transport word, is bound by its DS_POW_NONCE absorb above;
        # its permutation draws the first query word, word0.
        grind_check(pow0, tabs, QUERY_GRIND_BITS)
        fs0 = match(log(rate_sel), range(0, LIG_N_RATES), lambda r: level_positions(word0, fs0, lvl_queries, tabs, squeezes_g, LIG_TREE_DEPTH[ml + r * LIG_RATE_STRIDE], LIG_CAP_DEPTH[ml + r * LIG_RATE_STRIDE]))
        if const(lvl != last):
            # The level's batching challenge, the query message's last squeeze.
            sp = fs0
            no_rate = StackBuf(8)
            sp, lam = squeeze(sp, no_rate, 0)
            lam_inv = 1 / (lam + is_zero(lam))  # any value at lam = 0, which scales every use
            fs0 = sp[FS_TOKEN]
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
        fs0, cursor, claim, tail_c = opening_tail_round(fs0, cursor, claim, tabs)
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


def verify_bus_gkr(fs0, cursor, g_bus_mu, zeta, tabs, stream):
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
    sp = fs0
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


def verify_tables(fs0, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, claim_pool, chi, idxc_tab, gkr_leaves, tabs, bc_point, stream):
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
    sp = fs0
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
    bfs0 = sp[FS_TOKEN]
    for x in unroll(1, N_TUPLE_BITS):
        bfs0, cursor, bc_claim, bc_r = opening_tail_round(bfs0, cursor, bc_claim, tabs)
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
        for pos in unroll(TABLE_COL_BASE[t], TABLE_COL_BASE[t] + N_TABLE_EVALS[t]):
            if pos % 4 == 0:
                if pos != 0:
                    sp = fs_perm(sp, rate, 4)
                    rate = StackBuf(8)
            e, cursor = fs_next(rate, pos % 4, cursor)
            col_evals[EVAL_COL[pos]] = e
            claim_idx += 1
        if t == TABLE_KECCAK:
            # The row index's MLE at the table's point, the verifier's own.
            col_evals[KECCAK_IDX_COL] = match(log(tau_g), range(0, SIZE_BITS), lambda n: index_mle(chi, n))
        # The table's AIR constraint at the final point (col_evals is indexed by
        # local column index; the formulas mirror tables.rs Table::constraint). Every
        # value relation now rides the bus as a degree-2 coordinate, so only JUMP's
        # is-nonzero indicator and KECCAK's capacity lanes and left nodes have identities of their own.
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
            # A fresh row's capacity lane is zero, a continued one's the previous row's: `in_l + (cont_e + cont_o)
            # prev_l` (verifier::layout::keccak_constraints). Then a left node's lane 7 carries its child's last two
            # bytes: `nodeL (lo16(in_7) + prev_piece)`.
            link = col_evals[KECCAK_INW_COL + KECCAK_FLAG_CONT_EVEN] + col_evals[KECCAK_INW_COL + KECCAK_FLAG_CONT_ODD]
            for l in unroll(KECCAK_RATE_LANES, KECCAK_LANES):
                lane = col_evals[KECCAK_IN_COL + l] + link * col_evals[KECCAK_PREV_COL + l]
                constraint_eval += zc_xi_pows[ETA_OFFSET[t] + l - KECCAK_RATE_LANES] * lane
            node = col_evals[KECCAK_INW_COL + KECCAK_FLAG_NODE_L] * (col_evals[KECCAK_INW_COL + KECCAK_IW_LO16_7] + col_evals[KECCAK_PREV_COL + KECCAK_LANES])
            constraint_eval += zc_xi_pows[ETA_OFFSET[t] + KECCAK_LANES - KECCAK_RATE_LANES] * node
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
    return sp[FS_TOKEN], cursor, g_zc_n, bc_value, rm, col_eval_words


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


def keccak_layer(fs0, p0, p1, cursor, y_g, step_g, rem_g, claim, out, iota, tabs, stream, first: Const):
    # One layer (verifier::keccak::verify_layer): the claim on the states after
    # a round becomes one on the states before it. A claim's position weights are
    # never written out: they are the transpose of the linear layer applied to a
    # lane table times the eq table of six slice coordinates, which is all the
    # record keeps, and what `keccak_form` evaluates them from.
    # The first layer starts with the committed outputs' value waiting in the sponge, its
    # two rate cells p0 and p1.
    sp = fs0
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
    # At a random point a pack is one field element, after a grind: the polynomial has
    # degree KECCAK_PROD_BITS - 1.
    sp, s, cursor = fs_grind_squeeze(sp, rate, (first + KECCAK_PROD_BITS + 3) % 4 + 1, cursor, tabs, KECCAK_S_GRIND_BITS)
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
        blocks = StackBuf(5)  # Q_k, Q_0 = 0 never read
        blocks[1] = z41 * z51
        blocks[2] = blocks[1] + GEN ** 16 * (z4 * z51)
        blocks[3] = blocks[2] + GEN ** 32 * (z41 * z5)
        blocks[4] = blocks[3] + GEN ** 48 * (z4 * z5)
        lanes_eq = 0
        for lane in unroll(0, KECCAK_LANES):
            lanes_eq += f_lanes[LANE_OFF + lane] * prev_lanes[GEN ** lane]
        total = lanes_eq * blocks[4]
        for lane in unroll(0, KECCAK_LANES):
            used = 0
            win = 0
            for k in unroll(0, len(KECCAK_OWIN_WORD)):
                if const(KECCAK_OWIN_LANE[k] == lane):
                    used = 1
                    if const(KECCAK_OWIN_FROM[k] == 0):
                        run = blocks[KECCAK_OWIN_END[k] // 16]
                    else:
                        run = blocks[KECCAK_OWIN_END[k] // 16] + blocks[KECCAK_OWIN_FROM[k] // 16]
                    win += (prev_lanes[GEN ** KECCAK_OWIN_WORD[k]] * KECCAK_OWIN_SCALE[k]) * run
            if const(used == 1):
                total += f_lanes[LANE_OFF + lane] * win
        weight_at_local[0] = low * total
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
    return sp[FS_TOKEN], cursor


def keccak_plain_rounds(fs0, cursor, value, point, tabs, n: Const):
    # n rounds of a degree-2 sumcheck with no equality factor, each grinding for its degree.
    sp = fs0
    for i in unroll(0, n):
        rate = StackBuf(8)
        c0, cursor = fs_next(rate, 0, cursor)
        c2, cursor = fs_next(rate, 1, cursor)
        sp, challenge, cursor = fs_grind_squeeze(sp, rate, 2, cursor, tabs, ROUND2_GRIND_BITS)
        c1 = value + c2
        point[GEN ** i] = challenge
        value = c0 + challenge * (c1 + challenge * c2)
    return sp[FS_TOKEN], cursor, value


def shift_round(rd, chi_k, rho, xk, tabs):
    # One round of the shift sumcheck (`verify_shift`), its record carried to the next: the eq and successor
    # multilinears at chi, one coordinate more.
    f, c, cl, r = opening_tail_round(rd[GEN ** ROUND_FS], rd[GEN ** ROUND_CURSOR], rd[GEN ** ROUND_CLAIM], tabs)
    nxt = rd * GEN ** SHIFT_SLOTS
    nxt[GEN ** ROUND_FS] = f
    nxt[GEN ** ROUND_CURSOR] = c
    nxt[GEN ** ROUND_CLAIM] = cl
    eq_k = r * chi_k + (1 + r) * (1 + chi_k)
    below = rd[GEN ** SHIFT_BELOW]
    nxt[GEN ** SHIFT_EQ] = rd[GEN ** SHIFT_EQ] * eq_k
    nxt[GEN ** SHIFT_BELOW] = below * r * (1 + chi_k)
    nxt[GEN ** SHIFT_NEXT] = rd[GEN ** SHIFT_NEXT] * eq_k + below * (1 + r) * chi_k
    rho[xk] = r
    return


def verify_shift(fs0, cursor, tau_g, chi, words, rho, weights, tabs):
    # The KECCAK table's claims at chi on its output words, its previous row's words and its input words (verifier
    # verify_shift): a claim on the output words and one on the input words at rho, which the Keccak reduction takes.
    # `words` are the table's column evaluations from its output words on: the output words, the previous words, the
    # input words. The prover then sends I, the input words' weighted sum at rho, which waits in the rate for
    # verify_keccak. Writes the output words' weights c into `weights`, then the input words' e from KECCAK_OUT_WORDS
    # on, and returns the sponge, the cursor, I, and X, what the output words weighed by c sum to at rho.
    sp = fs0
    no_rate = StackBuf(8)
    r_w = HeapBuf(SHIFT_WORD_BITS)
    for i in unroll(0, SHIFT_WORD_BITS):
        sp, r = squeeze(sp, no_rate, 0)
        r_w[GEN ** i] = r
    # The weight of word index i is e_i = eq(r_w, i): the eq table of the low SHIFT_LOW_BITS challenges, times the
    # top two's quarter weight, which multiplies a quarter's sum once.
    lows = StackBuf(2 ** (SHIFT_LOW_BITS + 1) - 2)
    eqtree_frame(r_w, lows, SHIFT_LOW_BITS, 2 ** SHIFT_LOW_BITS)
    r_a = r_w[GEN ** SHIFT_LOW_BITS]
    r_b = r_w[GEN ** (SHIFT_LOW_BITS + 1)]
    quarters = StackBuf(4)
    quarters[0] = (1 + r_a) * (1 + r_b)
    quarters[1] = r_a * (1 + r_b)
    quarters[2] = (1 + r_a) * r_b
    quarters[3] = r_a * r_b
    claim = 0
    for q in unroll(0, 4):
        part = 0
        used = 0
        for i in unroll(0, KECCAK_OUT_WORDS):
            if const(i // SHIFT_QUARTER == q):
                used = 1
                part += lows[SHIFT_LOW_OFF + i % SHIFT_QUARTER] * words[GEN ** i]
        for p in unroll(0, KECCAK_N_PREV):
            if const((SHIFT_PREV_BASE + p) // SHIFT_QUARTER == q):
                used = 1
                part += lows[SHIFT_LOW_OFF + (SHIFT_PREV_BASE + p) % SHIFT_QUARTER] * words[GEN ** (KECCAK_OUT_WORDS + p)]
        for v in unroll(0, KECCAK_IN_WORDS):
            if const((SHIFT_INPUT_BASE + v) // SHIFT_QUARTER == q):
                used = 1
                part += lows[SHIFT_LOW_OFF + (SHIFT_INPUT_BASE + v) % SHIFT_QUARTER] * words[GEN ** (KECCAK_OUT_WORDS + KECCAK_N_PREV + v)]
        if const(used == 1):
            claim += quarters[q] * part
    rounds = HeapBuf((tau_g * GEN) ** SHIFT_SLOTS)
    rounds[GEN ** ROUND_FS] = sp[FS_TOKEN]
    rounds[GEN ** ROUND_CURSOR] = cursor
    rounds[GEN ** ROUND_CLAIM] = claim
    rounds[GEN ** SHIFT_EQ] = 1
    rounds[GEN ** SHIFT_BELOW] = 1
    rounds[GEN ** SHIFT_NEXT] = 0
    for xk in mul_range(1, tau_g):
        shift_round(rounds * xk ** SHIFT_SLOTS, chi[xk], rho, xk, tabs)
    last = rounds * tau_g ** SHIFT_SLOTS
    rate = StackBuf(8)
    in_value, cursor = fs_next(rate, 0, last[GEN ** ROUND_CURSOR])
    # The rounds end on eq(chi, rho) (sum_w e_w out_w + I) + next(rho, chi) sum_p e_p out_(w(p)) at rho, linear in the
    # output words: c_w = eq e_w + next sum_(p : PREV_WORDS[p] = w) e_p.
    eq = last[GEN ** SHIFT_EQ]
    nxt = last[GEN ** SHIFT_NEXT]
    eq_q = StackBuf(4)
    next_q = StackBuf(4)
    for q in unroll(0, 4):
        used = 0
        for i in unroll(0, KECCAK_OUT_WORDS):
            if const(i // SHIFT_QUARTER == q):
                used = 1
        if const(used == 1):
            eq_q[q] = eq * quarters[q]
        used = 0
        for p in unroll(0, KECCAK_N_PREV):
            if const((SHIFT_PREV_BASE + p) // SHIFT_QUARTER == q):
                used = 1
        if const(used == 1):
            next_q[q] = nxt * quarters[q]
    for w in unroll(0, KECCAK_OUT_WORDS):
        c = eq_q[w // SHIFT_QUARTER] * lows[SHIFT_LOW_OFF + w % SHIFT_QUARTER]
        for p in unroll(0, KECCAK_N_PREV):
            if const(KECCAK_PREV_WORDS[p] == w):
                c += next_q[(SHIFT_PREV_BASE + p) // SHIFT_QUARTER] * lows[SHIFT_LOW_OFF + (SHIFT_PREV_BASE + p) % SHIFT_QUARTER]
        weights[GEN ** w] = c
    for v in unroll(0, KECCAK_IN_WORDS):
        weights[GEN ** (KECCAK_OUT_WORDS + v)] = quarters[(SHIFT_INPUT_BASE + v) // SHIFT_QUARTER] * lows[SHIFT_LOW_OFF + (SHIFT_INPUT_BASE + v) % SHIFT_QUARTER]
    return last[GEN ** ROUND_FS], cursor, in_value, last[GEN ** ROUND_CLAIM] + eq * in_value


def verify_keccak(fs0, cursor, tau_g, rho, weights, in_value, out_value, z_vals, slices, tabs, stream):
    # KECCAK validity (verifier::keccak::verify_keccak): a claim on every segment's output, KECCAK_DEPTH layers down
    # to the committed states, every segment at once, then one opening of them. The last segment's output is the
    # permutation's: the shift sumcheck's claim on it at rho[..tau] (`verify_shift`) weighs its words by `weights`'
    # first KECCAK_OUT_WORDS, c, and sums to out_value, and the prover sends the committed outputs' part. Its claim on
    # the input words, weighed by e from KECCAK_OUT_WORDS on and summing to in_value at rho, is opened with them. The
    # opening leaves 64 slices of q_keccak, `slices`, at the point written to `z_vals`: the step, tau coordinates,
    # then the slot.
    # tau >= FLOORS[TABLE_KECCAK] is certified, so the pack count is a real count.
    # The ring-switching map's challenges are drawn after it, by the caller, under
    # the batch grind.
    sp = fs0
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
    # The segment, after its grind: the first claim is multilinear in it. I still waits in the rate (`verify_shift`).
    pending = StackBuf(8)
    fs_pack(pending, 0, in_value, DS_OBSERVE)
    segment = point * pack_g
    sp, r, cursor = fs_grind_squeeze(sp, pending, 1, cursor, tabs, KECCAK_SEG_GRIND_BITS)
    segment[GEN ** 0] = r
    for i in unroll(1, KECCAK_SEG_LOG):
        sp, r = squeeze(sp, no_rate, 0)
        segment[GEN ** i] = r
    # The committed outputs' value waits in the sponge until the first layer's words.
    value_rate = StackBuf(8)
    committed, cursor = fs_next(value_rate, 0, cursor)
    fs0 = sp[FS_TOKEN]

    # The first claim combines the output words: instance weights eq(rho_low), position weights c on the word times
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
    segment_tree = HeapBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree(segment, segment_tree, KECCAK_SEG_LOG)
    claims[GEN ** KC_VALUE] = committed + segment_tree[GEN ** (2 ** KECCAK_SEG_LOG - 2 + KECCAK_SEGMENTS - 1)] * out_value

    for step in unroll(0, KECCAK_DEPTH):
        claim = claims * GEN ** (step * KC_SIZE)
        # iota flips known positions of lane 0, per segment a different round's.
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
            fs0, cursor = keccak_layer(fs0, value_rate[0], value_rate[1], cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, tabs, stream, 1)
        else:
            fs0, cursor = keccak_layer(fs0, 0, 0, cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, tabs, stream, 0)

    # ---- the opening: the inputs the layers leave, and at rho the committed outputs and the input words ----
    # Batched by the powers of gamma (grinding_bits(2), as beta's): one sumcheck over the step, a pack's instances
    # first, then over the slot, then the 64 slices there.
    last = claims * GEN ** (KECCAK_DEPTH * KC_SIZE)
    sp, gamma, cursor = fs_grind_squeeze(fs0, no_rate, 0, cursor, tabs, KECCAK_BETA_GRIND_BITS)
    value = last[GEN ** KC_VALUE] + gamma * (committed + gamma * in_value)
    fs0, cursor, value = keccak_plain_rounds(sp[FS_TOKEN], cursor, value, z_vals, tabs, KECCAK_PACK_LOG)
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
        round_sp, challenge, cur = fs_grind_squeeze(round_sp, rate, 2, cur, tabs, ROUND2_GRIND_BITS)
        z_pack[xt] = challenge
        challenge1 = 1 + challenge
        rd_next = rd * GEN ** OPEN_SLOTS
        rd_next[GEN ** ROUND_FS] = round_sp[FS_TOKEN]
        rd_next[GEN ** ROUND_CURSOR] = cur
        rd_next[GEN ** ROUND_CLAIM] = c0 + challenge * (rd[GEN ** ROUND_CLAIM] + challenge1 * c2)
        rd_next[GEN ** OPEN_EQ_PACK] = rd[GEN ** OPEN_EQ_PACK] * (challenge1 + last_point[xt])
        rd_next[GEN ** OPEN_EQ_INST] = rd[GEN ** OPEN_EQ_INST] * (challenge1 + point[xt])
    opened = rounds * pack_g ** OPEN_SLOTS
    slot = z_vals * tau_g
    fs0, cursor, value = keccak_plain_rounds(opened[GEN ** ROUND_FS], opened[GEN ** ROUND_CURSOR], opened[GEN ** ROUND_CLAIM], slot, tabs, QKECCAK_SLOT_LOG)
    sp = fs0
    rate = StackBuf(8)
    for z in unroll(0, BASE_FIELD_BITS):
        if z % 4 == 0:
            if z != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        w, cursor = fs_next(rate, z % 4, cursor)
        slices[GEN ** z] = w
    sp = fs_perm(sp, rate, 4)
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
    # 8 k) x^z s_z, a byte at a time by Horner (prefix[0] = 0 never read).
    prefix = StackBuf(9)
    for j in unroll(0, 8):
        byte = slices[GEN ** (8 * j + 7)]
        for u in unroll(1, 8):
            byte = byte * GEN + slices[GEN ** (8 * j + 7 - u)]
        if j == 0:
            prefix[1] = byte
        else:
            prefix[j + 1] = prefix[j] + GEN ** (8 * j) * byte
    seg_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(segment, seg_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    # The committed outputs, state m + 1 at slots KECCAK_LANES (1 + m) on: each lane's word, then the output windows.
    out_lanes = StackBuf(KECCAK_LANES)
    lane_words = 0
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS - 1):
            lane_acc += seg_tree[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * (1 + m) + lane]
        out_lanes[lane] = lane_acc
        lane_words += lane_acc * first_words[GEN ** lane]
    total = lane_words * prefix[8]
    for lane in unroll(0, KECCAK_LANES):
        used = 0
        win = 0
        for k in unroll(0, len(KECCAK_OWIN_WORD)):
            if const(KECCAK_OWIN_LANE[k] == lane):
                used = 1
                if const(KECCAK_OWIN_FROM[k] == 0):
                    run = prefix[KECCAK_OWIN_END[k] // 8]
                else:
                    run = prefix[KECCAK_OWIN_END[k] // 8] + prefix[KECCAK_OWIN_FROM[k] // 8]
                win += (first_words[GEN ** KECCAK_OWIN_WORD[k]] * KECCAK_OWIN_SCALE[k]) * run
        if const(used == 1):
            total += out_lanes[lane] * win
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
        if const(KECCAK_IWIN_FROM[g] == 0):
            run = prefix[KECCAK_IWIN_END[g] // 8]
        else:
            run = prefix[KECCAK_IWIN_END[g] // 8] + prefix[KECCAK_IWIN_FROM[g] // 8]
        inputs += (coef * KECCAK_IWIN_SCALE[g]) * run
    assert on_inputs + opened[GEN ** OPEN_EQ_INST] * gamma * (total + gamma * inputs) == value
    return sp[FS_TOKEN], cursor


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
    fs0 = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda s: squeeze_point_from(sp[FS_TOKEN], z_first, ood_z, LIG_MIN_LOG_SIZE + s))
    ood_value = HeapBuf(1)
    # The bus's grind nonce joins the value: its permutation draws the first weight.
    word0, pow_word, fs0, cursor = opening_message(fs0, cursor, ood_value, 1, 1)

    # ---- bus challenges ----
    # They fail with probability at most 2^mu / |E| (verifier::bus), so a grind of
    # BUS_GRIND_BITS[mu] comes first, mu the push side's depth: at least BUS_MIN_MU,
    # its least over executions of this bytecode. A tuple is fingerprinted linearly: slot x weighs its own
    # challenge fp_w[x] (doc sec:gp).
    bus_grind = g_bus_mu * INV_GEN ** BUS_MIN_MU
    assert log(bus_grind) < BUS_GRIND_ARMS
    done = match(log(bus_grind), range(0, BUS_GRIND_ARMS), lambda d: bus_grind_check(pow_word, tabs, d))  # a match needs a target
    sp = fs0
    no_rate = StackBuf(8)
    fp_w = HeapBuf(N_TUPLE_SLOTS)
    fp_w[GEN ** 0] = word0
    for x in unroll(1, N_TUPLE_SLOTS):
        sp, wx = squeeze(sp, no_rate, 0)
        fp_w[GEN ** x] = wx
    sp, beta = squeeze(sp, no_rate, 0)

    # ---- ONE GKR grand product: every tree batched ----
    fs0, cursor, gkr_leaves = verify_bus_gkr(sp[FS_TOKEN], cursor, g_bus_mu, zeta, tabs, stream)

    # ---- the bus leaves, the table sumcheck, and the public-input claim ----
    chi = HeapBuf(SIZE_BITS)  # chi[i] = the challenge that bound variable i
    idx_tab = HeapBuf(SIZE_BITS)  # INDEX_MLE_FACTORS[t] = 1 + g^(2^t)
    for t in unroll(0, SIZE_BITS):
        idx_tab[GEN ** t] = INDEX_MLE_FACTORS[t]
    bc_point = HeapBuf(N_TUPLE_BITS)
    fs0, cursor, g_zc_n, bc_value, rm, col_eval_words = verify_tables(fs0, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w, beta, claim_pool, chi, idx_tab, gkr_leaves, tabs, bc_point, stream)

    # ---- KECCAK validity, by GKR over the rounds ----
    tau_keccak_g = dims_g[GEN ** (TABLE_KECCAK + 1)]  # the KECCAK table's certified tau
    z_vals = HeapBuf(QKECCAK_VARS_CAP)
    slices = HeapBuf(BASE_FIELD_BITS)
    rho = HeapBuf(SIZE_BITS + KECCAK_SEG_LOG)  # then the Keccak reduction's segment
    shift_weights = HeapBuf(KECCAK_OUT_WORDS + KECCAK_IN_WORDS)
    fs0, cursor, in_value, out_value = verify_shift(fs0, cursor, tau_keccak_g, chi, col_eval_words * GEN ** (KECCAK_OUT_POOL - N_BUS_CLAIMS), rho, shift_weights, tabs)
    fs0, cursor = verify_keccak(fs0, cursor, tau_keccak_g, rho, shift_weights, in_value, out_value, z_vals, slices, tabs, stream)
    sp = fs0

    # ---- stacked mixed opening: ring-switch front + claim combination ----
    # The opening's slices were read and bound above; this block only binds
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
    target = ring_switch_target(slices, map_challenges)
    # ONE batching challenge for the whole pool: N_CLAIMS - 1 fewer Fiat-Shamir
    # hashes than a challenge per claim, and none for the values themselves,
    # `fs_next` having bound every one it read and the public-input ones deriving
    # from the seeded statement and rm, so `lam_cl` already depends on all of
    # them. Disjoint power ranges, as for the zc_xi-powers above:
    # the ring-switch claim takes lam_cl^0, the pool lam_cl^1 onward (bar the KECCAK
    # virtual columns' claims, which the shift sumcheck consumed), and the OOD claim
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
    target += lam_pow * ood_value[1]
    # One arm per size, the rate passed on. Both are transcript-bound and range-checked
    # above, so a single compiled guest dispatches independently for every inner proof
    # in a mixed-rate batch.
    sumcheck_target, point, point1, inner_total, yr_at_tail = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda m_idx: open_stacked(m_idx, rate_sel, sp[FS_TOKEN], target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares))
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


# ========================= leanXMSS signature verification ========================
# Every hash is one KECCAK row over the packed input P | ADRSc | values (`keccak_row`): P from the claim's cells QP0
# and QP1, ADRSc from a cell holding the leaf index, read through the byte-swap word (`kp`), or a node's window cell,
# read under a shift, and the immediate. A chain step or a Merkle node takes the previous row's output through its
# token and hints its other value (`free=`). The one-time public key hashes the packed stream of the chain ends, its
# grid cells hinted once (`WOTS_STREAM`): each walked chain's last step writes its end where the stream holds it (`sw`),
# and a chain at digit CHAIN_STEPS is its own end.


@inline
def wots_chain(c, k, his0, stream, toks, t: Const, i: Const, d: Const, steps: Const):
    # Chain i of `steps` steps, either scheme's, from digit d to its end: step j hashes (CHAIN, leaf, i, j) and the
    # value, the first the hinted start, each later one the previous row's output. The last writes the end at byte
    # 40 + 18 i of the stream, in grid cells m and m + 1. A step that continues writes its token at toks[t + 2 + its
    # index]: its `out` run overlaps the tokens before it, which it does not write.
    if const(d == steps):
        # No row: its hinted value is popped all the same, so every signature pops a value a chain.
        free_skip(free="wots_chain")
    if const(d != steps):
        m = (48 + 18 * i) // 16 - 3
        if const(d + 1 == steps):
            keccak_row([c[0], c[1], his0, k[0], k[2], k[0], k[0], k[1], k[3]], stream[m:m + 2], odd=1, kp=1, start=1, w0=1, w1=1, sw=i % 8, imm=const(i * 2 ** 24 + d * 2 ** 56), free="wots_chain")
        else:
            keccak_row([c[0], c[1], his0, k[0], k[2], k[0], k[0], k[1], k[3]], toks[t:t + 3], odd=1, kp=1, start=1, more=1, imm=const(i * 2 ** 24 + d * 2 ** 56), free="wots_chain")
            for j in unroll(d + 1, steps):
                u = t + j - d - 1
                if const(j + 1 == steps):
                    keccak_row([c[0], c[1], his0, k[0], k[2], k[0], k[0], k[1], k[3]], stream[m:m + 2], odd=1, kp=1, chain=1, tok=toks[u + 2:u + 3], w0=1, w1=1, sw=i % 8, imm=const(i * 2 ** 24 + j * 2 ** 56))
                else:
                    keccak_row([c[0], c[1], his0, k[0], k[2], k[0], k[0], k[1], k[3]], toks[u + 1:u + 4], odd=1, kp=1, chain=1, tok=toks[u + 2:u + 3], more=1, imm=const(i * 2 ** 24 + j * 2 ** 56))
    return


@inline
def lx_group(c, k, his0, stream, powers, product, encoded, g: Const, v: Const):
    # The four chains of byte g of the digest at the digits of its value v, most significant first, their tokens one
    # run (a chain at digit d writes 18 // (7 d + 9) of them: 2, 1, 0, 0). Folds the digits' sum into `product`, in the exponent,
    # and v into `encoded` where the digest holds byte g.
    toks = StackBuf(2 * DIGIT_GROUP + 2)
    wots_chain(c, k, his0, stream, toks, const(0), const(4 * g), const((v // 64 % 4)), CHAIN_STEPS)
    wots_chain(c, k, his0, stream, toks, const(18 // (7 * (v // 64 % 4) + 9)), const(4 * g + 1), const((v // 16 % 4)), CHAIN_STEPS)
    wots_chain(c, k, his0, stream, toks, const(18 // (7 * (v // 64 % 4) + 9) + 18 // (7 * (v // 16 % 4) + 9)), const(4 * g + 2), const((v // 4 % 4)), CHAIN_STEPS)
    wots_chain(c, k, his0, stream, toks, const(18 // (7 * (v // 64 % 4) + 9) + 18 // (7 * (v // 16 % 4) + 9) + 18 // (7 * (v // 4 % 4) + 9)), const(4 * g + 3), const((v // 1 % 4)), CHAIN_STEPS)
    return product * powers[DIGIT_SUMS[v]], encoded + const(v * 2 ** (8 * (g % CELL_GROUPS)))


@inline
def lx_nodes(c, k, cell, toks, w: Const, b: Const, top: Const):
    # The LX_WINDOW nodes of window w, whose index bits are b's: node z the parent of the previous row's output and
    # the hinted sibling, its address the window cell (TREE, x^8 his[w + 1]) read under the shift s, the immediate
    # x^(8 - s) (z x^32 + sub) leaving (TREE, 0, z, leaf >> z). Node z reads the token at toks[WOTS_BLOCKS + z]
    # and writes the next one after it, the top one the root into the claim's digest input.
    for r in unroll(0, LX_WINDOW):
        t = WOTS_BLOCKS + LX_WINDOW * w + r + 1
        if const(r + 1 == LX_WINDOW):
            if const(top == 1):
                keccak_row([c[0], c[1], cell, k[0], k[0], k[4], k[0], k[1], k[3]], c[3:5], odd=1, node_l=1 - b // 2 ** r % 2, node_r=b // 2 ** r % 2, shift=LX_WINDOW - 1 - r, imm=GEN ** (r + 1) * const((LX_WINDOW * w + r + 1) * 2 ** 32 + b // 2 ** (r + 1)), tok=toks[t:t + 1], free="lx_sib", w0=1, w1=1, sw=2)
            else:
                keccak_row([c[0], c[1], cell, k[0], k[0], k[4], k[0], k[1], k[3]], toks[t - 1:t + 2], odd=1, node_l=1 - b // 2 ** r % 2, node_r=b // 2 ** r % 2, shift=LX_WINDOW - 1 - r, imm=GEN ** (r + 1) * const((LX_WINDOW * w + r + 1) * 2 ** 32 + b // 2 ** (r + 1)), tok=toks[t:t + 1], free="lx_sib", more=1)
        else:
            keccak_row([c[0], c[1], cell, k[0], k[0], k[4], k[0], k[1], k[3]], toks[t - 1:t + 2], odd=1, node_l=1 - b // 2 ** r % 2, node_r=b // 2 ** r % 2, shift=LX_WINDOW - 1 - r, imm=GEN ** (r + 1) * const((LX_WINDOW * w + r + 1) * 2 ** 32 + b // 2 ** (r + 1)), tok=toks[t:t + 1], free="lx_sib", more=1)
    return


@inline
def lx_window(c, k, cell, toks, his, w: Const, b: Const):
    # Window w of the path (`lx_nodes`). Returns his[w] as his[w + 1] and b spell it, which the dispatch writes where
    # the hinted his[w] already is: so the index the addresses use is the one the path takes.
    lx_nodes(c, k, cell, toks, w, b, 0)
    return his[w + 1] * GEN ** LX_WINDOW + b


@inline
def lx_top_window(c, k, toks, w: Const, b: Const):
    # The top window, nothing above it: its cell is (TREE, 0) and his[w] is b alone.
    lx_nodes(c, k, LX_NODE_TYPE, toks, w, b, 1)
    return const(b)


@inline
def verify_lean_xmss(signer):
    # `signer` is one entry of the leanXMSS coverage table, the hash of the claim's hinted cells: P as QP0, QP1, then
    # the digest input's cells D1, D2, D3, M0, M1, M2, built from the key and the message. D2 and D3 hold the root,
    # which the path's top node writes, so the signature is the key's.
    c = StackBuf(CLAIM_INPUT)
    hint_witness(c, "lx_claim")
    claim = StackBuf(CLAIM_CELLS)
    claim[0] = signer[GEN ** 0]
    claim[1] = signer[GEN]
    keccak_cells(c, claim)
    # The constant message cells every arm reads: two zeros (a run), then the padding past a chain step's value, lane
    # 16's closing byte and the padding past a node's children.
    k = StackBuf(5)
    k[0] = 0
    k[1] = 0
    k[2] = PAD_CHAIN
    k[3] = PAD_LAST
    k[4] = PAD_NODE

    # The leaf index rides the signature: his[w] is `leaf_index >> (LX_WINDOW * w)`, a field's value, and each window
    # of LX_WINDOW bits is hinted again in the exponent, range checked and dispatched on by the path (`lx_window`).
    # Each arm pins his[w] to his[w + 1] and its own bits, and the top one has nothing above it, so his[0] is the
    # index the windows spell, which the chains and the leaf hash.
    his = StackBuf(LX_WINDOWS)
    hint_witness(his, "lx_index")
    windows = StackBuf(LX_WINDOWS)
    hint_witness(windows, "lx_windows")
    his0 = his[0]
    stream = StackBuf(WOTS_STREAM)
    hint_witness(stream, "lx_stream")
    # The padding's cells: lane 167's 0x01 and lane 169's 0x80, the other limb of its cell zero.
    stream[WOTS_STREAM - 2] = 1
    stream[WOTS_STREAM - 1] = 2 ** 63

    # The digest Keccak-256(R | P | root | FRAME | M | BE32(leaf)), one even row: R hinted, the claim's cells, FRAME's
    # constant and the padding's last byte, lane 16. The leaf index's bytes, most significant first, are the input's
    # bytes 118 to 121, lane 14's top two and lane 15's bottom two, the claim's last cell: byte w of the index is
    # his[w] + x^8 his[w + 1] (a window is a byte), at byte 121 - w.
    leaf_bytes = his[3] * GEN ** 48 + (his[2] + his[3] * GEN ** 8) * GEN ** 56
    leaf_bytes = leaf_bytes + Y_TOWER * (his[1] + his[2] * GEN ** 8 + (his[0] + his[1] * GEN ** 8) * GEN ** 8)
    digest = StackBuf(2)
    keccak_row([0, c[2], c[3], c[4], LX_FRAME, c[5], c[6], c[7] + leaf_bytes, 2 ** 63], digest, dig=1, w0=1, w1=1, trunc=1, free="lx_rand")

    # The codeword: its digits a byte at a time, each byte hinted in the exponent, range checked and dispatched on, the
    # arm walking its chains' remaining steps; the digits' sum must be the target, and the bytes the digest's.
    groups = StackBuf(V // DIGIT_GROUP)
    hint_witness(groups, "lx_digits")
    for g in unroll(0, V // DIGIT_GROUP):
        assert log(groups[g]) < DIGIT_GROUPS
    powers = StackBuf(DIGIT_GROUP * CHAIN_STEPS + 1)
    for s in unroll(0, DIGIT_GROUP * CHAIN_STEPS + 1):
        powers[s] = GEN ** s
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    for g in unroll(0, CELL_GROUPS):
        digit_product, encoded_lo = match(log(groups[g]), range(0, DIGIT_GROUPS), lambda v: lx_group(c, k, his0, stream, powers, digit_product, encoded_lo, g, v))
    for g in unroll(CELL_GROUPS, V // DIGIT_GROUP):
        digit_product, encoded_hi = match(log(groups[g]), range(0, DIGIT_GROUPS), lambda v: lx_group(c, k, his0, stream, powers, digit_product, encoded_hi, g, v))
    digest[0] = encoded_lo
    digest[1] = encoded_hi
    assert digit_product == GEN ** LX_TARGET_SUM

    # The one-time public key, Th(P, (WOTS_PK, leaf, 0, 0), ends): WOTS_BLOCKS rows over the stream, block b reading
    # its grid cells from (17 b + 1) // 2 in the layout of its parity, the shared half cell through the limb with no
    # lane, each continuing the one before it.
    # The tokens of the leaf's blocks and the path's nodes, one run: block b writes toks[b + 2], node z reads
    # toks[WOTS_BLOCKS + z] and writes the one after it. A row's `out` run overlaps the tokens before its own.
    toks = StackBuf(WOTS_BLOCKS + LX_HEIGHT + 1)
    keccak_row([c[0], c[1], his0 + LX_LEAF_TYPE, stream[0], stream[1], stream[2], stream[3], stream[4], stream[5]], toks[0:3], odd=1, kp=1, more=1)
    for b in unroll(1, WOTS_BLOCKS):
        m = (17 * b + 1) // 2 - 3
        keccak_row([stream[m], stream[m + 1], stream[m + 2], stream[m + 3], stream[m + 4], stream[m + 5], stream[m + 6], stream[m + 7], stream[m + 8]], toks[b:b + 3], odd=1 - b % 2, cont=1, tok=toks[b + 1:b + 2], more=1)

    # The path, a window at a time, from the leaf the last block left.
    for w in unroll(0, LX_WINDOWS):
        assert log(windows[w]) < LX_WINDOW_ARMS
        if const(w + 1 == LX_WINDOWS):
            his[w] = match(log(windows[w]), range(0, LX_WINDOW_ARMS), lambda b: lx_top_window(c, k, toks, w, b))
        else:
            cell = LX_NODE_TYPE + Y_TOWER * GEN ** LX_WINDOW * his[w + 1]
            his[w] = match(log(windows[w]), range(0, LX_WINDOW_ARMS), lambda b: lx_window(c, k, cell, toks, his, w, b))
    return


# ======================== leanSPHINCS signature verification ======================
# One KECCAK row a hash, as leanXMSS's (`keccak_row`). The message digest H_msg is one even row over the claim's cells,
# R hinted (`dig`). Its bits name each FORS leaf and the hypertree's index: each window of them is hinted in the
# exponent and dispatched on, the arm hashing its levels, and its bits folded into the digest's cells where H_msg's
# output holds them. A FORS tree is its leaf, a `start` row over the hinted secret, then its nodes, each the parent of
# the previous row's output and a hinted sibling; its top node writes its root into the FORS key's packed stream
# (`sw`). Each layer's key signs the previous row's output, the FORS key or the root below: the encoding chains from it
# with a hinted counter, its digits are dispatched two at a time (`sp_group`), and the key's rows and its tree's path
# follow (`sp_window`).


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
def sp_fors_low(c, k, cell, toks, b: Const):
    # A FORS tree's leaf, the start row over its hinted secret, and the SP_FORS_HALF levels above it: b is the leaf
    # index's low half, and the window cell holds the index above it, so node z's address reads it under the shift
    # SP_FORS_HALF - z, the immediate x^(8 - s) (z x^32 + (b >> z)). The tree's tokens are one run: the leaf writes
    # toks[2], node z reads toks[z + 1] and writes toks[z + 2], its `out` run overlapping the tokens before it.
    keccak_row([c[0], c[1], cell, k[0], k[2], k[0], k[0], k[1], k[3]], toks[0:3], odd=1, kp=1, start=1, shift=SP_FORS_HALF, imm=GEN ** (8 - SP_FORS_HALF) * const(b), free="sp_fors", more=1)
    for z in unroll(1, SP_FORS_HALF + 1):
        keccak_row([c[0], c[1], cell, k[0], k[0], k[4], k[0], k[1], k[3]], toks[z:z + 3], odd=1, kp=1, node_l=1 - b // 2 ** (z - 1) % 2, node_r=b // 2 ** (z - 1) % 2, shift=SP_FORS_HALF - z, imm=GEN ** (8 - SP_FORS_HALF + z) * const(z * 2 ** 32 + b // 2 ** z), tok=toks[z + 1:z + 2], free="sp_fors", more=1)
    return


@inline
def sp_fors_low1(c, k, cell, toks, acc, ch: Const, b: Const, q: Const):
    # `sp_fors_low`, its bits folded into acc, digest cell q's.
    sp_fors_low(c, k, cell, toks, b)
    return sp_md_bits(acc, ch, 0, b, q)


@inline
def sp_fors_low2(c, k, cell, toks, acc, acc_next, ch: Const, b: Const, q: Const):
    # `sp_fors_low` for a half across digest cells q and q + 1.
    sp_fors_low(c, k, cell, toks, b)
    return sp_md_bits(acc, ch, 0, b, q), sp_md_bits(acc_next, ch, 0, b, q + 1)


@inline
def sp_fors_high(c, k, cell, toks, roots, acc, ch: Const, h: Const, q: Const):
    # FORS tree ch's top SP_FORS_HALF levels, node z reading toks[z + 1]: h is the leaf index's high half, and the cell
    # holds the tree, the index above it, so node z's shift is SP_FORS_HEIGHT - z. The top node writes the root where
    # the FORS key's stream holds it, byte 40 + 18 ch. Returns h, which pins the low half's cell, and acc with its bits.
    for z in unroll(SP_FORS_HALF + 1, SP_FORS_HEIGHT + 1):
        if const(z == SP_FORS_HEIGHT):
            m = (48 + 18 * ch) // 16 - 3
            keccak_row([c[0], c[1], cell, k[0], k[0], k[4], k[0], k[1], k[3]], roots[m:m + 2], odd=1, kp=1, node_l=1 - h // 2 ** (z - 1 - SP_FORS_HALF) % 2, node_r=h // 2 ** (z - 1 - SP_FORS_HALF) % 2, shift=0, imm=GEN ** 8 * const(z * 2 ** 32), tok=toks[z + 1:z + 2], free="sp_fors", w0=1, w1=1, sw=ch % 8)
        else:
            keccak_row([c[0], c[1], cell, k[0], k[0], k[4], k[0], k[1], k[3]], toks[z:z + 3], odd=1, kp=1, node_l=1 - h // 2 ** (z - 1 - SP_FORS_HALF) % 2, node_r=h // 2 ** (z - 1 - SP_FORS_HALF) % 2, shift=SP_FORS_HEIGHT - z, imm=GEN ** (z + 8 - SP_FORS_HEIGHT) * const(z * 2 ** 32 + h // 2 ** (z - SP_FORS_HALF)), tok=toks[z + 1:z + 2], free="sp_fors", more=1)
    return const(h), sp_md_bits(acc, ch, 1, h, q)


@inline
def sp_fors_tree(c, k, base, fw, fh, roots, acc, acc_next, ch: Const):
    # FORS tree ch, its leaf index's two halves dispatched in turn. fh[ch] is the high half, hinted for the low half's
    # window cell and pinned by the high half's arm. The leaf's bits are digest cell acc's, the low half's reaching
    # into acc_next's for one tree a cell.
    cell = base + Y_TOWER * GEN ** 8 * (fh[ch] + const(SP_FORS_ARMS * ch))
    toks = StackBuf(SP_FORS_HEIGHT + 2)
    if const((SP_FORS_HEIGHT * ch + SP_FORS_HEIGHT - 1) // SP_CELL_BITS == SP_FORS_HEIGHT * ch // SP_CELL_BITS):
        acc = match(log(fw[2 * ch]), range(0, SP_FORS_ARMS), lambda b: sp_fors_low1(c, k, cell, toks, acc, ch, b, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    else:
        acc, acc_next = match(log(fw[2 * ch]), range(0, SP_FORS_ARMS), lambda b: sp_fors_low2(c, k, cell, toks, acc, acc_next, ch, b, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    top = base + Y_TOWER * GEN ** 8 * const(ch)
    fh[ch], acc = match(log(fw[2 * ch + 1]), range(0, SP_FORS_ARMS), lambda h: sp_fors_high(c, k, top, toks, roots, acc, ch, h, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    return acc, acc_next


@inline
def sp_group(c, k, kc, stream, product, encoded, g: Const, v: Const):
    # The two chains of byte g of the encoding at the digits of its value v, the high one first, their tokens one run
    # (a chain at digit d writes 14 - d of them, none at 15). Folds the digits' sum into `product`, in the exponent,
    # and v into `encoded` where the encoding holds byte g.
    toks = StackBuf(2 * SP_CHAIN_STEPS)
    wots_chain(c, k, kc, stream, toks, const(0), const(2 * g), const(v // 16), SP_CHAIN_STEPS)
    wots_chain(c, k, kc, stream, toks, const(SP_CHAIN_STEPS - 1 + v // 16 // SP_CHAIN_STEPS - v // 16), const(2 * g + 1), const(v % 16), SP_CHAIN_STEPS)
    return product * GEN ** (v // 16 + v % 16), encoded + const(v * 2 ** (8 * (g % SP_CELL_GROUPS)))


def sp_layer(c0, c1, kc, tok):
    # One layer's key, whose chain cell is kc and whose QP cells are c0 and c1, on the previous row's output (tok).
    # The encoding chains from tok with its counter hinted; its digits are dispatched a byte at a time (`sp_group`),
    # their sum the target and their bytes its output's; the key hashes the packed stream of the chain ends, each
    # walked chain's last step writing its end. Returns the key's token, which the path's first node reads.
    c = StackBuf(2)
    c[0] = c0
    c[1] = c1
    k = StackBuf(7)
    k[0] = 0
    k[1] = 0
    k[2] = PAD_CHAIN
    k[3] = PAD_LAST
    k[4] = PAD_NODE
    k[5] = SP_ENC_PAD
    k[6] = 2 ** 63
    enc = StackBuf(2)
    keccak_row([c[0], c[1], kc + SP_ENC_TYPE, k[0], k[5], k[0], k[0], k[1], k[3]], enc, odd=1, kp=1, chain=1, enc=1, tok=tok, free="sp_ctr", w0=1, w1=1, trunc=1)
    # The stream's cells but the last, hinted; the last one's high limb is the padding's first byte, its low limb
    # hinted in K.
    stream = StackBuf(SP_WOTS_STREAM)
    hint_witness(stream[0:SP_WOTS_STREAM - 1], "sp_stream")
    lane = hint_witness("sp_stream_lane")
    assert_in_k(lane, lane)
    stream[SP_WOTS_STREAM - 1] = lane + Y_TOWER
    groups = StackBuf(SP_GROUPS)
    hint_witness(groups, "sp_digits")
    for g in unroll(0, SP_GROUPS):
        assert log(groups[g]) < 256
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    for g in unroll(0, SP_CELL_GROUPS):
        digit_product, encoded_lo = match(log(groups[g]), range(0, 256), lambda v: sp_group(c, k, kc, stream, digit_product, encoded_lo, g, v))
    for g in unroll(SP_CELL_GROUPS, SP_GROUPS):
        digit_product, encoded_hi = match(log(groups[g]), range(0, 256), lambda v: sp_group(c, k, kc, stream, digit_product, encoded_hi, g, v))
    enc[0] = encoded_lo
    enc[1] = encoded_hi
    assert digit_product == GEN ** SP_TARGET_SUM
    # The key's blocks write their tokens into one run, block b at toks[b + 2]; the last block is the stream's last cell
    # and padding.
    toks = StackBuf(SP_WOTS_BLOCKS + 2)
    keccak_row([c[0], c[1], kc + SP_PK_TYPE, stream[0], stream[1], stream[2], stream[3], stream[4], stream[5]], toks[0:3], odd=1, kp=1, more=1)
    for b in unroll(1, SP_WOTS_BLOCKS - 1):
        m = (17 * b + 1) // 2 - 3
        keccak_row([stream[m], stream[m + 1], stream[m + 2], stream[m + 3], stream[m + 4], stream[m + 5], stream[m + 6], stream[m + 7], stream[m + 8]], toks[b:b + 3], odd=1 - b % 2, cont=1, tok=toks[b + 1:b + 2], more=1)
    last = SP_WOTS_BLOCKS - 1
    keccak_row([stream[SP_WOTS_STREAM - 1], 0, 0, 0, 0, 0, k[0], k[1], k[6]], toks[last:last + 3], odd=0, cont=1, tok=toks[last + 1:last + 2], more=1)
    return toks[SP_WOTS_BLOCKS + 1]


@inline
def sp_window(c, c1, k, cell, tok, pt, lo: Const, n: Const, last: Const, b: Const):
    # Levels lo + 1 to lo + n of a tree, the window whose index bits are b's: node z the parent of the previous row's
    # output and the hinted sibling, its address the window cell (TREE, x^8 h) read under the shift s, h the index
    # above the window, the immediate x^(8 - s) (z x^32 + (b >> (z - lo))) leaving (TREE, 0, z, leaf >> z). Node z
    # writes its token at pt[z + 1], its `out` run overlapping the tokens before it, and reads the one before, the
    # first node the key's (tok). The tree's top node, when `last`, writes the root into the claim's digest input;
    # the bottom and middle trees' top node writes a token.
    for r in unroll(0, n):
        if const(lo + r == 0):
            t = tok
        else:
            t = pt[lo + r + 1]
        if const(last * n == r + 1):
            keccak_row([c[0], c1, cell, k[0], k[0], k[4], k[0], k[1], k[3]], c[3:5], odd=1, kp=1, node_l=1 - b // 2 ** r % 2, node_r=b // 2 ** r % 2, shift=n - 1 - r, imm=GEN ** (9 - n + r) * const((lo + r + 1) * 2 ** 32 + b // 2 ** (r + 1)), tok=t, free="sp_sib", w0=1, w1=1, sw=2)
        else:
            keccak_row([c[0], c1, cell, k[0], k[0], k[4], k[0], k[1], k[3]], pt[lo + r:lo + r + 3], odd=1, kp=1, node_l=1 - b // 2 ** r % 2, node_r=b // 2 ** r % 2, shift=n - 1 - r, imm=GEN ** (9 - n + r) * const((lo + r + 1) * 2 ** 32 + b // 2 ** (r + 1)), tok=t, free="sp_sib", more=1)
    return


@inline
def sp_low_path(c, c1, k, cell, tok, pt, acc, at: Const, b: Const):
    # A lower layer's path, its 5 levels one window (`sp_window`): b holds its leaf in its low 5 bits and other index
    # bits or unused digest bits above them, digest byte `at` of acc's limb. Returns the leaf and acc with b.
    sp_window(c, c1, k, cell, tok, pt, 0, 5, 0, const(b % 32))
    return const(b % 32), acc + const(b * 2 ** (8 * at))


@inline
def sp_top_window(c, c2, k, cell, tok, pt, h, acc, lo: Const, n: Const, last: Const, at: Const, b: Const):
    # Window lo of the top layer's path (`sp_window`), its n index bits b's low ones, b at bit `at` of acc's limb, the
    # top window's highest bit unused. Returns the index from bit lo up as h and b spell it, which the dispatch writes
    # where the hinted one already is, and acc with b.
    sp_window(c, c2, k, cell, tok, pt, lo, n, last, const(b % 2 ** n))
    return h * GEN ** n + const(b % 2 ** n), acc + const(b * 2 ** at)


@inline
def verify_lean_sphincs(signer):
    # `signer` is one entry of the leanSPHINCS coverage table: the Keccak-256 of the CLAIM_INPUT cells c, hinted and
    # laid out as a leanXMSS claim's: PK.seed as QP0, QP1, then H_msg's input cells D1, D2, D3, M0, M1, M2 with R
    # zero. D2 and D3 hold PK.root, which the top node writes, so the signature is the key's.
    c = StackBuf(CLAIM_INPUT)
    hint_witness(c, "sp_claim")
    claim = StackBuf(CLAIM_CELLS)
    claim[0] = signer[GEN ** 0]
    claim[1] = signer[GEN]
    keccak_cells(c, claim)
    k = StackBuf(6)
    k[0] = 0
    k[1] = 0
    k[2] = PAD_CHAIN
    k[3] = PAD_LAST
    k[4] = PAD_NODE
    k[5] = 1

    # The index's pieces (SP_L0 ...), and its windows in the exponent, each a byte or less of the digest: digest byte 23
    # (the bottom leaf and 3 unused bits), the middle leaf, then the top leaf's bits 0 to 2, 3 to 10 and 11 to 17 with
    # an unused bit, digest bytes 22 (above the middle leaf), 21 and 20. Each piece is pinned by the arm of its window.
    hx = StackBuf(5)
    hint_witness(hx, "sp_index")
    wins = StackBuf(5)
    hint_witness(wins, "sp_index_windows")
    assert log(wins[0]) < 256
    assert log(wins[1]) < 32
    assert log(wins[2]) < 8
    assert log(wins[3]) < 256
    assert log(wins[4]) < 256

    # H_msg, one even row on R | claim | FRAME, R hinted.
    d = StackBuf(2)
    keccak_row([0, c[2], c[3], c[4], SP_FRAME_0, SP_FRAME_1, c[5], c[6], c[7]], d, dig=1, w0=1, w1=1, free="sp_rand")

    # The key cells: each layer's tree at x^40 and its leaf, the bottom layer's tree the middle leaf and the top leaf
    # above it, the middle layer's the top leaf.
    k0 = (hx[SP_L1] + hx[SP_L2] * GEN ** 5) * GEN ** 40 + hx[SP_L0]
    k1 = hx[SP_L2] * GEN ** 40 + hx[SP_L1]

    # FORS: each tree from its leaf to its root, the roots into the FORS key's stream, then its three rows.
    fw = StackBuf(2 * SP_FORS_TREES)
    hint_witness(fw, "sp_fors_windows")
    for i in unroll(0, 2 * SP_FORS_TREES):
        assert log(fw[i]) < SP_FORS_ARMS
    fh = StackBuf(SP_FORS_TREES)
    hint_witness(fh, "sp_fors_index")
    roots = StackBuf(SP_ROOTS)
    hint_witness(roots, "sp_roots")
    base = k0 + SP_FORS_TYPE
    acc0 = 0
    acc1 = 0
    for ch in unroll(0, SP_FORS_TREES):
        if const(SP_FORS_HEIGHT * ch // SP_CELL_BITS == 0):
            acc0, acc1 = sp_fors_tree(c, k, base, fw, fh, roots, acc0, acc1, ch)
        if const(SP_FORS_HEIGHT * ch // SP_CELL_BITS == 1):
            acc1, none = sp_fors_tree(c, k, base, fw, fh, roots, acc1, 0, ch)
    fk = StackBuf(5)
    keccak_row([c[0], c[1], k0 + SP_ROOTS_TYPE, roots[0], roots[1], roots[2], roots[3], roots[4], roots[5]], fk[0:3], odd=1, kp=1, more=1)
    keccak_row([roots[6], roots[7], roots[8], roots[9], roots[10], roots[11], roots[12], roots[13], roots[14]], fk[1:4], odd=0, cont=1, tok=fk[2:3], more=1)
    keccak_row([roots[14], roots[15], roots[16], roots[17], k[5], 0, k[0], k[1], k[3]], fk[2:5], odd=1, cont=1, tok=fk[3:4], more=1)

    # The hypertree, bottom up: each layer's key signs what the layer below gives (`sp_layer`), then its path. The
    # digest's index bytes, 20 to 23, are its first cell's lane 2 from bit 32, where acc1 holds the FORS leaves' bits.
    c1 = c[1] + Y_TOWER * GEN ** 16
    c2 = c[1] + Y_TOWER * GEN ** 17
    pt0 = StackBuf(7)
    t0 = sp_layer(c[0], c[1], k0, fk[4])
    cell0 = (hx[SP_L1] + hx[SP_L2] * GEN ** 5) * GEN ** 40 + SP_TREE_TYPE
    hx[SP_L0], acc1 = match(log(wins[0]), range(0, 256), lambda b: sp_low_path(c, c[1], k, cell0, t0, pt0, acc1, 7, b))
    pt1 = StackBuf(7)
    t1 = sp_layer(c[0], c1, k1, pt0[6])
    cell1 = hx[SP_L2] * GEN ** 40 + SP_TREE_TYPE
    hx[SP_L1], acc1 = match(log(wins[1]), range(0, 32), lambda b: sp_low_path(c, c1, k, cell1, t1, pt1, acc1, 6, b))
    pt2 = StackBuf(20)
    t2 = sp_layer(c[0], c2, hx[SP_L2], pt1[6])
    cell = SP_TREE_TYPE + Y_TOWER * GEN ** 8 * hx[SP_H3]
    hx[SP_L2], acc1 = match(log(wins[2]), range(0, 8), lambda b: sp_top_window(c, c2, k, cell, t2, pt2, hx[SP_H3], acc1, 0, 3, 0, 53, b))
    cell = SP_TREE_TYPE + Y_TOWER * GEN ** 8 * hx[SP_H11]
    hx[SP_H3], acc1 = match(log(wins[3]), range(0, 256), lambda b: sp_top_window(c, c2, k, cell, t2, pt2, hx[SP_H11], acc1, 3, 8, 0, 40, b))
    hx[SP_H11], acc1 = match(log(wins[4]), range(0, 256), lambda b: sp_top_window(c, c2, k, SP_TREE_TYPE, t2, pt2, 0, acc1, 11, 7, 1, 32, b))

    # The digest: what the windows spell, and its last lane, unused, hinted in K.
    junk = hint_witness("sp_junk")
    assert_in_k(junk, junk)
    d[0] = acc0
    d[1] = acc1 + junk * Y_TOWER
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


# A declared claim list is hashed CLAIM_GROUP claims a loop frame: a claim is 32 bytes,
# two cells, so a group is 34 cells, two block pairs. The sponge state is carried between
# frames through a heap chain, KECCAK_STATE cells a record, record j holding the token frame
# j - 1 left. The hash's first block pair starts it, in the first big frame, else the first
# group frame, else the claims after the last group (`fresh`); every later frame continues
# the record before it. Only the claims after the last whole group depend on the length: a
# `match` on their count.


@inline
def chain_blocks(blk, n: Const, nxt, st, fresh: Const):
    # The block pairs of blk's first n cells into nxt's record: the hash's start if fresh, else continuing st's.
    if const(fresh == 1):
        keccak_cells(blk[0:n], nxt[0:KECCAK_STATE], final=0)
    else:
        keccak_cells(blk[0:n], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    return


@inline
def chain_last(blk, n: Const, digest, st, fresh: Const):
    # The last blocks, blk's first n cells: the whole hash if fresh, else continuing st's record.
    if const(fresh == 1):
        keccak_cells(blk[0:n], digest)
    else:
        keccak_cells(blk[0:n], digest, state=st[0:KECCAK_STATE])
    return


@inline
def chain_end(digest, st, fresh: Const):
    # No claims after the last frame: the padding alone, continuing st's record, or the empty string's hash if fresh.
    if const(fresh == 1):
        keccak([0, 0], [0, 0], digest, len=0)
    else:
        keccak_cells([0], digest, state=st[0:KECCAK_STATE], len=0)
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


@inline
def claim_frame(blk, n: Const, nxt, st, fresh: Const):
    # n claims hinted into blk, hashed into nxt's record (`chain_blocks`).
    for j in unroll(0, n):
        hint_witness(blk[CLAIM_CELLS * j:CLAIM_CELLS * j + CLAIM_CELLS], "claims")
    chain_blocks(blk, CLAIM_CELLS * n, nxt, st, fresh)
    return


def claim_list_chain(entries_ptr, n_g, bigs, groups, rest):
    # A non-empty list's hash, in a function of its own so that its buffer precedes its first call.
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    mid = chain * bigs ** KECCAK_STATE
    mid_entries = entries_ptr * bigs ** (CLAIM_CELLS * CLAIM_BIG)
    last = mid * groups ** KECCAK_STATE
    tail = mid_entries * groups ** (CLAIM_CELLS * CLAIM_GROUP)
    digest = StackBuf(2)
    if bigs != 1:
        claim_frame(entries_ptr, CLAIM_BIG, chain * GEN ** KECCAK_STATE, chain, 1)
        for xq in mul_range(GEN, bigs):
            st = chain * xq ** KECCAK_STATE
            claim_frame(entries_ptr * xq ** (CLAIM_CELLS * CLAIM_BIG), CLAIM_BIG, st * GEN ** KECCAK_STATE, st, 0)
        for xq in mul_range(1, groups):
            st = mid * xq ** KECCAK_STATE
            claim_frame(mid_entries * xq ** (CLAIM_CELLS * CLAIM_GROUP), CLAIM_GROUP, st * GEN ** KECCAK_STATE, st, 0)
        d0, d1 = claim_list_tail(last, tail, rest, 0)
        digest[0] = d0
        digest[1] = d1
    elif groups != 1:
        claim_frame(entries_ptr, CLAIM_GROUP, chain * GEN ** KECCAK_STATE, chain, 1)
        for xq in mul_range(GEN, groups):
            st = chain * xq ** KECCAK_STATE
            claim_frame(entries_ptr * xq ** (CLAIM_CELLS * CLAIM_GROUP), CLAIM_GROUP, st * GEN ** KECCAK_STATE, st, 0)
        d0, d1 = claim_list_tail(last, tail, rest, 0)
        digest[0] = d0
        digest[1] = d1
    else:
        d0, d1 = claim_list_tail(last, tail, rest, 1)
        digest[0] = d0
        digest[1] = d1
    # list_split's split checked again here, where the claims' cells are written: bigs, groups and
    # rest g-powers below the memory size, and its identity, so those cells tile [0, n).
    assert_gpow(bigs)
    assert_gpow(groups)
    assert_gpow(rest)
    assert bigs ** CLAIM_BIG * groups ** CLAIM_GROUP * rest == n_g
    # n_g a g-power below the memory size: the bound of the claims' cells written above.
    assert_gpow(n_g)
    return digest[0], digest[1]


def claim_list_tail(state, blk, rest, fresh: Const):
    # The last block's hash: the dispatch on the rest, at the top of a body.
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: claim_list_last(state, blk, k, fresh))
    return d0, d1


def claim_list_last(state, blk, k: Const, fresh: Const):
    digest = StackBuf(2)
    if const(k == 0):
        chain_end(digest, state, fresh)
    else:
        for j in unroll(0, k):
            hint_witness(blk[CLAIM_CELLS * j:CLAIM_CELLS * j + CLAIM_CELLS], "claims")
        chain_last(blk, CLAIM_CELLS * k, digest, state, fresh)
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
            d0, d1 = child_claim_list_mono(entries_ptr, region, base, limit_g, bigs, groups, rest)
            digest[0] = d0
            digest[1] = d1
        else:
            d0, d1 = child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest)
            digest[0] = d0
            digest[1] = d1
    return digest[0], digest[1]


@inline
def any_frame(entries_ptr, region, marks, last_g, blk, n: Const, nxt, st, fresh: Const):
    # n of a child's claims into blk (`child_claims`), hashed into nxt's record (`chain_blocks`).
    child_claims(entries_ptr, region, marks, last_g, blk, n)
    chain_blocks(blk, CLAIM_CELLS * n, nxt, st, fresh)
    return


def child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest):
    last_g = limit_g / GEN
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    mid = chain * bigs ** KECCAK_STATE
    mid_base = base * bigs ** CLAIM_BIG
    last = mid * groups ** KECCAK_STATE
    tail_base = mid_base * groups ** CLAIM_GROUP
    digest = StackBuf(2)
    if bigs != 1:
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        any_frame(entries_ptr, region, base, last_g, blk, CLAIM_BIG, chain * GEN ** KECCAK_STATE, chain, 1)
        for xq in mul_range(GEN, bigs):
            st = chain * xq ** KECCAK_STATE
            blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
            any_frame(entries_ptr, region, base * xq ** CLAIM_BIG, last_g, blk, CLAIM_BIG, st * GEN ** KECCAK_STATE, st, 0)
        for xq in mul_range(1, groups):
            st = mid * xq ** KECCAK_STATE
            blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
            any_frame(entries_ptr, region, mid_base * xq ** CLAIM_GROUP, last_g, blk, CLAIM_GROUP, st * GEN ** KECCAK_STATE, st, 0)
        d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_last(last, entries_ptr, region, tail_base, last_g, k, 0))
        digest[0] = d0
        digest[1] = d1
    elif groups != 1:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        any_frame(entries_ptr, region, base, last_g, blk, CLAIM_GROUP, chain * GEN ** KECCAK_STATE, chain, 1)
        for xq in mul_range(GEN, groups):
            st = chain * xq ** KECCAK_STATE
            blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
            any_frame(entries_ptr, region, base * xq ** CLAIM_GROUP, last_g, blk, CLAIM_GROUP, st * GEN ** KECCAK_STATE, st, 0)
        d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_last(last, entries_ptr, region, tail_base, last_g, k, 0))
        digest[0] = d0
        digest[1] = d1
    else:
        d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_last(last, entries_ptr, region, tail_base, last_g, k, 1))
        digest[0] = d0
        digest[1] = d1
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return digest[0], digest[1]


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


@inline
def mono_frame(cov, ent, mark, blk, n: Const, nxt, st, fresh: Const):
    # n claims of the walk from slot cov and entry ent into blk (`child_claims_mono`), hashed into nxt's record
    # (`chain_blocks`), which takes the walk's next slot and entry.
    walk = StackBuf(2)
    child_claims_mono(cov, ent, mark, blk, walk, n)
    nxt[GEN ** KECCAK_STATE] = walk[0]
    nxt[GEN ** (KECCAK_STATE + 1)] = walk[1]
    chain_blocks(blk, CLAIM_CELLS * n, nxt, st, fresh)
    return


def child_claim_list_mono(entries_ptr, region, base, limit_g, bigs, groups, rest):
    # The walk of a list at strictly increasing offsets o_j = e_0 + ... + e_j + j, every
    # e_j in [0, 2^h): its first offset is at least zero, and the count of claims, a
    # memory address (`assert_gpow`, below 2^30), keeps the sum below 2^60, short
    # of wrapping, so bounding its last offset below the region's size
    # (child_claim_list_mono_last) bounds them all. A record carries the token, then
    # the walk's coverage slot and table entry, which the first frame takes from the
    # region and the table.
    chain = HeapBuf((bigs * groups * GEN) ** MONO_REC)
    mid = chain * bigs ** MONO_REC
    last = mid * groups ** MONO_REC
    digest = StackBuf(2)
    if bigs != 1:
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        mono_frame(region, entries_ptr, base, blk, CLAIM_BIG, chain * GEN ** MONO_REC, chain, 1)
        for xq in mul_range(GEN, bigs):
            rec = chain * xq ** MONO_REC
            blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
            mono_frame(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], base, blk, CLAIM_BIG, rec * GEN ** MONO_REC, rec, 0)
        for xq in mul_range(1, groups):
            rec = mid * xq ** MONO_REC
            blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
            mono_frame(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], base, blk, CLAIM_GROUP, rec * GEN ** MONO_REC, rec, 0)
        cov = last[GEN ** KECCAK_STATE]
        ent = last[GEN ** (KECCAK_STATE + 1)]
        d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_mono_last(last, cov, ent, region, base, limit_g, k, 0))
        digest[0] = d0
        digest[1] = d1
    elif groups != 1:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        mono_frame(region, entries_ptr, base, blk, CLAIM_GROUP, chain * GEN ** MONO_REC, chain, 1)
        for xq in mul_range(GEN, groups):
            rec = chain * xq ** MONO_REC
            blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
            mono_frame(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], base, blk, CLAIM_GROUP, rec * GEN ** MONO_REC, rec, 0)
        cov = last[GEN ** KECCAK_STATE]
        ent = last[GEN ** (KECCAK_STATE + 1)]
        d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_mono_last(last, cov, ent, region, base, limit_g, k, 0))
        digest[0] = d0
        digest[1] = d1
    else:
        d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_mono_last(last, region, entries_ptr, region, base, limit_g, k, 1))
        digest[0] = d0
        digest[1] = d1
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return digest[0], digest[1]


def child_claim_list_mono_last(rec, cov, ent, region, mark, limit_g, k: Const, fresh: Const):
    # The claims after the last frame, the walk from slot cov and entry ent.
    digest = StackBuf(2)
    if const(k == 0):
        chain_end(digest, rec, fresh)
        cov_end = cov
    else:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        walk = StackBuf(2)
        child_claims_mono(cov, ent, mark, blk, walk, k)
        chain_last(blk, CLAIM_CELLS * k, digest, rec, fresh)
        cov_end = walk[0]
    # The offset after the last claim is at most the region's size.
    assert log(cov_end / region) < log(limit_g * GEN)
    return digest[0], digest[1]


def child_claim_list_last(state, entries_ptr, region, marks, last_g, k: Const, fresh: Const):
    digest = StackBuf(2)
    if const(k == 0):
        chain_end(digest, state, fresh)
    else:
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        child_claims(entries_ptr, region, marks, last_g, blk, k)
        chain_last(blk, CLAIM_CELLS * k, digest, state, fresh)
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
    # either scheme is a public key and the message it signed, and each signature is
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
    # what makes the statement's split mean which scheme verified which claim. A slot of
    # either scheme is CLAIM_CELLS cells, the Keccak-256 of the claim's CLAIM_INPUT cells
    # built from the key and the message.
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
    # Each list's digest is a plain hash of its claims, 32 bytes a claim, its padding
    # binding its length; the statement carries the two digests side by side.
    lx_table = HeapBuf(lx_table_size)
    lean_sphincs_table = HeapBuf(lean_sphincs_table_size)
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
    # byte_bits[g^v] = v, read at a byte's exponent (`da_verify`).
    byte_bits = HeapBuf(SP_BYTE_VALUES)
    for v in unroll(0, SP_BYTE_VALUES):
        byte_bits[GEN ** v] = v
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
        verify_lean_sphincs(lean_sphincs_table * (off_hint ** CLAIM_CELLS))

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
    # every record carries (PEND_SLOTS) beside its token.
    fresh_row = HeapBuf(n_children_g)
    carried_row = HeapBuf(n_children_g)
    seed = StackBuf(KECCAK_STATE)
    keccak_cells([AGG_LABEL_0, AGG_LABEL_1, 0, 0], seed, final=0)
    rate = StackBuf(8)
    fs_pack(rate, 0, n_children_g, DS_OBSERVE)
    for j in unroll(1, 4):
        fs_pack(rate, j, 0, DS_OBSERVE)
    absorb = HeapBuf((n_children_g * GEN) ** PEND_SLOTS)
    absorb[GEN ** 0] = seed[FS_TOKEN]
    for j in unroll(0, 8):
        absorb[GEN ** (1 + j)] = rate[j]
    for xc in mul_range(1, n_children_g):
        row = absorb * xc ** PEND_SLOTS
        row_cap = fs_load(row, 0, 1)
        st = fs_perm_pending(row_cap, row, 1)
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
            nxt[GEN ** (1 + j)] = rate[j]
    absorbed = absorb * n_children_g ** PEND_SLOTS

    # ---- the batching sumcheck (BYTECODE_VARS variables, 2 claims per child) ----
    # One challenge lam, after a grind whose nonce follows the last full rate: child i's fresh
    # claim takes lam^(2i), its carried one lam^(2i+1). Fresh and carried share one
    # layout (point, then value), so the two differ only in which buffer they come
    # from. Each record holds the child's power of lam^2, then the running value.
    absorbed_cap = fs_load(absorbed, 0, 1)
    full = fs_perm_pending(absorbed_cap, absorbed, 1)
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
    fs0, bc_running = batch_sumcheck(st[FS_TOKEN], bc_msgs * GEN ** BC_LAM_WORDS, bc_running, bc_point, tabs, BYTECODE_VARS)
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
