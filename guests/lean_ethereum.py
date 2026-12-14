# The recursive aggregation guest: zkDSL, not runnable Python (see
# crates/zkdsl_compiler/zkDSL.md). One node of an aggregation tree verifies raw leanXMSS
# and leanSPHINCS signatures and sub-proofs OF THIS SAME BYTECODE, and publishes the
# statement digest binding its signature claims and at most one LeanDA root: that of a
# blob matrix it checks directly, or one of its children's, passed on.
# Reading order: `main` is the
# node, `verify_sub` the in-circuit copy of `verifier::verify_execution`, the link's
# functions the copy of `verifier::link`, and `open_stacked` the WHIR opening it dispatches into.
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
# link enforces for every cell a KECCAK reads or writes. COORD_BASIS is the coordinate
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
# One sumcheck round of a Keccak opening.
ROUND_FS = 0
ROUND_CURSOR = ROUND_FS + 1
ROUND_CLAIM = ROUND_CURSOR + 1
ROUND_SLOTS = ROUND_CLAIM + 1

# ------------------------------------------------------------------ the program
# An instruction's 16 slots, indexed by LOG2_BYTECODE_COLS bits: the link weighs slot s by eq(alpha, s).
LOG2_BYTECODE_COLS = LOG2_BYTECODE_COLS_PLACEHOLDER
INDEX_MLE_FACTORS = INDEX_MLE_FACTORS_PLACEHOLDER  # 1 + g^(2^i)

# ------------------------------------------------------------- the six tables
# FLOORS[t] is the table's least log height (the Keccak reduction is sized for at least
# one block of 2^9 steps).
TABLE_JUMP = 4
TABLE_KECCAK = 5
N_TABLES = N_TABLES_PLACEHOLDER
FLOORS = FLOORS_PLACEHOLDER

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
# The stack's blocks (verifier::layout::stack_blocks), the memory's three then q_keccak's
# first: each one's kappa source (0 = const COL_KAPPA_ADJ, 1 = log_mem, 2+t = tau_t) and
# adjustment. A column group is a run of blocks sharing both. Then the PCS floor for the
# stacked size.
N_COMMITTED_COLS = N_COMMITTED_COLS_PLACEHOLDER
N_COLUMN_LOGS = N_COLUMN_LOGS_PLACEHOLDER
COL_KAPPA_SRC = COL_KAPPA_SRC_PLACEHOLDER
COL_KAPPA_ADJ = COL_KAPPA_ADJ_PLACEHOLDER
N_COL_GROUPS = N_COL_GROUPS_PLACEHOLDER
COL_GROUP_START = COL_GROUP_START_PLACEHOLDER  # a column group's first column, then N_COMMITTED_COLS
PCS_MIN_MU = PCS_MIN_MU_PLACEHOLDER
QKECCAK_BLOCK = QKECCAK_BLOCK_PLACEHOLDER
# Level 0's lanes, its leaves' words: the stack's 2^lane_folds rows. Its leaves lead with
# fewer zero lanes than ZERO_LANES_CAP: above the PCS floor the placed words fill more than
# half the stack, and at the floor at least the least execution's do.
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
BC_ROUND_WORDS = 2  # a batching round's (g1, g_inf)
MAX_STACK_LOG = LIG_MIN_LOG_SIZE + LIG_N_LOG_SIZES - 1
SEL_NIBBLES = (MAX_STACK_LOG + 3) // 4  # four selector bits share one table lookup
SEL_EQ_STRIDE = 32                      # a nibble's eq tables over its top 1..4 coords, strided
# Where a nibble's level-w table starts: levels 0..2 interleaved in one 16-cell row, each
# shifted into the others' gaps (their entries are multiples of 8, 4 and 2), level 3 a row.
SEL_EQ_OFF = [4, 2, 1, 16]
EQ_CHAIN_ARMS = SIZE_BITS + QKECCAK_SLOT_LOG + 1  # eq prefix chain lengths
SEL_TAB_NIBBLES = (SIZE_BITS + 3) // 4  # nibbles of a small exponent (assert_small_g_power)
RANK_KEYS_AT = SIZE_BITS + 16 * SEL_TAB_NIBBLES  # where exponent_tables keeps the rank keys
RANK_STRIDE = N_COMMITTED_COLS + 1  # above any block index
RANK_KEY_BOUND = SIZE_BITS * RANK_STRIDE   # above any step between two rank keys
WIN_TAB_AT = RANK_KEYS_AT + SIZE_BITS  # a bit window's pattern by its g-power: [g^n] = n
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
# The Hotwire link (verifier::link, verifier::layout::tables): the tables' non-pointer columns arrive
# in one sent run, in table then column order; a form is TERM_COEF * a * b over that run, a missing factor
# LINK_NO_POS. A sent column's claim lands on its stack block, on a q_keccak slot (N_COMMITTED_COLS + slot)
# or nowhere (LINK_NO_POS: a KECCAK output or input word, whose claims the Keccak reduction takes, from
# SENT_OUT_WORDS on). A pointer w bits wide splits into CHUNK_D[w] chunks, row w of the CHUNK_* tables,
# CHUNK_CAP entries each.
LINK_N_SENT = LINK_N_SENT_PLACEHOLDER
LINK_NO_POS = LINK_NO_POS_PLACEHOLDER
SENT_TARGET = SENT_TARGET_PLACEHOLDER
SENT_OUT_WORDS = SENT_OUT_WORDS_PLACEHOLDER
FORM_START = FORM_START_PLACEHOLDER
TERM_COEF = TERM_COEF_PLACEHOLDER
TERM_A = TERM_A_PLACEHOLDER
TERM_B = TERM_B_PLACEHOLDER
STATE_PC = STATE_PC_PLACEHOLDER
STATE_FP = STATE_FP_PLACEHOLDER
STATE_NEXT0 = STATE_NEXT0_PLACEHOLDER
STATE_NEXT1 = STATE_NEXT1_PLACEHOLDER
BC_OP_START = BC_OP_START_PLACEHOLDER
BC_OP_FORM = BC_OP_FORM_PLACEHOLDER
BC_OP_SLOT = BC_OP_SLOT_PLACEHOLDER  # an operand equation's first slot, whose challenge weighs it
ACC_START = ACC_START_PLACEHOLDER
ACC_ADDR = ACC_ADDR_PLACEHOLDER
ACC_VALUE = ACC_VALUE_PLACEHOLDER
ACC_GATE = ACC_GATE_PLACEHOLDER
ACC_SHIFT = ACC_SHIFT_PLACEHOLDER
N_ACCESSES = N_ACCESSES_PLACEHOLDER
ACC_PTR = ACC_PTR_PLACEHOLDER
# The word reads: the word at pointer WR_PTR, under access WR_ACC's mu, scaled by form WR_SCALE.
N_WORD_READS = N_WORD_READS_PLACEHOLDER
WR_PTR = WR_PTR_PLACEHOLDER
WR_ACC = WR_ACC_PLACEHOLDER
WR_SCALE = WR_SCALE_PLACEHOLDER
# A table's pointer columns, PTR_START[t] on, each on its block or a q_keccak slot (N_COMMITTED_COLS + slot).
PTR_START = PTR_START_PLACEHOLDER
PTR_BLOCK = PTR_BLOCK_PLACEHOLDER
N_POINTERS = N_POINTERS_PLACEHOLDER
LINK_Q_VARS = LINK_Q_VARS_PLACEHOLDER
LINK_MAX_SHIFT = LINK_MAX_SHIFT_PLACEHOLDER
JUMP_IDS = JUMP_IDS_PLACEHOLDER
MAX_PTR_WIDTH = MAX_PTR_WIDTH_PLACEHOLDER
CHUNK_CAP = CHUNK_CAP_PLACEHOLDER
CHUNK_D = CHUNK_D_PLACEHOLDER
CHUNK_WIDTH = CHUNK_WIDTH_PLACEHOLDER
CHUNK_IDX = CHUNK_IDX_PLACEHOLDER
CHUNK_WORD = CHUNK_WORD_PLACEHOLDER
LINK_D_MIN = LINK_D_MIN_PLACEHOLDER  # the chunks of the narrowest pointer, BYTECODE_LOG bits, at least two
SPLIT_COUNT_BITS = 6  # split_count takes a count below 2^SPLIT_COUNT_BITS
N_ROW_LOGS = MAX_PTR_WIDTH + 1  # a table's log height is at most the pointer width
ROW_BITS = N_ROW_LOGS + 1  # a row count's bits, a table's stride in the row-bit buffer
LINK_D_ARMS = CHUNK_CAP + 1 - LINK_D_MIN
LINK_REC = 3  # a round's record: the sponge, the cursor, the claim
LINK_TAIL_CAP = CHUNK_CAP + 1  # a row round's coefficients past c1
# The link's challenges whose count is fixed (verifier::link::packed_challenges): theta,
# gamma, mu, alpha, eta and eps. tau, zeta and nu follow, then the last permutation's unused cells.
LINK_FIXED = N_TABLES + 5 + N_ACCESSES + LOG2_BYTECODE_COLS + 2 + N_POINTERS
LINK_CHAL_CAP = LINK_FIXED + MAX_PTR_WIDTH + MAX_PTR_WIDTH + CHUNK_CAP + 4
LINK_VALS_CAP = 2 * CHUNK_CAP  # D_i at r and at 1 + r, at the widest chunking
EQ_Q_AT = 2 ** LINK_Q_VARS - 2  # eq(q_point, .) in its eqtree
# The Keccak opening's point: the step, then the slot.
QKECCAK_VARS_CAP = COUNT_BITS + QKECCAK_SLOT_LOG

# ------------------------------------------------------ statements and deferral
# A node defers one claim on the program split by opcode (the link's columns, N_SPLIT
# of them padded to 2^SPLIT_LOG). DEFER_SIZE is the region one sub-proof's verification
# exports: the link point's BYTECODE_LOG instruction coordinates, then the split columns'
# values there. DEFER_STMT_* index the batched claim a node's OWN statement carries: its
# point (instructions, then columns), then its value. The Fiat-Shamir IV rides the public
# input rather than being baked, so one compiled guest verifies proofs of any inner program.
BYTECODE_LOG = BYTECODE_LOG_PLACEHOLDER  # log rows of the program
DEFER_SIZE = DEFER_SIZE_PLACEHOLDER
BYTECODE_VARS = BYTECODE_VARS_PLACEHOLDER  # = BYTECODE_LOG + SPLIT_LOG
N_SPLIT = N_SPLIT_PLACEHOLDER
SPLIT_LOG = SPLIT_LOG_PLACEHOLDER
# The program side (verifier::link::slot_weights): term i adds PW_COEF * factor * split
# column PW_COL to X_omega, or to P_fp when PW_FRAME. The factor is eta_bc * slot[PW_ARG]
# (kind 0), eta_mem * gm0 * mu[PW_ARG] (kind 1) or eta_mem * gm1 * mu[PW_ARG] (kind 2).
N_SPLIT_TERMS = N_SPLIT_TERMS_PLACEHOLDER
PW_COL = PW_COL_PLACEHOLDER
PW_FRAME = PW_FRAME_PLACEHOLDER
PW_KIND = PW_KIND_PLACEHOLDER
PW_ARG = PW_ARG_PLACEHOLDER
PW_COEF = PW_COEF_PLACEHOLDER
DEFER_STMT_CELLS = BYTECODE_VARS + 1
DEFER_STMT_BC_VALUE = BYTECODE_VARS
LINK_W_ARMS = MAX_PTR_WIDTH + 1 - BYTECODE_LOG  # the pointer widths from BYTECODE_LOG
# The aggregation transcript's label, whose fresh permutation seeds its sponge, and the zeros padding a child's words
# to whole rates (so every child starts with a full rate waiting).
AGG_LABEL_0 = AGG_LABEL_0_PLACEHOLDER
AGG_LABEL_1 = AGG_LABEL_1_PLACEHOLDER
AGG_CHILD_PAD = AGG_CHILD_PAD_PLACEHOLDER
AGG_CHILD_WORDS = 2 + DEFER_SIZE + DEFER_STMT_CELLS
# The statement digest's preimage: the STMT_HEADER header cells (the IV, then the
# leanXMSS and leanSPHINCS claim-list digests and the DA one), then the deferred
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
# Claims a declared claim list absorbs a loop frame: 85 cells, five block pairs. The
# list's bulk goes CLAIM_BIG claims a frame, BIG_GROUPS of those groups, so that the
# sponge state's trip through the heap is paid once per CLAIM_BIG claims; the rest
# CLAIM_GROUP a frame, then a `match` on the last group's count.
CLAIM_GROUP = CLAIM_GROUP_PLACEHOLDER
BIG_GROUPS = BIG_GROUPS_PLACEHOLDER
# A claim's cells in a list, 80 bytes: root[12..14] | P | root[0..12], the message's first 32 bytes (leanXMSS's from
# byte 30, wrapped), then M[32..36] | root[14..18] and eight zero bytes. A raw signature's check writes them
# (`verify_lean_xmss`, `verify_lean_sphincs`).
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
# A raw signature's claim cells, either scheme's, are CLAIM_INPUT hash-ready cells: EP0, EP1, then six cells of the
# message digest's padded block, R's two bytes in the first zero: leanXMSS's lanes 2 to 7 and 10 to 15, its leaf
# index zero, leanSPHINCS's lanes 2 to 7 and 12 to 16.
CLAIM_INPUT = CLAIM_INPUT_PLACEHOLDER
# A raw signature's claim hint: its CLAIM_INPUT cells, the third plus a 16-bit piece, then the cells the rows pinning
# them read (`canonical_claim`).
LX_CLAIM_HINT = LX_CLAIM_HINT_PLACEHOLDER
SP_CLAIM_HINT = SP_CLAIM_HINT_PLACEHOLDER
# A value read's cell 4, (0, x^32 u), times HI32_X16 is x^16 u.
HI32_X16 = HI32_X16_PLACEHOLDER
# leanXMSS's one-time public key's input, WOTS_BLOCKS blocks, as WOTS_STREAM grid cells: grid cell k is input cell
# k + 2, so value i of the stream sits at grid cell (8 + 18 i) // 16, byte (8 + 2 i) % 16.
WOTS_STREAM = WOTS_STREAM_PLACEHOLDER
WOTS_BLOCKS = WOTS_BLOCKS_PLACEHOLDER
# Lane 16's closing byte (`CLOSE`), the same in a cell's high limb, and the padding past a node's two values, byte 76:
# the high limb of message cell 4.
CLOSE = 2 ** 63
CLOSE_HI = 2 ** 127
PAD_NODE = 2 ** 96

# ----------------------------------------------------- leanXMSS (host-supplied)
# One tree of height LX_HEIGHT over keys of V chains, one per digit of the digest, which is a codeword when they sum to
# LX_TARGET_SUM. A value is 18 bytes, packed: every hash input is P | ADRSc | values, a KECCAK row's lanes in the even
# layout (`keccak_row`), P in the claim's cells EP0 = P[0..16] and EP1 = (P[16..18], 0).
LX_TARGET_SUM = LX_TARGET_SUM_PLACEHOLDER
LX_HEIGHT = LX_HEIGHT_PLACEHOLDER
# The path is dispatched LX_WINDOW index bits at a time (`lx_window`).
LX_WINDOW = LX_WINDOW_PLACEHOLDER
LX_WINDOWS = LX_HEIGHT // LX_WINDOW
LX_WINDOW_ARMS = 2 ** LX_WINDOW
# FRAME's lanes 8 and 9 of the digest input, one cell; its bytes in claim cells 4 and 5, and cell 7's constant bytes.
LX_FRAME = LX_FRAME_PLACEHOLDER
LX_D3_FRAME = LX_D3_FRAME_PLACEHOLDER
LX_M0_FRAME = LX_M0_FRAME_PLACEHOLDER
LX_PAD7 = LX_PAD7_PLACEHOLDER
# A T cell's type, byte 3 of lane 3: a node's TREE, the leaf's WOTS_PK.
LX_NODE_TYPE = LX_NODE_TYPE_PLACEHOLDER
LX_LEAF_TYPE = LX_LEAF_TYPE_PLACEHOLDER

# -------------------------------------------------- leanSPHINCS (host-supplied)
# The scheme's own letters, prefixed SP_: under each bottom leaf a FORS instance of SP_FORS_TREES trees of height
# SP_FORS_HEIGHT, and above them three layers of trees over WOTS+C keys of SP_V chains of SP_CHAIN_STEPS steps, of
# heights 5, 5 and 18 from the bottom. Every hash input is P | ADRSc | values, packed as leanXMSS's: P in the claim's
# cells EP0 and EP1, the layer at EP1's bit 16, and lane 3 of a key's T cells BE24(tree) | type | BE32(leaf) (`th_t`).
# A claim's CLAIM_INPUT cells hold its digest's block but for FRAME's lanes 8 to 11.
SP_TARGET_SUM = SP_TARGET_SUM_PLACEHOLDER
SP_V = SP_V_PLACEHOLDER
SP_CHAIN_STEPS = SP_CHAIN_STEPS_PLACEHOLDER
SP_CHAIN_LENGTH = SP_CHAIN_STEPS + 1
# A codeword's digits are dispatched one at a time, the encoding's first cell holding 2 SP_CELL_GROUPS of them, two a
# byte.
SP_CELL_GROUPS = 16
SP_FORS_TREES = SP_FORS_TREES_PLACEHOLDER
SP_FORS_HEIGHT = SP_FORS_HEIGHT_PLACEHOLDER
# A FORS leaf index is dispatched SP_FORS_HALF bits at a time, the low half first.
SP_FORS_HALF = SP_FORS_HEIGHT // 2
SP_FORS_ARMS = 2 ** SP_FORS_HALF
SP_FRAME_0 = SP_FRAME_0_PLACEHOLDER
SP_FRAME_1 = SP_FRAME_1_PLACEHOLDER
# FRAME's bytes in claim cell 4, and cell 7's constant bytes.
SP_D3_FRAME = SP_D3_FRAME_PLACEHOLDER
SP_PAD7 = SP_PAD7_PLACEHOLDER
SP_PK_TYPE = SP_PK_TYPE_PLACEHOLDER
SP_TREE_TYPE = SP_TREE_TYPE_PLACEHOLDER
SP_FORS_TYPE = SP_FORS_TYPE_PLACEHOLDER
SP_ROOTS_TYPE = SP_ROOTS_TYPE_PLACEHOLDER
SP_ENC_TYPE = SP_ENC_TYPE_PLACEHOLDER
# The one-time public key's input, SP_WOTS_BLOCKS blocks: grid cells 0 to SP_WOTS_STREAM - 1 hold the chain ends, the
# last block's other cells are padding alone.
SP_WOTS_STREAM = SP_WOTS_STREAM_PLACEHOLDER
SP_WOTS_BLOCKS = SP_WOTS_BLOCKS_PLACEHOLDER
# The FORS key's input: grid cells 0 to SP_ROOTS - 1 of its three blocks hold the roots and the padding's first byte,
# the rest of the last block is padding alone. The hashes over these keys assume their block counts and parities, which aggregation's hints.rs
# asserts.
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
# A word is a cell, so a value a transcript absorbs whole needs no check of its own.
# Exposing a word's K limbs is the one thing that does: the tower representation is
# unique, so proving that the exposed limbs are in K and weigh back to the word is the
# whole check, no equality to make, one less hint to distrust. A KECCAK cell's top limb
# is zero by the memory link, which binds the limb a hash input leaves out.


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
# A duplex sponge over Keccak-f in overwrite mode (fiat_shamir::FiatShamirState). The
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
    # no shift leaves the limb. The honest prover searches the u64 nonces while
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
def opening_query(cap, flags, eqw, queries, link, tabs, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    # One opened position: the hinted row hashed up its Merkle path, tied to the path whose run is at link[0], and
    # folded as the prover folded the lanes, into the query's fold cell, a dot product with the level's eq table eqw.
    # A level-0 row is one hinted K word a lane, its leaf image listing the lanes from the top down. A deeper row is
    # its leaf's hinted cells, three for every two E lanes, (c0, c1) (c2, c0') (c1', c2'): the middle one's limbs
    # exposed (`split_limbs`), they are the lanes again. Stores the path's run at link[1], before the walk reads
    # through it.
    query, tie = open_query(queries, n_last)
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
    walk_path(walk, run, query[GEN ** Q_WINS], link[GEN ** 0], tie, tabs, cap, flags, path_depth)
    return


def opening_first(cap, flags, eqw, queries, links, tabs, n_last, zeros, folds: Const, leaf_cells: Const, path_depth: Const):
    # A level-0 opening's odd first position, the first of all: tied to nothing, its run stored for
    # the path after it (`opening_query`). A function of its own, where its path's dispatches chain.
    opening_query(cap, flags, eqw, queries, links, tabs, n_last, zeros, 1, folds, leaf_cells, path_depth)
    return


def opening_queries(cap, flags, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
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
            opening_first(cap, flags, eqw, queries, links, tabs, n_last, zeros, folds, leaf_cells, path_depth)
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
            walk_a[0], walk_a[1], walk_b[0], walk_b[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_rows(eqw, query_a, query_b, folds, z))
            run_a = addr(walk_a)
            link[GEN ** 1] = run_a
            walk_path(walk_a, run_a, query_a[GEN ** Q_WINS], link[GEN ** 0], tie_a, tabs, cap, flags, path_depth)
            run_b = addr(walk_b)
            link[GEN ** 2] = run_b
            walk_path(walk_b, run_b, query_b[GEN ** Q_WINS], run_a, tie_b, tabs, cap, flags, path_depth)
        else:
            link = loop_links * xi
            opening_query(cap, flags, eqw, queries, link, tabs, n_last, 0, base, folds, leaf_cells, path_depth)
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
    # A level's Merkle cap, hinted and checked up to its root, the level's distinct query
    # positions walked into it (`opening_queries`), and the queries that repeat one
    # (`level_repeats`), which leaves every query's fold in its cell: for `level_residual`, or at
    # the final level for `final_folds`. Returns the root and lam^n_queries. At level 0 a leaf
    # image lists its lanes from the top down: the lanes a padding-free commitment leaves out are
    # its LEADING words, whose whole blocks the committer hashes once for all leaves. The flip is a
    # compile-time index. Every opened row folds by the eq table of the level's challenges.
    eqs = HeapBuf(GEN ** (2 ** (folds + 1) - 2))
    eqtree(alphas, eqs, folds)
    eqw = eqs * GEN ** (2 ** folds - 2)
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
    opening_queries(cap * GEN ** (2 ** (cap_depth + 1)), flags * GEN ** (2 ** cap_depth), eqw, queries, tabs, counts[0], odd_g, GEN ** (n_queries - 1), zeros, base, folds, leaf_cells, depth - cap_depth)
    level_repeats(queries, GEN ** n_queries / distinct_g, GEN ** (n_queries - 1))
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
    # <= 2^m, or at the PCS floor the least execution's placed words, put the honest zero
    # lanes under ZERO_LANES_CAP.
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


# ============================== inner-proof verification ============================
# The phases of `verify_sub`, in the order it runs them: the link (verifier::link), then
# the Keccak reduction, the ring switch and the stack's opening.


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
def split_count(count_g, low: Const):
    # count = 2^low q + r, r < 2^low, from count's SPLIT_COUNT_BITS advice bits: g^q and g^r.
    bits = StackBuf(SPLIT_COUNT_BITS)
    hint_decompose_bits_exponent(bits, count_g, SPLIT_COUNT_BITS)
    r_g = GEN ** 0
    q_g = GEN ** 0
    for k in unroll(0, SPLIT_COUNT_BITS):
        b = bits[k]
        bits[k] = b * b
        if const(k // low == 0):
            r_g *= 1 + b * (1 + GEN ** (2 ** k))
        else:
            q_g *= 1 + b * (1 + GEN ** (2 ** (k - low)))
    assert q_g ** const(2 ** low) * r_g == count_g
    return q_g, r_g


@inline
def squeeze_cells(sp, cells, n: Const):
    # n permutations with nothing waiting, each writing its four challenges (cells 2i and 2i + 1 of its output, as
    # challenge_from_state reads cells 0 and 1) to cells, in order. Returns the last output.
    no_rate = StackBuf(8)
    for i in unroll(0, n):
        sp = fs_perm(sp, no_rate, 0)
        for j in unroll(0, 4):
            cells[GEN ** (4 * i + j)] = sp[2 * j] + Y_SQ * sp[2 * j + 1]
    return sp


def squeeze_packed(sp, out, count_g):
    # A packed draw's count = log(count_g) permutations with nothing waiting (transcript::samples_packed), four
    # challenges each, into out in order: four permutations a loop frame, count = 4 h + r, then the r left. A record
    # per frame carries the sponge. Returns the last sponge.
    h_g, r_g = split_count(count_g, 2)
    recs = HeapBuf(h_g * GEN)
    recs[GEN ** 0] = sp
    for xk in mul_range(1, h_g):
        last = squeeze_cells(recs[xk], out * xk ** 16, 4)
        recs[xk * GEN] = fs_ptr(last)
    tail = recs[h_g]
    end = match(log(r_g), range(0, 4), lambda k: squeeze_packed_last(tail, out * h_g ** 16, k))
    return end


def squeeze_packed_last(sp, cells, k: Const):
    # squeeze_packed's last k < 4 permutations.
    if const(k == 0):
        end = sp
    else:
        last = squeeze_cells(sp, cells, k)
        end = fs_ptr(last)
    return end


@inline
def link_round(sp, cur, cl, out, n_tail: Const):
    # One plain sum-check round (transcript::sumcheck_round_poly with no eq factor): c0 and the n_tail coefficients
    # from c2 on are sent, c1 = claim + their sum, then the challenge y. Returns the sponge; out takes y, the cursor
    # and the claim.
    rate = StackBuf(8)
    tail = StackBuf(LINK_TAIL_CAP)
    c0, cur = fs_next(rate, 0, cur)
    for j in unroll(0, n_tail):
        if const((j + 1) % 4 == 0):
            sp = fs_perm(sp, rate, 4)
            rate = StackBuf(8)
        x, cur = fs_next(rate, (j + 1) % 4, cur)
        tail[j] = x
    sp, y = squeeze(sp, rate, n_tail % 4 + 1)
    acc = tail[n_tail - 1]
    tsum = tail[n_tail - 1]
    for j in unroll(1, n_tail):
        acc = acc * y + tail[n_tail - 1 - j]
        tsum = tsum + tail[n_tail - 1 - j]
    acc = acc * y + (cl + tsum)
    out[0] = y
    out[1] = cur
    out[2] = acc * y + c0
    return sp


def link_rounds(sp, cursor, claim, point, count_g, n_tail: Const):
    # count = log(count_g) link_round's, into point[0..count): four a loop frame, count = 4 h + r, then the r left,
    # their record after the last frame's. A record carries the sponge, the cursor and the claim between loop frames.
    h_g, r_g = split_count(count_g, 2)
    recs = HeapBuf((h_g * GEN * GEN) ** LINK_REC)
    recs[GEN ** 0] = sp
    recs[GEN ** 1] = cursor
    recs[GEN ** 2] = claim
    for xk in mul_range(1, h_g):
        rd = recs * xk ** LINK_REC
        pts = point * xk ** 4
        o0 = StackBuf(3)
        sp0 = link_round(rd[GEN ** 0], rd[GEN ** 1], rd[GEN ** 2], o0, n_tail)
        pts[GEN ** 0] = o0[0]
        o1 = StackBuf(3)
        sp1 = link_round(sp0, o0[1], o0[2], o1, n_tail)
        pts[GEN ** 1] = o1[0]
        o2 = StackBuf(3)
        sp2 = link_round(sp1, o1[1], o1[2], o2, n_tail)
        pts[GEN ** 2] = o2[0]
        o3 = StackBuf(3)
        sp3 = link_round(sp2, o2[1], o2[2], o3, n_tail)
        pts[GEN ** 3] = o3[0]
        nxt = rd * GEN ** LINK_REC
        fs_store(nxt, 0, 1, sp3)
        nxt[GEN ** 1] = o3[1]
        nxt[GEN ** 2] = o3[2]
    last = recs * h_g ** LINK_REC
    out = last * GEN ** LINK_REC
    done = match(log(r_g), range(0, 4), lambda k: link_rounds_last(last, out, point * h_g ** 4, n_tail, k))
    return out[GEN ** 0], out[GEN ** 1], out[GEN ** 2]


def link_rounds_last(rd, out, pts, n_tail: Const, k: Const):
    # link_rounds' last k < 4 rounds, from record rd into record out, their challenges at pts[0..k).
    if const(k == 0):
        out[GEN ** 0] = rd[GEN ** 0]
        out[GEN ** 1] = rd[GEN ** 1]
        out[GEN ** 2] = rd[GEN ** 2]
    else:
        o0 = StackBuf(3)
        sp0 = link_round(rd[GEN ** 0], rd[GEN ** 1], rd[GEN ** 2], o0, n_tail)
        pts[GEN ** 0] = o0[0]
        if const(k == 1):
            fs_store(out, 0, 1, sp0)
            out[GEN ** 1] = o0[1]
            out[GEN ** 2] = o0[2]
        else:
            o1 = StackBuf(3)
            sp1 = link_round(sp0, o0[1], o0[2], o1, n_tail)
            pts[GEN ** 1] = o1[0]
            if const(k == 2):
                fs_store(out, 0, 1, sp1)
                out[GEN ** 1] = o1[1]
                out[GEN ** 2] = o1[2]
            else:
                o2 = StackBuf(3)
                sp2 = link_round(sp1, o1[1], o1[2], o2, n_tail)
                pts[GEN ** 2] = o2[0]
                fs_store(out, 0, 1, sp2)
                out[GEN ** 1] = o2[1]
                out[GEN ** 2] = o2[2]
    return 0


def link_row_side(sp, cursor, claim, chi, q_point, g_n, d: Const):
    # The row rounds, then the pointer-column rounds, at d >= 2 chunks a pointer (link::round_coefficients): d + 1
    # and d coefficients past c1.
    sp, cursor, claim = link_rounds(sp, cursor, claim, chi, g_n, d + 1)
    sp, cursor, claim = link_rounds(sp, cursor, claim, q_point, GEN ** LINK_Q_VARS, d)
    return sp, cursor, claim


def chunk_d(w: Const):
    # g^d, d the chunks of a w-bit pointer (link::Chunks).
    return GEN ** CHUNK_D[w]


def message_squeeze(sp, msg, n: Const):
    # The n words at msg absorbed as transcript scalars, four a permutation, then the permutation the next challenge
    # comes from. Returns the sponge and the challenge.
    rate = StackBuf(8)
    for pos in unroll(0, n):
        if pos % 4 == 0:
            if pos != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        fs_pack(rate, pos % 4, msg[GEN ** pos], DS_OBSERVE)
    sp, challenge = squeeze(sp, rate, (n + 3) % 4 + 1)
    return fs_ptr(sp), challenge


def table_size(rows, bits, h: Const):
    # Certify h against the table's row count and keep its bits: the advice is the bits
    # of rows + (2^h - 1), the complements of the row count's low bits, then its bit h,
    # set only alone. Returns g^rows and the least-height test's terms.
    word = rows + const(2 ** h - 1)
    hint_decompose_bits(bits, word, h + 1)
    g_rows = GEN ** 0
    for k in unroll(0, h):
        c = bits[GEN ** k]
        bits[GEN ** k] = c * c
        g_rows *= 1 + (1 + c) * (1 + GEN ** (2 ** k))
    top = bits[GEN ** h]
    bits[GEN ** h] = top * top
    g_rows *= 1 + top * (1 + GEN ** (2 ** h))
    if const(h == 0):
        low = 0
        lead = 1
        rest = 1
    else:
        below = 0
        for k in unroll(1, h):
            below = below * 2 + bits[GEN ** (h - 1 - k)]
        low = below + bits[GEN ** (h - 1)] * (2 ** (h - 1))
        lead = top + 1 + bits[GEN ** (h - 1)]
        rest = top + below + const(2 ** (h - 1) - 1)
    assert low + top * (2 ** h) == word
    assert top * (low + const(2 ** h - 1)) == 0
    return g_rows, lead, rest


def table_point(theta, tau, chi, bits, h: Const):
    # A table at its row point chi[..h], from its row count's complement bits: its row
    # weight theta sum_{u < rows} eq(tau, u) eq(chi, u) (link::omega_at, by prefix_sum's
    # walk from the top), LT_rows(chi) and eq(tau, chi).
    full = StackBuf(N_ROW_LOGS + 1)
    low = StackBuf(N_ROW_LOGS)
    high = StackBuf(N_ROW_LOGS)
    full[0] = 1
    pad = 1
    for k in unroll(0, h):
        t = tau[GEN ** k]
        x = chi[GEN ** k]
        hi = t * x
        e = 1 + t + x
        low[k] = hi + e
        high[k] = hi
        full[k + 1] = full[k] * e
        c = bits[GEN ** k]
        pad = c * x + (c + x) * pad
    top = bits[GEN ** h]
    total = top * full[h]
    prefix = 1
    for jj in unroll(0, h):
        j = h - 1 - jj
        bit = 1 + bits[GEN ** j]
        total = total + bit * prefix * low[j] * full[j]
        prefix = prefix * (low[j] + bit * (high[j] + low[j]))
    return theta * total, 1 + (1 + top) * pad, full[h]


def state_ends(zeta, cbits, w: Const):
    # eq(zeta[..w], 0) and eq(zeta[..w], cycles), the state identity's ends.
    e0 = 1
    ec = 1
    for k in unroll(0, w):
        z = zeta[GEN ** k]
        e0 = e0 * (1 + z)
        ec = ec * (1 + cbits[GEN ** k] + z)
    return e0, ec


def index_side(r, zeta, below, w: Const):
    # At the index point r[..w]: index_mle, eq(zeta, r), its shift by one (link::shift_eq),
    # and below[k] = prod_{k <= i < w} (1 + r_i) for k <= w (link's `below`).
    idx = index_mle(r, w)
    eqzr = 1
    shz = 0
    carry = 1
    for k in unroll(0, w):
        x = r[GEN ** k]
        z = zeta[GEN ** k]
        e = 1 + z + x
        shz = shz * e + carry * (1 + x) * z
        carry = carry * x * (1 + z)
        eqzr = eqzr * e
    below[GEN ** w] = 1
    acc = 1
    for kk in unroll(0, w):
        k = w - 1 - kk
        acc = acc * (1 + r[GEN ** k])
        below[GEN ** k] = acc
    return idx, eqzr, shz


def one_plus_suffixes(chain, a, n: Const):
    # chain[k] = prod_{k <= i < n} (1 + a_i), for k <= n.
    chain[GEN ** n] = 1
    v = 1
    for kk in unroll(0, n):
        k = n - 1 - kk
        v = v * (1 + a[GEN ** k])
        chain[GEN ** k] = v
    return 0


@inline
def link_form(sent, f: Const):
    # Form f over the sent values: its terms TERM_COEF * a * b, a missing factor one.
    acc = 0
    for j in unroll(FORM_START[f], FORM_START[f + 1]):
        if const(TERM_A[j] == LINK_NO_POS):
            term = TERM_COEF[j]
        elif const(TERM_B[j] == LINK_NO_POS):
            term = TERM_COEF[j] * sent[GEN ** TERM_A[j]]
        else:
            term = TERM_COEF[j] * sent[GEN ** TERM_A[j]] * sent[GEN ** TERM_B[j]]
        acc = acc + term
    return acc


def link_terminal(r, sent, coef, shifts, cert_w, nu, rest, claim, w: Const):
    # The summand at the end point (link::Functionals::summand) from the pointer words'
    # 64 bit-slices, at the w-bit chunking: (coef D_0 + sum_s c_s T_s) prod_{i >= 1} D_i,
    # T_s chunk 0 read s further inside its window (zero past it), and the mirror
    # certificate, chunk i under cert_w nu_i. `rest` is eq0(q) times the base terms.
    d = CHUNK_D[w]
    # Chunk i's eq table at stride `step`, twice the widest chunk's (chunk 0's) size.
    step = const(2 ** (CHUNK_WIDTH[CHUNK_CAP * w] + 1))
    eqs = HeapBuf(GEN ** (CHUNK_D[w] * step))
    for i in unroll(0, d):
        eqtree(r * GEN ** CHUNK_IDX[CHUNK_CAP * w + i], eqs * GEN ** (step * i), CHUNK_WIDTH[CHUNK_CAP * w + i])
    sl = sent * GEN ** LINK_N_SENT
    vals = StackBuf(LINK_VALS_CAP)
    # D_i at r_i and at 1 + r_i.
    for i in unroll(0, d):
        n = 2 ** CHUNK_WIDTH[CHUNK_CAP * w + i]
        ws = CHUNK_WORD[CHUNK_CAP * w + i]
        at = step * i + n - 2
        acc = 0
        accr = 0
        for v in unroll(0, n):
            s_v = sl[GEN ** (ws + v)]
            acc = acc + eqs[GEN ** (at + v)] * s_v
            accr = accr + eqs[GEN ** (at + n - 1 - v)] * s_v
        vals[i] = acc
        vals[d + i] = accr
    # Chunk 0's factor: coef D_0 and each shift s's T_s under c_s.
    n0 = 2 ** CHUNK_WIDTH[CHUNK_CAP * w]
    low = coef * vals[0]
    for s in unroll(1, LINK_MAX_SHIFT + 1):
        acc = 0
        for v in unroll(0, n0):
            if const((v + s) // n0 == 0):
                acc = acc + eqs[GEN ** (n0 - 2 + v + s)] * sl[GEN ** v]
        low = low + shifts[GEN ** (s - 1)] * acc
    for i in unroll(1, d):
        low = low * vals[i]
    cert = 0
    for i in unroll(0, d):
        ci = cert_w * nu[GEN ** i]
        mirror = 1
        for k in unroll(CHUNK_IDX[CHUNK_CAP * w + i], CHUNK_IDX[CHUNK_CAP * w + i] + CHUNK_WIDTH[CHUNK_CAP * w + i]):
            x = r[GEN ** k]
            mirror = mirror * (x * x + x)
        cert = cert + ci * (vals[i] * vals[d + i] + mirror)
    assert low + cert + rest == claim
    return 0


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
    # Returns the sponge, the permutation taking the last slices, whose four challenges lead the ring switch's packed
    # draw, and the cursor.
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
    return fs_ptr(sp), cursor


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


def rs_eq_rows_all(row, zs, ps, n: Const):
    # rs_eq_rows keeping every row: rows 1..n past `row`, 64 cells apart, row i + 1 being
    # row i times (zs_i^(2^k) + ps_i) at k.
    if const(n != 0):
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
                row[GEN ** (BASE_FIELD_BITS * (i + 1) + k)] = acc
    return 0


def ring_rows(chain, zs, ps, c_table, count_g):
    # Rows 0..count of 64 cells (row m at chain g^(64 m)): c_k prod_{n < m} (zs_n^(2^k) + ps_n),
    # RS_CHUNK coordinates an iteration, count = RS_CHUNK q + r pinned from advice bits.
    for k in unroll(0, BASE_FIELD_BITS):
        chain[GEN ** k] = c_table[GEN ** k]
    q_g, r_g = split_count(count_g, RS_CHUNK_BITS)
    for xq in mul_range(1, q_g):
        base = xq ** RS_CHUNK
        done = rs_eq_rows_all(chain * base ** BASE_FIELD_BITS, zs * base, ps * base, RS_CHUNK)
    base = q_g ** RS_CHUNK
    done = match(log(r_g), range(0, RS_CHUNK), lambda n: rs_eq_rows_all(chain * base ** BASE_FIELD_BITS, zs * base, ps * base, n))
    return


def ring_cols(row, scl, msk, n: Const):
    # sum_q msk_q sum_k row_k scl_q^(2^k) over n columns sharing `row`: a ring piece's weight
    # (ring_switch::ring_weight) from its point's row, its scale and its placement's weight above its point.
    rs = StackBuf(BASE_FIELD_BITS)
    for k in unroll(0, BASE_FIELD_BITS):
        rs[k] = row[GEN ** k]
    total = 0
    for q in unroll(0, n):
        acc = 0
        sv = scl[GEN ** q]
        for k in unroll(0, BASE_FIELD_BITS):
            acc = acc + rs[k] * sv
            if const(k != BASE_FIELD_BITS - 1):
                sv = sv * sv
        total = total + acc * msk[GEN ** q]
    return total


def check_stack_terminal(g_squares, kappa_base, col_offsets, gmv, chi, g_n, r_pt, g_log_mem, below_mem, rm, z_vals, eq_q, c_table, rho, lam, point, point1, inner_total, yr_at_tail, sumcheck_target, ood_z):
    # Every stack claim's weight at the opening point, batched by the powers of lam in the native order: the ring
    # claim (the Keccak inputs' on q_keccak, then the pointer columns' as rho times theirs, rho in each column's
    # scale), the memory term, the sent columns, the public input's three, the OOD sample. A claim at row point p on a
    # column of 2^kappa words is eq(p, x[..kappa]) times the column's selector; a column on a slot of q_keccak puts
    # the slot's bits between the two. point1 = 1 + point holds each coordinate's eq factor against a zero bit.
    rchi = HeapBuf((g_n * GEN) ** BASE_FIELD_BITS)
    pmask = HeapBuf(N_POINTERS)
    rq = HeapBuf(N_POINTERS)
    chain_chi = HeapBuf(EQ_CHAIN_ARMS + 1)
    chain_r = HeapBuf(EQ_CHAIN_ARMS + 1)
    pi_chain = HeapBuf(SIZE_BITS + 1)
    tq = HeapBuf(2 ** (QKECCAK_SLOT_LOG + 1) - 2)
    ood_chain = HeapBuf(MAX_STACK_LOG + 1)
    kb = StackBuf(N_TABLES + 2)
    for i in unroll(0, N_TABLES + 2):
        kb[i] = kappa_base[GEN ** i]
    # Every block's selector, from its certified offset and log size (certify_placement).
    sel_eq = selector_tables(point, point1)
    sel_g = g_squares * GEN ** SIZE_BITS  # exponent_tables' constant nibble shares
    sel = StackBuf(N_COMMITTED_COLS)
    for c in unroll(0, N_COMMITTED_COLS):
        offset = col_offsets[GEN ** c]
        kappa_g = kb[COL_KAPPA_SRC[c]] * GEN ** COL_KAPPA_ADJ[c]
        sel[c] = match(log(kappa_g), range(0, N_COLUMN_LOGS), lambda kappa: column_selector(offset, sel_eq, sel_g, kappa))
    h5_g = kb[2 + TABLE_KECCAK]
    kq_g = h5_g * GEN ** QKECCAK_SLOT_LOG
    sel_m0 = sel[0]
    sel_m1 = sel[1]
    sel_m2 = sel[2]
    sel_qk = sel[QKECCAK_BLOCK]

    # q_keccak's ring claim at the Keccak opening's point, its scale one.
    w_total = ring_switch_weight(z_vals, point1, c_table, kq_g) * sel_qk

    # The pointer columns' ring claim, column q scaled by rho eq(q_point, q): their map is v -> Phi(rho v), so rho
    # joins each column's scale and the rows take the map's c_k. A table's columns share its row point chi[..h_t],
    # hence one row, Frobenius being additive; a column on a q_keccak slot sits in KECCAK, at h5.
    for q in unroll(0, N_POINTERS):
        rq[GEN ** q] = rho * eq_q[GEN ** (EQ_Q_AT + q)]
    ring_rows(rchi, chi, point1, c_table, g_n)
    # A slot's bits sit right above h5, q_keccak being aligned to its size.
    eqtree(point * h5_g, tq, QKECCAK_SLOT_LOG)
    w_link = 0
    for t in unroll(0, N_TABLES):
        if const(PTR_START[t + 1] != PTR_START[t]):
            for q in unroll(PTR_START[t], PTR_START[t + 1]):
                b = PTR_BLOCK[q]
                if const(b // N_COMMITTED_COLS == 0):
                    pmask[GEN ** q] = sel[b]
                else:
                    pmask[GEN ** q] = tq[GEN ** (2 ** QKECCAK_SLOT_LOG - 2 + b - N_COMMITTED_COLS)] * sel_qk
            row = rchi * kb[2 + t] ** BASE_FIELD_BITS
            w_link = w_link + ring_cols(row, rq * GEN ** PTR_START[t], pmask * GEN ** PTR_START[t], const(PTR_START[t + 1] - PTR_START[t]))
    w_total = w_total + w_link

    # The memory term at r[..log_mem], on the three limbs, a word's limb i weighing Y^i.
    eq_prefix_chain(chain_r, 1, r_pt, point1, g_log_mem)
    w_mem = chain_r[g_log_mem] * below_mem * (sel_m0 + Y_TOWER * sel_m1 + Y_SQ * sel_m2)

    # The public input's claims at [rm, 0, ..], log_mem >= 1 coordinates.
    pi_chain[GEN ** 0] = 1
    pi_chain[GEN ** 1] = rm + point1[GEN ** 0]
    for xk in mul_range(GEN, g_log_mem):
        pi_chain[xk * GEN] = pi_chain[xk] * point1[xk]
    pi_eq = pi_chain[g_log_mem]

    # The OOD sample's claim closes the batch: eq(z, .) over the stack's m variables.
    eq_prefix_chain(ood_chain, 1, ood_z, point1, gmv)

    # The claims after the ring claim by Horner in lam, from the last: the OOD sample, the public input's three, the
    # sent columns (each at its table's row point, on its own block or a slot of q_keccak), the memory term.
    eq_prefix_chain(chain_chi, 1, chi, point1, g_n)
    acc = ood_chain[gmv]
    acc = acc * lam + pi_eq * sel_m2
    acc = acc * lam + pi_eq * sel_m1
    acc = acc * lam + pi_eq * sel_m0
    slot_eq = chain_chi[h5_g] * sel_qk
    for jj in unroll(0, LINK_N_SENT):
        j = LINK_N_SENT - 1 - jj
        if const(SENT_TARGET[j] != LINK_NO_POS):
            if const(SENT_TARGET[j] // N_COMMITTED_COLS == 0):
                b = SENT_TARGET[j]
                wgt = chain_chi[kb[COL_KAPPA_SRC[b]]] * sel[b]
            else:
                wgt = slot_eq * tq[GEN ** (2 ** QKECCAK_SLOT_LOG - 2 + SENT_TARGET[j] - N_COMMITTED_COLS)]
            acc = acc * lam + wgt
    acc = acc * lam + w_mem
    w_total = w_total + acc * lam
    assert (inner_total + w_total) * yr_at_tail == sumcheck_target
    return


def verify_sub(pi_0, pi_1, iv_0, iv_1, g_squares, defer_out):
    # In-circuit verification of ONE inner proof for the statement (pi_0, pi_1),
    # mirroring `crates/verifier` step for step; the `# ---- ... ----` headers below run
    # in that order. All proof data is hinted HERE, so each call pops the next
    # sub-proof's entry of every witness stream and the body lowers once. The
    # exponent tables are shared read-only; the deferred claim goes to `defer_out`.
    tabs = g_squares * GEN ** WIN_TAB_AT
    h_logs = HeapBuf(N_TABLES)
    rows_bits = HeapBuf(N_TABLES * ROW_BITS)
    cbits = HeapBuf(MAX_PTR_WIDTH)
    shape = HeapBuf(4)
    chal = HeapBuf(LINK_CHAL_CAP)
    slot = HeapBuf(30)
    r_pt = HeapBuf(MAX_PTR_WIDTH)
    below = HeapBuf(MAX_PTR_WIDTH + 1)
    splitv = HeapBuf(N_SPLIT)
    chi = HeapBuf(MAX_PTR_WIDTH)
    q_point = HeapBuf(LINK_Q_VARS)
    eq_q = HeapBuf(2 ** (LINK_Q_VARS + 1) - 2)
    corners = HeapBuf(MAX_PTR_WIDTH + 1)  # entry h: prod_{h <= i < n} (1 + chi_i), a table of 2^h rows
    shifts = HeapBuf(LINK_MAX_SHIFT)
    ood_z = HeapBuf(MAX_STACK_LOG)
    z_vals = HeapBuf(QKECCAK_VARS_CAP)
    kslices = HeapBuf(BASE_FIELD_BITS)
    # The KECCAK table's point, then the Keccak reduction's segment.
    rho_k = HeapBuf(SIZE_BITS + KECCAK_SEG_LOG)
    word_weights = HeapBuf(KECCAK_OUT_WORDS + KECCAK_IN_WORDS)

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
    # match scrutinees). log_mem is reassembled from its advice-decomposed bits. A
    # table's log height is advice, certified below to be the least holding its rows,
    # above its floor.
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
    g_log_mem = g_power_of_word(log_mem_word)
    assert log(g_log_mem) < MAX_LOG_MEM + 1  # native log_mem <= MAX_LOG_MEM
    assert log(g_log_mem / GEN ** MIN_LOG_MEM) < COUNT_BITS  # native MIN_LOG_MEM <= log_mem
    hint_witness(h_logs[0:N_TABLES], "table_logs")
    # kappa_base maps a kappa source index to its certified log (source 0 = const via
    # the baked adj). Each block's kappa then DERIVES from its structural source as a
    # compile-time offset off a certified log: no hint, and nothing left free.
    kappa_base = HeapBuf(N_TABLES + 2)
    kb = StackBuf(N_TABLES + 2)  # the same, in the frame
    kb[0] = 1
    kb[1] = g_log_mem
    for t in unroll(0, N_TABLES):
        kb[2 + t] = h_logs[GEN ** t]
    for i in unroll(0, N_TABLES + 2):
        kappa_base[GEN ** i] = kb[i]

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

    # ---- the shape: heights, cycles, rounds, pointer width ----
    # A table's height is the least power of two holding its rows, or its floor; the
    # cycles are the rows' sum; the pointer width w = max(bitlen(cycles), log_mem, kbc)
    # is at most MAX_PTR_WIDTH (link::Chunks). Then every log height is at most w too.
    g_cycles = GEN ** 0
    for t in unroll(0, N_TABLES):
        hh = kb[2 + t]
        assert log(hh) < N_ROW_LOGS
        rows = table_rows[GEN ** t]
        bits_t = rows_bits * GEN ** (ROW_BITS * t)
        g_rows, lead, rest = match(log(hh), range(0, N_ROW_LOGS), lambda h: table_size(rows, bits_t, h))
        if FLOORS[t] == 0:
            assert lead == 1
            assert rest != 0
        else:
            assert log(hh / GEN ** FLOORS[t]) < N_ROW_LOGS
            if hh != GEN ** FLOORS[t]:
                assert lead == 1
                assert rest != 0
        g_cycles *= g_rows
    hint_decompose_bits_exponent(cbits, g_cycles, MAX_PTR_WIDTH)
    rebuilt = GEN ** 0
    for k in unroll(0, MAX_PTR_WIDTH):
        b = cbits[GEN ** k]
        cbits[GEN ** k] = b * b
        rebuilt *= 1 + b * (1 + GEN ** (2 ** k))
    assert rebuilt == g_cycles
    # g^n_rows (the tallest height), g^w, whether w is the cycles' bit length, and g^p for
    # the p permutations that draw the link's packed challenges.
    hint_witness(shape[0:4], "link_shape")
    g_n = shape[GEN ** 0]
    g_w = shape[GEN ** 1]
    flag = shape[GEN ** 2]
    tallest = 1
    for t in unroll(0, N_TABLES):
        assert log(g_n / kb[2 + t]) < N_ROW_LOGS
        tallest = tallest * (g_n + kb[2 + t])
    assert tallest == 0
    assert log(g_w * INV_GEN ** BYTECODE_LOG) < LINK_W_ARMS
    assert log(g_w / g_log_mem) < N_ROW_LOGS
    assert_small_g_power(g_squares[g_w] * INV_GEN / g_cycles, g_squares)  # cycles < 2^w
    assert flag * flag == flag
    if flag == 1:
        assert_small_g_power(g_cycles / g_squares[g_w * INV_GEN], g_squares)  # 2^(w - 1) <= cycles
    else:
        assert (g_w + g_log_mem) * (g_w + GEN ** BYTECODE_LOG) == 0
    g_d = match(log(g_w * INV_GEN ** BYTECODE_LOG), range(0, LINK_W_ARMS), lambda k: chunk_d(k + BYTECODE_LOG))

    # ---- the committed size: placement, then g^m, m = max(log2_ceil(sum_blocks 2^kappa), PCS_MIN_MU) ----
    g_total, col_offsets = certify_placement(kappa_base, g_squares)
    gmv = log2_ceil_in_the_exponent(g_total, g_squares, PCS_MIN_MU, SIZE_BITS)  # g^m
    size_sel = gmv * LIG_MIN_SHIFT_INV  # g^(m - MIN)
    assert log(size_sel) < LIG_N_LOG_SIZES

    # ---- the root's OOD sample (verifier read_ood) ----
    # z of the stack's m variables, the first drawn by the permutation that takes the
    # root's halves, then the stack's value at z.
    sp, z_first = squeeze(sp, rate, (N_TABLES + 3) % 4 + 1)
    fs_out = fs_ptr(sp)
    fs0 = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda s: squeeze_point_from(fs_out, z_first, ood_z, LIG_MIN_LOG_SIZE + s))
    rate = StackBuf(8)
    ood_value, cursor = fs_next(rate, 0, cursor)

    # ---- the link's challenges (verifier::link::verify_link) ----
    # One packed draw, four challenges a permutation, the first taking the OOD value: the
    # fixed-count ones first, then tau, zeta and nu. The hinted count p is the one with
    # 4 p - 4 < count <= 4 p.
    g_p = shape[GEN ** 3]
    over = g_p ** 4 / (GEN ** LINK_FIXED * g_n * g_w * g_d)
    vanish = 1
    for j in unroll(0, 4):
        vanish = vanish * (over + GEN ** j)
    assert vanish == 0
    sp = fs_perm(fs0, rate, 1)
    for j in unroll(0, 4):
        chal[GEN ** j] = sp[2 * j] + Y_SQ * sp[2 * j + 1]
    fs0 = squeeze_packed(fs_ptr(sp), chal * GEN ** 4, g_p * INV_GEN)
    theta = chal
    gam = theta * GEN ** N_TABLES
    gs0 = gam[GEN ** 0]
    gs1 = gam[GEN ** 1]
    # On the address, the word and the presence.
    gm0 = gam[GEN ** 2]
    gm1 = gam[GEN ** 3]
    gm2 = gam[GEN ** 4]
    mu = gam * GEN ** 5
    alpha = mu * GEN ** N_ACCESSES
    etas = alpha * GEN ** LOG2_BYTECODE_COLS
    eta_mem = etas[GEN ** 0]
    eta_bc = etas[GEN ** 1]
    # The mirror certificates' coefficients: pointer column q's chunk c takes eps_q nu_c.
    eps = etas * GEN ** 2
    tau = eps * GEN ** N_POINTERS
    zeta = tau * g_n
    nu = zeta * g_w
    eqtree(alpha, slot, LOG2_BYTECODE_COLS)
    slot = slot * GEN ** (2 ** LOG2_BYTECODE_COLS - 2)  # eq(alpha, .) over the 16 slots

    # ---- the index side ----
    # The state identity: sum_j eq(zeta, j) A(j) + eq(zeta, j + 1) B(j) = eq(zeta, 0) s_init + eq(zeta, cycles) s_fin,
    # a state s being 1 + gs0 pc + gs1 fp.
    e0, ec = match(log(g_w * INV_GEN ** BYTECODE_LOG), range(0, LINK_W_ARMS), lambda k: state_ends(zeta, cbits, k + BYTECODE_LOG))
    claim = e0 * (1 + gs0 + gs1) + ec * (1 + gs0 * GEN ** (2 ** BYTECODE_LOG - 1) + gs1)
    fs0, cursor, claim = link_rounds(fs0, cursor, claim, r_pt, g_w, 1)
    # The memory term at r, then the five fresh coefficients, one packed draw, its first permutation taking it.
    rate = StackBuf(8)
    m1, cursor = fs_next(rate, 0, cursor)
    sp = fs_perm(fs0, rate, 1)
    cert = sp[0] + Y_SQ * sp[1]
    jump_0 = sp[2] + Y_SQ * sp[3]
    jump_1 = sp[4] + Y_SQ * sp[5]
    jump_2 = sp[6] + Y_SQ * sp[7]
    no_rate = StackBuf(8)
    sp = fs_perm(sp, no_rate, 0)
    jump_3 = sp[0] + Y_SQ * sp[1]
    fs0 = fs_ptr(sp)
    idx, eqzr, shz = match(log(g_w * INV_GEN ** BYTECODE_LOG), range(0, LINK_W_ARMS), lambda k: index_side(r_pt, zeta, below, k + BYTECODE_LOG))
    eq0_r = below[GEN ** 0]
    below_mem = below[g_log_mem]
    below_bc = below[GEN ** BYTECODE_LOG]
    # The split program at r[..kbc]: advice, the claim this proof raises (link::ProgramCheck). The program side
    # weighs it into X_omega (on the rows' weight) and P_fp (on omega fp).
    hint_witness(splitv[0:N_SPLIT], "split_values")
    em_g0 = eta_mem * gm0
    em_g1 = eta_mem * gm1
    program = 0
    frame_program = 0
    for i in unroll(0, N_SPLIT_TERMS):
        if const(PW_KIND[i] == 0):
            pw_f = eta_bc * slot[GEN ** PW_ARG[i]]
        elif const(PW_KIND[i] == 1):
            pw_f = em_g0 * mu[GEN ** PW_ARG[i]]
        else:
            pw_f = em_g1 * mu[GEN ** PW_ARG[i]]
        pw_t = PW_COEF[i] * pw_f * splitv[GEN ** PW_COL[i]]
        if const(PW_FRAME[i] == 0):
            program = program + pw_t
        else:
            frame_program = frame_program + pw_t
    y_mem = gm0 * idx + gm2 * below_mem + gm1 * m1
    x_bc = eta_bc * slot[GEN ** 1] * idx + below_bc * (eta_bc * slot[GEN ** 2] + program)
    p_fp = below_bc * frame_program

    # ---- the row side ----
    assert log(g_d * INV_GEN ** LINK_D_MIN) < LINK_D_ARMS
    fs0, cursor, claim = match(log(g_d * INV_GEN ** LINK_D_MIN), range(0, LINK_D_ARMS), lambda k: link_row_side(fs0, cursor, claim, chi, q_point, g_n, k + LINK_D_MIN))
    eqtree(q_point, eq_q, LINK_Q_VARS)
    assert log(g_n) < EQ_CHAIN_ARMS
    done = match(log(g_n), range(0, EQ_CHAIN_ARMS), lambda n: one_plus_suffixes(corners, chi, n))
    # The tables' sent columns, then the pointer words' 64 bit-slices, one message read where it lies in the
    # stream; the public-input challenge rm is the next permutation's.
    sent = cursor
    fs0, rm = message_squeeze(fs0, sent, LINK_N_SENT + BASE_FIELD_BITS)
    cursor = cursor * GEN ** (LINK_N_SENT + BASE_FIELD_BITS)

    # ---- the summand at the end point ----
    coef = 0
    base = 0
    cert_w = 0
    fq = StackBuf(N_POINTERS)  # eq(q_point, q) * corner * omega, per pointer
    acc_gm = StackBuf(N_ACCESSES)  # mu * gate, per access
    for t in unroll(0, N_TABLES):
        hh = kb[2 + t]
        bits_t = rows_bits * GEN ** (ROW_BITS * t)
        th = theta[GEN ** t]
        omega, act, eq_tau = match(log(hh), range(0, N_ROW_LOGS), lambda h: table_point(th, tau, chi, bits_t, h))
        corner = corners[hh]
        pc_t = sent[GEN ** STATE_PC[t]]
        fp_t = sent[GEN ** STATE_FP[t]]
        nx0 = link_form(sent, STATE_NEXT0[t])
        nx1 = link_form(sent, STATE_NEXT1[t])
        # The cycle pointer's weight: its row's state and successor under eq(zeta, r) and its shift.
        s_weight = eqzr * (1 + gs0 * pc_t + gs1 * fp_t) + shz * (1 + gs0 * nx0 + gs1 * nx1)
        r_bc = slot[GEN ** 1] * pc_t + slot[GEN ** 2] + slot[GEN ** 3] * GEN ** t
        for i in unroll(0, BC_OP_START[t + 1] - BC_OP_START[t]):
            r_bc = r_bc + slot[GEN ** BC_OP_SLOT[BC_OP_START[t] + i]] * link_form(sent, BC_OP_FORM[BC_OP_START[t] + i])
        memory = 0
        for a in unroll(ACC_START[t], ACC_START[t + 1]):
            if const(ACC_GATE[a] == LINK_NO_POS):
                gm_a = mu[GEN ** a]
            else:
                gm_a = mu[GEN ** a] * sent[GEN ** ACC_GATE[a]]
            acc_gm[a] = gm_a
            access = gm0 * link_form(sent, ACC_ADDR[a]) + gm2 + gm1 * link_form(sent, ACC_VALUE[a])
            memory = memory + gm_a * access
        table_base = omega * eq0_r * (eta_mem * memory + eta_bc * r_bc)
        if const(t == TABLE_JUMP):
            cnd = sent[GEN ** JUMP_IDS[0]]
            inv = sent[GEN ** JUMP_IDS[1]]
            flg = sent[GEN ** JUMP_IDS[2]]
            dst = sent[GEN ** JUMP_IDS[3]]
            frm = sent[GEN ** JUMP_IDS[4]]
            ids = jump_0 * (flg + cnd * inv) + jump_1 * cnd * (flg + 1)
            # The successor: b (v_pc, v_fp) + (b + 1) (g pc, fp).
            gpc = GEN * pc_t
            ids = ids + jump_2 * (nx0 + gpc + flg * (dst + gpc)) + jump_3 * (nx1 + fp_t + flg * (frm + fp_t))
            table_base = table_base + eq_tau * ids
        base = base + corner * table_base
        for q in unroll(PTR_START[t], PTR_START[t + 1]):
            e = eq_q[GEN ** (EQ_Q_AT + q)] * corner
            eo = e * omega
            fq[q] = eo
            cert_w = cert_w + eo * eps[GEN ** q]
            if const(q == PTR_START[t]):
                coef = coef + e * act * s_weight
            elif const(q == PTR_START[t] + 1):
                coef = coef + eo * (x_bc + fp_t * p_fp)
    ey = eta_mem * y_mem
    # The word reads weigh word(r) = m1 at their pointer.
    wm = em_g1 * m1
    for w in unroll(0, N_WORD_READS):
        coef = coef + fq[WR_PTR[w]] * mu[GEN ** WR_ACC[w]] * link_form(sent, WR_SCALE[w]) * wm
    for a in unroll(0, N_ACCESSES):
        if const(ACC_SHIFT[a] == 0):
            coef = coef + fq[ACC_PTR[a]] * acc_gm[a] * ey
    for s in unroll(0, LINK_MAX_SHIFT):
        sh = 0
        for a in unroll(0, N_ACCESSES):
            if const(ACC_SHIFT[a] == s + 1):
                sh = sh + fq[ACC_PTR[a]] * acc_gm[a] * ey
        shifts[GEN ** s] = sh
    rest = eq_q[GEN ** EQ_Q_AT] * base
    done = match(log(g_w * INV_GEN ** BYTECODE_LOG), range(0, LINK_W_ARMS), lambda k: link_terminal(r_pt, sent, coef, shifts, cert_w * cert, nu, rest, claim, k + BYTECODE_LOG))

    # ---- public-input binding: each memory limb's line through the public words ----
    # The words are 128-bit, so the top limb's claim is zero.
    lo_0, hi_0 = split_limbs(pi_0)
    lo_1, hi_1 = split_limbs(pi_1)
    pi_m0 = lo_0 + rm * (lo_0 + lo_1)
    pi_m1 = hi_0 + rm * (hi_0 + hi_1)

    # ---- KECCAK validity, by GKR over the rounds ----
    # The table's output and input words at its point become the reduction's two claims (keccak_claims).
    h5 = kb[2 + TABLE_KECCAK]
    for xk in mul_range(1, h5):
        rho_k[xk] = chi[xk]
    fs0, in_value, out_value = keccak_claims(fs0, sent * GEN ** SENT_OUT_WORDS, word_weights)
    kp, cursor = verify_keccak(fs0, cursor, h5, rho_k, word_weights, in_value, out_value, z_vals, kslices, stream)

    # ---- ring switching: the Keccak inputs' claim and the pointer columns', merged by rho ----
    # One packed draw (ring_switch): the map's f_0 .. f_7 then g_0 .. g_7, rho, and the
    # stacked opening's batching challenge lam, four a permutation, the first the one
    # that took the last slices. Phi(v) = sum_p f_p Psi(v)^(2^(8p)), Psi(v) = sum_b g_b v^(2^b).
    ch = StackBuf(2 * RING_MAP_WIDTH)  # f_0 .. f_7, then g_0 .. g_7
    for j in unroll(0, 4):
        ch[j] = kp[GEN ** (2 * j)] + Y_SQ * kp[GEN ** (2 * j + 1)]
    sp = fs_perm(kp, no_rate, 0)
    for i in unroll(1, 4):
        for j in unroll(0, 4):
            ch[4 * i + j] = sp[2 * j] + Y_SQ * sp[2 * j + 1]
        sp = fs_perm(sp, no_rate, 0)
    rho = sp[0] + Y_SQ * sp[1]
    lam = sp[2] + Y_SQ * sp[3]
    map_challenges = HeapBuf(2 * RING_MAP_WIDTH)
    for i in unroll(0, 2 * RING_MAP_WIDTH):
        map_challenges[GEN ** i] = ch[i]
    # The same map as a Frobenius sum, for the transparent weights: c_(8p+b) = f_p g_b^(2^(8p)).
    c_table = HeapBuf(BASE_FIELD_BITS)
    for b in unroll(0, RING_MAP_WIDTH):
        power = ch[RING_MAP_WIDTH + b]
        for p in unroll(0, RING_MAP_WIDTH):
            c_table[GEN ** (RING_MAP_WIDTH * p + b)] = ch[p] * power
            if const(p + 1 != RING_MAP_WIDTH):
                for t in unroll(0, RING_MAP_WIDTH):
                    power = power * power
    # The two ring claims as one, the pointer columns' as rho times theirs: rho scales
    # inside the map, so their slices take it, and so do their columns' scales
    # (check_stack_terminal).
    merged = HeapBuf(BASE_FIELD_BITS)
    link_slices = sent * GEN ** LINK_N_SENT
    for i in unroll(0, BASE_FIELD_BITS):
        merged[GEN ** i] = kslices[GEN ** i] + rho * link_slices[GEN ** i]
    target = ring_switch_target(merged, map_challenges)
    # The claims after the ring claim by Horner in lam, from the last: the OOD value, the
    # public input's three (the top limb's zero), the sent values, the memory term m1.
    acc = ood_value * lam
    acc = acc * lam + pi_m1
    acc = acc * lam + pi_m0
    for jj in unroll(0, LINK_N_SENT):
        j = LINK_N_SENT - 1 - jj
        if const(SENT_TARGET[j] != LINK_NO_POS):
            acc = acc * lam + sent[GEN ** j]
    acc = acc * lam + m1
    target = target + acc * lam
    # One arm per size, the rate passed on. Both are transcript-bound and range-checked
    # above, so a single compiled guest dispatches independently for every inner proof
    # in a mixed-rate batch.
    fs_out = fs_ptr(sp)
    sumcheck_target, point, point1, inner_total, yr_at_tail = match(log(size_sel), range(0, LIG_N_LOG_SIZES), lambda m_idx: open_stacked(m_idx, rate_sel, fs_out, target, commit_root_0, commit_root_1, g_total, cursor, tabs, g_squares))
    # `stream` is a fixed-capacity witness transport. The shape fixes the exact
    # consumed prefix, whose every word is transcript-bound; the unused suffix
    # is outside the recursively verified proof and intentionally unconstrained.

    # ---- every stack claim's weight at the opening point ----
    check_stack_terminal(g_squares, kappa_base, col_offsets, gmv, chi, g_n, r_pt, g_log_mem, below_mem, rm, z_vals, eq_q, c_table, rho, lam, point, point1, inner_total, yr_at_tail, sumcheck_target, ood_z)

    # ---- export this sub-proof's claim: the split program at r[..kbc] ----
    for k in unroll(0, BYTECODE_LOG):
        defer_out[GEN ** k] = r_pt[GEN ** k]
    for j in unroll(0, N_SPLIT):
        defer_out[GEN ** (BYTECODE_LOG + j)] = splitv[GEN ** j]
    return


# ============================ a raw signature's claim cells ===========================
# A raw signature's hinted claim cells c[0..8] are a claim's (`lean_xmss_claim_input`, `lean_sphincs_claim_input`):
# P at byte 0 (c[0], c[1]) and at the digest block's byte 18 (c[2] from byte 2, c[3]'s bytes 0 to 3), the root where
# the path's top node writes it (c[3] from byte 4, c[4]'s bytes 0 to 5), and every other byte but the message's the
# claim's constant. KECCAK rows that no scheme computes pin them, by two facts:
# - Keccak-f is a permutation: two rows writing the same 13 output cells read the same 25 lanes.
# - A value read is a range check: a slot's second cell holds 16 bits, in its low limb, and message cell 4 is
#   (0, x^32 u) with u of 32 bits.
# A limb holding message or root bytes beside constant ones is rebuilt from such pieces, its hinted cell the second
# write.


@inline
def canonical_claim(c, d3_frame):
    # Pins P's copies, the root's neighbours in c[3] and c[4], and c[4], whose FRAME bytes d3_frame holds. V1 reads P
    # as its slot x1, which the row puts at input byte 58: lanes 7 to 9 hold P from lane 7's byte 2, after slot x0's
    # second cell c[15], as the digest block's lanes 2 to 4 hold it after R's last bytes. Q1 reads c[2..6] in the odd
    # layout, as lanes 7 to 14. So c[2] is (c[15], P[0..14]) from byte 0, c[3]'s bytes 0 to 3 are P[14..18], and the
    # slot pins c[1] to P's last bytes and zeros. V1's cells 4 to 7 are c[8..12]: (0, x^32 c[3]'s top 32 bits), then
    # the limb pairs (c[3] high, c[4] low), (c[4] high, c[5] low) and (c[5] high, 0), which Q1 pins; its slot x0 is
    # c[14:16], zero then c[15]. c[4] is root[12..18], c[15] then c[12]'s piece, then FRAME. Returns c[2] less c[15],
    # the digest's cell D1.
    state = StackBuf(KECCAK_STATE)
    keccak_row([0, 0, 0, 0, c[8], c[9], c[10], c[11], 0], state, x0=c[14:16], x1=c[0:2], val=1, out_all=1)
    keccak_row([0, 0, 0, 0, c[2], c[3], c[4], c[5], 0], state, odd=1, out_all=1)
    c[4] = c[15] + c[12] * HI32_X16 + d3_frame
    return c[2] + c[15]


# ========================= leanXMSS signature verification ========================
# Every hash is one KECCAK row over the packed input P | ADRSc | values in the even layout (`keccak_row`): cell 0 the
# claim's EP0 = P[0..16]; cell 1 a T cell, the claim's EP1 = (P[16..18], 0) plus lane 3 (tree, type and keypair, big
# endian); cell 2's low limb the address word (w2, w3), big endian. A Th row's values are read from value slots (`val`):
# two cells holding a value at their bytes 0 to 18 and zero past them, input bytes 40 to 58 (`x0`) and 58 to 76
# (`x1`); the message cells hold zero there. A computed value is written where the next hash reads it (`place`): a
# chain step and a node into a fresh slot, at byte 0; a chain's end into the one-time key's grid; the root into the
# claim's cells. The hinted bytes are the signature's: a chain's start, a node's sibling, the one-time key's grid, a
# chain at digit CHAIN_STEPS its own end.


@inline
def be_word(v: Const, lo: Const, z: Const):
    # BE32((v 2^lo) >> z) at lane bits 32 to 64: an address word's w3, or a T cell's keypair.
    return const((v * 2 ** lo // 2 ** z) % 256 * 2 ** 56 + (v * 2 ** lo // 2 ** (z + 8)) % 256 * 2 ** 48 + (v * 2 ** lo // 2 ** (z + 16)) % 256 * 2 ** 40 + (v * 2 ** lo // 2 ** (z + 24)) % 256 * 2 ** 32)


@inline
def be24(v: Const, lo: Const):
    # BE24(v 2^lo) at lane bits 0 to 24: a key's tree, big endian.
    return const((v * 2 ** lo) % 256 * 2 ** 16 + (v * 2 ** lo // 2 ** 8) % 256 * 2 ** 8 + (v * 2 ** lo // 2 ** 16) % 256)


@inline
def wots_chain(c0, tc, stream, starts, i: Const, d: Const, steps: Const):
    # Chain i of `steps` steps, either scheme's, from digit d to its end: step j hashes (T cell tc, address word (i, j))
    # and the value in its slot, the first the hinted start starts[2 i..2 i + 2], each later one the slot the step
    # before wrote. Byte 58's padding is the slot x1, [1, 0]. The last step writes the end at byte 40 + 18 i of the
    # key's input: grid cells m and m + 1, at byte (8 + 2 i) % 16.
    if const(d != steps):
        m = (8 + 18 * i) // 16
        for j in unroll(d, steps):
            a = const(i * 2 ** 24 + j * 2 ** 56)
            if const(j == d):
                if const(j + 1 == steps):
                    keccak_row([c0, tc, a, 0, 0, 0, 0, 0, CLOSE], stream[m:m + 2], x0=starts[2 * i:2 * i + 2], x1=[1, 0], val=1, out_two=1, place=(8 + 2 * i) % 16)
                else:
                    run = StackBuf(2)
                    keccak_row([c0, tc, a, 0, 0, 0, 0, 0, CLOSE], run, x0=starts[2 * i:2 * i + 2], x1=[1, 0], val=1, out_two=1, place=0)
            elif const(j + 1 == steps):
                keccak_row([c0, tc, a, 0, 0, 0, 0, 0, CLOSE], stream[m:m + 2], x0=run[0:2], x1=[1, 0], val=1, out_two=1, place=(8 + 2 * i) % 16)
            else:
                nxt = StackBuf(2)
                keccak_row([c0, tc, a, 0, 0, 0, 0, 0, CLOSE], nxt, x0=run[0:2], x1=[1, 0], val=1, out_two=1, place=0)
                run = nxt
    return


@inline
def th_node(c0, t, kn, a, cur, sib, out, z: Const, bit: Const, at: Const, place: Const):
    # Node z of a tree, over node z - 1 (the slot cur[2 z - 2..2 z]) and its sibling, the left one by `bit`: T cell t,
    # address word a, the padding past the values `kn`. Writes out[at..at + 2] at byte `place`: a node below the top
    # the fresh slot cur[2 z..2 z + 2] at byte 0.
    if const(bit == 0):
        keccak_row([c0, t, a, 0, kn[0], kn[1], kn[2], kn[3], CLOSE], out[at:at + 2], x0=cur[2 * z - 2:2 * z], x1=sib[2 * z - 2:2 * z], val=1, out_two=1, place=place)
    else:
        keccak_row([c0, t, a, 0, kn[0], kn[1], kn[2], kn[3], CLOSE], out[at:at + 2], x0=sib[2 * z - 2:2 * z], x1=cur[2 * z - 2:2 * z], val=1, out_two=1, place=place)
    return


@inline
def key_blocks(c0, t, grid, states, n: Const):
    # A one-time key's first n blocks over its input [c0, t] | grid, block b reading its cells from input cell 17 b // 2
    # in the layout of its parity, the shared half cell through the limb with no lane. Block b writes its state into
    # states[13 b..13 b + 13] in the next block's layout, whose rate cells the next XORs its cells into and whose
    # capacity cells it reads. The caller writes the last block.
    keccak_row([c0, t, grid[0], grid[1], grid[2], grid[3], grid[4], grid[5], grid[6]], states[0:KECCAK_STATE], out_all=1, out_odd=1)
    for b in unroll(1, n):
        m = 17 * b // 2 - 2
        at = KECCAK_STATE * (b - 1)
        x = StackBuf(9)
        for j in unroll(0, 9):
            x[j] = grid[m + j] + states[at + j]
        keccak_row([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]], states[at + KECCAK_STATE:at + 2 * KECCAK_STATE], cap=states[at + 9:at + KECCAK_STATE], odd=b % 2, out_all=1, out_odd=(b + 1) % 2)
    return


@inline
def lx_group(c0, tc, stream, starts, powers, product, encoded, g: Const, v: Const):
    # The DIGIT_GROUP chains of byte g of the digest at the digits of its value v, most significant first. Folds the
    # digits' sum into `product`, in the exponent, and v into `encoded` where the digest holds byte g.
    for r in unroll(0, DIGIT_GROUP):
        wots_chain(c0, tc, stream, starts, const(DIGIT_GROUP * g + r), const(v // CHAIN_LENGTH ** (DIGIT_GROUP - 1 - r) % CHAIN_LENGTH), CHAIN_STEPS)
    return product * powers[DIGIT_SUMS[v]], encoded + const(v * 2 ** (8 * (g % CELL_GROUPS)))


@inline
def lx_levels(c, tt, kn, cur, sib, p, q, w: Const, b: Const):
    # Window w of the path, whose index bits are b's: node z = LX_WINDOW w + s for s = 1 to LX_WINDOW, its children
    # ordered by bit s - 1 of b, the root into the claim's digest input at byte 4 of c[3], where the claim holds it. Node
    # z's address word is (z, leaf >> z): the arm's constant, z and b's bits from s, plus p's, the windows above. Pins
    # q's cells of window w, its part of the address words of the windows below.
    for s in unroll(1, LX_WINDOW + 1):
        z = const(LX_WINDOW * w + s)
        own = be_word(b, 0, s)
        k = const(z * 2 ** 24) + own
        if const(z == LX_HEIGHT):
            th_node(c[0], tt, kn, k, cur, sib, c, z, b // 2 ** (s - 1) % 2, 3, 4)
        else:
            if const(w + 1 == LX_WINDOWS):
                th_node(c[0], tt, kn, k, cur, sib, cur, z, b // 2 ** (s - 1) % 2, 2 * z, 0)
            else:
                th_node(c[0], tt, kn, k + p[LX_WINDOW * w + s - 1], cur, sib, cur, z, b // 2 ** (s - 1) % 2, 2 * z, 0)
        if const(w != 0):
            pin = be_word(b, const(LX_WINDOW * w), s)
            q[LX_WINDOW * (w - 1) + s - 1] = pin
    return


@inline
def lx_window(c, tt, kn, cur, sib, p, q, his, w: Const, b: Const):
    # `lx_levels`, returning his[w] as his[w + 1] and b spell it, which the dispatch writes where the hinted his[w]
    # already is: so the index the keys use is the one the path takes.
    lx_levels(c, tt, kn, cur, sib, p, q, w, b)
    return his[w + 1] * GEN ** LX_WINDOW + b


@inline
def lx_top_window(c, tt, kn, cur, sib, p, q, w: Const, b: Const):
    # The top window, nothing above it: his[w] is b alone.
    lx_levels(c, tt, kn, cur, sib, p, q, w, b)
    return const(b)


@inline
def byte_value(tabs, e):
    # A byte hinted in the exponent, range checked, as the K value of its bits: the window table's entry.
    assert log(e) < BYTE_VALUES
    return tabs[e]


@inline
def verify_lean_xmss(signer, tabs):
    # `signer` is one entry of the leanXMSS coverage table, written from the claim cells c: P as EP0, EP1, then the
    # digest input's cells D1, D2, D3, M0, M1, M2, built from the key and the message. D2 and D3 hold the root, which
    # the path's top node writes, so the signature is the key's. `canonical_claim` pins EP1 to D3; two value reads
    # pin M0 and M2: their slots' second cells c[16] to c[19] and cell 2 c[20], c[13] the second's cell 4. M0 is
    # FRAME's last bytes, then M[0..6] as c[16] and c[13]'s piece, then M[6..14] as c[20]; M2 is M[30..36] as c[17]
    # to c[19], the leaf index zero and the padding's first byte.
    c = StackBuf(LX_CLAIM_HINT)
    hint_witness(c, "lx_claim")
    c2 = canonical_claim(c, LX_D3_FRAME)
    spare = StackBuf(2)
    keccak_row([0, 0, c[20], 0, c[12], c[13], c[14], c[15], 0], spare[0:1], x0=c[15:17], x1=c[16:18], val=1)
    keccak_row([0, 0, 0, 0, c[13], c[14], c[15], c[16], 0], spare[1:2], x0=c[17:19], x1=c[18:20], val=1)
    c[5] = LX_M0_FRAME + c[16] * GEN ** 16 + c[13] * Y_INV + c[20] * Y_TOWER
    c[7] = c[17] + c[18] * GEN ** 16 + c[19] * GEN ** 32 + LX_PAD7
    # The claim's cells (`lean_xmss_raw_cells`): D1 with root[12..14] for R's bytes, D2, M0 with M[30..32] for FRAME's,
    # M1, then M[32..36] and root[14..18] in the low limb.
    signer[GEN ** 0] = c[2]
    signer[GEN] = c[3]
    signer[GEN ** 2] = c[5] + LX_M0_FRAME + c[17]
    signer[GEN ** 3] = c[6]
    signer[GEN ** 4] = c[18] + c[19] * GEN ** 16 + c[12] * Y_INV
    # A node's message cells 4 to 7: the padding past its values, then zeros.
    kn = StackBuf(4)
    kn[0] = PAD_NODE
    kn[1] = 0
    kn[2] = 0
    kn[3] = 0

    # The leaf index rides the signature: his[w] is `leaf_index >> (LX_WINDOW * w)`, a field's value, and each window
    # of LX_WINDOW bits is hinted again in the exponent, range checked and dispatched on by the path (`lx_window`).
    # Each arm pins his[w] to his[w + 1] and its own bits, and the top one has nothing above it, so his[0] is the
    # index the windows spell, which the keys and the digest hash.
    his = StackBuf(LX_WINDOWS)
    hint_witness(his, "lx_index")
    windows = StackBuf(LX_WINDOWS)
    hint_witness(windows, "lx_windows")
    # The index's bytes b_k = his[k] + x^8 his[k + 1] (a window is a byte), and the keypair: BE32(leaf) at lane 3's bits
    # 32 to 64. The T cells: a chain step's (type CHAIN, 0), the one-time key's and a node's (keypair 0).
    b3 = his[3]
    b2 = his[2] + GEN ** 8 * his[3]
    b1 = his[1] + GEN ** 8 * his[2]
    b0 = his[0] + GEN ** 8 * his[1]
    keypair = GEN ** 32 * (b3 + GEN ** 8 * (b2 + GEN ** 8 * (b1 + GEN ** 8 * b0)))
    tc = c[1] + Y_TOWER * keypair
    tpk = c[1] + Y_TOWER * (keypair + LX_LEAF_TYPE)
    tt = c[1] + Y_TOWER * LX_NODE_TYPE

    # The one-time key's grid: cell 0's low limb is the key's address word, zero, its high limb the first end's first
    # bytes; the last value cell's high limb is the padding's first byte; then the closing byte.
    stream = StackBuf(WOTS_STREAM)
    hint_witness(stream[1:WOTS_STREAM - 2], "lx_stream")
    edges = StackBuf(2)
    hint_witness(edges, "lx_stream_edges")
    assert_in_k(edges[0], edges[1])
    stream[0] = Y_TOWER * edges[0]
    stream[WOTS_STREAM - 2] = edges[1] + Y_TOWER
    stream[WOTS_STREAM - 1] = CLOSE_HI

    # The digest Keccak-256(R | P | root | FRAME | M | BE32(leaf)), one even row: R's first 16 bytes hinted, its last
    # two hinted bytes added to the claim's cell D1, where R is zero; the claim's cells, FRAME's constant and the
    # padding's last byte, lane 16. The leaf index's bytes, most significant first, are the input's bytes 118 to 121,
    # lane 14's top two and lane 15's bottom two, the claim's last cell.
    rand = StackBuf(3)
    hint_witness(rand, "lx_rand")
    d1 = c2 + byte_value(tabs, rand[1]) + byte_value(tabs, rand[2]) * GEN ** 8
    leaf_bytes = b3 * GEN ** 48 + b2 * GEN ** 56 + Y_TOWER * (b1 + b0 * GEN ** 8)
    digest = StackBuf(2)
    keccak_row([rand[0], d1, c[3], c[4], LX_FRAME, c[5], c[6], c[7] + leaf_bytes, CLOSE], digest, out_two=1, place=0)

    # The codeword: its digits a byte at a time, each byte hinted in the exponent, range checked and dispatched on, the
    # arm walking its chains' remaining steps; the digits' sum must be the target, and the bytes the digest's.
    groups = StackBuf(V // DIGIT_GROUP)
    hint_witness(groups, "lx_digits")
    # Every chain's start, in one entry, so that every signature pops as much and a loop over signatures runs as
    # segments. The start of a chain at the top digit is unread.
    starts = StackBuf(2 * V)
    hint_witness(starts, "wots_chain")
    for g in unroll(0, V // DIGIT_GROUP):
        assert log(groups[g]) < DIGIT_GROUPS
    powers = StackBuf(DIGIT_GROUP * CHAIN_STEPS + 1)
    for s in unroll(0, DIGIT_GROUP * CHAIN_STEPS + 1):
        powers[s] = GEN ** s
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    for g in unroll(0, CELL_GROUPS):
        digit_product, encoded_lo = match(log(groups[g]), range(0, DIGIT_GROUPS), lambda v: lx_group(c[0], tc, stream, starts, powers, digit_product, encoded_lo, g, v))
    for g in unroll(CELL_GROUPS, V // DIGIT_GROUP):
        digit_product, encoded_hi = match(log(groups[g]), range(0, DIGIT_GROUPS), lambda v: lx_group(c[0], tc, stream, starts, powers, digit_product, encoded_hi, g, v))
    digest[0] = encoded_lo
    digest[1] = encoded_hi
    assert digit_product == GEN ** LX_TARGET_SUM

    # The one-time public key, Th(P, (WOTS_PK, leaf, 0, 0), ends): WOTS_BLOCKS rows over the grid (`key_blocks`). The
    # last, the leaf, writes node 0's slot.
    cur = StackBuf(2 * LX_HEIGHT)
    states = StackBuf(KECCAK_STATE * (WOTS_BLOCKS - 1))
    key_blocks(c[0], tpk, stream, states, WOTS_BLOCKS - 1)
    m = 17 * (WOTS_BLOCKS - 1) // 2 - 2
    at = KECCAK_STATE * (WOTS_BLOCKS - 2)
    x = StackBuf(9)
    for j in unroll(0, 9):
        x[j] = stream[m + j] + states[at + j]
    keccak_row([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]], cur[0:2], cap=states[at + 9:at + KECCAK_STATE], odd=(WOTS_BLOCKS - 1) % 2, out_two=1, place=0)

    # The path, a window at a time, over the hinted siblings. A node's address word below the top window adds the
    # windows above it: p[LX_WINDOW w + s - 1] = x^(LX_WINDOW w) (q's cells of every window above w, at s), q's cells
    # hinted and pinned by their window's arm (`lx_levels`).
    sib = StackBuf(2 * LX_HEIGHT)
    hint_witness(sib, "lx_sibs")
    q = StackBuf(LX_WINDOW * (LX_WINDOWS - 1))
    hint_witness(q, "lx_q")
    p = StackBuf(LX_WINDOW * (LX_WINDOWS - 1))
    for s in unroll(0, LX_WINDOW):
        above = q[2 * LX_WINDOW + s] + q[LX_WINDOW + s]
        p[s] = q[s] + above
        p[LX_WINDOW + s] = GEN ** LX_WINDOW * above
        p[2 * LX_WINDOW + s] = GEN ** (2 * LX_WINDOW) * q[2 * LX_WINDOW + s]
    for w in unroll(0, LX_WINDOWS):
        assert log(windows[w]) < LX_WINDOW_ARMS
        if const(w + 1 == LX_WINDOWS):
            his[w] = match(log(windows[w]), range(0, LX_WINDOW_ARMS), lambda b: lx_top_window(c, tt, kn, cur, sib, p, q, w, b))
        else:
            his[w] = match(log(windows[w]), range(0, LX_WINDOW_ARMS), lambda b: lx_window(c, tt, kn, cur, sib, p, q, his, w, b))
    return


# ======================== leanSPHINCS signature verification ======================
# One KECCAK row a hash, as leanXMSS's (`keccak_row`). The message digest H_msg is one even row over the claim's cells,
# R's first 16 bytes hinted and its last two added to the claim's cell D1. Its bits name each FORS leaf and the
# hypertree's index: each window of them is hinted in the exponent and dispatched on, the arm hashing its levels, and
# its bits folded into the digest's cells where H_msg's output holds them. A FORS tree is its leaf, over the hinted
# secret, then its nodes over the hinted siblings; its top node writes its root into the FORS key's grid. Each layer's
# key signs the value the hash below writes into a fresh slot (the FORS key or the root below): the encoding reads it
# with the hinted counter's four bytes, its digits are dispatched one at a time (`sp_digit`), the key's rows follow,
# the last one its leaf, then its tree's path.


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
def sp_fors_low(c0, tf, kn, sec, cur, sib, fq, acc, ch: Const, b: Const, q: Const):
    # FORS tree ch's leaf, over its hinted secret, and its nodes 1 to SP_FORS_HALF, node z's children ordered by bit
    # z - 1 of b, the leaf index's low half. Node z's address word is (z, (ch, index) >> z): the arm's constant for z,
    # ch and b, plus fq[z], the high half's, which its arm pins. Returns acc with b's bits, digest cell q's.
    for z in unroll(0, SP_FORS_HALF + 1):
        own = be_word(b, 0, z)
        tree = be_word(ch, SP_FORS_HEIGHT, z)
        k = const(z * 2 ** 24) + own + tree
        if const(z == 0):
            keccak_row([c0, tf, k + fq[0], 0, 0, 0, 0, 0, CLOSE], cur[0:2], x0=sec[0:2], x1=[1, 0], val=1, out_two=1, place=0)
        else:
            th_node(c0, tf, kn, k + fq[z], cur, sib, cur, z, b // 2 ** (z - 1) % 2, 2 * z, 0)
    return sp_md_bits(acc, ch, 0, b, q)


@inline
def sp_fors_low2(c0, tf, kn, sec, cur, sib, fq, acc, acc_next, ch: Const, b: Const, q: Const):
    # `sp_fors_low` for a half across digest cells q and q + 1.
    return sp_fors_low(c0, tf, kn, sec, cur, sib, fq, acc, ch, b, q), sp_md_bits(acc_next, ch, 0, b, q + 1)


@inline
def sp_fors_high(c0, tf, kn, cur, sib, fq, roots, acc, ch: Const, h: Const, q: Const):
    # FORS tree ch's nodes from SP_FORS_HALF + 1 up, ordered by the bits of h, the leaf index's high half, their address
    # words the arm's constants. The top node writes the root where the FORS key's grid holds it, byte 40 + 18 ch of its
    # input. Pins fq, the high half's part of the low nodes' address words, and returns acc with its bits.
    for z in unroll(0, SP_FORS_HALF + 1):
        pin = be_word(h, SP_FORS_HALF, z)
        fq[z] = pin
    for z in unroll(SP_FORS_HALF + 1, SP_FORS_HEIGHT + 1):
        own = be_word(h, SP_FORS_HALF, z)
        tree = be_word(ch, SP_FORS_HEIGHT, z)
        k = const(z * 2 ** 24) + own + tree
        if const(z == SP_FORS_HEIGHT):
            th_node(c0, tf, kn, k, cur, sib, roots, z, h // 2 ** (z - 1 - SP_FORS_HALF) % 2, (8 + 18 * ch) // 16, (8 + 2 * ch) % 16)
        else:
            th_node(c0, tf, kn, k, cur, sib, cur, z, h // 2 ** (z - 1 - SP_FORS_HALF) % 2, 2 * z, 0)
    return sp_md_bits(acc, ch, 1, h, q)


@inline
def sp_fors_tree(c0, tf, kn, fw, roots, acc, acc_next, ch: Const):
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
        acc = match(log(fw[2 * ch]), range(0, SP_FORS_ARMS), lambda b: sp_fors_low(c0, tf, kn, sec, cur, sib, fq, acc, ch, b, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    else:
        acc, acc_next = match(log(fw[2 * ch]), range(0, SP_FORS_ARMS), lambda b: sp_fors_low2(c0, tf, kn, sec, cur, sib, fq, acc, acc_next, ch, b, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    acc = match(log(fw[2 * ch + 1]), range(0, SP_FORS_ARMS), lambda h: sp_fors_high(c0, tf, kn, cur, sib, fq, roots, acc, ch, h, SP_FORS_HEIGHT * ch // SP_CELL_BITS))
    return acc, acc_next


@inline
def sp_digit(c0, tc, stream, starts, product, encoded, i: Const, v: Const):
    # Chain i of the encoding at its digit v. Folds v into `product`, in the exponent, and into `encoded` where the
    # encoding holds digit i: byte i // 2, its high nibble for an even i.
    wots_chain(c0, tc, stream, starts, i, v, SP_CHAIN_STEPS)
    return product * GEN ** v, encoded + const(v * 2 ** (8 * (i // 2 % SP_CELL_GROUPS) + 4 * (1 - i % 2)))


def sp_layer(c0, ep1, key, m0, m1, tabs):
    # One layer's key, its T cells ep1 (P's last bytes and the layer) plus key and a type at lane 3, on the slot
    # (m0, m1) the hash below wrote. The encoding reads it, then the slot of the counter's four hinted bytes and the
    # padding; its digits are dispatched one at a time (`sp_digit`), their sum the target and their nibbles its
    # output's; the key hashes the grid of the chain ends, each walked chain's last step writing its end. Returns the
    # key, the tree's leaf, a fresh slot.
    tenc = ep1 + Y_TOWER * (key + SP_ENC_TYPE)
    tc = ep1 + Y_TOWER * key
    tpk = ep1 + Y_TOWER * (key + SP_PK_TYPE)
    ctr = StackBuf(4)
    hint_witness(ctr, "sp_ctr")
    counter = byte_value(tabs, ctr[0]) + byte_value(tabs, ctr[1]) * GEN ** 8
    counter = counter + byte_value(tabs, ctr[2]) * GEN ** 16 + byte_value(tabs, ctr[3]) * GEN ** 24
    cs = StackBuf(2)
    cs[0] = counter + 2 ** 32
    cs[1] = 0
    enc = StackBuf(2)
    keccak_row([c0, tenc, 0, 0, 0, 0, 0, 0, CLOSE], enc, x0=[m0, m1], x1=cs[0:2], val=1, out_two=1, place=0)
    # The grid's cells but the first, hinted; the first one's low limb is the key's address word, zero, its high limb
    # hinted in K.
    stream = StackBuf(SP_WOTS_STREAM)
    hint_witness(stream[1:SP_WOTS_STREAM], "sp_stream")
    lane = hint_witness("sp_stream_lane")
    assert_in_k(lane, lane)
    stream[0] = Y_TOWER * lane
    digits = StackBuf(SP_V)
    hint_witness(digits, "sp_digits")
    # Every chain's start, in one entry, as `verify_lean_xmss` pops them.
    starts = StackBuf(2 * SP_V)
    hint_witness(starts, "wots_chain")
    for i in unroll(0, SP_V):
        assert log(digits[i]) < SP_CHAIN_LENGTH
    digit_product = 1
    encoded_lo = 0
    encoded_hi = 0
    for i in unroll(0, 2 * SP_CELL_GROUPS):
        digit_product, encoded_lo = match(log(digits[i]), range(0, SP_CHAIN_LENGTH), lambda v: sp_digit(c0, tc, stream, starts, digit_product, encoded_lo, i, v))
    for i in unroll(2 * SP_CELL_GROUPS, SP_V):
        digit_product, encoded_hi = match(log(digits[i]), range(0, SP_CHAIN_LENGTH), lambda v: sp_digit(c0, tc, stream, starts, digit_product, encoded_hi, i, v))
    enc[0] = encoded_lo
    enc[1] = encoded_hi
    assert digit_product == GEN ** SP_TARGET_SUM
    # The key's blocks (`key_blocks`). The last one's cells are the grid's last cell, then the padding's first byte,
    # zeros and the closing byte, XORed into the state's cells.
    states = StackBuf(KECCAK_STATE * (SP_WOTS_BLOCKS - 1))
    key_blocks(c0, tpk, stream, states, SP_WOTS_BLOCKS - 1)
    at = KECCAK_STATE * (SP_WOTS_BLOCKS - 2)
    leaf = StackBuf(2)
    keccak_row([stream[SP_WOTS_STREAM - 1] + states[at], states[at + 1] + 1, states[at + 2], states[at + 3], states[at + 4], states[at + 5], states[at + 6], states[at + 7], states[at + 8] + CLOSE_HI], leaf, cap=states[at + 9:at + KECCAK_STATE], odd=1, out_two=1, place=0)
    return leaf


@inline
def sp_low_path(c0, t, kn, cur, sib, out, acc, at: Const, b: Const):
    # A lower layer's path, its 5 levels one window: node z's children ordered by bit z - 1 of b, which holds its leaf in
    # its low 5 bits and unused digest bits above them, digest byte `at` of acc's limb; node z's address word (z,
    # leaf >> z) the arm's constant. The root writes out[0..2], the next layer's signed slot. Returns the leaf and acc
    # with b.
    for z in unroll(1, 6):
        own = be_word(const(b % 32), 0, z)
        k = const(z * 2 ** 24) + own
        if const(z == 5):
            th_node(c0, t, kn, k, cur, sib, out, z, b // 2 ** (z - 1) % 2, 0, 0)
        else:
            th_node(c0, t, kn, k, cur, sib, cur, z, b // 2 ** (z - 1) % 2, 2 * z, 0)
    return const(b % 32), acc + const(b * 2 ** (8 * at))


@inline
def sp_top_window(c, t, kn, cur, sib, pa, qt, g, h, acc, wi: Const, lo: Const, n: Const, at: Const, b: Const):
    # Window wi of the top layer's path, its index bits lo to lo + n - 1 b's low n bits, b at bit `at` of acc's limb
    # (window 2's highest bit unused): node z = lo + r + 1, its children ordered by bit r of b. Its address word is
    # (z, leaf >> z): the arm's constant plus, below the top window, the windows' above it (window 0: pa, window 1: the
    # top window's qt). The top node, 18, writes the root into the claim's digest input at byte 4 of c[3], where the
    # claim holds PK.root. Pins g[wi], the window's part of BE24(top leaf), and its qt cells, its part of the address
    # words of the windows below. Returns the index from bit lo up as h and b spell it, which the dispatch writes where
    # the hinted one already is, and acc with b.
    for r in unroll(0, n):
        z = const(lo + r + 1)
        own = be_word(const(b % 2 ** n), lo, z)
        k = const(z * 2 ** 24) + own
        if const(wi == 0):
            th_node(c[0], t, kn, k + pa[z - 1], cur, sib, cur, z, b // 2 ** r % 2, 2 * z, 0)
        if const(wi == 1):
            th_node(c[0], t, kn, k + qt[z + 2], cur, sib, cur, z, b // 2 ** r % 2, 2 * z, 0)
        if const(wi == 2):
            if const(r + 1 == n):
                th_node(c[0], t, kn, k, cur, sib, c, z, b // 2 ** r % 2, 3, 4)
            else:
                th_node(c[0], t, kn, k, cur, sib, cur, z, b // 2 ** r % 2, 2 * z, 0)
    part = be24(const(b % 2 ** n), lo)
    g[wi] = part
    if const(wi == 1):
        for z in unroll(1, 4):
            pin = be_word(b, 3, z)
            qt[z - 1] = pin
    if const(wi == 2):
        for z in unroll(1, 12):
            pin = be_word(const(b % 128), 11, z)
            qt[z + 2] = pin
    return h * GEN ** n + const(b % 2 ** n), acc + const(b * 2 ** at)


@inline
def verify_lean_sphincs(signer, tabs):
    # `signer` is one entry of the leanSPHINCS coverage table, written from the CLAIM_INPUT cells c, hinted and laid
    # out as a leanXMSS claim's: PK.seed as EP0, EP1, then H_msg's input cells D1, D2, D3, M0, M1, M2 with R
    # zero. D2 and D3 hold PK.root, which the top node writes, so the signature is the key's. `canonical_claim` pins
    # EP1 to D3; a value read pins M2, M[32..36] as its slots' second cells c[16] and c[17], then the padding, and the
    # unused c[13] to zero as message cell 3 (cells 4 to 7 stay c[12..16], read in place).
    c = StackBuf(SP_CLAIM_HINT)
    hint_witness(c, "sp_claim")
    c2 = canonical_claim(c, SP_D3_FRAME)
    spare = StackBuf(1)
    keccak_row([0, 0, 0, c[13], c[12], c[13], c[14], c[15], 0], spare, x0=c[15:17], x1=c[16:18], val=1)
    c[7] = c[16] + c[17] * GEN ** 16 + SP_PAD7
    # The claim's cells (`lean_sphincs_raw_cells`): D1 with root[12..14] for R's bytes, D2, M[0..16], M[16..32], then
    # M[32..36] and root[14..18] in the low limb.
    signer[GEN ** 0] = c[2]
    signer[GEN] = c[3]
    signer[GEN ** 2] = c[5]
    signer[GEN ** 3] = c[6]
    signer[GEN ** 4] = c[7] + SP_PAD7 + c[12] * Y_INV
    kn = StackBuf(4)
    kn[0] = PAD_NODE
    kn[1] = 0
    kn[2] = 0
    kn[3] = 0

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

    # H_msg, one even row on R | claim | FRAME, R's first 16 bytes hinted and its last two added to D1.
    rand = StackBuf(3)
    hint_witness(rand, "sp_rand")
    d1 = c2 + byte_value(tabs, rand[1]) + byte_value(tabs, rand[2]) * GEN ** 8
    d = StackBuf(2)
    keccak_row([rand[0], d1, c[3], c[4], SP_FRAME_0, SP_FRAME_1, c[5], c[6], c[7]], d, out_two=1)

    # The keys' lane 3, BE24(tree) + BE32(leaf) x^32, a type added per hash. The bottom tree is digest bytes 20 to 22,
    # big endian: H11, then H3's low byte, then the middle leaf and L2's low 3 bits. BE24 of the top leaf is the sum of
    # g's cells, each its window's, pinned by its arm (`sp_top_window`).
    tree0 = hx[SP_H11] + GEN ** 8 * (hx[SP_H3] + GEN ** 8 * hx[SP_H11]) + GEN ** 16 * (hx[SP_L1] + GEN ** 5 * (hx[SP_L2] + GEN ** 3 * hx[SP_H3]))
    g = StackBuf(3)
    hint_witness(g, "sp_g")
    top = g[0] + g[1] + g[2]
    key0 = tree0 + GEN ** 56 * hx[SP_L0]
    key1 = top + GEN ** 56 * hx[SP_L1]
    key2 = GEN ** 40 * top

    # FORS: each tree from its leaf to its root, the roots into the FORS key's grid, then its three rows. The grid's
    # first cell's low limb is the key's address word, zero; its cell SP_ROOTS - 1 holds the last root's last bytes and
    # the padding's first byte; past it the last block holds the closing byte alone.
    fw = StackBuf(2 * SP_FORS_TREES)
    hint_witness(fw, "sp_fors_windows")
    for i in unroll(0, 2 * SP_FORS_TREES):
        assert log(fw[i]) < SP_FORS_ARMS
    roots = StackBuf(SP_ROOTS)
    hint_witness(roots[1:SP_ROOTS - 1], "sp_roots")
    re = StackBuf(2)
    hint_witness(re, "sp_roots_edges")
    assert_in_k(re[0], re[1])
    roots[0] = Y_TOWER * re[0]
    roots[SP_ROOTS - 1] = re[1] + Y_TOWER
    tf = c[1] + Y_TOWER * (key0 + SP_FORS_TYPE)
    acc0 = 0
    acc1 = 0
    for ch in unroll(0, SP_FORS_TREES):
        if const(SP_FORS_HEIGHT * ch // SP_CELL_BITS == 0):
            acc0, acc1 = sp_fors_tree(c[0], tf, kn, fw, roots, acc0, acc1, ch)
        if const(SP_FORS_HEIGHT * ch // SP_CELL_BITS == 1):
            acc1, none = sp_fors_tree(c[0], tf, kn, fw, roots, acc1, 0, ch)
    tr = c[1] + Y_TOWER * (key0 + SP_ROOTS_TYPE)
    fk = StackBuf(2 * KECCAK_STATE)
    key_blocks(c[0], tr, roots, fk, 2)
    signed0 = StackBuf(2)
    s = KECCAK_STATE
    keccak_row([roots[15] + fk[s], roots[16] + fk[s + 1], roots[17] + fk[s + 2], roots[18] + fk[s + 3], fk[s + 4], fk[s + 5], fk[s + 6], fk[s + 7], fk[s + 8] + CLOSE], signed0, cap=fk[s + 9:2 * KECCAK_STATE], out_two=1, place=0)

    # The hypertree, bottom up: each layer's key signs what the layer below writes into a fresh slot (`sp_layer`), then
    # its path over the hinted siblings, from the key's leaf. The digest's index bytes, 20 to 23, are its first cell's
    # lane 2 from bit 32, where acc1 holds the FORS leaves' bits.
    sib0 = StackBuf(2 * 5)
    hint_witness(sib0, "sp_sibs")
    cur0 = StackBuf(2 * 5)
    leaf0 = sp_layer(c[0], c[1], key0, signed0[0], signed0[1], tabs)
    cur0[0] = leaf0[0]
    cur0[1] = leaf0[1]
    t0 = c[1] + Y_TOWER * (tree0 + SP_TREE_TYPE)
    signed1 = StackBuf(2)
    hx[SP_L0], acc1 = match(log(wins[0]), range(0, 256), lambda b: sp_low_path(c[0], t0, kn, cur0, sib0, signed1, acc1, 7, b))
    sib1 = StackBuf(2 * 5)
    hint_witness(sib1, "sp_sibs")
    cur1 = StackBuf(2 * 5)
    ep1 = c[1] + 2 ** 16
    leaf1 = sp_layer(c[0], ep1, key1, signed1[0], signed1[1], tabs)
    cur1[0] = leaf1[0]
    cur1[1] = leaf1[1]
    t1 = ep1 + Y_TOWER * (top + SP_TREE_TYPE)
    signed2 = StackBuf(2)
    hx[SP_L1], acc1 = match(log(wins[1]), range(0, 32), lambda b: sp_low_path(c[0], t1, kn, cur1, sib1, signed2, acc1, 6, b))
    sib2 = StackBuf(2 * 18)
    hint_witness(sib2, "sp_sibs")
    cur2 = StackBuf(2 * 18)
    ep2 = c[1] + 2 ** 17
    leaf2 = sp_layer(c[0], ep2, key2, signed2[0], signed2[1], tabs)
    cur2[0] = leaf2[0]
    cur2[1] = leaf2[1]
    t2 = ep2 + Y_TOWER * SP_TREE_TYPE
    # The top windows' parts of the address words below them: qt holds window 1's for nodes 1 to 3, then window 2's
    # for nodes 1 to 11; pa their sums for window 0's nodes.
    qt = StackBuf(14)
    hint_witness(qt, "sp_top_q")
    pa = StackBuf(3)
    for z in unroll(0, 3):
        pa[z] = qt[z] + qt[z + 3]
    hx[SP_L2], acc1 = match(log(wins[2]), range(0, 8), lambda b: sp_top_window(c, t2, kn, cur2, sib2, pa, qt, g, hx[SP_H3], acc1, 0, 0, 3, 53, b))
    hx[SP_H3], acc1 = match(log(wins[3]), range(0, 256), lambda b: sp_top_window(c, t2, kn, cur2, sib2, pa, qt, g, hx[SP_H11], acc1, 1, 3, 8, 40, b))
    hx[SP_H11], acc1 = match(log(wins[4]), range(0, 256), lambda b: sp_top_window(c, t2, kn, cur2, sib2, pa, qt, g, 0, acc1, 2, 11, 7, 32, b))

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
    # A header value is a digest half, one cell. A deferred word is a full field element,
    # its 24 bytes: two fill three cells (`pack_pair`).
    cells = StackBuf(STMT_CELLS)
    cells[0] = iv_0  # the STMT_HEADER header cells
    cells[1] = iv_1
    cells[2] = xd_0
    cells[3] = xd_1
    cells[4] = sd_0
    cells[5] = sd_1
    cells[6] = da_0
    cells[7] = da_1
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
def claim_frame(blk, n: Const, st):
    # n claims hinted into blk, hashed on from st's record into the next one.
    for j in unroll(0, n):
        hint_witness(blk[CLAIM_CELLS * j:CLAIM_CELLS * j + CLAIM_CELLS], "claims")
    nxt = st * GEN ** KECCAK_STATE
    keccak_cells(blk[0:CLAIM_CELLS * n], nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    return


def claim_list_chain(entries_ptr, n_g, bigs, groups, rest):
    # A non-empty list's hash, in a function of its own so that its buffer precedes its first call.
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    zero_state(chain)
    for xq in mul_range(1, bigs):
        claim_frame(entries_ptr * xq ** (CLAIM_CELLS * CLAIM_BIG), CLAIM_BIG, chain * xq ** KECCAK_STATE)
    mid = chain * bigs ** KECCAK_STATE
    mid_entries = entries_ptr * bigs ** (CLAIM_CELLS * CLAIM_BIG)
    for xq in mul_range(1, groups):
        claim_frame(mid_entries * xq ** (CLAIM_CELLS * CLAIM_GROUP), CLAIM_GROUP, mid * xq ** KECCAK_STATE)
    d0, d1 = claim_list_tail(mid * groups ** KECCAK_STATE, mid_entries * groups ** (CLAIM_CELLS * CLAIM_GROUP), rest)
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
    claims_canonical(blk, n)
    return


@inline
def claims_canonical(blk, n: Const):
    # Each of n claims in blk has its last cell in K: its high limb, the claim's zero bytes, is zero, so the cells are
    # the claim of a key and a message (`lean_xmss_raw_cells`, `lean_sphincs_raw_cells`). One check covers two claims.
    for j in unroll(0, n // 2):
        assert_in_k(blk[CLAIM_CELLS * (2 * j) + CLAIM_CELLS - 1], blk[CLAIM_CELLS * (2 * j + 1) + CLAIM_CELLS - 1])
    if const(n % 2 == 1):
        assert_in_k(blk[CLAIM_CELLS * n - 1], blk[CLAIM_CELLS * n - 1])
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
def any_frame(entries_ptr, region, marks, last_g, blk, n: Const, st):
    # n of a child's claims into blk (`child_claims`), hashed on from st's record into the next one.
    child_claims(entries_ptr, region, marks, last_g, blk, n)
    nxt = st * GEN ** KECCAK_STATE
    keccak_cells(blk, nxt[0:KECCAK_STATE], state=st[0:KECCAK_STATE], final=0)
    return


def child_claim_list_any(entries_ptr, region, base, limit_g, bigs, groups, rest):
    last_g = limit_g / GEN
    chain = HeapBuf((bigs * groups * GEN) ** KECCAK_STATE)
    zero_state(chain)
    for xq in mul_range(1, bigs):
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        any_frame(entries_ptr, region, base * xq ** CLAIM_BIG, last_g, blk, CLAIM_BIG, chain * xq ** KECCAK_STATE)
    mid = chain * bigs ** KECCAK_STATE
    mid_base = base * bigs ** CLAIM_BIG
    for xq in mul_range(1, groups):
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        any_frame(entries_ptr, region, mid_base * xq ** CLAIM_GROUP, last_g, blk, CLAIM_GROUP, mid * xq ** KECCAK_STATE)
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
    claims_canonical(blk, n)
    out[0] = cov * GEN ** n
    out[1] = ent * GEN ** (CLAIM_CELLS * n)
    return


@inline
def mono_frame(rec, mark, blk, n: Const):
    # n claims of the walk from rec's slot and entry into blk (`child_claims_mono`), hashed on from rec's state into the
    # next record, which takes the walk's next slot and entry.
    walk = StackBuf(2)
    child_claims_mono(rec[GEN ** KECCAK_STATE], rec[GEN ** (KECCAK_STATE + 1)], mark, blk, walk, n)
    nxt = rec * GEN ** MONO_REC
    nxt[GEN ** KECCAK_STATE] = walk[0]
    nxt[GEN ** (KECCAK_STATE + 1)] = walk[1]
    keccak_cells(blk, nxt[0:KECCAK_STATE], state=rec[0:KECCAK_STATE], final=0)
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
        blk = StackBuf(CLAIM_CELLS * CLAIM_BIG)
        mono_frame(chain * xq ** MONO_REC, base, blk, CLAIM_BIG)
    mid = chain * bigs ** MONO_REC
    for xq in mul_range(1, groups):
        blk = StackBuf(CLAIM_CELLS * CLAIM_GROUP)
        mono_frame(mid * xq ** MONO_REC, base, blk, CLAIM_GROUP)
    last = mid * groups ** MONO_REC
    d0, d1 = match(log(rest), range(0, CLAIM_GROUP), lambda k: child_claim_list_mono_last(last, region, base, limit_g, k))
    # list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
    assert_gpow(bigs)
    assert_gpow(groups)
    return d0, d1


def child_claim_list_mono_last(rec, region, mark, limit_g, k: Const):
    # The claims after the last frame, the walk from rec's slot and entry.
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
    # either scheme is CLAIM_CELLS cells, the claim's key and message bytes, which a raw
    # signature's check writes from its pinned claim cells.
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
    # Each list's digest is a plain hash of its claims, 80 bytes a claim, its padding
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
        verify_lean_xmss(lx_table * (idx ** CLAIM_CELLS), tabs)
    for xj in mul_range(1, n_raw_s_g):
        off_hint = hint_witness("sp_raw_index")
        assert log(off_hint) < log(lean_sphincs_slots_g)
        sp_cover[off_hint] = n_raw_x_g * xj
        verify_lean_sphincs(lean_sphincs_table * (off_hint ** CLAIM_CELLS), tabs)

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
        aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt)

    own_0, own_1 = statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, da[1], da[GEN], defer_stmt)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == own_0
    assert GEN[1] == own_1
    return


def aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt):
    # Every child contributes two claims on the split program: the one IT
    # deferred (carried in its statement) and the fresh one raised by verifying its
    # proof, its split columns' values at its link point. A fresh transcript binds all of them, samples the batching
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
    # lam^(2i), its carried one lam^(2i+1). Then SPLIT_LOG column challenges col turn each
    # fresh claim into one at (r, col). Each record holds the child's power of lam^2, then the
    # running value.
    st = fs_perm_pending(absorbed)
    lam = challenge_from_state(st)
    lam_sq = lam * lam
    # The column challenges fold each fresh claim's values into one at (r, col).
    col = HeapBuf(SPLIT_LOG)
    no_rate = StackBuf(8)
    for k in unroll(0, SPLIT_LOG):
        st, col_k = squeeze(st, no_rate, 0)
        col[GEN ** k] = col_k
    eq_col_tree = HeapBuf(2 ** (SPLIT_LOG + 1) - 2)
    eqtree(col, eq_col_tree, SPLIT_LOG)
    eq_col = eq_col_tree * GEN ** (2 ** SPLIT_LOG - 2)
    fresh_val = HeapBuf(n_children_g)
    for xc in mul_range(1, n_children_g):
        fresh = fresh_row[xc]
        fv = 0
        for j in unroll(0, N_SPLIT):
            fv = fv + eq_col[GEN ** j] * fresh[GEN ** (BYTECODE_LOG + j)]
        fresh_val[xc] = fv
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
        nxt[GEN ** 1] = row[GEN ** 1] + lam_pow * (fresh_val[xc] + lam * carried[GEN ** DEFER_STMT_BC_VALUE])
    bc_end = bc_chain * n_children_g ** PAIR_SLOTS
    bc_running = bc_end[GEN ** 1]
    bc_point = HeapBuf(BYTECODE_VARS)
    fs0, bc_running = batch_sumcheck(fs_ptr(st), bc_msgs, bc_running, bc_point, BYTECODE_VARS)
    bc_point1 = HeapBuf(BYTECODE_VARS)  # 1 + bc_point, so an eq factor is one XOR
    for k in unroll(0, BYTECODE_VARS):
        bc_point1[GEN ** k] = 1 + bc_point[GEN ** k]
    # A fresh claim's point is (r, col): its column factor is common to every child.
    for k in unroll(0, SPLIT_LOG):
        if const(k == 0):
            eq_cols = col[GEN ** k] + bc_point1[GEN ** (BYTECODE_LOG + k)]
        else:
            eq_cols *= col[GEN ** k] + bc_point1[GEN ** (BYTECODE_LOG + k)]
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
            elif const(k // BYTECODE_LOG == 0):
                eq_fresh *= fresh[GEN ** k] + rk1
                eq_carried *= carried[GEN ** k] + rk1
            else:
                eq_carried *= carried[GEN ** k] + rk1
        row = bc_chain * xc ** PAIR_SLOTS
        bc_wsum[xc * GEN] = bc_wsum[xc] + row[GEN ** 0] * (eq_fresh * eq_cols + lam * eq_carried)
    assert bc_running == bytecode_star * bc_wsum[n_children_g]

    for k in unroll(0, BYTECODE_VARS):
        defer_stmt[GEN ** k] = bc_point[GEN ** k]
    defer_stmt[GEN ** DEFER_STMT_BC_VALUE] = bytecode_star
    return
