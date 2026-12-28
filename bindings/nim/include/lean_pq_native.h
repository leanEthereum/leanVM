/*
 * Internal ABI between managed-language wrappers and the Rust implementation.
 *
 * It is not a supported public C API. Every non-empty input range must point to readable
 * memory. Every output pointer must be writable and aligned for its type; input pointer arrays
 * (the children of an aggregation) need no alignment.
 * Handles are opaque and must be destroyed exactly once with their matching destroy function.
 * Buffers returned through lpq_buffer must be released with lpq_buffer_free exactly once, which
 * zeroes them first, best effort: a secret key's bytes are its seed.
 *
 * Public keys and messages are 40 bytes. Secret keys in both schemes are their 32-byte seed.
 * leanXMSS signatures are 2264 bytes, their leaf index (4 bytes, big-endian) first.
 * leanSPHINCS signatures are 6772 bytes.
 *
 * A VRF key is a 32-byte seed and slots [first, last], both included. VRF roots are 40 bytes and
 * proofs 1320: the slot's 40-byte secret, then its leaf's 32 40-byte siblings.
 *
 * leanPCS commits to 2^n 64-bit words, 16 <= n <= 32. An element is 24 bytes, a point n elements,
 * a commitment 64 bytes: its root (40), then its out-of-domain value (one element). A claim is
 * version (1 byte, 1) | n (1 byte) | commitment (64) | point (24 n) | value (24): 90 + 24 n bytes.
 * A statement and a claim's hash are 40 bytes.
 *
 * A list of byte strings of varying lengths is one buffer: each string after its length, 4 bytes
 * little-endian. A length that runs past the buffer's end is a checked error.
 */
#ifndef LEAN_PQ_NATIVE_H
#define LEAN_PQ_NATIVE_H

#include <stddef.h>
#include <stdint.h>

/*
 * The ABI revision marker: a no-op whose name carries the revision. A binding references it at load
 * or link time, so a library of another revision fails there instead of reading or writing past a
 * buffer. Bump it (rename it here, in lpq_abi_N's definition and in every binding) whenever a record's
 * layout or a function's signature changes.
 */
void lpq_abi_7(void);

/* The most children an aggregation takes. The size budget admits fewer. */
#define LPQ_MAX_CHILDREN 32
/* The fewest and the most variables n of a leanPCS commitment, which binds 2^n words. */
#define LPQ_LEANPCS_MIN_VARIABLES 16
#define LPQ_LEANPCS_MAX_VARIABLES 32
/* The most claims in a leanPCS statement. */
#define LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT 255
/* The most claims of an aggregation's raw statement, whose opening proofs it takes. */
#define LPQ_LEANPCS_MAX_RAW_CLAIMS 16

typedef struct { uint8_t *data; size_t len; } lpq_buffer;
typedef struct lpq_xmss_secret_key lpq_xmss_secret_key;
typedef struct lpq_sphincs_secret_key lpq_sphincs_secret_key;
typedef struct lpq_aggregate lpq_aggregate;
typedef struct lpq_vrf_key lpq_vrf_key;
typedef struct lpq_leanpcs_committed lpq_leanpcs_committed;

/* Returns 0 on success, 1 for a checked error, and 2 when Rust caught a panic. */
int32_t lpq_last_error(lpq_buffer *out);
void lpq_buffer_free(uint8_t *data, size_t len);

/*
 * Starts the prover with threads threads (0: one per physical core). Fails above the machine's parallelism,
 * if it runs with another count, or in a process forked after it started.
 */
int32_t lpq_setup(size_t threads);
/* Nonzero on: lower peak memory, slower proving. Off by default. */
void lpq_set_low_memory(int32_t on);
/*
 * Prepares bytes of memory so that the next aggregation runs faster. The memory stays until 12 seconds after the
 * next aggregation, lpq_leanpcs_commit or lpq_leanpcs_committed_open ends. Call lpq_setup first to choose the
 * thread count. Does nothing on Windows.
 */
int32_t lpq_warm_memory(size_t bytes);
/* Proofs and signatures are compatible only between builds with the same protocol version. */
uint32_t lpq_protocol_version(void);

/* The full key. Slow: it hashes all 2^32 one-time keys, so keep its cache. */
int32_t lpq_xmss_secret_key_generate(lpq_xmss_secret_key **out);
/* The full key from its 32-byte seed. Restore a pruned key with lpq_xmss_secret_key_from_seed_pruned or from its cache. */
int32_t lpq_xmss_secret_key_from_bytes(const uint8_t *data, size_t len, lpq_xmss_secret_key **out);
/* A key with the leaf indices [0, 2^b - 1] only, for testnets. Never use one seed with two values of b. Fails if b > 32. */
int32_t lpq_xmss_secret_key_from_seed_pruned(const uint8_t *seed, size_t seed_len, uint32_t b, lpq_xmss_secret_key **out);
/* The key's 32-byte seed alone, whatever its b. */
int32_t lpq_xmss_secret_key_to_bytes(lpq_xmss_secret_key *key, lpq_buffer *out);
/*
 * A key's cache, without any secret: its range, then the lowest level of its tree it stores. And a key,
 * pruned or not, loaded from its seed, its 40-byte public key and those bytes in place of building the tree.
 * Loading checks the cache against the public key, and fails for any bytes that are not this key's cache.
 * The public key must be authentic, never a copy stored beside the cache: nothing ties its root to the seed,
 * and a forged root and cache make the key sign again at a one-time key it already used.
 */
int32_t lpq_xmss_secret_key_cache_to_bytes(lpq_xmss_secret_key *key, lpq_buffer *out);
int32_t lpq_xmss_secret_key_from_cache_bytes(const uint8_t *seed, size_t seed_len, const uint8_t *public_key, size_t public_key_len, const uint8_t *cache, size_t cache_len, lpq_xmss_secret_key **out);
int32_t lpq_xmss_secret_key_public_key(lpq_xmss_secret_key *key, lpq_buffer *out);
/* The leaf indices the key signs at, both ends included: 0 to 2^b - 1. */
int32_t lpq_xmss_secret_key_leaf_indices(lpq_xmss_secret_key *key, uint32_t *first, uint32_t *last);
/* The signature's 2264 bytes, which start with leaf_index. Fails for a leaf index outside the range. */
int32_t lpq_xmss_secret_key_sign(lpq_xmss_secret_key *key, const uint8_t *message, size_t message_len, uint32_t leaf_index, lpq_buffer *out);
void lpq_xmss_secret_key_destroy(lpq_xmss_secret_key *key);
/*
 * Returns 0 when the signature verifies; 1, with lpq_last_error set, when it
 * does not or when an input is null or of the wrong length; and 2 when Rust caught a panic.
 *
 * On Linux x86-64 and AArch64 the call runs the proved leanXMSS verifier, under the three premises
 * on the input buffers that lpq_sphincs_verify states below. There the proved wrapper uses
 * wrapperStackSize bytes of stack below its entry stack pointer: 7344 on x86-64 and 7216 on AArch64
 * (formal/Bridge/XmssAsm/Statement/{X64,Arm}.lean). A caller on a custom stack reserves that,
 * plus on x86-64 the 8-byte return address slot, plus headroom for its own frames and this
 * library's Rust frames between the call and the wrapper.
 */
int32_t lpq_xmss_verify(const uint8_t *public_key, size_t public_key_len, const uint8_t *message, size_t message_len, const uint8_t *signature, size_t signature_len);

int32_t lpq_sphincs_secret_key_generate(lpq_sphincs_secret_key **out);
int32_t lpq_sphincs_secret_key_from_seed(const uint8_t *seed, size_t seed_len, lpq_sphincs_secret_key **out);
int32_t lpq_sphincs_secret_key_from_bytes(const uint8_t *data, size_t len, lpq_sphincs_secret_key **out);
int32_t lpq_sphincs_secret_key_to_bytes(lpq_sphincs_secret_key *key, lpq_buffer *out);
int32_t lpq_sphincs_secret_key_public_key(lpq_sphincs_secret_key *key, lpq_buffer *out);
int32_t lpq_sphincs_secret_key_sign(lpq_sphincs_secret_key *key, const uint8_t *message, size_t message_len, lpq_buffer *out);
void lpq_sphincs_secret_key_destroy(lpq_sphincs_secret_key *key);
/*
 * Returns 0 when the signature verifies; 1, with lpq_last_error set, when it does not or when an
 * input is null or of the wrong length; and 2 when Rust caught a panic.
 *
 * On Linux x86-64 and AArch64 the call runs the proved leanSPHINCS verifier, whose proof assumes
 * three premises that the caller must uphold. Each of the three input buffers stays unchanged until
 * the call returns (no other thread writes it), does not wrap around the end of the address space,
 * and does not overlap the stack that the call uses below the caller's stack pointer.
 *
 * There the proved wrapper uses wrapperStackSize bytes of stack below its entry stack pointer:
 * 20048 on x86-64 and 19904 on AArch64 (formal/Bridge/SphincsAsm/Statement/{X64,Arm}.lean).
 * A caller on a custom stack reserves that, plus on x86-64 the 8-byte return address slot, plus
 * headroom for its own frames and this library's Rust frames between the call and the wrapper.
 */
int32_t lpq_sphincs_verify(const uint8_t *public_key, size_t public_key_len, const uint8_t *message, size_t message_len, const uint8_t *signature, size_t signature_len);

/*
 * Raw signatures are concatenated fixed-width records: public key (40) | message (40) | signature
 * (2264), 2344 bytes, for leanXMSS, and public key (40) | message (40) | signature (6772), 6852
 * bytes, for leanSPHINCS. Children are at most LPQ_MAX_CHILDREN aggregates; the call neither
 * consumes nor retains them.
 *
 * leanpcs_opening_proofs holds the claims of at most one leanPCS statement, in order, each followed
 * by its opening proof, as a list of byte strings (above) of leanpcs_opening_proofs_len bytes: at
 * most LPQ_LEANPCS_MAX_RAW_CLAIMS claims, none for no statement. The result proves the
 * statement (lpq_leanpcs_statement) of the claims. To prove several statements, aggregate each on
 * its own and pass the aggregates as children.
 *
 * leanpcs_merge_first and leanpcs_merge_second name two statements the children prove, each as its
 * claims' hashes (lpq_leanpcs_claim_hash), concatenated 40-byte records, the same one twice if
 * wanted. A null leanpcs_merge_first means no merge, and the other three must then be 0 and null.
 * Otherwise each list holds at least 1 hash and the two at most
 * LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT together. The result also proves the statement
 * (lpq_leanpcs_statement_of_hashes) of the first's hashes then the second's, with no opening proof.
 *
 * Proving runs on a thread of this library's own, as does the verification in
 * lpq_aggregate_from_bytes: the caller's stack size does not matter to either. The raw signatures
 * are verified first on the calling thread, as lpq_xmss_verify and lpq_sphincs_verify verify them:
 * the caller's stack must hold the larger leanSPHINCS budget stated above when the call takes a
 * leanSPHINCS signature, and the leanXMSS budget otherwise. The raw opening proofs are verified next,
 * as lpq_leanpcs_verify verifies them, and one that does not verify is named by its index.
 */
int32_t lpq_aggregate_create(lpq_aggregate *const *children, size_t child_count, const uint8_t *xmss, size_t xmss_count, const uint8_t *sphincs, size_t sphincs_count, const uint8_t *leanpcs_opening_proofs, size_t leanpcs_opening_proofs_len, const uint8_t *leanpcs_merge_first, size_t leanpcs_merge_first_count, const uint8_t *leanpcs_merge_second, size_t leanpcs_merge_second_count, lpq_aggregate **out);
/*
 * lpq_aggregate_create, but the result proves exactly these claims and these leanPCS statements, given
 * as lpq_aggregate_from_bytes takes them; each must be one the inputs cover.
 */
int32_t lpq_aggregate_create_only(lpq_aggregate *const *children, size_t child_count, const uint8_t *xmss, size_t xmss_count, const uint8_t *sphincs, size_t sphincs_count, const uint8_t *xmss_claims, size_t xmss_claim_count, const uint8_t *sphincs_claims, size_t sphincs_claim_count, const uint8_t *leanpcs_opening_proofs, size_t leanpcs_opening_proofs_len, const uint8_t *leanpcs_merge_first, size_t leanpcs_merge_first_count, const uint8_t *leanpcs_merge_second, size_t leanpcs_merge_second_count, const uint8_t *leanpcs_statements, size_t leanpcs_statement_count, lpq_aggregate **out);
/*
 * Verifies that a proof proves exactly these claims, given as concatenated 80-byte public key (40)
 * | message (40) records in any order, and exactly these leanPCS statements, given as concatenated
 * 40-byte records in any order; a repeated claim or statement counts once. A returned handle is
 * always a verified aggregate. Returning 1 does not always mean the proof is invalid: it also does
 * when the library cannot start the thread that verifies, a resource failure whose lpq_last_error
 * message starts with "cannot start a thread", and in a process forked while its parent was
 * building the aggregation guest.
 */
int32_t lpq_aggregate_from_bytes(const uint8_t *data, size_t len, const uint8_t *xmss_claims, size_t xmss_count, const uint8_t *sphincs_claims, size_t sphincs_count, const uint8_t *leanpcs_statements, size_t leanpcs_statement_count, lpq_aggregate **out);
/* The proof alone, without its claims and statements. */
int32_t lpq_aggregate_to_bytes(lpq_aggregate *aggregate, lpq_buffer *out);
/* Claims are concatenated 80-byte public key (40) | message (40) records, strictly sorted. */
int32_t lpq_aggregate_xmss_claims(lpq_aggregate *aggregate, lpq_buffer *out);
int32_t lpq_aggregate_sphincs_claims(lpq_aggregate *aggregate, lpq_buffer *out);
/* The proven leanPCS statements: concatenated 40-byte records, strictly sorted by their bytes. */
int32_t lpq_aggregate_leanpcs_statements(lpq_aggregate *aggregate, lpq_buffer *out);
void lpq_aggregate_destroy(lpq_aggregate *aggregate);

/*
 * Commits to word_count 64-bit words, which the call copies: words needs no alignment. Fails unless
 * word_count is 2^n with LPQ_LEANPCS_MIN_VARIABLES <= n <= LPQ_LEANPCS_MAX_VARIABLES, and when the copy
 * cannot be allocated. The handle holds the copy and its encoding until it is opened or destroyed,
 * and may be used from several threads.
 *
 * Committing and opening run on the prover's threads, one prover call at a time, as an aggregation
 * does: lpq_setup first chooses the thread count, and both fail in a process forked after the prover
 * started.
 */
int32_t lpq_leanpcs_commit(const uint64_t *words, size_t word_count, lpq_leanpcs_committed **out);
/* The commitment's 64 bytes, available once opened too. */
int32_t lpq_leanpcs_committed_commitment(lpq_leanpcs_committed *committed, lpq_buffer *out);
/*
 * Opens the committed polynomial at point, 24 n bytes, and returns the claim and its opening proof.
 * A commitment opens once: the call frees the words and their encoding, a later one fails, and the
 * handle is still destroyed with lpq_leanpcs_committed_destroy. A failed call writes neither buffer.
 * One refused for an argument, such as a point of another length, leaves the commitment to open, and
 * one that fails in the prover, as in a forked process, opens it all the same.
 */
int32_t lpq_leanpcs_committed_open(lpq_leanpcs_committed *committed, const uint8_t *point, size_t point_len, lpq_buffer *claim, lpq_buffer *opening_proof);
void lpq_leanpcs_committed_destroy(lpq_leanpcs_committed *committed);
/*
 * Returns 1 when the opening proof does not prove the claim, when the claim is malformed (anything
 * but version 1, 16 <= n <= 32 and 90 + 24 n bytes), and when the thread it runs on cannot start, a
 * resource failure whose lpq_last_error message starts with "cannot start a thread". That thread is
 * this library's own: the caller's stack size does not matter.
 */
int32_t lpq_leanpcs_verify(const uint8_t *claim, size_t claim_len, const uint8_t *opening_proof, size_t opening_proof_len);
/*
 * The 40-byte statement of 1 to LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT claims, in their order and with
 * their repeats, given as a list of byte strings (above) of claims_len bytes. It checks each claim's
 * form, not its opening proof.
 */
int32_t lpq_leanpcs_statement(const uint8_t *claims, size_t claims_len, lpq_buffer *out);
/* A claim's 40-byte hash, what a statement hashes of it. It checks the claim's form. */
int32_t lpq_leanpcs_claim_hash(const uint8_t *claim, size_t claim_len, lpq_buffer *out);
/*
 * The statement of the claims whose hashes are given, 1 to LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT
 * concatenated 40-byte records.
 */
int32_t lpq_leanpcs_statement_of_hashes(const uint8_t *hashes, size_t hash_count, lpq_buffer *out);

/* The key over the full tree. Slow: it hashes all 2^32 slots, so keep its cache. */
int32_t lpq_vrf_key_from_seed(const uint8_t *seed, size_t seed_len, lpq_vrf_key **out);
/* A key over the slots [first, last] only, both included, for testnets: its root is not the full tree's. Hashes every slot of the range. */
int32_t lpq_vrf_key_from_seed_pruned(const uint8_t *seed, size_t seed_len, uint32_t first, uint32_t last, lpq_vrf_key **out);
/* Rebuilds a key from its seed and a cache from lpq_vrf_key_cache_to_bytes. Fails if the cache does not lead to root. */
int32_t lpq_vrf_key_from_cache_bytes(const uint8_t *seed, size_t seed_len, const uint8_t *root, size_t root_len, const uint8_t *cache, size_t cache_len, lpq_vrf_key **out);
/* Encodes the key's cache: its range and cached layer, no secret. */
int32_t lpq_vrf_key_cache_to_bytes(lpq_vrf_key *key, lpq_buffer *out);
int32_t lpq_vrf_key_root(lpq_vrf_key *key, lpq_buffer *out);
/* Fails for a slot outside the range. */
int32_t lpq_vrf_key_proof(lpq_vrf_key *key, uint32_t slot, lpq_buffer *out);
void lpq_vrf_key_destroy(lpq_vrf_key *key);
/* Returns 0 when the proof opens and 1, with lpq_last_error set, when not. */
int32_t lpq_vrf_verify(const uint8_t *root, size_t root_len, uint64_t slot, const uint8_t *proof, size_t proof_len);

#endif
