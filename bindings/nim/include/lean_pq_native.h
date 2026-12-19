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
void lpq_abi_4(void);

/* The most children an aggregation takes. The size budget admits fewer. */
#define LPQ_MAX_CHILDREN 32

typedef struct { uint8_t *data; size_t len; } lpq_buffer;
typedef struct lpq_xmss_secret_key lpq_xmss_secret_key;
typedef struct lpq_sphincs_secret_key lpq_sphincs_secret_key;
typedef struct lpq_aggregate lpq_aggregate;
typedef struct lpq_vrf_key lpq_vrf_key;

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
 * Prepares bytes of memory so that the next aggregation runs faster. The memory stays until 12 seconds after that
 * aggregation ends. Call lpq_setup first to choose the thread count. Does nothing on Windows.
 */
int32_t lpq_warm_memory(size_t bytes);
/* Proofs and signatures are compatible only between builds with the same protocol version. */
uint32_t lpq_protocol_version(void);

/* The specification's key, over the whole tree. Slow: it hashes all 2^32 one-time keys, so keep its cache. */
int32_t lpq_xmss_secret_key_generate(lpq_xmss_secret_key **out);
/* The specification's key again, from its 32-byte seed. A pruned key is restored with its range, or from its cache. */
int32_t lpq_xmss_secret_key_from_bytes(const uint8_t *data, size_t len, lpq_xmss_secret_key **out);
/* A key over the leaf indices [first, last] only, for testnets and custom setups: its public key is not the specification's. Fails if first > last. */
int32_t lpq_xmss_secret_key_from_seed_pruned(const uint8_t *seed, size_t seed_len, uint32_t first, uint32_t last, lpq_xmss_secret_key **out);
/* The key's 32-byte seed alone, whatever its range. */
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
/*
 * A key loaded as by lpq_xmss_secret_key_from_cache_bytes, from the file at the UTF-8 path [path, path + path_len),
 * which holds the cache's bytes from offset on; bytes after them are ignored. The key keeps the file open and keeps in
 * memory only the levels of its tree from level 20 up: a signature under a node of level 20 its last signatures were
 * not under reads the 2^10 nodes of the file under it again, and fails when the file can no longer be read or changed
 * since the key was loaded. With next_leaf not null, the key is loaded prepared (lpq_xmss_secret_key_prepare) for
 * *next_leaf, from the bytes it reads to load; it fails when *next_leaf is outside the key's range.
 */
int32_t lpq_xmss_secret_key_from_cache_file(const uint8_t *seed, size_t seed_len, const uint8_t *public_key, size_t public_key_len, const uint8_t *path, size_t path_len, uint64_t offset, const uint32_t *next_leaf, lpq_xmss_secret_key **out);
int32_t lpq_xmss_secret_key_public_key(lpq_xmss_secret_key *key, lpq_buffer *out);
/* The leaf indices the key signs at, both ends included: every one unless pruned. */
int32_t lpq_xmss_secret_key_leaf_indices(lpq_xmss_secret_key *key, uint32_t *first, uint32_t *last);
/*
 * Computes and keeps what a signature at leaf_index needs, so that lpq_xmss_secret_key_sign there does the work of the
 * message only and reads no file: call it for the next leaf index after signing, out of the way of the next signature.
 * The signature is the same with or without it. Fails as lpq_xmss_secret_key_sign does.
 */
int32_t lpq_xmss_secret_key_prepare(lpq_xmss_secret_key *key, uint32_t leaf_index);
/* The signature's 2264 bytes, which start with leaf_index. Fails for a leaf index outside the range, and for a key loaded from a cache file that can no longer be read or changed. */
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
 * Proving runs on a thread of this library's own, as does the verification in
 * lpq_aggregate_from_bytes: the caller's stack size does not matter to either. The raw signatures
 * are verified first on the calling thread, as lpq_xmss_verify and lpq_sphincs_verify verify them:
 * the caller's stack must hold the larger leanSPHINCS budget stated above when the call takes a
 * leanSPHINCS signature, and the leanXMSS budget otherwise.
 */
int32_t lpq_aggregate_create(lpq_aggregate *const *children, size_t child_count, const uint8_t *xmss, size_t xmss_count, const uint8_t *sphincs, size_t sphincs_count, lpq_aggregate **out);
/*
 * lpq_aggregate_create, but the result proves exactly these claims, given as lpq_aggregate_from_bytes
 * takes them; each must be one the inputs cover.
 */
int32_t lpq_aggregate_create_only(lpq_aggregate *const *children, size_t child_count, const uint8_t *xmss, size_t xmss_count, const uint8_t *sphincs, size_t sphincs_count, const uint8_t *xmss_claims, size_t xmss_claim_count, const uint8_t *sphincs_claims, size_t sphincs_claim_count, lpq_aggregate **out);
/*
 * Verifies that a proof proves exactly these claims, given as concatenated 80-byte public key (40)
 * | message (40) records in any order; a repeated claim counts once. A returned handle is always a
 * verified aggregate. Returning 1 does not always mean the proof is invalid: it also does when the
 * library cannot start the thread that verifies, a resource failure whose lpq_last_error message
 * starts with "cannot start a thread", and in a process forked while its parent was building the
 * aggregation guest.
 */
int32_t lpq_aggregate_from_bytes(const uint8_t *data, size_t len, const uint8_t *xmss_claims, size_t xmss_count, const uint8_t *sphincs_claims, size_t sphincs_count, lpq_aggregate **out);
/* The proof alone, without its claims. */
int32_t lpq_aggregate_to_bytes(lpq_aggregate *aggregate, lpq_buffer *out);
/* Claims are concatenated 80-byte public key (40) | message (40) records, strictly sorted. */
int32_t lpq_aggregate_xmss_claims(lpq_aggregate *aggregate, lpq_buffer *out);
int32_t lpq_aggregate_sphincs_claims(lpq_aggregate *aggregate, lpq_buffer *out);
void lpq_aggregate_destroy(lpq_aggregate *aggregate);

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
