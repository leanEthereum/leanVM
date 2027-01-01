package org.ethereum.leanpq;

import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.List;
import java.util.Objects;

/** All FFM interaction is confined here; public binding classes never expose native addresses. */
final class Native {
    static final int PUBLIC_KEY_LENGTH = 40;
    static final int MESSAGE_LENGTH = 40;
    static final int CLAIM_LENGTH = PUBLIC_KEY_LENGTH + MESSAGE_LENGTH;
    static final int SEED_LENGTH = 32;
    static final int XMSS_SIGNATURE_LENGTH = 2264;
    static final int SPHINCS_SIGNATURE_LENGTH = 6772;
    static final int VRF_ROOT_LENGTH = 40;
    static final int LEANPCS_STATEMENT_LENGTH = 40;
    static final int BLOB_LENGTH = 131072;
    static final int MAX_BLOBS = 32;
    static final int DA_COMMITMENT_LENGTH = 40;

    private static final int OK = 0;
    private static final int CHECKED_ERROR = 1;
    private static final long U32_MAX = 0xffff_ffffL;
    private static final ValueLayout.OfLong SIZE = ValueLayout.JAVA_LONG;
    private static final MemoryLayout BUFFER = MemoryLayout.structLayout(ValueLayout.ADDRESS, SIZE);
    private static final Linker LINKER = Linker.nativeLinker();
    private static final Arena LIBRARY_ARENA = Arena.ofShared();
    private static final String NATIVE_PATH_PROPERTY = "lean.pq.native.path";
    private static final SymbolLookup LIBRARY = loadLibrary();

    private static final FunctionDescriptor HANDLE_TO_BUFFER = FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS);
    private static final FunctionDescriptor BYTES_TO_HANDLE = FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS);
    private static final FunctionDescriptor DESTROY = FunctionDescriptor.ofVoid(ValueLayout.ADDRESS);
    private static final FunctionDescriptor VERIFY = FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE);

    /** The ABI revision marker: a library of another revision fails to load here. */
    private static final MethodHandle ABI_MARKER = downcall("lpq_abi_9", FunctionDescriptor.ofVoid());
    private static final MethodHandle SETUP = downcall("lpq_setup", FunctionDescriptor.of(ValueLayout.JAVA_INT, SIZE));
    private static final MethodHandle SET_LOW_MEMORY = downcall("lpq_set_low_memory", FunctionDescriptor.ofVoid(ValueLayout.JAVA_INT));
    private static final MethodHandle WARM_MEMORY = downcall("lpq_warm_memory", FunctionDescriptor.of(ValueLayout.JAVA_INT, SIZE));
    private static final MethodHandle PROTOCOL_VERSION = downcall("lpq_protocol_version", FunctionDescriptor.of(ValueLayout.JAVA_INT));
    private static final MethodHandle LAST_ERROR = downcall("lpq_last_error", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle BUFFER_FREE = downcall("lpq_buffer_free", FunctionDescriptor.ofVoid(ValueLayout.ADDRESS, SIZE));

    private static final MethodHandle XMSS_GENERATE = downcall("lpq_xmss_secret_key_generate", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle XMSS_FROM_BYTES = downcall("lpq_xmss_secret_key_from_bytes", BYTES_TO_HANDLE);
    private static final MethodHandle XMSS_FROM_SEED_PRUNED = downcall("lpq_xmss_secret_key_from_seed_pruned", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle XMSS_TO_BYTES = downcall("lpq_xmss_secret_key_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle XMSS_CACHE_TO_BYTES = downcall("lpq_xmss_secret_key_cache_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle XMSS_FROM_CACHE_BYTES = downcall("lpq_xmss_secret_key_from_cache_bytes", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS));
    private static final MethodHandle XMSS_PUBLIC_KEY = downcall("lpq_xmss_secret_key_public_key", HANDLE_TO_BUFFER);
    private static final MethodHandle XMSS_LEAF_INDICES = downcall("lpq_xmss_secret_key_leaf_indices", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.ADDRESS));
    private static final MethodHandle XMSS_SIGN = downcall("lpq_xmss_secret_key_sign", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle XMSS_DESTROY = downcall("lpq_xmss_secret_key_destroy", DESTROY);
    private static final MethodHandle XMSS_VERIFY = downcall("lpq_xmss_verify", VERIFY);

    private static final MethodHandle SPHINCS_GENERATE = downcall("lpq_sphincs_secret_key_generate", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle SPHINCS_FROM_SEED = downcall("lpq_sphincs_secret_key_from_seed", BYTES_TO_HANDLE);
    private static final MethodHandle SPHINCS_FROM_BYTES = downcall("lpq_sphincs_secret_key_from_bytes", BYTES_TO_HANDLE);
    private static final MethodHandle SPHINCS_TO_BYTES = downcall("lpq_sphincs_secret_key_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle SPHINCS_PUBLIC_KEY = downcall("lpq_sphincs_secret_key_public_key", HANDLE_TO_BUFFER);
    private static final MethodHandle SPHINCS_SIGN = downcall("lpq_sphincs_secret_key_sign", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS));
    private static final MethodHandle SPHINCS_DESTROY = downcall("lpq_sphincs_secret_key_destroy", DESTROY);
    private static final MethodHandle SPHINCS_VERIFY = downcall("lpq_sphincs_verify", VERIFY);

    private static final MethodHandle AGGREGATE_CREATE = downcall("lpq_aggregate_create", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle AGGREGATE_CREATE_ONLY = downcall("lpq_aggregate_create_only", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle AGGREGATE_FROM_BYTES = downcall("lpq_aggregate_from_bytes", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS));
    private static final MethodHandle AGGREGATE_TO_BYTES = downcall("lpq_aggregate_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle AGGREGATE_XMSS_CLAIMS = downcall("lpq_aggregate_xmss_claims", HANDLE_TO_BUFFER);
    private static final MethodHandle AGGREGATE_SPHINCS_CLAIMS = downcall("lpq_aggregate_sphincs_claims", HANDLE_TO_BUFFER);
    private static final MethodHandle AGGREGATE_LEANPCS_STATEMENTS = downcall("lpq_aggregate_leanpcs_statements", HANDLE_TO_BUFFER);
    private static final MethodHandle AGGREGATE_DA_COMMITMENT = downcall("lpq_aggregate_da_commitment", HANDLE_TO_BUFFER);
    private static final MethodHandle AGGREGATE_DESTROY = downcall("lpq_aggregate_destroy", DESTROY);

    private static final MethodHandle BLOB_MATRIX_CREATE = downcall("lpq_blob_matrix_create", BYTES_TO_HANDLE);
    private static final MethodHandle BLOB_MATRIX_COMMITMENT = downcall("lpq_blob_matrix_commitment", HANDLE_TO_BUFFER);
    private static final MethodHandle BLOB_MATRIX_DESTROY = downcall("lpq_blob_matrix_destroy", DESTROY);

    private static final MethodHandle LEANPCS_COMMIT = downcall("lpq_leanpcs_commit", BYTES_TO_HANDLE);
    private static final MethodHandle LEANPCS_COMMITTED_COMMITMENT = downcall("lpq_leanpcs_committed_commitment", HANDLE_TO_BUFFER);
    private static final MethodHandle LEANPCS_COMMITTED_OPEN = downcall("lpq_leanpcs_committed_open", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, ValueLayout.ADDRESS));
    private static final MethodHandle LEANPCS_COMMITTED_DESTROY = downcall("lpq_leanpcs_committed_destroy", DESTROY);
    private static final MethodHandle LEANPCS_VERIFY = downcall("lpq_leanpcs_verify", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE));
    private static final MethodHandle LEANPCS_STATEMENT = downcall("lpq_leanpcs_statement", BYTES_TO_HANDLE);

    private static final MethodHandle VRF_KEY_FROM_SEED = downcall("lpq_vrf_key_from_seed", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS));
    private static final MethodHandle VRF_KEY_FROM_SEED_PRUNED = downcall("lpq_vrf_key_from_seed_pruned", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_INT, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle VRF_KEY_FROM_CACHE_BYTES = downcall("lpq_vrf_key_from_cache_bytes", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS));
    private static final MethodHandle VRF_KEY_CACHE_TO_BYTES = downcall("lpq_vrf_key_cache_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle VRF_KEY_ROOT = downcall("lpq_vrf_key_root", HANDLE_TO_BUFFER);
    private static final MethodHandle VRF_KEY_PROOF = downcall("lpq_vrf_key_proof", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle VRF_KEY_DESTROY = downcall("lpq_vrf_key_destroy", DESTROY);
    private static final MethodHandle VRF_VERIFY = downcall("lpq_vrf_verify", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_LONG, ValueLayout.ADDRESS, SIZE));

    private Native() {}

    static void setup(int threads) {
        check(status(SETUP, (long) threads));
    }

    static void setLowMemory(boolean on) {
        invoke(SET_LOW_MEMORY, on ? 1 : 0);
    }

    static void warmMemory(long bytes) {
        check(status(WARM_MEMORY, bytes));
    }

    static int protocolVersion() {
        return (int) invoke(PROTOCOL_VERSION);
    }

    /** Returns {@code bytes} after checking it is non-null and exactly {@code length} bytes long. */
    static byte[] requireLength(byte[] bytes, int length, String name) {
        Objects.requireNonNull(bytes, name);
        if (bytes.length != length) {
            throw new IllegalArgumentException(name + " must be exactly " + length + " bytes, got " + bytes.length);
        }
        return bytes;
    }

    static MemorySegment xmssGenerate() {
        return handle(XMSS_GENERATE);
    }

    static MemorySegment xmssFromBytes(byte[] bytes) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(XMSS_FROM_BYTES, copy(arena, bytes), (long) bytes.length);
        }
    }

    static MemorySegment xmssFromSeedPruned(byte[] seed, long b) {
        int pruning = u32(b, "b");
        try (Arena arena = Arena.ofConfined()) {
            return handle(XMSS_FROM_SEED_PRUNED, copy(arena, seed), (long) seed.length, pruning);
        }
    }

    static byte[] xmssToBytes(MemorySegment key) {
        return buffer(XMSS_TO_BYTES, key);
    }

    static byte[] xmssCacheToBytes(MemorySegment key) {
        return buffer(XMSS_CACHE_TO_BYTES, key);
    }

    static MemorySegment xmssFromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(XMSS_FROM_CACHE_BYTES,
                copy(arena, seed), (long) seed.length,
                copy(arena, publicKey), (long) publicKey.length,
                copy(arena, cache), (long) cache.length);
        }
    }

    static byte[] xmssPublicKey(MemorySegment key) {
        return buffer(XMSS_PUBLIC_KEY, key);
    }

    /** The key's first and last leaf index. */
    static long[] xmssLeafIndices(MemorySegment key) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment first = arena.allocate(ValueLayout.JAVA_INT);
            MemorySegment last = arena.allocate(ValueLayout.JAVA_INT);
            check(status(XMSS_LEAF_INDICES, key, first, last));
            return new long[] {
                Integer.toUnsignedLong(first.get(ValueLayout.JAVA_INT, 0)),
                Integer.toUnsignedLong(last.get(ValueLayout.JAVA_INT, 0)),
            };
        }
    }

    static byte[] xmssSign(MemorySegment key, byte[] message, long leafIndex) {
        int leaf = u32(leafIndex, "leafIndex");
        try (Arena arena = Arena.ofConfined()) {
            return buffer(XMSS_SIGN, key, copy(arena, message), (long) message.length, leaf);
        }
    }

    static boolean xmssVerify(byte[] publicKey, byte[] message, byte[] signature) {
        return verify(XMSS_VERIFY, publicKey, message, signature);
    }

    static void destroyXmss(MemorySegment pointer) {
        invoke(XMSS_DESTROY, pointer);
    }

    static MemorySegment sphincsGenerate() {
        return handle(SPHINCS_GENERATE);
    }

    static MemorySegment sphincsFromSeed(byte[] seed) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(SPHINCS_FROM_SEED, copy(arena, seed), (long) seed.length);
        }
    }

    static MemorySegment sphincsFromBytes(byte[] bytes) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(SPHINCS_FROM_BYTES, copy(arena, bytes), (long) bytes.length);
        }
    }

    static byte[] sphincsToBytes(MemorySegment key) {
        return buffer(SPHINCS_TO_BYTES, key);
    }

    static byte[] sphincsPublicKey(MemorySegment key) {
        return buffer(SPHINCS_PUBLIC_KEY, key);
    }

    static byte[] sphincsSign(MemorySegment key, byte[] message) {
        try (Arena arena = Arena.ofConfined()) {
            return buffer(SPHINCS_SIGN, key, copy(arena, message), (long) message.length);
        }
    }

    static boolean sphincsVerify(byte[] publicKey, byte[] message, byte[] signature) {
        return verify(SPHINCS_VERIFY, publicKey, message, signature);
    }

    static void destroySphincs(MemorySegment pointer) {
        invoke(SPHINCS_DESTROY, pointer);
    }

    /**
     * Records are concatenated {@code pk|msg|sig} entries of the scheme's fixed record width;
     * {@code leanpcsOpeningProofs} is the raw leanPCS opening proofs of at most one statement, in
     * the C ABI's length-prefixed form. {@code blobs} is a blob matrix, or NULL for none.
     */
    static MemorySegment aggregate(
            List<MemorySegment> children, byte[] xmss, long xmssCount, byte[] sphincs, long sphincsCount, byte[] leanpcsOpeningProofs,
            MemorySegment blobs, int logInvRate) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(AGGREGATE_CREATE,
                pointerArray(arena, children), (long) children.size(),
                copy(arena, xmss), xmssCount,
                copy(arena, sphincs), sphincsCount,
                copy(arena, leanpcsOpeningProofs), (long) leanpcsOpeningProofs.length,
                blobs,
                logInvRate);
        }
    }

    /**
     * {@link #aggregate}, proving exactly the given claims, statements and DA commitment, as
     * {@link #aggregateFromBytes} takes them.
     */
    static MemorySegment aggregateOnly(
            List<MemorySegment> children, byte[] xmss, long xmssCount, byte[] sphincs, long sphincsCount,
            byte[] xmssClaims, long xmssClaimCount, byte[] sphincsClaims, long sphincsClaimCount,
            byte[] leanpcsOpeningProofs, byte[] leanpcsStatements, MemorySegment blobs, byte[] daCommitment, int logInvRate) {
        byte[] commitment = daCommitment == null ? new byte[0] : daCommitment;
        try (Arena arena = Arena.ofConfined()) {
            return handle(AGGREGATE_CREATE_ONLY,
                pointerArray(arena, children), (long) children.size(),
                copy(arena, xmss), xmssCount,
                copy(arena, sphincs), sphincsCount,
                copy(arena, xmssClaims), xmssClaimCount,
                copy(arena, sphincsClaims), sphincsClaimCount,
                copy(arena, leanpcsOpeningProofs), (long) leanpcsOpeningProofs.length,
                copy(arena, leanpcsStatements), (long) leanpcsStatements.length / LEANPCS_STATEMENT_LENGTH,
                blobs,
                copy(arena, commitment), (long) commitment.length,
                logInvRate);
        }
    }

    /**
     * Claims are concatenated 80-byte {@code pk|msg} records, statements concatenated 40-byte ones.
     * {@code daCommitment} is null for none.
     */
    static MemorySegment aggregateFromBytes(
            byte[] bytes, byte[] xmssClaims, long xmssCount, byte[] sphincsClaims, long sphincsCount, byte[] leanpcsStatements,
            byte[] daCommitment) {
        byte[] commitment = daCommitment == null ? new byte[0] : daCommitment;
        try (Arena arena = Arena.ofConfined()) {
            return handle(AGGREGATE_FROM_BYTES,
                copy(arena, bytes), (long) bytes.length,
                copy(arena, xmssClaims), xmssCount,
                copy(arena, sphincsClaims), sphincsCount,
                copy(arena, leanpcsStatements), (long) leanpcsStatements.length / LEANPCS_STATEMENT_LENGTH,
                copy(arena, commitment), (long) commitment.length);
        }
    }

    static byte[] aggregateToBytes(MemorySegment aggregate) {
        return buffer(AGGREGATE_TO_BYTES, aggregate);
    }

    /** Returns concatenated 80-byte {@code pk|msg} records. */
    static byte[] xmssClaims(MemorySegment aggregate) {
        return buffer(AGGREGATE_XMSS_CLAIMS, aggregate);
    }

    /** Returns concatenated 80-byte {@code pk|msg} records. */
    static byte[] sphincsClaims(MemorySegment aggregate) {
        return buffer(AGGREGATE_SPHINCS_CLAIMS, aggregate);
    }

    /** Returns concatenated 40-byte statements. */
    static byte[] leanpcsStatements(MemorySegment aggregate) {
        return buffer(AGGREGATE_LEANPCS_STATEMENTS, aggregate);
    }

    /** Returns the 40-byte DA commitment, or no bytes for none. */
    static byte[] aggregateDaCommitment(MemorySegment aggregate) {
        return buffer(AGGREGATE_DA_COMMITMENT, aggregate);
    }

    static void destroyAggregate(MemorySegment pointer) {
        invoke(AGGREGATE_DESTROY, pointer);
    }

    static MemorySegment vrfKeyFromSeed(byte[] seed) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(VRF_KEY_FROM_SEED, copy(arena, seed), (long) seed.length);
        }
    }

    static MemorySegment vrfKeyFromSeedPruned(byte[] seed, long first, long last) {
        int firstSlot = u32(first, "first");
        int lastSlot = u32(last, "last");
        try (Arena arena = Arena.ofConfined()) {
            return handle(VRF_KEY_FROM_SEED_PRUNED, copy(arena, seed), (long) seed.length, firstSlot, lastSlot);
        }
    }

    static MemorySegment vrfKeyFromCacheBytes(byte[] seed, byte[] root, byte[] cache) {
        try (Arena arena = Arena.ofConfined()) {
            return handle(VRF_KEY_FROM_CACHE_BYTES, copy(arena, seed), (long) seed.length, copy(arena, root), (long) root.length, copy(arena, cache), (long) cache.length);
        }
    }

    static byte[] vrfCacheToBytes(MemorySegment key) {
        return buffer(VRF_KEY_CACHE_TO_BYTES, key);
    }

    static byte[] vrfRoot(MemorySegment key) {
        return buffer(VRF_KEY_ROOT, key);
    }

    static byte[] vrfProof(MemorySegment key, long slot) {
        return buffer(VRF_KEY_PROOF, key, u32(slot, "slot"));
    }

    static void destroyVrfKey(MemorySegment pointer) {
        invoke(VRF_KEY_DESTROY, pointer);
    }

    /** The slot is passed as an unsigned 64-bit integer. */
    static boolean vrfVerify(byte[] root, long slot, byte[] proof) {
        try (Arena arena = Arena.ofConfined()) {
            return verified(status(VRF_VERIFY,
                copy(arena, root), (long) root.length,
                slot,
                copy(arena, proof), (long) proof.length));
        }
    }

    /** The blobs are passed concatenated. */
    static MemorySegment blobMatrixCreate(List<byte[]> blobs) {
        List<byte[]> copy = List.copyOf(blobs);
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment records = MemorySegment.NULL;
            // Another count is passed without its blobs: the library refuses it before reading any.
            if (!copy.isEmpty() && copy.size() <= MAX_BLOBS) {
                records = arena.allocate((long) copy.size() * BLOB_LENGTH, 1);
                for (int index = 0; index < copy.size(); index++) {
                    byte[] blob = requireLength(copy.get(index), BLOB_LENGTH, "blob");
                    MemorySegment.copy(blob, 0, records, ValueLayout.JAVA_BYTE, (long) index * BLOB_LENGTH, BLOB_LENGTH);
                }
            }
            return handle(BLOB_MATRIX_CREATE, records, (long) copy.size());
        }
    }

    static byte[] blobMatrixCommitment(MemorySegment matrix) {
        return buffer(BLOB_MATRIX_COMMITMENT, matrix);
    }

    static void destroyBlobMatrix(MemorySegment pointer) {
        invoke(BLOB_MATRIX_DESTROY, pointer);
    }

    /** {@code words} holds native-order 64-bit words; a heap segment is copied off the heap. */
    static MemorySegment leanpcsCommit(MemorySegment words) {
        if (words.byteSize() % Long.BYTES != 0) {
            throw new IllegalArgumentException("words must be a whole number of 64-bit words, got " + words.byteSize() + " bytes");
        }
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment input = words.isNative() ? words : arena.allocate(words.byteSize(), Long.BYTES).copyFrom(words);
            return handle(LEANPCS_COMMIT, input, words.byteSize() / Long.BYTES);
        }
    }

    static byte[] leanpcsCommitment(MemorySegment committed) {
        return buffer(LEANPCS_COMMITTED_COMMITMENT, committed);
    }

    static LeanpcsOpenedClaim leanpcsOpen(MemorySegment committed, byte[] point) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment claim = arena.allocate(BUFFER);
            MemorySegment openingProof = arena.allocate(BUFFER);
            check(status(LEANPCS_COMMITTED_OPEN, committed, copy(arena, point), (long) point.length, claim, openingProof));
            return new LeanpcsOpenedClaim(take(claim), take(openingProof));
        }
    }

    static void destroyLeanpcsCommitted(MemorySegment pointer) {
        invoke(LEANPCS_COMMITTED_DESTROY, pointer);
    }

    static boolean leanpcsVerify(byte[] claim, byte[] openingProof) {
        try (Arena arena = Arena.ofConfined()) {
            return verified(status(LEANPCS_VERIFY, copy(arena, claim), (long) claim.length, copy(arena, openingProof), (long) openingProof.length));
        }
    }

    /** {@code claims} holds each claim after its length, 4 bytes little-endian. */
    static byte[] leanpcsStatement(byte[] claims) {
        try (Arena arena = Arena.ofConfined()) {
            return buffer(LEANPCS_STATEMENT, copy(arena, claims), (long) claims.length);
        }
    }

    /**
     * Loads {@code -Dlean.pq.native.path} when set; otherwise extracts the library bundled in this jar
     * for the current platform and loads it: from a private temporary directory on Linux and macOS,
     * from a per-user cache on Windows.
     */
    private static SymbolLookup loadLibrary() {
        String override = System.getProperty(NATIVE_PATH_PROPERTY);
        if (override != null && !override.isBlank()) {
            return SymbolLookup.libraryLookup(Path.of(override).toAbsolutePath(), LIBRARY_ARENA);
        }
        String platform = bundledPlatform();
        String library = switch (platform) {
            case "macos-universal" -> "liblean_pq_native.dylib";
            case "windows-x86_64" -> "lean_pq_native.dll";
            default -> "liblean_pq_native.so";
        };
        try (InputStream bundled = Native.class.getResourceAsStream("native/" + platform + "/" + library)) {
            if (bundled == null) {
                throw new IllegalStateException("this lean-pq jar bundles no native library for " + platform
                    + "; set -D" + NATIVE_PATH_PROPERTY + " to a lean-pq native library built for this platform");
            }
            if (platform.equals("windows-x86_64")) {
                return lookupBundled(cachedLibrary(bundled.readAllBytes(), library), platform);
            }
            // createTempDirectory makes an owner-only directory on POSIX file systems.
            Path directory = Files.createTempDirectory("lean-pq-");
            Path file = directory.resolve(library);
            try {
                Files.copy(bundled, file);
                return lookupBundled(file, platform);
            } finally {
                // The loaded library stays mapped after its file is removed, so nothing is left behind.
                Files.deleteIfExists(file);
                Files.deleteIfExists(directory);
            }
        } catch (IOException error) {
            throw new UncheckedIOException("could not extract the bundled lean-pq native library", error);
        }
    }

    private static SymbolLookup lookupBundled(Path file, String platform) {
        try {
            return SymbolLookup.libraryLookup(file, LIBRARY_ARENA);
        } catch (IllegalArgumentException error) {
            throw new IllegalStateException("could not load the bundled lean-pq native library for " + platform
                + " (Linux builds need glibc 2.17 or newer); set -D" + NATIVE_PATH_PROPERTY
                + " to a lean-pq native library built for this system", error);
        }
    }

    /**
     * Windows cannot delete a loaded DLL, so the library is installed once per distinct build as
     * {@code %LOCALAPPDATA%\lean-pq\native\<SHA-256 of the library>\<library>} and reused by every
     * later JVM. An existing copy is used only if its bytes equal the bundled library; otherwise a
     * fresh copy is written beside it and moved into place atomically.
     */
    private static Path cachedLibrary(byte[] bytes, String library) throws IOException {
        String digest;
        try {
            digest = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
        } catch (NoSuchAlgorithmException error) {
            throw new IllegalStateException("SHA-256 is unavailable", error);
        }
        String localAppData = System.getenv("LOCALAPPDATA");
        Path root = localAppData != null && !localAppData.isBlank()
            ? Path.of(localAppData)
            : Path.of(System.getProperty("user.home"), "AppData", "Local");
        Path directory = root.resolve("lean-pq").resolve("native").resolve(digest);
        Path file = directory.resolve(library);
        if (hasContent(file, bytes)) {
            return file;
        }
        Files.createDirectories(directory);
        Path partial = Files.createTempFile(directory, library, ".partial");
        try {
            Files.write(partial, bytes);
            try {
                Files.move(partial, file, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
            } catch (IOException error) {
                // Another JVM may have installed the same library meanwhile and now holds it loaded.
                if (!hasContent(file, bytes)) {
                    throw error;
                }
            }
        } finally {
            Files.deleteIfExists(partial);
        }
        return file;
    }

    private static boolean hasContent(Path file, byte[] bytes) throws IOException {
        return Files.isRegularFile(file) && Files.size(file) == bytes.length && Arrays.equals(Files.readAllBytes(file), bytes);
    }

    /** Names the jar's native resource directory for this JVM's platform. */
    private static String bundledPlatform() {
        String os = System.getProperty("os.name", "");
        String arch = System.getProperty("os.arch", "");
        boolean x86_64 = arch.equals("amd64") || arch.equals("x86_64");
        if (os.startsWith("Mac OS X")) {
            // One universal library carries both the x86_64 and arm64 slices.
            return "macos-universal";
        }
        if (os.equals("Linux") && x86_64) {
            return "linux-x86_64";
        }
        if (os.equals("Linux") && arch.equals("aarch64")) {
            return "linux-aarch64";
        }
        if (os.startsWith("Windows") && x86_64) {
            return "windows-x86_64";
        }
        throw new IllegalStateException("lean-pq bundles native libraries for Linux x86_64 and aarch64 (glibc), macOS"
            + " (x86_64 and arm64) and Windows x86_64, not " + os + " " + arch + "; set -D" + NATIVE_PATH_PROPERTY
            + " to a lean-pq native library built for this platform");
    }

    private static MethodHandle downcall(String name, FunctionDescriptor descriptor) {
        MemorySegment symbol = LIBRARY.find(name).orElseThrow(() -> new IllegalStateException("missing native symbol " + name));
        return LINKER.downcallHandle(symbol, descriptor);
    }

    private static boolean verify(MethodHandle function, byte[] publicKey, byte[] message, byte[] signature) {
        try (Arena arena = Arena.ofConfined()) {
            return verified(status(function,
                copy(arena, publicKey), (long) publicKey.length,
                copy(arena, message), (long) message.length,
                copy(arena, signature), (long) signature.length));
        }
    }

    private static boolean verified(int status) {
        if (status == CHECKED_ERROR) {
            return false;
        }
        check(status);
        return true;
    }

    private static MemorySegment handle(MethodHandle function, Object... arguments) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment out = arena.allocate(ValueLayout.ADDRESS);
            Object[] all = Arrays.copyOf(arguments, arguments.length + 1);
            all[arguments.length] = out;
            check(status(function, all));
            MemorySegment result = out.get(ValueLayout.ADDRESS, 0);
            if (result.address() == 0) {
                throw new LeanPqException("native operation returned a null handle");
            }
            return MemorySegment.ofAddress(result.address());
        }
    }

    private static byte[] buffer(MethodHandle function, Object... arguments) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment out = arena.allocate(BUFFER);
            Object[] all = Arrays.copyOf(arguments, arguments.length + 1);
            all[arguments.length] = out;
            check(status(function, all));
            return take(out);
        }
    }

    /** Copies the {@code lpq_buffer} at {@code out} to the heap and frees it. */
    private static byte[] take(MemorySegment out) {
        MemorySegment data = out.get(ValueLayout.ADDRESS, 0);
        long length = out.get(SIZE, ValueLayout.ADDRESS.byteSize());
        try {
            if (length < 0 || length > Integer.MAX_VALUE) {
                throw new LeanPqException("native buffer length is invalid: " + length);
            }
            return length == 0 ? new byte[0] : data.reinterpret(length).toArray(ValueLayout.JAVA_BYTE);
        } finally {
            invoke(BUFFER_FREE, data, length);
        }
    }

    private static int status(MethodHandle function, Object... arguments) {
        return (int) invoke(function, arguments);
    }

    private static Object invoke(MethodHandle function, Object... arguments) {
        try {
            return function.invokeWithArguments(arguments);
        } catch (RuntimeException error) {
            throw error;
        } catch (Throwable error) {
            throw new IllegalStateException("FFM invocation failed", error);
        }
    }

    private static void check(int status) {
        if (status != OK) {
            throw new LeanPqException(errorMessage());
        }
    }

    private static String errorMessage() {
        String message = new String(buffer(LAST_ERROR), StandardCharsets.UTF_8);
        return message.isBlank() ? "native lean-pq operation failed" : message;
    }

    private static MemorySegment copy(Arena arena, byte[] bytes) {
        if (bytes.length == 0) {
            return MemorySegment.NULL;
        }
        MemorySegment copy = arena.allocate(bytes.length, 1);
        MemorySegment.copy(bytes, 0, copy, ValueLayout.JAVA_BYTE, 0, bytes.length);
        return copy;
    }

    private static MemorySegment pointerArray(Arena arena, List<MemorySegment> pointers) {
        if (pointers.isEmpty()) {
            return MemorySegment.NULL;
        }
        MemorySegment result = arena.allocate(ValueLayout.ADDRESS, pointers.size());
        for (int index = 0; index < pointers.size(); index++) {
            result.setAtIndex(ValueLayout.ADDRESS, index, pointers.get(index));
        }
        return result;
    }

    private static int u32(long value, String name) {
        if (value < 0 || value > U32_MAX) {
            throw new IllegalArgumentException(name + " must fit an unsigned 32-bit integer");
        }
        return (int) value;
    }
}
