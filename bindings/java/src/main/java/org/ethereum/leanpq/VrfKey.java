package org.ethereum.leanpq;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A VRF key: a 32-byte seed and its slots, the whole tree unless pruned. Close it to free its native memory.
 */
public final class VrfKey implements AutoCloseable {
    private final NativeHandle handle;

    private VrfKey(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyVrfKey);
    }

    /**
     * Builds the key over the full tree. It hashes all 2^32 slots, which is slow:
     * keep its cache ({@link #cacheToBytes()}) to rebuild it with {@link #fromCacheBytes}.
     */
    public static VrfKey fromSeed(byte[] seed) {
        return new VrfKey(Native.vrfKeyFromSeed(Native.requireLength(seed, Native.SEED_LENGTH, "seed")));
    }

    /**
     * Builds a key over the slots {@code first} to {@code last} only, both included, for testnets: its
     * root is not the full tree's, so keep the range with the seed. Hashes every slot of the range,
     * which must be nonempty. Endpoints that do not fit an unsigned 32-bit integer throw
     * {@link IllegalArgumentException}.
     */
    public static VrfKey fromSeedPruned(byte[] seed, long first, long last) {
        return new VrfKey(Native.vrfKeyFromSeedPruned(Native.requireLength(seed, Native.SEED_LENGTH, "seed"), first, last));
    }

    /**
     * Rebuilds a key from its seed, its root and a cache from {@link #cacheToBytes()}, without
     * hashing the range. Throws {@link LeanPqException} if the cache is malformed or does not lead to
     * the root.
     */
    public static VrfKey fromCacheBytes(byte[] seed, byte[] root, byte[] cache) {
        Native.requireLength(seed, Native.SEED_LENGTH, "seed");
        Native.requireLength(root, Native.VRF_ROOT_LENGTH, "root");
        return new VrfKey(Native.vrfKeyFromCacheBytes(seed, root, Objects.requireNonNull(cache, "cache")));
    }

    /** Encodes the key's cache: its ERC-8519 header, range and cached layer, no secret. */
    public byte[] cacheToBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfCacheToBytes(borrowed.pointer());
        }
    }

    /** Returns the 40-byte root of the key's tree. */
    public byte[] root() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfRoot(borrowed.pointer());
        }
    }

    /**
     * Returns the 1320-byte proof of a slot of the range: its 40-byte secret, then its leaf's 32 40-byte
     * siblings.
     */
    public byte[] proof(long slot) {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfProof(borrowed.pointer(), slot);
        }
    }

    @Override
    public void close() {
        handle.close();
    }
}
