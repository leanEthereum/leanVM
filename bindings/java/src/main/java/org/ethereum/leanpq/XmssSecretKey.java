package org.ethereum.leanpq;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
 * different messages at the same leaf index. Close it promptly to release its native allocation.
 */
public final class XmssSecretKey implements AutoCloseable {
    private final NativeHandle handle;

    private XmssSecretKey(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyXmss);
    }

    /**
     * Generates a key from fresh randomness. Hashes all 2^32 one-time keys, about 266 * 2^32 Keccak
     * permutations: keep its cache ({@link #cacheToBytes()}) to load it with {@link #fromCacheBytes}.
     */
    public static XmssSecretKey generate() {
        return new XmssSecretKey(Native.xmssGenerate());
    }

    /**
     * Derives a key from a 32-byte seed; the seed is the key's entire secret material. As slow as
     * {@link #generate()}.
     */
    public static XmssSecretKey fromSeed(byte[] seed) {
        return new XmssSecretKey(Native.xmssFromBytes(Native.requireLength(seed, Native.SEED_LENGTH, "seed")));
    }

    /**
     * Derives a key over the leaf indices {@code first} to {@code last} only, both included, for
     * testnets and custom setups: over {@code 0..2^b - 1} it is the specification's key pruned at
     * {@code b}, and any other range is outside the specification. Keep the range with the seed, and
     * never derive two keys from one seed. Throws {@link LeanPqException} if the range is empty, and
     * {@link IllegalArgumentException} if an endpoint does not fit an unsigned 32-bit integer.
     */
    public static XmssSecretKey fromSeedPruned(byte[] seed, long first, long last) {
        return new XmssSecretKey(Native.xmssFromSeedPruned(Native.requireLength(seed, Native.SEED_LENGTH, "seed"), first, last));
    }

    /**
     * Builds the specification's key from its 32-byte seed, which is all {@link #toBytes()} holds: a
     * pruned key is restored by {@link #fromSeedPruned} with its range, or from its cache. As slow as
     * {@link #generate()}.
     */
    public static XmssSecretKey fromBytes(byte[] bytes) {
        return new XmssSecretKey(Native.xmssFromBytes(Objects.requireNonNull(bytes, "bytes")));
    }

    /**
     * Loads a key, pruned or not, from its 32-byte seed, its 40-byte public key and the bytes of
     * {@link #cacheToBytes()}, building no tree. The cache is checked against the public key.
     */
    public static XmssSecretKey fromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        Native.requireLength(seed, Native.SEED_LENGTH, "seed");
        Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey");
        return new XmssSecretKey(Native.xmssFromCacheBytes(seed, publicKey, Objects.requireNonNull(cache, "cache")));
    }

    /** Returns the 32-byte secret seed. */
    public byte[] toBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssToBytes(borrowed.pointer());
        }
    }

    /**
     * Returns the key's cache, without any secret: its range, then the lowest level of its tree it
     * stores (80 MiB for the specification's key).
     */
    public byte[] cacheToBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssCacheToBytes(borrowed.pointer());
        }
    }

    /** Returns the 40-byte public key. */
    public byte[] publicKey() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssPublicKey(borrowed.pointer());
        }
    }

    /** Returns the first leaf index the key signs at: 0 unless pruned. */
    public long firstLeafIndex() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssLeafIndices(borrowed.pointer())[0];
        }
    }

    /** Returns the last leaf index the key signs at: 2^32 - 1 unless pruned. */
    public long lastLeafIndex() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssLeafIndices(borrowed.pointer())[1];
        }
    }

    /**
     * Signs a 40-byte message at an unsigned 32-bit leaf index, returning a 2264-byte signature
     * that starts with the leaf index. Throws {@link LeanPqException} if the leaf index is outside
     * the key's range.
     */
    public byte[] sign(byte[] message, long leafIndex) {
        Native.requireLength(message, Native.MESSAGE_LENGTH, "message");
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssSign(borrowed.pointer(), message, leafIndex);
        }
    }

    @Override
    public void close() {
        handle.close();
    }
}
