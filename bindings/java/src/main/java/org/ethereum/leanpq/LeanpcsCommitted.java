package org.ethereum.leanpq;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A leanPCS commitment with what opens it, from {@link LeanPq#leanpcsCommit(long[])}. It opens once. Until
 * then it holds the words and their encoding: close it to free them.
 */
public final class LeanpcsCommitted implements AutoCloseable {
    private final NativeHandle handle;

    LeanpcsCommitted(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyLeanpcsCommitted);
    }

    /** The 64-byte commitment: the root (40 bytes), then the out-of-domain value (24). */
    public byte[] commitment() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.leanpcsCommitment(borrowed.pointer());
        }
    }

    /**
     * Returns the claim that the polynomial takes a value at {@code point}, {@code n} elements of 24
     * bytes, and the opening proof that proves it. Throws {@link LeanPqException} for a point of another
     * length, which leaves the commitment to open, and if it is already opened. Runs on the prover,
     * as an aggregation does.
     */
    public LeanpcsOpenedClaim open(byte[] point) {
        Objects.requireNonNull(point, "point");
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.leanpcsOpen(borrowed.pointer(), point);
        }
    }

    @Override
    public void close() {
        handle.close();
    }
}
