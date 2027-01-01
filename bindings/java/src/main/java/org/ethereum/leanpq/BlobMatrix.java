package org.ethereum.leanpq;

import java.lang.foreign.MemorySegment;
import java.util.List;
import java.util.Objects;

/**
 * Data-availability blobs, encoded and committed to, which an aggregation proves. Aggregating does not
 * consume it: close it to free it.
 */
public final class BlobMatrix implements AutoCloseable {
    private final NativeHandle handle;

    private BlobMatrix(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyBlobMatrix);
    }

    /**
     * Encodes 1 to {@link LeanPq#MAX_BLOBS} blobs of {@link LeanPq#BLOB_LENGTH} bytes and commits to
     * them. Throws {@link LeanPqException} for another number of blobs, and
     * {@link IllegalArgumentException} for a blob of another length.
     */
    public static BlobMatrix build(List<byte[]> blobs) {
        return new BlobMatrix(Native.blobMatrixCreate(Objects.requireNonNull(blobs, "blobs")));
    }

    /** The 40-byte DA commitment an aggregation of these blobs carries. */
    public byte[] commitment() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.blobMatrixCommitment(borrowed.pointer());
        }
    }

    NativeHandle.Borrow borrow() {
        return handle.borrow();
    }

    @Override
    public void close() {
        handle.close();
    }
}
