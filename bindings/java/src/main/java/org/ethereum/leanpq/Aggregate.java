package org.ethereum.leanpq;

import java.lang.foreign.MemorySegment;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Objects;

/**
 * A verified proof that every listed public key signed its message, across leanXMSS and
 * leanSPHINCS, and that the opening proofs of every listed leanPCS statement's claims verified. Its
 * encoding is the proof alone: send the claims and statements alongside it, or let the receiver
 * rebuild them, and check it with {@link #fromBytes(byte[], List, List, List)}.
 */
public final class Aggregate implements AutoCloseable {
    private final NativeHandle handle;

    Aggregate(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyAggregate);
    }

    /** {@link #fromBytes(byte[], List, List, List)} with no leanPCS statement. */
    public static Aggregate fromBytes(byte[] bytes, List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims) {
        return fromBytes(bytes, xmssClaims, sphincsClaims, List.of());
    }

    /**
     * Verifies that {@code bytes}, from {@link #toBytes()}, prove exactly the given claims and
     * 40-byte leanPCS statements, in any order; a repeat counts once. Throws {@link LeanPqException}
     * if the bytes are not a proof of exactly these.
     */
    public static Aggregate fromBytes(
            byte[] bytes, List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims, List<byte[]> leanpcsStatements) {
        Objects.requireNonNull(bytes, "bytes");
        byte[] xmssRecords = claimRecords(Objects.requireNonNull(xmssClaims, "xmssClaims"));
        byte[] sphincsRecords = claimRecords(Objects.requireNonNull(sphincsClaims, "sphincsClaims"));
        byte[] statements = statementRecords(Objects.requireNonNull(leanpcsStatements, "leanpcsStatements"));
        return new Aggregate(Native.aggregateFromBytes(
            bytes, xmssRecords, xmssRecords.length / Native.CLAIM_LENGTH,
            sphincsRecords, sphincsRecords.length / Native.CLAIM_LENGTH, statements));
    }

    /** Returns the proof alone, without its claims. */
    public byte[] toBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.aggregateToBytes(borrowed.pointer());
        }
    }

    /** The proven leanXMSS claims, strictly sorted. */
    public List<SignatureClaim> xmssClaims() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return claims(Native.xmssClaims(borrowed.pointer()));
        }
    }

    /** The proven leanSPHINCS claims, strictly sorted. */
    public List<SignatureClaim> sphincsClaims() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return claims(Native.sphincsClaims(borrowed.pointer()));
        }
    }

    /** The proven 40-byte leanPCS statements, strictly sorted by their bytes. */
    public List<byte[]> leanpcsStatements() {
        byte[] records;
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            records = Native.leanpcsStatements(borrowed.pointer());
        }
        if (records.length % Native.LEANPCS_STATEMENT_LENGTH != 0) {
            throw new LeanPqException("native statement data is not a multiple of " + Native.LEANPCS_STATEMENT_LENGTH + " bytes");
        }
        List<byte[]> statements = new ArrayList<>(records.length / Native.LEANPCS_STATEMENT_LENGTH);
        for (int offset = 0; offset < records.length; offset += Native.LEANPCS_STATEMENT_LENGTH) {
            statements.add(Arrays.copyOfRange(records, offset, offset + Native.LEANPCS_STATEMENT_LENGTH));
        }
        return List.copyOf(statements);
    }

    NativeHandle.Borrow borrow() {
        return handle.borrow();
    }

    @Override
    public void close() {
        handle.close();
    }

    static byte[] claimRecords(List<SignatureClaim> claims) {
        int count = claims.size();
        byte[] records = new byte[Math.multiplyExact(count, Native.CLAIM_LENGTH)];
        for (int index = 0; index < count; index++) {
            Objects.requireNonNull(claims.get(index), "claim").writeRecord(records, index * Native.CLAIM_LENGTH);
        }
        return records;
    }

    static byte[] statementRecords(List<byte[]> statements) {
        return records(statements, "statement");
    }

    /** Concatenates 40-byte statements or claim hashes. */
    static byte[] records(List<byte[]> values, String name) {
        List<byte[]> copy = List.copyOf(values);
        byte[] records = new byte[Math.multiplyExact(copy.size(), Native.LEANPCS_STATEMENT_LENGTH)];
        for (int index = 0; index < copy.size(); index++) {
            byte[] value = Native.requireLength(copy.get(index), Native.LEANPCS_STATEMENT_LENGTH, name);
            System.arraycopy(value, 0, records, index * Native.LEANPCS_STATEMENT_LENGTH, value.length);
        }
        return records;
    }

    private static List<SignatureClaim> claims(byte[] records) {
        if (records.length % Native.CLAIM_LENGTH != 0) {
            throw new LeanPqException("native claim data is not a multiple of " + Native.CLAIM_LENGTH + " bytes");
        }
        List<SignatureClaim> claims = new ArrayList<>(records.length / Native.CLAIM_LENGTH);
        for (int offset = 0; offset < records.length; offset += Native.CLAIM_LENGTH) {
            claims.add(new SignatureClaim(
                Arrays.copyOfRange(records, offset, offset + Native.PUBLIC_KEY_LENGTH),
                Arrays.copyOfRange(records, offset + Native.PUBLIC_KEY_LENGTH, offset + Native.CLAIM_LENGTH)));
        }
        return List.copyOf(claims);
    }
}
